"""Score official AutoVerus on every registered new target under the same 300-second clock."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import os
import re
import shutil

import fresh_autoverus as runner
import substitution_trial as trial

sc = trial.sc
OUT = trial.OUT/'autoverus-new'


def main(rows=None, out=OUT, *, diagnose=False):
    i=int(os.environ.get('GIT_CONFIG_COUNT','0'))
    os.environ.update({'GIT_CONFIG_COUNT':str(i+1),'GIT_CONFIG_KEY_'+str(i):'safe.directory',
                       'GIT_CONFIG_VALUE_'+str(i):sc.ext.ROOT.as_posix()})
    out.mkdir(exist_ok=True,parents=True)
    def one(row):
        k=row['task']
        path=out/(k+'.json')
        if path.exists():
            return sc.read(path)
        original=sc.source(row,'holdout').decode()
        elapsed=0
        result=dict(task=k,group=row['group'],attempts=[],accepted=False)
        for attempt in range(2):
            minutes=int((300-elapsed)//60)
            if minutes<1:
                break
            args=SimpleNamespace(retry_service=False,minutes=minutes,max_output_tokens=32768,model=sc.ext.MODEL,
                  effort='low',max_responses=0,total_output_tokens=0,max_checks=0,baseline_attempts=3)
            with sc.scratch() as temp:
                work=Path(temp)
                shutil.copy2(sc.ext.native.API.__file__,work/'model-client.py')
                check=sc.ext.native.SourceTools(original,work,1)
                check.verify(90)
                task=dict(task_id=k,folder_id=row['group'],proof_style='proof-annotation',source_text=original,
                          initial_feedback=check.checks[-1]['diagnostic'])
                native=runner.official.job(task,'autoverus',work,args)
                elapsed+=native['seconds']
                message=native.get('error') or ''
                result['attempts'].append(dict(seconds=native['seconds'],stop=native['stop'],
                    configuration=native['config'],model=native['model'],revision=native['artifact_revision'],
                    calls=len(native['calls']),checks=len(native['checks']),service=native['infrastructure_error'],
                    timeout_response=bool(re.search('timed out|timeout',message,re.I)),raw_accepted=native['accepted']))
                if diagnose and message:
                    status=re.findall(r'\b(?:401|402|403|404|408|429|500|502|503|504)\b',message)
                    classes=re.findall(r'timeout|timed out|rate limit|quota|insufficient|usage limit|connection refused|connection reset|permission denied|access denied|network is unreachable|invalid api key|authentication|no such file|filename too long|WinError \d+|HTTPError|URLError',message,re.I)
                    result['attempts'][-1]['error_categories']=sorted(set(status+[c.lower() for c in classes]))
                if native['accepted']:
                    source=(work/'outputs'/(row['group']+'__autoverus')/native['final_candidate']).read_text(encoding='utf8')
                    replay=sc.ext.verify_one(original,source,90)
                    assert replay['accepted']
                    result.update(accepted=elapsed<=300,replay=replay,proof=source,
                                  sha256=sha256(source.encode()).hexdigest())
                    break
                if not native['infrastructure_error']:
                    break
        result['seconds']=elapsed
        result['service']=not result['accepted'] and result['attempts'][-1]['service']
        sc.p.rep.dump(path,result)
        return result
    with ThreadPoolExecutor(max_workers=2) as workers:
        records=list(workers.map(one,trial.old.rows('new') if rows is None else rows))
    print('official',len(records),'delivered',sum(r['accepted'] for r in records),
          'service',sum(r['service'] for r in records),flush=True)


if __name__=='__main__':
    main()
