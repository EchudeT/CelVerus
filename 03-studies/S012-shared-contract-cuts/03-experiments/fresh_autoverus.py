"""Official comparator on the first frozen task in each new project group."""
from collections import defaultdict
from pathlib import Path
from types import SimpleNamespace
import argparse
import os
import re
import shutil
import sys

import scoped_run as sc
from proof_structure_audit import RUN, OUT

sys.path.insert(0,str(sc.p.STUDY.parent/'S004-obligation-bridge-repair/03-experiments'))


def main(repeat_service=False, only=None):
    import verusweave_agent as official
    # The official runner records git rev-parse at the end of a task.
    i=int(os.environ.get('GIT_CONFIG_COUNT','0'))
    os.environ.update({'GIT_CONFIG_COUNT':str(i+1),'GIT_CONFIG_KEY_'+str(i):'safe.directory',
                       'GIT_CONFIG_VALUE_'+str(i):sc.ext.ROOT.as_posix()})
    groups=defaultdict(list)
    for row in sc.read(RUN/'fresh.json'):
        groups[row['group']].append(row)
    primary=OUT/'autoverus'
    out=OUT/'autoverus-service-replay' if repeat_service else primary
    out.mkdir(exist_ok=True,parents=True)
    for group,rows in groups.items():
        if only and group!=only:
            continue
        if repeat_service:
            prior=primary/(group+'.json')
            if not prior.exists() or not sc.read(prior)['infrastructure_error']:
                continue
        row=rows[0]
        dest=out/(group+'.json')
        if dest.exists():
            continue
        original=sc.source(row,'holdout').decode()
        args=SimpleNamespace(retry_service=False,minutes=5,max_output_tokens=32768,model=sc.ext.MODEL,
            effort='low',max_responses=0,total_output_tokens=0,max_checks=0,baseline_attempts=3)
        with sc.scratch() as temp:
            work=Path(temp)
            shutil.copy2(sc.ext.native.API.__file__,work/'model-client.py')
            check=sc.ext.native.SourceTools(original,work,1)
            check.verify(90)
            task=dict(task_id=row['task'],folder_id=group,proof_style='proof-annotation',source_text=original,
                      initial_feedback=check.checks[-1]['diagnostic'])
            folder=work/'outputs'/(group+'__autoverus')
            try:
                result=official.job(task,'autoverus',work,args)
            except RuntimeError:
                log=folder/'official.log'
                if log.is_file():
                    lines=log.read_text(encoding='utf-8',errors='replace').splitlines()
                    print('official launcher:',lines[-1][:250],flush=True)
                raise
            record={k:v for k,v in result.items() if k not in ('calls','checks','error','transport_errors')}
            record.update(calls=len(result['calls']),checks=len(result['checks']),raw_accepted=result['accepted'],
                          accepted=bool(result['accepted'] and result['seconds']<=args.minutes*60))
            if result['infrastructure_error']:
                message=result.get('error') or ''
                record['transport_indicators']=[name for name,pattern in (
                    ('timeout',r'tim(?:ed?\s*out|eout)'),('http',r'HTTP [45]\d\d'),
                    ('connection',r'connection|stream'),('provider',r'provider response failed'))
                    if re.search(pattern,message,re.I)]
            if result['accepted']:
                candidate=(folder/result['final_candidate']).read_text(encoding='utf-8')
                record['replay']=sc.ext.verify_one(original,candidate,300)
                assert record['replay']['accepted']
                (out/(group+'.rs')).write_text(candidate,encoding='utf-8')
            sc.p.rep.dump(dest,record)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--repeat-service',action='store_true',
                        help='Run a separate fresh attempt only for a primary transport error.')
    parser.add_argument('--group')
    args=parser.parse_args()
    main(args.repeat_service,args.group)
