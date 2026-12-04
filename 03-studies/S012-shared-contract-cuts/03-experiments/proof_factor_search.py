"""Certify local cuts and goal factors independently and assemble the surviving certificates."""
from hashlib import sha256
import re
import time

import obligation_factors as shape
import focused_search as local
import scoped_relations as sr

EMPTY=dict(calls=[],facts=[],split=None,axis=None)


def digest(s):
    return sha256(s.encode()).hexdigest()


def leaf_steps(fac):
    n=shape.fs.node(fac['goal'])
    if n is None:
        return ''
    sides=shape.p.binary(n,'==') or shape.p.binary(n,'===')
    if sides:
        a,b=map(shape.fs.text,sides)
        return 'assert(('+a+') =~= ('+b+'));'
    if re.search(r'(?:[%*/])',fac['goal']):
        premise=shape.conjunction(fac['guards']) if fac['guards'] else 'true'
        return 'assert(('+premise+') ==> ('+fac['goal']+')) by (nonlinear_arith);'
    return ''


def certificate(space,fac,plan,extra='',tactic=False):
    calls='\n'.join(plan['calls'])
    facts='\n'.join(shape.wrap(a,'') for a in plan['facts'])
    support='\n'.join(s for s in [extra,calls,facts,leaf_steps(fac) if tactic else ''] if s)
    if plan['split']:
        case=plan['split']
        body='assert(('+fac['goal']+'));'
        support+='\nif ('+case+') {\n'+body+'\n} else {\n'+body+'\n}'
    idx=plan.get('axis')
    if idx is None or space['where'] or idx>=len(fac.get('axes',[])):
        return shape.wrap(fac,support),''
    axis=fac['axes'][idx]
    # Each helper proves exactly its local sequent for arbitrary original parameters.
    name='fact_induct_'+digest(shape.wrap(fac)+support+str(idx))[:16]
    receiver='self.' if space['method'] else ('Self::' if space['associated'] else '')
    params=[k for k in space['params'] if k!='self']+list(fac['bind'])
    arguments=', '.join(params)
    nextargs=', '.join(axis['next'] if k==axis['var'] else k for k in params)
    pre=space['pre']+fac['guards']
    guard=shape.conjunction([sr.substitute(a,{axis['var']:'('+axis['next']+')'}) for a in pre
                             if axis['var'] in sr.words(a)]+[axis['test']])
    sig=space['signature'].strip()[1:-1].strip().rstrip(',')
    if any(not v for v in fac['bind'].values()):
        return shape.wrap(fac,support),''
    sig=', '.join(x for x in [sig,', '.join(k+': '+v for k,v in fac['bind'].items())] if x)
    req='requires '+', '.join(pre)+',\n' if pre else ''
    step='if '+guard+' { '+receiver+name+'('+nextargs+'); '+('assert('+axis['fact']+');' if axis['fact'] else '')+' }'
    helper=('proof fn '+name+space['generic']+'('+sig+')\n'+req+'ensures '+fac['goal']+',\ndecreases '+axis['rank']+',\n'
            +'{\n'+step+'\n'+support+'\n}')
    return shape.wrap(fac,receiver+name+'('+arguments+');'),helper


def assembled(space,fragments):
    statements='\n'.join(dict.fromkeys(body for body,helper in fragments if body))
    helpers='\n'.join(dict.fromkeys(helper for body,helper in fragments if helper))
    return shape.restore(space,statements,helpers)


def cut_factor(parent,sub):
    # The additional arbitrary variable cannot escape its cut; the parent binds its own variables.
    out=dict(bind={**parent['bind'],**sub['bind']},guards=parent['guards']+sub['guards'],goal=sub['goal'],
             axes=parent['axes'])
    out['trigger']=shape.trigger(out)
    return out


def native_search(space,answers,check,limit,initial_cost,*,max_checks=45):
    """check(projected_factor_or_None, restored_body, remaining_time) verifies a disposable probe or the original."""
    start=time.monotonic()
    charged=initial_cost
    receipts=[]
    cache={}
    solved={}
    facts={}
    accepted=[]
    origins=[]
    factors=space['factors']
    answer_delay=sum(r.get('seconds',0) for r in answers.values())
    selections={i:answers.get(i,{}).get('plans',[]) for i in range(len(factors))}
    def remaining():
        return limit-charged-(time.monotonic()-start)

    def probe(fac,fragments,label):
        body=assembled(space,fragments)
        scope=shape.wrap(fac) if fac else ''
        key=digest(scope+'\0'+body)
        if key in cache:
            return cache[key]
        left=remaining()
        if left<1 or len(receipts)>=(max_checks-1 if fac else max_checks) or len(body)>80000:
            return False
        record=check(fac,body,min(25,left))
        ok=record['accepted'] and remaining()>=0
        receipts.append(dict(query=label,kind='projection' if fac else 'original',scope=digest(scope)[:12],
                             source=key,accepted=ok,timeout=record['timeout'],seconds=record['seconds']))
        cache[key]=ok
        return ok

    def final(fragments,stage,method):
        if not probe(None,fragments,stage+'/'+method):
            return None
        return dict(stage=stage,method=method,body=assembled(space,fragments),charged=limit-remaining(),
                    checks=receipts,solved=list(solved),factors=len(factors),cuts=list(facts),origins=origins,model_seconds=answer_delay)

    def all_parts():
        return list(accepted)

    def retain(i,fragment,kind,stage):
        accepted.append(fragment)
        origins.append(dict(factor=i,kind=kind,stage=stage,order=len(accepted)-1))

    for stage in ['static','model']:
        if stage=='model':
            if not any(selections.values()):
                break
            charged+=answer_delay
        batches={i:([EMPTY,dict(EMPTY,axis=0)] if stage=='static' and f.get('axes') else [EMPTY])
                 if stage=='static' else selections[i] for i,f in enumerate(factors)}
        # Check two whole-function proposals; retain this verifier control separately from composition.
        for ri in range(1 if stage=='static' else 2):
            full=[certificate(space,f,bs[min(ri,len(bs)-1)] if bs else EMPTY) for i,f in enumerate(factors)
                  for bs in [batches[i]]]
            delivered=final(full,stage,'same-plan-'+str(ri))
            if delivered:
                return delivered
        # A model-independent failed query cannot consume the entire shared native budget.
        planned=0
        for i,fac in enumerate(factors):
            if i in solved or remaining()<1:
                continue
            for plan in batches[i]:
                frag=certificate(space,fac,plan)
                prior=all_parts()
                if probe(fac,[*prior,frag],stage+'/factor'):
                    solved[i]=frag
                    retain(i,frag,'goal',stage)
                    break
                if stage=='static':
                    alt=certificate(space,fac,plan,tactic=True)
                    if alt!=frag and probe(fac,[*prior,alt],'static/tactic'):
                        solved[i]=alt
                        retain(i,alt,'goal',stage)
                        break
                    planned+=1
                    if planned>=15:
                        break
                else:
                    # An unsolved compound plan still supplies independently checkable cuts.
                    for sub in plan['facts']:
                        cf=cut_factor(fac,sub)
                        key=shape.wrap(cf)
                        if key in facts:
                            continue
                        for calls in [[],plan['calls']]:
                            edge=certificate(space,cf,dict(EMPTY,calls=calls,axis=plan['axis']))
                            if probe(cf,[*all_parts(),edge],'model/cut'):
                                facts[key]=edge
                                retain(i,edge,'cut',stage)
                                break
                    for moves in [dict(EMPTY,calls=plan['calls'],axis=plan['axis']),
                                  dict(EMPTY,axis=plan['axis'],split=plan['split'])]:
                        candidate=certificate(space,fac,moves,tactic=False)
                        if probe(fac,[*all_parts(),candidate],'model/recombine'):
                            solved[i]=candidate
                            retain(i,candidate,'goal',stage)
                            break
                    if i in solved:
                        break
        if stage=='model' and (solved or facts):
            # Reopen a pending factor when a later certificate shares a concrete observation.
            for i,fac in enumerate(factors):
                if i in solved or remaining()<1:
                    continue
                active=sr.words(fac['goal'])-shape.STOP
                producers=[j for j in solved if j!=i and active & sr.words(factors[j]['goal'])]
                if not producers and not facts:
                    continue
                moves=[EMPTY]+[dict(EMPTY,calls=plan['calls'],axis=plan['axis']) for plan in batches[i]]
                for move in moves:
                    fragment=certificate(space,fac,move)
                    if probe(fac,[*all_parts(),fragment],'model/resume'):
                        solved[i]=fragment
                        retain(i,fragment,'resumed-goal',stage)
                        break
        if solved or facts:
            delivered=final(all_parts(),stage,'compose')
            if delivered:
                return delivered
    return dict(stage=None,method=None,charged=limit-remaining(),checks=receipts,solved=list(solved),
                factors=len(factors),cuts=list(facts),origins=origins,model_seconds=answer_delay)
