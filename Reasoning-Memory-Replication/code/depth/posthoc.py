"""Exploratory follow-ups. No changes to prespecified primary outcomes."""
from collections import Counter
from statistics import mean
from design import ROOT,HIST,walk,bits,write,MODELS
from analyze import rows,measure
from report import emit
import math

def ceiling_at(hmax,h):
    return next(k for k,v in enumerate(hmax) if v>=h)

def main():
    prior=rows(ROOT/'prior.csv')
    cells=rows(ROOT/'cells.csv')
    bykey={(v['model'],v['mode'],v['b'],v['d']):v for v in cells}
    def cost(v,k):return int(v[k])
    results=[];profiles=[]
    for c in prior:
        mode=c['mode'];b=int(c['b']);d=int(c['d'])
        hist=Counter(tuple(y for _,y in walk(mode,b,d,lambda p:bits(i)[p[-1]]))for i in HIST)
        sizes=sorted(hist.values(),reverse=True)
        assert all(x.bit_count()==1 for x in sizes) and sum(sizes)==64
        assert len(sizes)==int(c['trace_codes'])
        hmax=[sum(sizes[:2**k]) for k in range(7)]
        fix=dict(mode=mode,b=b,d=d,counts=' '.join(map(str,sizes)),**{f'correct_{k}b':v for k,v in enumerate(hmax)},
                 min_95=ceiling_at(hmax,61),min_all=ceiling_at(hmax,64))
        profiles.append(fix)
        for model in MODELS:
            row=bykey[model,mode,str(b),str(d)]
            h=cost(row,'full_hit');w=cost(row,'bits')
            assert h<=hmax[w]
            if mode!='feedback' and h>32:assert w>=int(c['bits'])
            results.append(dict(model=model,mode=mode,b=b,d=d,observed=h,width=w,oracle_min=ceiling_at(hmax,h),
                         oracle_max=hmax[w],unattained=hmax[w]-h,baseline_diff=int(c['bits'])!=int(c['raw_leaves'])))
    write(ROOT/'coverage.csv',profiles);write(ROOT/'accuracy-frontier.csv',results)
    for s in profiles:
        if s['mode']=='feedback'and s['b']==2 and s['d']==2:print('Feedback, b=2 d=2',s)
    for m in list(MODELS)+['pooled']:
        sel=[v for v in cells if int(v['d']) and (m=='pooled'or v['model']==m)]
        sel2=[v for v in sel if v['ideal_bits']!=v['raw_leaves']]
        per=[v for v in results if v['d'] and (m=='pooled'or v['model']==m)]
        print(m,'discordant cells',len(sel2),'absolute error sums and hits',[(k,sum(abs(int(v[k])-int(v['bits']))for v in sel2),sum(v[k]==v['bits'] for v in sel2))for k in ('ideal_bits','raw_leaves','all_bits')])
        print(' lower/equal/higher', [sum(int(v['bits'])-int(v['ideal_bits'])==j for v in sel) for j in range(-6,7)],'over half, model gaps',sum(v['observed']>32 for v in per),sum(v['width']>v['oracle_min'] for v in per))
    # Substitute only the 24 available Granite fresh scores. A changed early
    # digit would require unobserved paths. Abort if any early digit changes.
    obs={(int(r['i']),r['path']):float(r['p'])for r in rows(ROOT/'granite/observations.csv')}
    replay=rows(ROOT/'granite/replay.csv')
    for r in replay:
        assert not int(r['disagree']) or len(r['path'])==4
        obs[int(r['i']),r['path']]=float(r['fresh'])
    updated=[measure('granite',obs,c)for c in prior]
    write(ROOT/'granite-replay-sensitivity.csv',updated)
    for key in ['trace_codes','bits','terminal_codes','terminal_bits','full_hit','terminal_hit','prob_codes','prob_bits']:
        diffs=sum(int(v[key])!=int(bykey['granite',v['mode'],str(v['b']),str(v['d'])][key])for v in updated)
        print('Granite cells changed',key,diffs)
    print('Granite mean absolute replay gap',mean(float(v['error'])for v in replay))
    ctrl=rows(ROOT/'granite/controls.csv')
    assert len(ctrl)==8 and [int(r['i'])for r in ctrl]==list(range(0,64,9))
    assert max(float(r['packed_max_gap']) for r in ctrl)==0
    raw={(int(r['i']),r['path']):float(r['p']) for r in rows(ROOT/'granite/observations.csv')}
    for r in ctrl:
        i=int(r['i'])
        assert r['path']=='AAAA' and float(r['cached'])==raw[i,'AAAA']
        assert r['frozen_digits']==''.join(str(int(raw[i,'A'*k]>.5)) for k in (1,2,3))
        for arm in ['solo','chunked','original','clone','duplicate']:
            z,o=float(r[arm+'_zero']),float(r[arm+'_one'])
            assert abs(float(r[arm])-1/(1+math.exp(z-o)))<1e-14
        assert float(r['fresh'])==obs[i,'AAAA']
        assert float(r['clone_max_logit_gap'])==0 and float(r['clone_max_gap'])==0
    print('PASS: Granite follow-up frozen histories and control probabilities')
    print('Granite logit checks' ,sum(int(r['packed_checks']) for r in ctrl))
    for key in ['clone_max_gap','duplicate_max_gap','solo_chunk_gap','chunk_original_gap']:
        print('Granite',key,max(float(r[key])for r in ctrl))
    print('Granite decision changes between execution modes')
    for a,b in [('solo','chunked'),('original','clone'),('original','duplicate'),('cached','solo')]:
        print(a,b,sum((float(r[a])>.5)!=(float(r[b])>.5) for r in ctrl))
    emit('control',[[f"{int(r['i']):06b}"]+[f"{float(r[k]):.3f}"for k in ('cached','fresh','solo','chunked','original','clone','duplicate')]for r in ctrl])
if __name__=='__main__':main()
