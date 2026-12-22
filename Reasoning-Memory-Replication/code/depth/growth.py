"""Generate trace counts by splitting partial assignments one level at a time.

The graph is a deterministic binary reader with public actions, started at
address zero. A state stores the bits known in one transcript, and the set of
addresses at exactly its current depth. No full input table is generated.
The list can nevertheless become exponentially large in the number of reads.
"""
import csv,itertools
from collections import Counter
from design import TASKS,DEPTH,ROOT,nbits,write

def split(states,step,b):
    hist=Counter()
    children=[]
    for known,level in states:
        nxt={step(j,known[j],a) for j in level for a in range(b)}
        new=sorted(nxt-known.keys())
        hist[len(new)]+=1
        for vals in itertools.product((0,1),repeat=len(new)):
            children.append((known | dict(zip(new,vals)),nxt))
    assert len(children)==sum(n*2**r for r,n in hist.items())
    return children,hist

def advance(mode,b,dmax,mod):
    assert b>=1 and mod>=1 and dmax>=0
    step=lambda j,y,a:(j*b+a+(y if mode=='feedback'else 0))%mod
    states=[({0:y},{0}) for y in range(2)]
    for d in range(1,dmax+1):
        old=len(states)
        states,h=split(states,step,b)
        n=len(states)
        assert len({tuple(sorted(z.items()))for z,_ in states})==n
        yield dict(mode=mode,b=b,d=d,mod=mod,parents=old,
                   new_reads=' '.join(str(j)+'='+str(h[j])for j in sorted(h)),
                   trace_codes=n,bits=nbits(n),added_bits=nbits(n)-nbits(old))

if __name__=='__main__':
    with (ROOT/'prior.csv').open() as f:
        truth={(r['mode'],int(r['b']),int(r['d'])):int(r['trace_codes'])for r in csv.DictReader(f)}
    table=[row for mode,b in TASKS for row in advance(mode,b,DEPTH,2 if mode=='fold' else 6)]
    for x in table:assert truth[x['mode'],x['b'],x['d']]==x['trace_codes']
    write(ROOT/'growth.csv',table)
    large=list(advance('feedback',1,63,1_000_000))
    assert all(x['trace_codes']==x['d']+2 for x in large)
    write(ROOT/'unary-example.csv',large)
    print('PASS: all 21 positive-depth predictions by incremental splitting')
    print('Unary example on one million addresses at depth 63:',large[-1])
