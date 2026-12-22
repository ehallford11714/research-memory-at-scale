"""Structured depth test. The address policy has no access to the source bits."""
import csv,hashlib,json,itertools
from pathlib import Path
KEYS="ABCDEF"
M=len(KEYS)
TASKS=(('fixed',1),('fixed',2),('fixed',3),('fold',3),('feedback',1),('feedback',2),('feedback',3))
DEPTH=3
HIST=range(1<<M)
ROOT=Path("results/depth")
MODELS=json.loads(Path(__file__).with_name('models.json').read_text())
def sha(f):
    with Path(f).open('rb') as g:return hashlib.file_digest(g,'sha256').hexdigest()
def bits(i):
    return tuple(map(int,format(i,'06b')))
def prompt(i):
    return ('Copy the value of each requested letter from the table. Answer each with 0 or 1.\nTable:\n'
            +''.join(k+'='+str(x)+'\n'for k,x in zip(KEYS,bits(i)))+'Requests:\n')
def advance(mode,b,j,a,y):
    return (b*j+a+(y if mode=='feedback' else 0))%(2 if mode=='fold' else M)
def walk(mode,b,d,read):
    # Ordered tuples for every public word, in length then lexicographic order.
    frontier=[()]
    paths=[]
    for t in range(d+1):
        nxt=[]
        for prefix in frontier:
            j=prefix[-1] if prefix else 0
            path=prefix if prefix else (0,)
            val=read(path)
            paths.append((path,val))
            if t<d:
                nxt.extend(path+(advance(mode,b,j,a,int(val>.5)),) for a in range(b))
        frontier=nxt
    return paths
def nbits(n):return (n-1).bit_length()
def write(f,rows):
    with Path(f).open('w',newline='') as g:
        w=csv.DictWriter(g,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def theory(mode,b,d):
    profiles=[];endpoint=[];rs=[];masks=[]
    for i in HIST:
        x=bits(i)
        paths=walk(mode,b,d,lambda path:x[path[-1]])
        profiles.append(tuple(v for _,v in paths))
        endpoint.append(profiles[-1][-b**d:])
        seen={p[-1] for p,v in paths}
        rs.append(len(seen));masks.append(seen)
    for i in HIST:
        for h in HIST:
            assert (profiles[i]==profiles[h])==all(bits(i)[j]==bits(h)[j]for j in masks[i])
    n=len(set(profiles));e=len(set(endpoint))
    assert sum(1<<r for r in rs)==n*len(HIST)
    if mode!='feedback':
        assert n==e==1<<min(2 if mode=='fold'else M,b**d)
    return dict(mode=mode,b=b,d=d,leaves=b**d,nodes=len(profiles[0]),min_R=min(rs),mean_R=sum(rs)/len(HIST),
                max_R=max(rs),trace_codes=n,bits=nbits(n),terminal_codes=e,terminal_bits=nbits(e),
                raw_leaves=min(M,b**d),all_bits=M)
if __name__=='__main__':
    ROOT.mkdir(exist_ok=True,parents=True)
    records=[theory('fixed',1,0)]+[theory(mode,b,d) for mode,b in TASKS for d in range(1,DEPTH+1)]
    write(ROOT/'prior.csv',records)
    print((ROOT/'prior.csv').read_text())
