"""Reconstruct the model-specific minimum messages from archived scores."""
import argparse,csv,itertools,sys,json
from statistics import mean
from pathlib import Path
from design import MODELS,ROOT,HIST,KEYS,walk,write,bits,nbits,sha,theory
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import graphs
def rows(file):
    with file.open() as h:return list(csv.DictReader(h))
def measure(model,obs,cell):
    b,d=int(cell['b']),int(cell['d'])
    mode=cell['mode']
    assert cell=={k:str(v) for k,v in theory(mode,b,d).items()}
    def profile(read):return tuple(v for _,v in walk(mode,b,d,read))
    ideal=[profile(lambda path:bits(i)[path[-1]])for i in HIST]
    probs=[profile(lambda path:obs[i,''.join(KEYS[j] for j in path)])for i in HIST]
    native=[tuple(int(x>.5) for x in r)for r in probs]
    n=len(set(native)); m=len({r[-b**d:]for r in native})
    adj,_=graphs._relations(probs,.05)
    clique=graphs._clique(adj)
    c,colors=graphs._color(adj,clique)
    assert set(colors)==set(range(c))
    split=merged=wide=close=0
    for i,j in itertools.combinations(HIST,2):
        same=ideal[i]==ideal[j];equal=native[i]==native[j]
        edge=(adj[i]>>j)&1
        assert not edge or colors[i]!=colors[j]
        split+=same and not equal
        merged+=not same and equal
        wide+=same and edge
        close+=not same and not edge
    hit=sum(a==z for u,v in zip(ideal,native)for a,z in zip(u[-b**d:],v[-b**d:]))
    full=sum(u==v for u,v in zip(ideal,native))
    delta=max(abs(a-z) for u,v in zip(ideal,probs)for a,z in zip(u,v))
    assert delta>.1 or (wide==close==0)
    assert (wide or close) or c==int(cell['trace_codes'])
    return dict(model=model,mode=mode,b=b,d=d,leaves=b**d,
        trace_codes=n,bits=nbits(n),terminal_codes=m,terminal_bits=nbits(m),
        ideal_codes=int(cell['trace_codes']),ideal_bits=int(cell['bits']),
        ideal_terminal_codes=int(cell['terminal_codes']),ideal_terminal_bits=int(cell['terminal_bits']),
        raw_leaves=int(cell['raw_leaves']),all_bits=int(cell['all_bits']),
        terminal_hit=hit,terminal_n=len(HIST)*b**d,terminal_accuracy=hit/(len(HIST)*b**d),
        full_hit=full,full_accuracy=full/len(HIST),split_pairs=split,merged_pairs=merged,
        prob_bits=nbits(c),prob_codes=c,wide_pairs=wide,close_pairs=close,
        certified=int(not (wide or close)),delta=delta,clique_size=len(clique),
        colors=' '.join(map(str,colors)),clique=' '.join(map(str,clique)))
def summary(key,group,subset):
    assert group
    avg=lambda name:mean(x[name]for x in group)
    err=lambda a,b:mean(abs(x[a]-x[b])for x in group)
    hits=lambda a,b:sum(x[a]==x[b]for x in group)
    return dict(model=key,group=subset,n=len(group),
        mae=err('bits','ideal_bits'),hits=hits('bits','ideal_bits'),
        naive_mae=err('bits','raw_leaves'),naive_hits=hits('bits','raw_leaves'),
        six_mae=err('bits','all_bits'),six_hits=hits('bits','all_bits'),
        count_hits=hits('trace_codes','ideal_codes'),
        partition_hits=sum(x['split_pairs']==x['merged_pairs']==0 for x in group),
        perfect_cells=sum(x['full_accuracy']==1 for x in group),
        end_hits=hits('terminal_bits','ideal_terminal_bits'),end_mae=err('terminal_bits','ideal_terminal_bits'),
        terminal_accuracy=avg('terminal_accuracy'), full_accuracy=avg('full_accuracy'),
        split_pairs=sum(x['split_pairs']for x in group),merged_pairs=sum(x['merged_pairs']for x in group),
        prob_hits=hits('prob_bits','ideal_bits'),prob_mae=err('prob_bits','ideal_bits'),
        prob_count_hits=hits('prob_codes','ideal_codes'),certified=sum(x['certified']for x in group),
        mean_bits=avg('bits'), mean_prob_bits=avg('prob_bits'), extra_prob=sum(x['bits']<x['prob_bits']for x in group))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--model',choices=MODELS)
    p.add_argument('--root',type=Path,default=ROOT)
    args=p.parse_args();root=args.root
    sel=[args.model] if args.model else list(MODELS)
    out=[];sums=[]
    cells=rows(root/'prior.csv')
    for k in sel:
        folder=root/k;cfg=json.loads((folder/'config.json').read_text())
        for name,file in [('prior',root/'prior.csv'),('inference',Path(__file__).with_name('run.py')),
                          ('design',Path(__file__).with_name('design.py')), ('data',folder/'observations.csv')]:
            assert sha(file)==cfg[name],name
        obs={(int(r['i']),r['path']):float(r['p'])for r in rows(folder/'observations.csv')}
        assert len(obs)==cfg['rows']
        for cell in cells:out.append(measure(k,obs,cell))
    for k in sel+['pooled']:
        for mode in ['all','fixed','fold','feedback']:
            group=[r for r in out if r['d'] and (k=='pooled' or r['model']==k) and (mode=='all' or r['mode']==mode)]
            s=summary(k,group,mode);sums.append(s)
            if mode=='all':print(k,s['hits'],'/',s['n'],'hits, MAE',round(s['mae'],4),'bits, probability hits',s['prob_hits'])
    write(root/'cells.csv',out);write(root/'summary.csv',sums)
if __name__=='__main__':main()
