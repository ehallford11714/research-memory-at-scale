"""Batched branching teacher-free digit reads with llama.cpp on CPU.
Uses shared-prefix KV slots. Every unique request path has one greedy trace.
"""
import argparse,ctypes,math,platform,time
from collections import defaultdict
from pathlib import Path
import llama_cpp as c
from design import TASKS,MODELS,DEPTH,KEYS,HIST,ROOT,sha,prompt,advance,write,walk
import json
CTX=3072
SEQS=256
BATCH=1024

class Decoder:
    def __init__(self,path,threads):
        c.llama_backend_init()
        mp=c.llama_model_default_params()
        mp.n_gpu_layers=0
        self.model=c.llama_model_load_from_file(str(path).encode(),mp)
        assert self.model
        cp=c.llama_context_default_params()
        cp.n_ctx=CTX;cp.n_seq_max=SEQS;cp.n_batch=BATCH;cp.n_ubatch=BATCH
        cp.n_threads=threads;cp.n_threads_batch=threads
        cp.kv_unified=True;cp.n_outputs_max=SEQS;cp.n_outputs_max_per_seq=1
        self.ctx=c.llama_init_from_model(self.model,cp)
        assert self.ctx
        self.kv=c.llama_get_memory(self.ctx)
        self.vocab=c.llama_model_get_vocab(self.model)
        self.batch=c.llama_batch_init(BATCH,0,1)
        self.count=0
        u,v=self.tok('0'),self.tok('1')
        assert len(u)==len(v)==1 and u!=v
        self.zero,self.one=u[0],v[0]
        self.params=c.llama_model_n_params(self.model)
    def close(self):
        c.llama_batch_free(self.batch)
        c.llama_free(self.ctx)
        c.llama_model_free(self.model)
        c.llama_backend_free()
    def tok(self,s,begin=False):
        a=s.encode();T=c.llama_token*(len(a)+16);z=T()
        n=c.llama_tokenize(self.vocab,a,len(a),z,len(z),begin,False)
        assert n>0
        return tuple(z[:n])
    def clear(self):
        c.llama_memory_clear(self.kv,True)
        self.used=0
    def clone(self,src,dst):
        c.llama_memory_seq_cp(self.kv,src,dst,-1,-1)
    def read(self,requests):
        # Each sequence receives one contiguous run, returning its final logits.
        b=self.batch
        j=0;seen=set();last=[]
        for seq,pos,ids in requests:
            assert seq not in seen and 0<=seq<SEQS and ids
            seen.add(seq)
            assert j+len(ids)<=BATCH
            for offset,token in enumerate(ids):
                b.token[j]=token;b.pos[j]=pos+offset;b.n_seq_id[j]=1
                b.seq_id[j][0]=seq;b.logits[j]=int(offset+1==len(ids))
                j+=1
            last.append(j-1)
        b.n_tokens=j
        self.used+=j; self.count+=j
        assert self.used<=CTX
        ret=c.llama_decode(self.ctx,b)
        if ret!=0:raise RuntimeError(('decode',ret,len(requests),j,self.used))
        scores=[]
        for idx in last:
            l=c.llama_get_logits_ith(self.ctx,idx)
            z,o=float(l[self.zero]),float(l[self.one])
            assert math.isfinite(z) and math.isfinite(o)
            scores.append((z,o,1/(1+math.exp(z-o))))
        return scores

def pname(path):
    return ''.join(KEYS[j] for j in path)

def raw_row(i,path,score):
    z,o,p=score
    return dict(i=i,path=pname(path),zero=z,one=o,p=p)

def forest(m,ids):
    m.clear();obs={};rows=[];active={};req=[]
    for s,i in enumerate(ids):
        text=prompt(i)+'A='
        toks=m.tok(text,True)
        req.append((s,0,toks))
        active[(i,(0,))]=(set(TASKS),s,toks,text)
    for level in range(DEPTH+1):
        scores=m.read(req)
        assert len(scores)==len(active)
        todo=defaultdict(set);tokens={};texts={}
        for ((i,path),(tasks,seq,ctx,s)),score in zip(active.items(),scores):
            rows.append(raw_row(i,path,score));obs[i,path]=score
            if level==DEPTH: continue
            y=int(score[2]>.5)
            for mode,b in tasks:
                for a in range(b):
                    j=advance(mode,b,path[-1],a,y)
                    nxt=i,path+(j,)
                    todo[nxt].add((mode,b))
                    if nxt not in tokens:
                        add=str(y)+'\n'+KEYS[j]+'='
                        ext=m.tok(add)
                        assert ext[0]==(m.one if y else m.zero)
                        texts[nxt]=s+add
                        assert ctx+ext==m.tok(s+add,True)
                        tokens[nxt]=ext
        if level==DEPTH:break
        new={};req=[];seqmax=len(active);parents=set()
        for (i,path),subset in sorted(todo.items()):
            parent=active[i,path[:-1]]
            seq=parent[1];ctx=parent[2]
            if seq in parents:
                assert seqmax<SEQS
                m.clone(seq,seqmax);seq=seqmax;seqmax+=1
            else:parents.add(seq)
            ext=tokens[i,path]
            new[i,path]=(subset,seq,ctx+ext,texts[i,path])
            req.append((seq,len(ctx),ext))
        assert len(new)==seqmax
        active=new
    for i in ids:
        needed=set()
        for mode,b in TASKS:
            needed.update(p for p,v in walk(mode,b,DEPTH,lambda p:obs[i,p][2]))
        assert needed=={p for k,p in obs if k==i}
    return rows

def audit(m,rows):
    # Independent re-prefill of complete text on selected frozen paths.
    # Include one repeated and one lexicographically last depth-three path.
    scores={(r['i'],r['path']):r['p'] for r in rows}
    samples=[]
    for i in [0,9,18,27,36,45,54,63]:
        paths=sorted(p for j,p in scores if j==i and len(p)==4)
        for path in ('A',paths[0],paths[-1]):
            text=prompt(i)
            for k,a in enumerate(path):
                if k:text+=str(int(scores[i,path[:k]]>.5))+'\n'
                text+=a+'='
            samples.append((i,path,m.tok(text,True)))
    checks=[]
    for start in range(0,len(samples),8):
        chunk=samples[start:start+8];m.clear()
        comp=m.read([(j,0,q) for j,(_,_,q) in enumerate(chunk)])
        for (i,path,q),(_,_,p) in zip(chunk,comp):
            ref=scores[i,path]
            checks.append(dict(i=i,path=path,cached=ref,fresh=p,error=abs(ref-p),disagree=int((p>.5)!=(ref>.5))))
    return checks

def main(args):
    spec=MODELS[args.model];path=args.weights/spec['name']
    assert path.stat().st_size==spec['size'] and sha(path)==spec['sha256']
    assert (ROOT/'prior.csv').exists()
    dst=args.out/args.model
    dst.mkdir(parents=True,exist_ok=False)
    print('verified',spec,flush=True)
    m=Decoder(path,args.threads)
    pref=[dict(i=i,text=prompt(i),tokens=' '.join(map(str,m.tok(prompt(i)+'A=',True)))) for i in HIST]
    write(dst/'inputs.csv',pref)
    t0=time.monotonic();data=[]
    print('start',args.model,m.params,m.zero,m.one,len(m.tok(prompt(0)+'A=',True)),flush=True)
    for start in range(0,len(HIST),args.group):
        part=forest(m,HIST[start:start+args.group])
        data.extend(part)
        write(dst/'observations.csv',data)
        print(start+len(HIST[start:start+args.group]),len(data),m.count,round(time.monotonic()-t0,2),flush=True)
    sec=time.monotonic()-t0;qty=m.count
    checks=audit(m,data);write(dst/'replay.csv',checks)
    meta=dict(**spec,parameters=m.params,threads=args.threads,group=args.group,n_ctx=CTX,n_batch=BATCH,n_seq_max=SEQS,
             python=platform.python_version(),llama_cpp_python=c.__version__,sys=c.llama_print_system_info().decode(),
             zero=m.zero,one=m.one,rows=len(data),histories=len(HIST),token_positions=qty,seconds=sec,
             inputs=sha(dst/'inputs.csv'),data=sha(dst/'observations.csv'),prior=sha(ROOT/'prior.csv'),
             inference=sha(__file__),design=sha(Path(__file__).with_name('design.py')),
             replay_max=max(x['error'] for x in checks),replay_flips=sum(x['disagree']for x in checks))
    m.close()
    (dst/'config.json').write_text(json.dumps(meta,indent=2)+'\n')
    print('complete',args.model,meta['replay_max'],meta['replay_flips'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('model',choices=MODELS);p.add_argument('--threads',type=int,default=8)
    p.add_argument('--group',type=int,default=3,choices=[1,2,3])
    p.add_argument('--weights',type=Path,default=Path('weights'))
    p.add_argument('--out',type=Path,default=ROOT)
    main(p.parse_args())
