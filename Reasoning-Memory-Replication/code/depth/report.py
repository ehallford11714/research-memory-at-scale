"""Rebuild manuscript tables and vector figures, using archived summaries."""
import argparse,json
import numpy as np
import pandas as pd
from pathlib import Path
from design import ROOT,TASKS,MODELS
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
T=Path('paper/tables');F=Path('paper/figures')
plt.rcParams.update({'font.family':['IBM Plex Sans','DejaVu Sans'],'font.size':9,'pdf.fonttype':42,
        'text.color':'#173248','axes.labelcolor':'#173248','axes.spines.right':False,'axes.spines.top':False,
        'axes.spines.left':False,'axes.edgecolor':'#D2DFE2','xtick.color':'#476070','ytick.color':'#476070'})
ink='#16364D';teal='#00796F';clay='#BF5526';blue='#356CA7';gray='#708596'
names={'granite':'Granite 2B','q4':'Qwen3 4B','q8':'Qwen3 8B','pooled':'All three'}
label={'fixed':'Fixed','feedback':'Feedback','fold':'Folded'}
colors=[blue,teal,clay]
def save(fig,name):
    fig.savefig(F/(name+'.pdf'),bbox_inches='tight',pad_inches=.04,metadata={'CreationDate':None,'Creator':'kineteq.ai research'})
    plt.close(fig)
def base(ax):
    ax.set_xticks([0,1,2,3]);ax.set_xlabel('Transitions')
    ax.grid(axis='y',lw=.6,color='#D5E3E6');ax.set_axisbelow(True)
    ax.tick_params(length=0,pad=4)
def theory():
    a=pd.read_csv(ROOT/'prior.csv')
    fig,axs=plt.subplots(1,2,figsize=(7.1,1.95),gridspec_kw={'wspace':.3})
    styles=[('fixed',3,ink,'o','Fixed, 3'),('feedback',2,clay,'s','Feedback, 2'),('fold',3,teal,'D','Folded, 3')]
    for ix,(ax,key,title)in enumerate(zip(axs,['bits','trace_codes'],['Minimum bits','Distinct transcripts'])):
        base(ax)
        ax.set_yticks([0,2,4,6] if ix==0 else [0,16,32,48,64])
        ax.set_ylim((0,6.6)if ix==0 else (0,70))
        ax.set_title(title,loc='left',fontsize=10,fontweight='bold')
        for mode,b,c,m,l in styles:
            r=a[(a['d']==0)|((a['mode']==mode)&(a.b==b))]
            ax.plot(r.d,r[key],'-'if m!='s'else '--',marker=m,c=c,label=l,ms=5,mfc='white'if m=='s'else c,lw=1.65)
    fig.legend(*axs[0].get_legend_handles_labels(),frameon=False,loc='lower center',ncol=3,bbox_to_anchor=(.5,-.32))
    save(fig,'depth-theory')
def emit(name,rows):
    (T/('depth-'+name+'.tex')).write_text(''.join(' & '.join(map(str,r))+r'\\'+'\n'for r in rows))
def empirical():
    c=pd.read_csv(ROOT/'cells.csv')
    s=pd.read_csv(ROOT/'summary.csv')
    s=s[s.group=='all'].set_index('model')
    models=list(MODELS)
    assert len(c)==66 and len(s)==4
    out=[];acc=[]
    for key,r in s.iterrows():
        out.append([names[key],int(r.n),int(r.hits),f'{r.mae:.3f}',int(r.naive_hits),f'{r.naive_mae:.3f}',int(r.six_hits),f'{r.six_mae:.3f}'])
        acc.append([names[key],int(r.count_hits),int(r.partition_hits),int(r.perfect_cells),f'{r.terminal_accuracy*100:.2f}',f'{r.full_accuracy*100:.2f}',int(r.prob_hits),int(r.certified)])
    emit('compare',out);emit('acc',acc)
    keys=c[c.model==models[0]][['mode','b','d']].itertuples(index=False,name=None)
    out=[]
    for mode,b,d in keys:
        sub=c[(c['mode']==mode)&(c.b==b)&(c.d==d)].set_index('model').loc[models]
        heading='Root'if not d else (label[mode]+' '+str(b)if d==1 else '')
        if d==1:heading=r'\addlinespace[2pt] '+heading
        out.append([heading,d,int(sub.ideal_codes.iloc[0]),int(sub.ideal_bits.iloc[0])]+
            [int(r[k])for _,r in sub.iterrows()for k in ['trace_codes','bits','prob_bits']])
    emit('cells',out)
    replay=[]
    for k in models:
        cfg=json.loads((ROOT/k/'config.json').read_text())
        replay.append([names[k],f"{cfg['parameters']/1e9:.3f}",f"{cfg['rows']:,}",f"{cfg['token_positions']:,}",str(cfg['replay_flips'])+'/24',f"{cfg['replay_max']:.3g}"])
    emit('replay',replay)
    fig,axs=plt.subplots(1,3,figsize=(7.15,2.3),sharey=True,gridspec_kw={'wspace':.13})
    for ix,(m,ax)in enumerate(zip(models,axs)):
        a=c[(c.model==m)&(c.d>0)]
        ax.set_title(names[m],loc='left',fontsize=10,fontweight='bold')
        ax.set_xticks([1,2,3]);ax.set_yticks([0,1,2,3,4,5,6]);ax.set_ylim(-.2,6.39);ax.set_xlim(.62,3.38)
        ax.grid(axis='y',lw=.55,color='#D5E3E6');ax.set_axisbelow(True)
        ax.tick_params(length=0,pad=4)
        if not ix:ax.set_ylabel('Minimum bits')
        ax.set_xlabel('Transitions')
        for idx,(key,col,mrk)in enumerate(zip(['ideal_bits','bits','prob_bits'],[ink,teal,clay],['s','o','D'])):
            for d in [1,2,3]:
                q=a[a.d==d][key]
                for y,mult in q.value_counts().items():
                    ax.scatter([d+(idx-1)*.175],[y],s=14*mult,c=col,marker=mrk,edgecolors='white',linewidth=.5,zorder=4)
    handles=[Line2D([],[],marker=mrk,ls='',color=color,label=lab,ms=6)for lab,color,mrk in zip(['Ideal bits','Model digits','Model probabilities'],[ink,teal,clay],['s','o','D'])]
    fig.legend(handles=handles,loc='lower center',bbox_to_anchor=(.5,-.27),frameon=False,ncol=3)
    save(fig,'depth-models')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--theory',action='store_true')
    args=ap.parse_args()
    theory()
    if not args.theory:empirical()
