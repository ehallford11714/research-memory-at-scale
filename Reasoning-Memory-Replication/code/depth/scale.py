"""Exact static payloads and conditional address budgets. Integer arithmetic."""
from design import ROOT,write
from pathlib import Path
from fractions import Fraction
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from report import save,emit,ink,teal,clay,blue
GB=10**9
def packed(n):return (n+7)//8
def age(p,b):
    assert p>=1 and b>=2
    n=1;d=0
    while n<p:n*=b;d+=1
    assert b**d>=p and (d==0 or b**(d-1)<p)
    return d
def clean(f):
    return f'{float(f):,.3f}'.rstrip('0').rstrip('.')
def main():
    scales=[];table=[];physical=[]
    for n in [1,2,4,7,8,70,100,405,1000,10000]:
        p=n*GB;tag=f'{n}B'if n<1000 else f'{n//1000}T'
        ages=[age(p,b) for b in (2,4,10)]
        vals=[packed(q*p) for q in (4,8,16,32)]
        scales.append(dict(label=tag,parameters=p,bytes4=vals[0],bytes8=vals[1],bytes16=vals[2],bytes32=vals[3],
                           age2=ages[0],age4=ages[1],age10=ages[2]))
        table.append([tag]+[clean(Fraction(n,GB))for n in vals]+ages)
        for q in (1,4,8,16,32):
            for b in (2,4,10):
                for d in range(age(p,b)+2):
                    m=min(p,b**d);c=q*m
                    physical.append(dict(parameters=p,q=q,b=b,d=d,addressable=m,lookup_bits=c,lookup_bytes=packed(c),
                       payload_bytes=packed(p*q),with_36_independent_classes_bytes=packed(q*p+6),
                       binary_behavior_upper=min(p*q,(b**(d+1)-1)//(b-1))))
    assert [scales[-1][f'bytes{q}'] for q in (4,8,16,32)]==[5*10**12,10**13,2*10**13,4*10**13]
    assert ages==[44,22,13] and packed(2**43)==1099511627776
    assert packed(16*p+6)==20000000000001
    emit('scale',table)
    write(ROOT/'scales.csv',scales);write(ROOT/'lookup.csv',physical)
    fig,ax=plt.subplots(figsize=(7.1,2.4))
    for b,c,style in [(2,ink,'-'),(4,teal,'--'),(10,clay,'-.')]:
        xs=range(0,48)
        ys=[min(p,b**d)*16/8 for d in xs]
        ax.plot(xs,ys,label=f'{b} choices per step',color=c,lw=2,ls=style)
        j=age(p,b);ax.scatter([j],[2*p],color=c,s=34,zorder=4)
        ax.annotate(f'd = {j}',(j,2*p),xytext=(0,7),textcoords='offset points',color=c,ha='center',fontsize=9)
    ax.set_yscale('log');ax.set_yticks([2,2e3,2e6,2e9,2e12,2e13],['2 B','2 kB','2 MB','2 GB','2 TB','20 TB'])
    ax.set_ylim(1,1.6e15);ax.set_xlim(0,47);ax.set_xticks([0,5,10,15,20,25,30,35,40,45])
    ax.set_xlabel('Transitions before the delayed lookup');ax.set_axisbelow(True);ax.grid(axis='y',color='#D0DFE1',lw=.6)
    ax.legend(loc='lower center',bbox_to_anchor=(.5,-.49),ncols=3,frameon=False)
    save(fig,'depth-scale')
    print('PASS:',len(scales),'scales,',len(physical),'indexed cases across word sizes, branching factors and depths')
if __name__=='__main__':main()
