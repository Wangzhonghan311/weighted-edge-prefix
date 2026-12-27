# SPDX-License-Identifier: Apache-2.0
"""Check both continuations on discrete laws. Coordinates use half-units."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError("enable assertions")
def shift(x,t,s):
    return x[:t]+(x[t]+s,)+x[t+1:]
def variation(d,t):
    return 1-sum(min(w,d.get((shift(x,t,10),b),0)) for (x,b),w in d.items())
def labels(d):
    Z=defaultdict(int)
    for (x,b),w in d.items():Z[b]+=w
    return Z
def mean(d):
    return tuple(sum(w*F(x[t],2) for (x,b),w in d.items()) for t in range(3))
def run(side):
    base=defaultdict(int);n=3
    for x in product(range(side),repeat=3):
        for bias in ((0,0,0),(10,0,10),(-10,0,-10)):
            y=tuple((2*z-(side-1))*5+c for z,c in zip(x,bias))
            base[y,()]+=F(1,3*side**n)
    assert mean(base)==(0,0,0)
    stages=[None]*4;stages[3]=dict(base)
    for t in (2,1,0):
        d=stages[t+1];pull=defaultdict(lambda:[0,0])
        for (x,b),w in d.items():
            for u in (-1,1):pull[shift(x,t,u*5),b][(1+u)//2]=w
        out={}
        for (x,b),a in pull.items():
            for j,z in enumerate(sorted(a,reverse=True)):
                if z:out[x,(j,)+b]=z/2
        assert sum(out.values())==1 and mean(out)==(0,0,0)
        assert sum(w for (x,b),w in out.items() if b[0])==(1-variation(d,t))/2
        for k in range(3):assert variation(out,k)<=variation(d,k)<=F(1,5)
        stages[t]=out
    todo=[(stages[0],())];ctrl={};centers=[]
    for t in range(3):
        nxt=[]
        for d,h in todo:
            assert labels(d)==labels(stages[t])
            assert mean(d)[t:]==(0,)*(3-t)
            fixed=defaultdict(int);flex=[]
            for (x,b),w in d.items():
                pre=[(shift(x,t,u*5),b[1:]) for u in (-1,1)]
                legal=[key for key in pre if key in stages[t+1]]
                if b[0]:
                    assert len(legal)==2
                    flex.append((legal,w))
                else:fixed[legal[0]]+=w
            p=sum(w for _,w in flex);assert p>=F(2,5)
            center=sum(F(x[t],2)*w for (x,b),w in fixed.items())+sum(F(a[0][0][t]+5,2)*w for a,w in flex)
            assert abs(center)<=F(3,2);centers.append(abs(center))
            for sig in (-1,1):
                rate=F(1,2)+F(sig,5*p)
                assert 0<=rate<=1
                out=fixed.copy()
                for (a,b),w in flex:
                    if rate<1:out[a]+=(1-rate)*w
                    if rate>0:out[b]+=rate*w
                assert labels(out)==labels(stages[t+1])
                assert mean(out)[:t]==mean(d)[:t]
                assert mean(out)[t]==center+sig
                nxt.append((out,h+(sig,)))
        todo=nxt
    for d,h in todo:
        val=mean(d);x=(val[0],0,val[1],val[2]);assert set(d)<=set(base)
        for gap in (-1,1):
            signs=h[:1]+(gap,)+h[1:]
            for t in range(4):
                off=sum(x[j]*(-1)**(t+j) for j in range(t))/F(256)
                assert abs(off)<=F(1,4)
                s=x[t]-off-(0 if t==1 else signs[t])
                assert abs(s)<=(F(1,4) if t==1 else F(7,4))
                assert ctrl.setdefault(signs[:t],s)==s
    assert len(ctrl)==15
    print('side',side,'support',len(base),'TV',*[variation(base,i) for i in range(3)],'internal',len(ctrl),'paths',2*len(todo),'max center',max(centers),'max |s|',max(map(abs,ctrl.values())))
for side in (5,6):run(side)
