# SPDX-License-Identifier: Apache-2.0
"""Enumerate contiguous tie blocks and check the potential with exact rationals."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError('enable assertions')
g=F(1,8);h=g*g/12;K=80
c=[g+(K-i-1)*h for i in range(3)]
beta=F(1,8);a=F(1,65536);x=a
assert beta*h>x+a and 5*g<1
def sq(v):return sum(t*t for t in v)
def opt(y,z):
    order=sorted(range(3),key=lambda j:-y[j])
    r=[y[j]-b for j,b in zip(order,c)]
    cand=[]
    for cuts in ([0,3],[0,1,3],[0,2,3],[0,1,2,3]):
        q=[]
        for i,j in zip(cuts,cuts[1:]):q.extend([max(F(0),sum(r[i:j])/(j-i))]*(j-i))
        if q[0]<q[1] or q[1]<q[2]:continue
        val=sum((u-t)**2 for u,t in zip(q,r))
        cand.append((val,q))
    best=min(cand)
    assert all(v!=best[0] or u==best[1] for v,u in cand)
    q=best[1];Q=[q[order.index(i)] for i in range(3)]
    return Q,sum((u-t)**2 for u,t in zip(y,Q))+z*z+2*sum(b*t for b,t in zip(c,q))
grid=[-g,F(0),c[2],c[1],c[0],c[0]+h,c[0]+2*h,c[0]+4*h,F(3,8)]
C=Counter()
for y in product(grid,repeat=3):
    for z in (-g,g):
        q0,Z0=opt(y,z)
        if Z0>4*g:continue
        d=beta*(y[0]-y[1])+a*z
        last=Z0
        C['segments']+=1
        if min(y)<0:C['negative']+=1
        if 0<abs(d)<=x:C['small']+=1
        for l in (F(0),F(1,2),F(1)):
            v=(y[0]-l*d*beta,y[1]+l*d*beta,y[2])
            w=z-l*d*a
            q,Z=opt(v,w)
            assert Z<=last
            last=Z
            delta=q[0]-q[1];t=beta*(v[0]-v[1])+a*w
            assert t==d*(1-l*(2*beta**2+a*a))
            if not delta:C['zero tie' if q[0]==0 else 'positive tie']+=1
            else:
                assert abs(v[0]-v[1])>=abs(delta)+h
                if abs(v[0]-v[1])==abs(delta)+h:C['exact margin']+=1
                assert abs(t)>beta*abs(delta)+x
            assert 0<=d*beta*delta<=d*t
            if abs(d)<=x:assert delta==0
        if abs(d)<=x:assert Z0-Z==(2-2*beta**2-a*a)*d*d
assert all(C[t] for t in ['zero tie','positive tie','exact margin','negative','small'])
print(dict(sorted(C.items())))
for p,q in [(F(1,2),F(1,2)),(F(1,4),F(3,8))]:
    loads=[max(1+p*s,1-q*s) for s in (-1,1)]
    assert min(loads)==1+min(p,q)
    print('a b LP integral',p,q,1,min(loads))
