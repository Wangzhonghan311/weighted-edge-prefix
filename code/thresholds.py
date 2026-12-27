# SPDX-License-Identifier: Apache-2.0
"""Exact threshold checks on signed pairs of sibling weights."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
if not __debug__:raise ValueError("enable assertions")
C=Counter()
def norm(a):return sum(map(abs,a))
def Hprice(a,H):
    m=norm(a)
    return tuple(x*8*H*min(1,max(0,2*m/H-1))/m for x in a) if m else a
def check(p,q,delta):
    A=norm(p)/2;B=norm(q)/2;T=max(A,B)
    if not T:return
    X=tuple((x-y)/2 for x,y in zip(p,q))
    D=abs(sum(X));d=abs(X[0]-X[1]);e=A+B-(abs(sum(p))+abs(sum(q)))/2
    assert abs(A-B)<=D+e and d<=norm(X)<=D+d
    if 8*d<=15*D:
        C['gain equality' if 8*d==15*D else 'inactive']+=1;return
    if T>4*min(A,B):
        assert e>T/12 and d<=15*e;C['skew']+=1;return
    if T==4*min(A,B):C['T=4min']+=1
    H=F(1)
    while T<2*H:H/=2
    while T>=4*H:H*=2
    assert 2*H<=T<4*H and min(norm(p),norm(q))>=H
    U=Hprice(p,H);V=Hprice(q,H)
    assert X==tuple((A*u-B*v)/(8*H) for u,v in zip(U,V))
    if T==2*H:C['T=2H']+=1
    r=norm(X)/T
    assert r*H<=d<=4*r*H and F(1,4)<=T/(8*H)<F(1,2)
    if abs(A-B)>delta*T:
        C['far']+=1;assert delta*H<d<=8*H
    else:
        C['near']+=1
        if abs(A-B)==delta*T:C['gap=threshold']+=1
        assert (T-min(A,B))/(8*H)<=delta*T/(8*H)
e=F(1,2**22)
for delta in (F(1,2),F(1,4),F(1,64),F(1,2**16)):
    for T,g,a,b in product((2-e,F(2),2+e,4-e,F(4)),(F(0),delta-e,delta,delta+e,F(3,4)-e,F(3,4),F(3,4)+e),(1,-1),(1,-1)):
        p=(2*T*a,F(0));q=(F(0),2*T*(1-g)*b)
        check(p,q,delta);check(q,p,delta)
        p=(T*a,-T*a)
        check(p,q,delta);check(q,p,delta)
    check((F(1),F(-1)),(F(0),F(0)),delta)
    check((F(0),F(0)),(F(-1),F(1)),delta)
for gap in (-e,F(),e):check((F(0),23+gap),(F(7),F(0)),F(1,2))
assert all(C[k] for k in ['near','far','T=4min','T=2H','gap=threshold','gain equality','skew'])
print('boundary tests',sum(C[x] for x in ['near','far','skew','inactive','gain equality']),dict(sorted(C.items())))
