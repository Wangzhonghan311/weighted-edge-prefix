# SPDX-License-Identifier: Apache-2.0
"""Exact tree control elimination, dual witnesses and exhaustive signs."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
if not __debug__:raise ValueError("enable assertions")
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def cast(V):
    return tuple(tuple(Q(x,8) for x in v) for v in V)
def solve(V,kap=Q(15,8)):
    n=len(V);m=len(V[0]);L=2**n
    P={}
    def add(T,a,c,w,r):
        scale=w or max((abs(x) for x in a),default=0) or Q(1)
        key=(tuple(Q(x,scale) for x in a),Q(w,scale));c=Q(c,scale)
        if key not in T or c>T[key][0]:
            T[key]=(c,{k:Q(z,scale) for k,z in r.items() if z})
    for h in range(1,L):
        for u in (-1,1):
            a=[0]*(L-1);a[h-1]=u
            add(P,a,-kap,0,{})
    for h in range(2,2*L):
        for i in range(m):
            a=[0]*(L-1);c=0;j=h
            while j>1:
                x=V[j.bit_length()-2][i];c+=(2*(j%2)-1)*x
                j//=2;a[j-1]+=x
            if not any(a):continue
            for s in (-1,1):add(P,[s*z for z in a],s*c,1,{(h,i):s})
    history=[];peak=0
    for h in reversed(range(1,L)):
        peak=max(peak,len(P))
        history.append(P);S={};pos=[];neg=[]
        for (a,w),(c,r) in P.items():
            if not a[-1]:add(S,a[:-1],c,w,r)
            else:(pos if a[-1]>0 else neg).append((a,c,w,r))
        assert len(pos)*len(neg)<50000
        for (a,c,w,r),(b,d,l,t) in product(pos,neg):
            u=-b[-1];v=a[-1]
            add(S,[u*x+v*y for x,y in zip(a[:-1],b[:-1])],u*c+v*d,u*w+v*l,
                {k:u*r.get(k,0)+v*t.get(k,0) for k in r.keys()|t.keys()})
        P=S
    assert all(w or c<=0 for (_,w),(c,r) in P.items())
    K,R=P[((),1)]
    controls=[]
    for stage in reversed(history):
        lo=-kap;hi=kap
        for (a,w),(c,r) in stage.items():
            rem=K*w-c-dot(controls,a[:-1])
            if a[-1]>0:hi=min(hi,rem/a[-1])
            elif a[-1]<0:lo=max(lo,rem/a[-1])
            else:assert rem>=0
        assert hi>=lo
        controls.append((lo+hi)/2)
    Z={1:[0]*m};p={};J=0;M=0;noend=0
    for h in range(1,L):
        s=controls[h-1];assert abs(s)<=kap
        for b in (-1,1):
            Z[2*h+(b+1)//2]=[z+(s+b)*v for z,v in zip(Z[h],V[h.bit_length()-1])]
    assert max(abs(z) for a in Z.values() for z in a)==K
    for h in reversed(range(2,2*L)):
        for i in range(m):
            subtotal=sum(p.get((j,i),0) for j in [2*h,2*h+1])
            p[h,i]=R.get((h,i),0)+subtotal;d=abs(p[h,i]-subtotal)
            M+=d
            if h<L:noend+=d
    for h in range(1,L):
        v=V[h.bit_length()-1];a,b=(dot(v,[p[g,i] for i in range(m)]) for g in (2*h,2*h+1))
        J+=b-a-kap*abs(b+a)
    assert J==K*M and M>0
    signs=[];prob={1:Q(1)};current=[0]*m
    for t,v in enumerate(V):
        avg=sum(mass*controls[j-1] for j,mass in prob.items())
        sig=1 if avg>=0 else -1;signs.append(sig)
        ratio=(1+sig-avg)/2;assert 0<=ratio<=1
        prob={2*j+b:mass*(ratio if b else 1-ratio) for j,mass in prob.items() for b in (0,1)}
        current=[x+sig*z for x,z in zip(current,v)]
        assert current==[sum(mass*Z[j][i] for j,mass in prob.items()) for i in range(m)]
    def measures(e):
        pref=max(abs(sum(v[i]*s for v,s in zip(V[:t],e))) for t in range(1,n+1) for i in range(m))
        g=max(sum(V[j][i]*e[j] for j in range(a,b+1)) for a in range(n) for b in range(a,n) for i in range(m))
        return pref,g
    selected=measures(signs);assert selected[0]<=K and selected[1]<=2*K
    opts=list(map(measures,product((-1,1),repeat=n)))
    return K,J,M,noend,selected,tuple(map(min,zip(*opts))),peak
def report(V):
    def out(z):
        if isinstance(z,tuple):return '('+','.join(map(out,z))+')'
        return str(z)
    print('V*8',V,' K J M M_nonleaf (selected prefix,window) (min prefix,min window) peak_size',*(out(v) for v in solve(cast(V))))
if __name__=='__main__':
    for V in [[(4,-4)],[(0,-4),(4,0)],[(4,-4,0),(0,4,-4)],[(4,-2,0),(1,0,-4),(0,3,-1)],[(4,-4,0),(0,4,-4),(4,-4,0)],[(2,-4),(4,-2),(2,-4)]]:report(V)
if __name__=='__main__':
    report([(4,-4,0),(0,4,-4),(4,0,-4),(4,-4,0)])
    report([(0,-2,3),(4,-1,0),(-1,0,4),(3,-2,0)])
    family=[(4,-4,0),(4,0,-1),(0,1,-4),(0,0,-2),(0,0,0),(3,-2,0)]
    cnt=Counter();worst=Q(0)
    for V in product(family,repeat=3):
        if not any(any(v) for v in V):continue
        K,J,M,E,chosen,opt,_=solve(cast(V))
        cnt['all']+=1
        cnt['tree>min-prefix']+=int(K>opt[0])
        cnt['window-not-minimized']+=int(chosen[1]>opt[1])
        cnt['leaf-needed']+=int(M>E)
        worst=max(worst,K)
    print('3-layer grid worst exact K',worst,dict(cnt))
