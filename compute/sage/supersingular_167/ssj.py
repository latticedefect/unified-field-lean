p=167
# F_{p^2} = F_p[i], i^2 = -1 (p = 3 mod 4)
def mul(x,y): return ((x[0]*y[0]-x[1]*y[1])%p, (x[0]*y[1]+x[1]*y[0])%p)
def add(x,y): return ((x[0]+y[0])%p,(x[1]+y[1])%p)
def sc(c,x): return ((c*x[0])%p,(c*x[1])%p)
def cst(c): return (c%p,0)
def pw(x,n):
    r=(1,0)
    for _ in range(n): r=mul(r,x)
    return r
def phi2(X,Y):
    t=[ (1,pw(X,3)), (1,pw(Y,3)), (-1,mul(pw(X,2),pw(Y,2))), (1488,mul(pw(X,2),Y)), (1488,mul(X,pw(Y,2))),
        (-162000,pw(X,2)), (-162000,pw(Y,2)), (40773375,mul(X,Y)), (8748000000,X), (8748000000,Y)]
    s=cst(-157464000000000)
    for c,v in t: s=add(s,sc(c,v))
    return s
F=[(a,b) for a in range(p) for b in range(p)]
def roots(j):
    # roots of phi2(j,Y) with multiplicity: brute force then multiplicity via derivative-free deflation count
    rs=[y for y in F if phi2(j,y)==(0,0)]
    return rs
# multiplicity: compare Y^3 coefficient expansion: use polynomial in Y: coefficients
def coeffs(X):
    # Phi2(X,Y) = Y^3 + c2 Y^2 + c1 Y + c0
    X2=pw(X,2); X3=pw(X,3)
    c2=add(add(sc(-1,X2),sc(1488,X)),cst(-162000))
    c1=add(add(sc(1488,X2),sc(40773375,X)),cst(8748000000))
    c0=add(add(add(X3,sc(-162000,X2)),sc(8748000000,X)),cst(-157464000000000))
    return c2,c1,c0
def mults(j):
    rs=roots(j); c2,c1,c0=coeffs(j)
    # find multiset of 3 from rs matching e1=-c2,e2=c1,e3=-c0
    import itertools
    for comb in itertools.combinations_with_replacement(rs,3):
        a,b,c=comb
        e1=add(add(a,b),c); e2=add(add(mul(a,b),mul(a,c)),mul(b,c)); e3=mul(mul(a,b),c)
        if e1==sc(-1,c2) and e2==c1 and e3==sc(-1,c0): return comb
    return None
# BFS from 1728
start=cst(1728)
seen=[start]; q=[start]; adj={}
while q:
    j=q.pop(0); m=mults(j); adj[j]=m
    for r in m:
        if r not in seen: seen.append(r); q.append(r)
print(len(seen), seen)
import json
json.dump({'seen':seen,'adj':{str(k):v for k,v in adj.items()}}, open('ssj.json','w'))
