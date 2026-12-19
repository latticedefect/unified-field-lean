# Quick test: tau(p) from E8+E8 alone. The p-neighbours of E8+E8, classified E8+E8 / D16+ through the
# W(E8) x W(E8) orbits on L/pL; hole eigenvalue mu = a - c, tau(p) = (mu - sum_{i=4}^{10} p^i - p^7)/(p^3+p^2+p+1).
import sys, time, math
from fractions import Fraction
from sage.all import matrix, ZZ, CartanMatrix, pari
import numpy as np
from scipy.sparse.csgraph import connected_components
p=int(sys.argv[1]); t0=time.time()
E=np.array(matrix(ZZ, CartanMatrix(['E',8])), dtype=np.int64)
N8=p**8; pw=[p**i for i in range(8)]
parent=np.arange(N8)
def find(a):
    r=a
    while parent[r]!=r: r=parent[r]
    while parent[a]!=r:
        nx=parent[a]; parent[a]=r; a=nx
    return r
# all vectors as array, reflections vectorised
V=np.array([[(c//pw[i])%p for i in range(8)] for c in range(N8)],dtype=np.int64)
EV=(V@E.T)
for i in range(8):
    W=V.copy(); W[:,i]=(W[:,i]-EV[:,i])%p
    codes=W@np.array(pw,dtype=np.int64)
    for c in range(N8):
        a,b=find(c),find(int(codes[c]))
        if a!=b: parent[a]=b
roots={}
for c in range(N8): roots.setdefault(find(c),[]).append(c)
orbits=list(roots.values())
qv=lambda c: int(V[c]@E@V[c])%p
print(f'p={p}: W(E8) orbits on E8/pE8: {len(orbits)}  ({time.time()-t0:.0f}s)')
G=np.zeros((16,16),dtype=np.int64); G[:8,:8]=E; G[8:,8:]=E
def classify(GM):
    r=pari(GM).qfminim(2,1000)
    Vr=np.array(matrix(ZZ,r[2]).transpose(),dtype=np.int64)
    ip=Vr@np.array(GM,dtype=np.int64)@Vr.T
    n,_=connected_components(ip!=0,directed=False)
    return int(r[0]),int(n)
def neighbour(x):
    x=x.copy(); c=(G@x)%p; k=int(np.nonzero(c)[0][0])
    xx=int(x@G@x); assert xx%(2*p)==0
    m=xx//(2*p); ck=int((G@x)[k])
    t=(-m*pow(ck%p,-1,p))%p
    x[k]+=p*t; assert int(x@G@x)%(2*p*p)==0
    inv=pow(int(c[k]),-1,p); gens=[]
    for i in range(16):
        if i==k: continue
        e=[0]*16; e[i]=p; e[k]=p*((-int(c[i])*inv)%p); gens.append(e)
    e=[0]*16; e[k]=p*p; gens.append(e); gens.append([int(s) for s in x])
    B=matrix(ZZ,gens).echelon_form()[:16]
    GM2=B*matrix(ZZ,G)*B.transpose()
    assert all(s%(p*p)==0 for s in GM2.list())
    GM=(GM2/(p*p)).change_ring(ZZ)
    assert GM.det()==1 and all(GM[i,i]%2==0 for i in range(16))
    return GM
total=0; d16=0
for O1 in orbits:
    for O2 in orbits:
        if (qv(O1[0])+qv(O2[0]))%p: continue
        if len(O1)==1 and len(O2)==1 and O1[0]==0 and O2[0]==0: continue
        x=np.concatenate([V[O1[0]],V[O2[0]]])
        r,n=classify(neighbour(x)); assert r==480
        lines=len(O1)*len(O2)//(p-1)
        total+=lines
        if n==1: d16+=lines
        if len(sys.argv)>2: print('   pair', (len(O1),qv(O1[0]),int(min(int(V[c]@E@V[c]) for c in O1[:1]))), (len(O2),qv(O2[0])), 'D16+' if n==1 else 'E8+E8', lines)
Npred=(p**8-1)*(p**7+1)//(p-1)
AutE=2*696729600**2; AutD=2**15*math.factorial(16)
mu=Fraction(total-d16)-Fraction(d16)*Fraction(AutD,AutE)
tau=(mu-sum(p**i for i in range(4,11))-p**7)/(p**3+p**2+p+1)
print(f'p={p}: neighbours {total} (formula {Npred}), D16+ {d16}, hole eigenvalue mu={mu}, tau(p)={tau}  ({time.time()-t0:.0f}s)')
