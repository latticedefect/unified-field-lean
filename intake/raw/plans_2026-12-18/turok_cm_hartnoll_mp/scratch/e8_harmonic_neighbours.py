# Quick test: the jitterbug on E8 itself with a harmonic weight. For each p-neighbour M of E8 (all are isometric to E8),
# sum P8 over the 240 roots of M, P8(y) = sum_{r root of E8} (r.y)^8 - 30 (y.y)^4 (W(E8)-invariant, harmonic, degree 8).
# Since theta_{M,P8} is a multiple of Delta for every M, sum_M theta_{M,P8} = kappa(p) theta_{E8,P8}; kappa(p) = S_p / S_1.
# Neighbours via W(E8) orbits on E8/pE8 (one neighbour per orbit, weight |orbit|/(p-1) lines).
import sys, time
from fractions import Fraction
from sage.all import matrix, ZZ, QQ, CartanMatrix, pari
import numpy as np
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
V=np.array([[(c//pw[i])%p for i in range(8)] for c in range(N8)],dtype=np.int64)
EV=(V@E.T)
for i in range(8):
    W=V.copy(); W[:,i]=(W[:,i]-EV[:,i])%p
    codes=W@np.array(pw,dtype=np.int64)
    for c in range(N8):
        a,b=find(c),find(int(codes[c]))
        if a!=b: parent[a]=b
orb={}
for c in range(N8): orb.setdefault(find(c),[]).append(c)
orbits=list(orb.values())
print(f'p={p}: W(E8) orbits on E8/pE8: {len(orbits)} ({time.time()-t0:.0f}s)', flush=True)
# roots of E8 in root coordinates
r=pari(matrix(ZZ,E)).qfminim(2,1000)
R=np.array(matrix(ZZ,r[2]).transpose(),dtype=np.int64); R=np.concatenate([R,-R])
assert len(R)==240
ER=R@E   # rows: r^T E, so (r.y) = ER @ y
def P8(y):  # y: rational coordinate vector (Fractions) in root coordinates
    dots=[sum(Fraction(int(ER[k][j]))*y[j] for j in range(8)) for k in range(240)]
    yy=sum(y[i]*sum(int(E[i][j])*y[j] for j in range(8)) for i in range(8))
    return sum(d**8 for d in dots)-30*yy**4
S1=sum(P8([Fraction(int(v)) for v in R[k]]) for k in range(240))
print('S_1 =',S1, flush=True)
G=E
def neighbour(x):
    x=x.copy(); c=(G@x)%p; k=int(np.nonzero(c)[0][0])
    xx=int(x@G@x); assert xx%(2*p)==0
    m=xx//(2*p); ck=int((G@x)[k])
    t=(-m*pow(ck%p,-1,p))%p
    x[k]+=p*t; assert int(x@G@x)%(2*p*p)==0
    inv=pow(int(c[k]),-1,p); gens=[]
    for i in range(8):
        if i==k: continue
        e=[0]*8; e[i]=p; e[k]=p*((-int(c[i])*inv)%p); gens.append(e)
    e=[0]*8; e[k]=p*p; gens.append(e); gens.append([int(s) for s in x])
    B=matrix(ZZ,gens).echelon_form()[:8]
    GM2=B*matrix(ZZ,G)*B.transpose()
    GM=(GM2/(p*p)).change_ring(ZZ)
    assert GM.det()==1 and all(GM[i,i]%2==0 for i in range(8))
    return B, GM
S=Fraction(0); lines=Fraction(0)
for O in orbits:
    x=V[O[0]]
    if not x.any(): continue
    if int(x@E@x)%(2*p): continue
    B,GM=neighbour(x)
    rr=pari(GM).qfminim(2,1000); A=matrix(ZZ,rr[2]).transpose()
    assert int(rr[0])==240 and A.nrows()==120
    w=Fraction(0)
    for a in A.rows():
        c=(matrix(QQ,[list(a)])*matrix(QQ,B)/p).list()
        y=[Fraction(int(q.numerator()),int(q.denominator())) for q in c]
        w+=2*P8(y)   # +r and -r
    S+=Fraction(len(O),p-1)*w; lines+=Fraction(len(O),p-1)
kappa=S/S1
print(f'p={p}: lines {lines} (formula {(p**4-1)*(p**3+1)//(p-1)}), S_p={S}, kappa(p)=S_p/S_1={kappa} ({time.time()-t0:.0f}s)', flush=True)
