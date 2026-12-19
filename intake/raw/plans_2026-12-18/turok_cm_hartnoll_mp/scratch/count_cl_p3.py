# Quick test: the 3-neighbours of E8+E8, classified E8+E8 / D16+, by W(E8) x W(E8) orbits on L/3L.
# Predicted (Chenevier-Lannes with tau(3) = 252): 4147200 of 7176640 are D16+, hole eigenvalue 100800.
from sage.all import matrix, ZZ, CartanMatrix, pari, gcd
import numpy as np, itertools, time
from scipy.sparse.csgraph import connected_components
t0=time.time()
E=np.array(matrix(ZZ, CartanMatrix(['E',8])), dtype=np.int64)
p=3
# W(E8) orbits on F_3^8 (root coordinates): s_i(v) = v - (E v)_i e_i
def enc(v): return int(sum(int(v[i])*3**i for i in range(8)))
def dec(c): return np.array([(c//3**i)%3 for i in range(8)],dtype=np.int64)
parent=list(range(3**8))
def find(a):
    while parent[a]!=a:
        parent[a]=parent[parent[a]]; a=parent[a]
    return a
for c in range(3**8):
    v=dec(c)
    for i in range(8):
        w=v.copy(); w[i]=(w[i]-int((E@v)[i]))%3
        a,b=find(c),find(enc(w))
        if a!=b: parent[a]=b
orb={}
for c in range(3**8): orb.setdefault(find(c),[]).append(c)
orbits=list(orb.values())
def q(c):
    v=dec(c); return int(v@E@v)%3
print('W(E8) orbits on E8/3E8:',len(orbits),sorted((len(o),q(o[0])) for o in orbits))
G=np.zeros((16,16),dtype=np.int64); G[:8,:8]=E; G[8:,8:]=E
def classify(GM):
    r=pari(GM).qfminim(2,1000)
    V=np.array(matrix(ZZ,r[2]).transpose(),dtype=np.int64)
    ip=V@np.array(GM,dtype=np.int64)@V.T
    n,_=connected_components(ip!=0,directed=False)
    return int(r[0]),int(n)
def neighbour(x):
    x=x.copy()
    c=(G@x)%3
    k=int(np.nonzero(c)[0][0])
    xx=int(x@G@x)
    assert xx%3==0
    # make x.x = 0 mod 18: add 3t e_k, x.x + 6t(Gx)_k + 18t^2
    ck=int((G@x)[k])
    t=((-(xx//6))*pow(ck%3,-1,3))%3 if xx%6==0 else None
    assert t is not None
    x[k]+=3*t
    assert int(x@G@x)%18==0
    gens=[]
    inv=pow(int(c[k]),-1,3)
    for i in range(16):
        if i==k: continue
        e=[0]*16; e[i]=3; e[k]=3*((-int(c[i])*inv)%3)
        gens.append(e)
    e=[0]*16; e[k]=9; gens.append(e)
    gens.append([int(s) for s in x])
    B=matrix(ZZ,gens).echelon_form()[:16]
    GM9=B*matrix(ZZ,G)*B.transpose()
    assert all(s%9==0 for s in GM9.list())
    GM=(GM9/9).change_ring(ZZ)
    assert GM.det()==1 and all(GM[i,i]%2==0 for i in range(16))
    return GM
total=0; d16=0; cases=0
for O1 in orbits:
    for O2 in orbits:
        if (q(O1[0])+q(O2[0]))%3: continue
        nvec=len(O1)*len(O2)
        if O1[0]==0 and O2[0]==0 and len(O1)==1 and len(O2)==1: continue   # the zero vector
        x=np.concatenate([dec(O1[0]),dec(O2[0])])
        if not x.any(): x=np.concatenate([dec(O1[1] if len(O1)>1 else O1[0]),dec(O2[1] if len(O2)>1 else O2[0])])
        roots,ncomp=classify(neighbour(x))
        assert roots==480
        lines=nvec//2
        total+=lines; cases+=1
        if ncomp==1: d16+=lines
print('orbit pairs classified:',cases)
print('3-neighbours of E8+E8:',total,' D16+:',d16,' E8+E8:',total-d16)
AutE=2*696729600**2; AutD=2**15*__import__('math').factorial(16)
from fractions import Fraction
c=Fraction(d16)*Fraction(AutD,AutE)
print('hole eigenvalue mu(3) = a - c =', Fraction(total-d16)-c)
print(f'{time.time()-t0:.0f}s')
