# The icosian Brandt operator at the prime 3 (norm 9, degree 10) on Eichler orders of split prime level p.
K.<phi>=NumberField(x^2-x-1); B.<i,j,k>=QuaternionAlgebra(K,-1,-1)
h2=K(1)/2
U=set()
from itertools import permutations
def even(p): 
    inv=sum(1 for a in range(4) for b in range(a+1,4) if p[a]>p[b]); return inv%2==0
for s in [1,-1]:
    for pos in range(4):
        v=[0]*4; v[pos]=s; U.add(tuple(v))
for sg in __import__('itertools').product([1,-1],repeat=4): U.add(tuple(h2*x for x in sg))
base=[0,1,1/phi,phi]
for p in permutations(range(4)):
    if not even(p): continue
    for sg in __import__('itertools').product([1,-1],repeat=3):
        v=[0]*4; vals=[0,sg[0]*1,sg[1]/phi,sg[2]*phi]
        for a in range(4): v[p[a]]=vals[a]*h2
        U.add(tuple(v))
units=[B(list(u)) for u in U]; assert len(units)==120 and all(u.reduced_norm()==1 for u in units)
# elements of reduced norm 3 with coordinates (a + b phi)/2, |a|,|b| small
cands=[]
rng=[K((a+b*phi)/2) for a in range(-7,8) for b in range(-4,5)]
small=[c for c in rng if all(abs(e(c))<=1.8 for e in K.embeddings(RR))]
import itertools
S=[]
for c0 in small:
  for c1 in small:
    n01=c0^2+c1^2
    if not all(e(n01)<=3.01 for e in K.embeddings(RR)): continue
    for c2 in small:
      n012=n01+c2^2
      if not all(e(n012)<=3.01 for e in K.embeddings(RR)): continue
      for c3 in small:
        if n012+c3^2==3:
          x=B([c0,c1,c2,c3])
          # integral in the icosian ring: x*u has... test membership via the Z-basis below
          S.append(x)
# icosian ring membership: Z-span of units; use a Z-basis
M=matrix(QQ,[[c for z in u.coefficient_tuple() for c in vector(K(z))] for u in units]); Bz=M.row_module(ZZ)
def inI(x): return vector(QQ,[c for z in x.coefficient_tuple() for c in vector(K(z))]) in Bz
S=[x for x in S if inI(x)]; print('icosians of nrd 3:',len(S))
reps=[]
for x in S:
    if not any((x*y.conjugate()/3) in units for y in reps): reps.append(x)
print('cosets',len(reps))
def splitting(p):
    F=GF(p); r=[t for t in F if t^2-t-1==0][0]
    a,b=[(a,b) for a in F for b in F if a^2+b^2==-1][0]
    I=matrix(F,[[0,-1],[1,0]]); J=matrix(F,[[a,b],[b,-a]])
    def red(z): z=K(z); c=vector(z); return F(c[0])+F(c[1])*r
    def rho(x): c=x.coefficient_tuple(); return red(c[0])+red(c[1])*I+red(c[2])*J+red(c[3])*I*J
    return F,r,(a,b),rho
def act(Mx,pt,F):
    v=vector(F,[pt,1]) if pt!='oo' else vector(F,[1,0]); w=Mx*v
    return 'oo' if w[1]==0 else w[0]/w[1]
res={}
for p in [11,19,29,31,41,59,61,71,79,89,101,109]:
    F,r,ab,rho=splitting(p); pts=list(F)+['oo']; RU=[rho(u) for u in units]; RA=[rho(a) for a in reps]
    seen={}; orbs=[]
    for x in pts:
        if x in seen: continue
        orb={act(m,x,F) for m in RU}; orbs.append(sorted(orb,key=str))
        for y in orb: seen[y]=len(orbs)-1
    h=len(orbs); T=matrix(ZZ,h,h)
    for a,o in enumerate(orbs):
        x=o[0]
        for m in RA: T[a,seen[act(m,x,F)]]+=1
    sizes=[len(o) for o in orbs]; cp=T.charpoly(); ev=[e for e,mlt in cp.roots(QQbar) for _ in range(mlt)]
    cusp=sorted([e for e in ev if abs(e-10)>1e-9],key=lambda z: -abs(z))
    print(f'p={p} r={r} h={h} sizes={sizes} rowsums={set(T*vector([1]*h))} charpoly={cp.factor()} max_cusp_over_6={float(max([abs(e) for e in cusp]+[0])/6):.4f}')
    res[p]=(int(r),ab,h,sizes,T)
save(res,'icosian_t3_res')
print('reps:'); [print(' ',list(a)) for a in reps]
