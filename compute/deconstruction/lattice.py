# Deconstruction of the ring (Tom 2026-12-30: "the spings are dimesions", "yes the spring are the spin axis myers perry blackhole", "you shoul dbuild the deconstruction").
# The library of the three tests beside it (spins.py, many_turns.py, two_spins.py). A simulation, nothing here is proved. Its own run below starts from rings that have not settled and carries no third spin: use spins.py.
# Run: /usr/local/bin/sage -python compute/deconstruction/spins.py
# Deconstruction: a ring of N points; each carries a torus shape z, a spin direction th on the torus, and a third spin of fixed size whose sign a mirror reverses.
# A spring between neighbours costs d(shape)^2 + ka*(angle between the spin directions)^2 + kh*(1 if the third spin comes back reversed).  Each spring takes the image (any s in GL2(Z)) that costs least.
import numpy as np, itertools, sys
from scipy.optimize import minimize
from multiprocessing import get_context
PHI=(1+5**.5)/2; U=2*np.log(PHI)
HALF=np.array([[1,1],[1,0]]); I2=np.eye(2,dtype=int)
R=range(-3,4)
S=np.array([[[a,b],[c,d]] for a in R for b in R for c in R for d in R if abs(a*d-b*c)==1])
DS=np.round(np.linalg.det(S)).astype(int)
def frame(x,ly,th):
    y=np.exp(ly);r=np.sqrt(y);c,s=np.cos(th),np.sin(th)
    B=np.stack([np.stack([x/r,y/r],-1),np.stack([1/r,0*r],-1)],-2)
    Rm=np.stack([np.stack([c,-s],-1),np.stack([s,c],-1)],-2)
    return B@Rm
def parts(M):                       # M = P R: shape distance^2, spin angle, hand
    det=M[...,0,0]*M[...,1,1]-M[...,0,1]*M[...,1,0]; neg=det<0
    t=np.clip((M**2).sum((-1,-2))/2,1,None); d=np.arccosh(t)
    M1=np.where(neg[...,None,None],M*np.array([1,-1]),M)
    a=np.arctan2(M1[...,1,0]-M1[...,0,1],M1[...,0,0]+M1[...,1,1])
    return d*d,a,neg
def link_cost(Bi,LB,ka,kh):
    d2,a,neg=parts(np.linalg.inv(Bi)@LB); return d2+ka*a*a+kh*neg
def energy(p,L,ka,kh):
    N=len(L);x,ly,th=p[:N],p[N:2*N],p[2*N:]
    B=frame(x,ly,th);LB=L@np.roll(B,-1,0)
    return link_cost(B,LB,ka,kh).sum()
def choose(p,L,ka,kh):
    N=len(L);x,ly,th=p[:N],p[N:2*N],p[2*N:]
    B=frame(x,ly,th);LB=L@np.roll(B,-1,0);ch=0;L=L.copy()
    base=link_cost(B,LB,ka,kh)
    for i in range(N):
        e=link_cost(np.broadcast_to(B[i],(len(S),2,2)),S@LB[i],ka,kh);j=int(np.argmin(e))
        if e[j]<base[i]-1e-9 and not (S[j]==I2).all(): L[i]=S[j]@L[i];ch+=1
    return L,ch
def start(r,N,off,psi,rng,noise=1e-3):
    h=r*U/N;x=[];ly=[];th=[];P=[]
    for i in range(N):
        s=(i+off)*h;k=int(round(s/U));K=np.linalg.matrix_power(HALF,k) if k>=0 else np.round(np.linalg.inv(np.linalg.matrix_power(HALF,-k))).astype(int)
        s0=s; z=complex(.5+5**.5/2*np.tanh(s0),5**.5/2/np.cosh(s0))
        Ki=np.round(np.linalg.inv(K)).astype(int);det=round(np.linalg.det(Ki))
        zz=z if det>0 else z.conjugate(); w=(Ki[0,0]*zz+Ki[0,1])/(Ki[1,0]*zz+Ki[1,1]); x.append(w.real);ly.append(np.log(w.imag));P.append(K)
    L=[I2]*N;L[-1]=np.linalg.matrix_power(HALF,r)
    L=np.array([np.round(np.linalg.inv(P[i])@L[i]@P[(i+1)%N]).astype(int) for i in range(N)])
    x=np.array(x);ly=np.array(ly);th=np.zeros(N)
    for i in range(N-1):                                     # carry the spin direction along the line
        B=frame(x,ly,th);best=None
        _,a,neg=parts(np.linalg.inv(B[i])@(L[i]@B[i+1])); th[i+1]=th[i+1]-(a if not neg else -a)
        B=frame(x,ly,th);_,a2,_=parts(np.linalg.inv(B[i])@(L[i]@B[i+1]))
        if abs(a2)>1e-6: th[i+1]+=2*(a if not neg else -a)
    p=np.concatenate([x,ly,th]); return p+noise*rng.normal(size=p.size),L
def flux_turns(L):
    F=[[1,0],[0,1]]
    for l in L:
        l=[[int(v) for v in row] for row in l];F=[[sum(F[i][k]*l[k][j] for k in(0,1)) for j in(0,1)] for i in(0,1)]
    t=abs(F[0][0]+F[1][1]);det=F[0][0]*F[1][1]-F[0][1]*F[1][0]
    return (2*np.arcsinh(t/2) if det<0 else 2*np.arccosh(t/2) if t>2 else 0.)/U
def run(a):
    r,mult,ka,kh,seed=a;rng=np.random.default_rng(seed);N=mult*r;p,L=start(r,N,rng.random(),0,rng);tot=0
    for it in range(40):
        L,ch=choose(p,L,ka,kh);tot+=ch
        p=minimize(energy,p,args=(L,ka,kh),method='L-BFGS-B',options=dict(maxiter=12)).x
        if ch==0 and it>8:break
    return a,flux_turns(L),energy(p,L,ka,kh),tot
if __name__=="__main__":
    jobs=[(r,8,ka,kh,s) for (ka,kh) in((0,0),(.05,0),(1,0),(0,1),(.05,1),(1,1)) for r in(1,2,3) for s in(1,2)]
    with get_context("fork").Pool(8) as P: out=P.map(run,jobs,chunksize=1)
    for a,f,e,t in out:print(f"spin direction spring {a[2]:5}  third spin spring {a[3]}  turns {a[0]} seed {a[4]}: turns left {f:5.2f}  energy {e:7.4f} (held: {(a[0]*U)**2/(8*a[0]):.4f})  changes {t}")
