# Which spins hold the turns: a spin direction on the torus, a third spin, both, or none; each spring takes the cheapest image of its neighbour. Simulation.
import sys; sys.path.insert(0,sys.argv[0].rsplit('/',1)[0])
from lattice import *
det2=lambda M:np.round(M[...,0,0]*M[...,1,1]-M[...,0,1]*M[...,1,0]).astype(int)
def smooth(p,L,ka):
    N=len(L);B=frame(p[:N],p[N:2*N],p[2*N:]);d2,a,_=parts(np.linalg.inv(B)@(L@np.roll(B,-1,0)));return d2+ka*a*a
def total(p,L,c,ka,kh):return smooth(p,L,ka).sum()+kh*(c!=det2(L)*np.roll(c,-1)).sum()
def pick(p,L,c,ka,kh):
    N=len(L);B=frame(p[:N],p[N:2*N],p[2*N:]);LB=L@np.roll(B,-1,0);L=L.copy();ch=0;cn=np.roll(c,-1)
    base=smooth(p,L,ka)+kh*(c!=det2(L)*cn)
    for i in range(N):
        d2,a,_=parts(np.linalg.inv(B[i])@(S@LB[i]));e=d2+ka*a*a+kh*(c[i]!=DS*det2(L[i])*cn[i]);j=int(np.argmin(e))
        if e[j]<base[i]-1e-9 and not (S[j]==I2).all():L[i]=S[j]@L[i];ch+=1
    return L,ch
def relax(p,L,ka,n):return minimize(lambda q:smooth(q,L,ka).sum(),p,method='L-BFGS-B',options=dict(maxiter=n,maxfun=10**6,ftol=1e-13)).x
def setup(r,mult,ka,psi,rng):
    N=mult*r;p,L=start(r,N,rng.random(),0,rng);p=relax(p,L,max(ka,1),300)
    if psi is not None:                              # turn every spin direction by the same angle in the carried frame
        sg=1;
        for i in range(N):p[2*N+i]+=sg*psi;sg*=det2(L[i])
        p=relax(p,L,max(ka,1),300)
    c=np.ones(N,int)
    for i in range(N-1):c[i+1]=det2(L[i])*c[i]
    return p,L,c
def run(a):
    r,mult,ka,kh,seed,kick=a;rng=np.random.default_rng(seed);p,L,c=setup(r,mult,ka,rng.random()*np.pi,rng)
    e1=total(p,L,c,ka,kh);p=p+kick*rng.normal(size=p.size);tot=0
    for it in range(60):
        L,ch=pick(p,L,c,ka,kh);tot+=ch;p=relax(p,L,ka,15)
        if ch==0 and it>8:break
    return a,e1,flux_turns(L),total(p,L,c,ka,kh),tot
if __name__=="__main__":
    jobs=[(r,8,ka,kh,s,.01) for (ka,kh) in((0,0),(.1,0),(1,0),(0,1),(.02,1),(.1,1),(1,1)) for r in(1,2,3,6) for s in(1,2,3,4)]
    with get_context("fork").Pool(8) as P: out=P.map(run,jobs,chunksize=1)
    G={}
    for a,e1,f,e,t in out:G.setdefault(a[:4],[]).append((e1,f,e,t))
    for k,v in G.items():
        r=k[0];print(f"direction {k[2]:4} third spin {k[3]} turns {r}: held {(r*U)**2/(8*r):.4f} settled {v[0][0]:.4f} | turns left",[round(float(x[1]),2) for x in v],"energy",[round(float(x[2]),3) for x in v],"changes",[x[3] for x in v])
