# Two spin axes and no third: 5, 6, 107 and 108 turns from random spin directions, and the energy it takes to knock them loose. Simulation.
import sys; sys.path.insert(0,sys.argv[0].rsplit('/',1)[0])
from many_turns import *
def turn(p,L,psi):
    p=p.copy();N=len(L);sg=1
    for i in range(N):p[2*N+i]+=sg*psi;sg*=det2(L[i])
    return p
def mk(L,ka):
    N=len(L)
    def grad(q):
        g=np.zeros_like(q);h=1e-5
        for b in range(3):
            for par in(0,1):
                for sg in(1,-1):
                    w=q.copy();w[b*N+par:(b+1)*N:2]+=sg*h;e=smooth(w,L,ka);loc=e+np.roll(e,1);g[b*N+par:(b+1)*N:2]+=sg*loc[par::2]/(2*h)
        return g
    return lambda q:(smooth(q,L,ka).sum(),grad(q))
def two(a):
    r,mult,ka,seed=a;rng=np.random.default_rng(seed);p,L,c=lay(r,mult,rng.random());p=turn(p,L,rng.random()*np.pi)
    if len(L)%2:raise SystemExit("odd N")
    p=minimize(mk(L,ka),p,jac=True,method='L-BFGS-B',options=dict(maxiter=4000,maxfun=10**5,ftol=1e-15,gtol=1e-9)).x;e1=total(p,L,c,ka,0)
    p=p+.005*rng.normal(size=p.size);tot=0
    for it in range(12):
        L,ch=pick(p,L,c,ka,0);tot+=ch;p=minimize(mk(L,ka),p,jac=True,method='L-BFGS-B',options=dict(maxiter=80)).x
        if ch==0 and it>4:break
    return a,e1,total(p,L,c,ka,0),tot
def bar0(a):                                   # third spin absent: least crossing energy, over the spin direction as well
    r,mult,ka=a;best=(9e9,None);p0,L,c=lay(r,mult,0.);p0=relax(p0,L,ka,400);N=len(L);e0=smooth(p0,L,ka).sum()
    B=lambda p,LL:smooth(p,LL,ka).sum();res=[]
    for s in [s for s in S if abs(s).max()<=2 and not (s==I2).all()]:
        o=9e9
        for off in np.arange(0,mult,mult/4):
            for psi in np.arange(0,np.pi,np.pi/8):
                q,La,_=lay(r,mult,off);q=turn(q,La,psi);Lb=La.copy();Lb[0]=s@Lb[0];v=max(B(q,La),B(q,Lb))
                if v<o:o,pb,A,Bb=v,q,La,Lb
        res.append((o,s,pb,A,Bb))
    res.sort(key=lambda v:v[0])
    for o,s,p,A,Bb in res[:12]:
        for beta in(20,200,2000):
            f=lambda q:(lambda e1,e2:max(e1,e2)+np.log1p(np.exp(-beta*abs(e1-e2)))/beta)(B(q,A),B(q,Bb));p=minimize(f,p,method='L-BFGS-B',options=dict(maxiter=60,maxfun=10**6)).x
        v=max(B(p,A),B(p,Bb))-e0
        if v<best[0]:best=(v,s.tolist())
    return a,best
if __name__=="__main__":
    with get_context("fork").Pool(8) as P:
        A=P.map_async(two,[(r,m,ka,s) for r,m in((5,6),(6,6),(107,4),(108,4)) for ka in(.1,1) for s in(1,2,3,4)],chunksize=1)
        Bq=P.map_async(bar0,[(r,m,ka) for r in(1,2,3) for m,ka in((6,.02),(6,.1),(12,.1),(12,1))],chunksize=1)
        G={}
        for a,e1,e,t in A.get():G.setdefault((a[0],a[2]),[]).append((e1,e,t,a[1]))
        for (r,ka),v in G.items():print(f"two spins, turns {r}, direction {ka}: held cost {(r*U)**2/(v[0][3]*r):.4f}; settled",[round(float(x[0]),3) for x in v],"end",[round(float(x[1]),3) for x in v],"changes",[x[2] for x in v],flush=True)
        for a,b in Bq.get():print(f"two spins, {a[0]} turns, {a[1]} springs a turn, direction {a[2]}: cost to knock loose {b[0]:.4f}")
