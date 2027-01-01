# 4, 106, 107 and 108 turns with all three spins, and the energy it takes to knock two turns loose. Simulation.
import sys; sys.path.insert(0,sys.argv[0].rsplit('/',1)[0])
from spins import *
def hp(k):return np.round(np.linalg.matrix_power(HALF.astype(float) if k>=0 else np.linalg.inv(HALF.astype(float)),abs(k))).astype(int)
def lay(r,mult,off):
    N=mult*r;s=(np.arange(N)+off)*r*U/N;k=np.round(s/U).astype(int);s=s-k*U;kn=np.append(k[1:],k[0]+r)
    x=.5+5**.5/2*np.tanh(s);y=5**.5/2/np.cosh(s);L=np.array([hp(a) for a in kn-k]);p=np.concatenate([x,np.log(y),np.zeros(N)])
    for i in range(N-1):
        for _ in range(3):
            B=frame(p[:N][[i,i+1]],p[N:2*N][[i,i+1]],p[2*N:][[i,i+1]]);_,a,neg=parts(np.linalg.inv(B[0])@(L[i]@B[1]))
            if abs(a)<1e-9:break
            q=p.copy();q[2*N+i+1]+=a;B=frame(q[:N][[i,i+1]],q[N:2*N][[i,i+1]],q[2*N:][[i,i+1]]);_,a2,_=parts(np.linalg.inv(B[0])@(L[i]@B[1]))
            if abs(a2)<abs(a):p=q
            else:p[2*N+i+1]-=a
    c=np.ones(N,int)
    for i in range(N-1):c[i+1]=det2(L[i])*c[i]
    return p,L,c
def big(a):                                     # many turns: neighbours choose, points relaxed by local sweeps of the smooth energy
    r,mult,ka,kh,seed=a;rng=np.random.default_rng(seed);p,L,c=lay(r,mult,rng.random());N=len(L)
    e1=total(p,L,c,ka,kh);p=p+.005*rng.normal(size=p.size);tot=0
    def grad(q):                                # each point sits in two springs: central differences, all even then all odd points at once
        g=np.zeros_like(q);h=1e-5
        for b in range(3):
            for par in(0,1):
                for sg in(1,-1):
                    w=q.copy();w[b*N+par:(b+1)*N:2]+=sg*h;e=smooth(w,L,ka);loc=e+np.roll(e,1);g[b*N+par:(b+1)*N:2]+=sg*loc[par::2]/(2*h)
        return g
    for it in range(12):
        L,ch=pick(p,L,c,ka,kh);tot+=ch
        p=minimize(lambda q:(smooth(q,L,ka).sum(),grad(q)),p,jac=True,method='L-BFGS-B',options=dict(maxiter=60)).x
        if ch==0 and it>4:break
    F=[[1,0],[0,1]]
    for l in L:
        l=[[int(v) for v in row] for row in l];F=[[sum(F[i][k]*l[k][j] for k in(0,1)) for j in(0,1)] for i in(0,1)]
    from math import log
    t=abs(F[0][0]+F[1][1]);left=(log(t)+0.)*2/U/1. if t>10**6 else flux_turns(L)
    return a,e1,left,total(p,L,c,ka,kh),tot,F[0][0]*F[1][1]-F[0][1]*F[1][0]
def barrier(a):
    r,mult,ka,kh=a;best=(9e9,None)
    cand=[s for s in S if abs(s).max()<=2 and not (s==I2).all()]
    p0,L,c=lay(r,mult,0.);N=len(L);e0=total(p0,L,c,ka,kh)
    B=lambda p,LL:smooth(p,LL,ka).sum()
    res=[]
    for s in cand:
        L2=L.copy();L2[0]=s@L2[0];add=kh*(det2(np.array(s))<0)
        o=np.inf
        for off in(0.,.25*mult,.5*mult,.75*mult):
            p,La,_=lay(r,mult,off);Lb=La.copy();Lb[0]=s@Lb[0]
            d=B(p,Lb)+add-B(p,La)
            if d<o:o,pb,A,Bb=d,p,La,Lb
        res.append((o,s,pb,A,Bb,add))
    res.sort(key=lambda v:v[0])
    for o,s,p,A,Bb,add in res[:10]:
        for beta in(20,200,2000):
            f=lambda q:(lambda e1,e2:max(e1,e2)+np.log1p(np.exp(-beta*abs(e1-e2)))/beta)(B(q,A),B(q,Bb)+add)
            p=minimize(f,p,method='L-BFGS-B',options=dict(maxiter=60,maxfun=10**6)).x
        v=max(B(p,A),B(p,Bb)+add)-e0
        if v<best[0]:best=(v,s.tolist())
    return a,best
if __name__=="__main__":
    with get_context("fork").Pool(8) as P:
        A=P.map_async(big,[(r,4,.1,.1,s) for r in(4,106,107,108) for s in(1,2)],chunksize=1)
        Bq=P.map_async(barrier,[(2,m,ka,kh) for m in(6,12) for ka,kh in((.02,.02),(.1,.02),(.1,.1),(1,.1),(1,1))],chunksize=1)
        for a,e1,l,e,t,d in A.get():print(f"turns {a[0]} seed {a[4]}: energy start {e1:.4f} end {e:.4f} (held {(a[0]*U)**2/(4*a[0]):.4f}) turns left {float(l):.2f} hand {d} changes {t}",flush=True)
        for a,b in Bq.get():print(f"barrier: 2 turns, {a[1]} springs a turn, direction {a[2]}, third spin {a[3]}: {b[0]:.4f} by {b[1]} (one turn costs {U*U/(2*a[1]):.4f})")
