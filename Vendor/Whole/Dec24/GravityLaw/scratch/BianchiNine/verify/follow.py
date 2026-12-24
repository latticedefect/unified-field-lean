# Second check: solution in volume time s=-sum b; windows [L,4L] against the ConeBilliard shot from the same start; attractor sums; cusps.
import numpy as np
from scipy.integrate import solve_ivp
dw=lambda x:x@x-x.sum()**2
def f(s,y):
    b,g,q=y[:3],y[3:6],y[6]; n=np.exp(2*b-q)
    V=.5*n@n-(n[0]*n[1]+n[1]*n[2]+n[2]*n[0])
    F=.5*np.array([(n[1]-n[2])**2-n[0]**2,(n[2]-n[0])**2-n[1]**2,(n[0]-n[1])**2-n[2]**2])
    return np.concatenate([-g,-(F-g*V),[-V]])
def start(b,v):
    e=np.exp(2*b); V=.5*e@e-(e[0]*e[1]+e[1]*e[2]+e[2]*e[0])
    r=np.roots([-6,-4*v.sum(),dw(v)+V]); r=min([x.real for x in r if abs(x.imag)<1e-12 and v.sum()+3*x.real>0],key=abs); v=v+r
    return np.concatenate([b,v/v.sum(),[np.log(v.sum())]])
def shoot(x,v,ls):   # ConeBilliard from x (sum 1) with velocity v (sum 1), l from 1
    out=[];l=1.;x=x.copy();v=v.copy();k=0
    while k<len(ls):
        d=[-x[i]/v[i] if v[i]<-1e-12 else np.inf for i in range(3)]; i=int(np.argmin(d)); h=l+max(d[i],0)
        while k<len(ls) and ls[k]<=h: out.append(x+v*(ls[k]-l));k+=1
        if k<len(ls):
            x=x+v*(h-l);x[i]=0;l=h;w=v+2*v[i];w[i]=-v[i];v=pr(w/w.sum())
    return np.array(out)
def pr(g,r2=1.):   # shear rescaled so that sum g=1, |g|^2=r2
    d=g-g.mean(); return 1/3+d*np.sqrt((r2-1/3)/(d@d))
def flow(y,s0,s1,h=2.):  # integrate in chunks, constraint |g|^2=1-V imposed at each
    G=[];Y=[]
    while s0<s1:
        r=solve_ivp(f,(s0,s0+h),y,method='DOP853',rtol=1e-11,atol=1e-13,max_step=.25,t_eval=np.linspace(s0,s0+h,21)[:-1]);G+=list(r.t);Y+=list(r.y.T)
        r=solve_ivp(f,(s0,s0+h),y,method='DOP853',rtol=1e-11,atol=1e-13,max_step=.25); y=r.y[:,-1].copy(); n=np.exp(2*y[:3]-y[6]); V=.5*n@n-(n[0]*n[1]+n[1]*n[2]+n[2]*n[0])
        y[3:6]=pr(y[3:6],1-V); s0+=h
    G=np.array(G);Y=np.array(Y); return lambda t:np.array([np.interp(t,G,Y[:,i]) for i in range(7)])
rng=np.random.default_rng(7); ls=np.linspace(1,4,61)
for case in range(3):
    b=rng.normal(size=3)*.4-1; v=rng.permutation([-.3,.6,.9])+rng.normal(size=3)*.1
    y0=start(b,v); s0=-y0[:3].sum()
    S=flow(y0,s0,8300.)
    print('case',case)
    for L in [16,64,256,1024,2048]:
        # start of the window: best time in [.7L,L] with all n_i tiny
        c=np.linspace(.7*L,L,400); j=min(range(400),key=lambda j:np.exp(2*S(c[j])[:3]-S(c[j])[6]).max()); l0=c[j]; y=S(l0)
        X=np.array([-S(l0*l)[:3]/l0 for l in ls]); B=shoot(np.maximum(X[0],0)/np.maximum(X[0],0).sum(),pr(y[3:6]),ls)
        n=np.exp(2*y[:3]-y[6]); m=max((lambda n:n[0]*n[1]+n[1]*n[2]+n[2]*n[0])(np.exp(2*S(t)[:3]-S(t)[6])) for t in np.linspace(L,2*L,4000))
        print(f'  L={L:5d} dewitt start {dw(X[0]):9.5f} sup|X-B| on [1,4] {abs(X-B).max():.4f}  sup n_i n_j on [L,2L] {m:.2e}  constraint {dw(y[3:6])+.5*n@n-(n[0]*n[1]+n[1]*n[2]+n[2]*n[0]):.1e}')
# depth reached by long billiards: least -dewitt(X)/l^2 at the later times
x=np.array([.2,.3,.5]);
for sd in range(4):
    r=np.random.default_rng(sd); a=r.uniform(0,2*np.pi); w=np.array([np.cos(a),np.cos(a+2*np.pi/3),np.cos(a-2*np.pi/3)])*2/3+1/3
    l=1.;p=x.copy();v=w.copy();mn=[]
    for _ in range(20000):
        d=[-p[i]/v[i] if v[i]<-1e-14 else np.inf for i in range(3)]; i=int(np.argmin(d)); h=max(d[i],0)
        p=p+v*h;p[i]=0;l+=h;w=v+2*v[i];w[i]=-v[i];v=pr(w/w.sum()); p=p/p.sum(); mn.append(-dw(p))
    print('billiard',sd,'20000 bounces: least -dewitt at sum 1 =',f'{min(mn):.2e}','; bounces with -dewitt<0.01:',sum(q<.01 for q in mn))
