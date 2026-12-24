# Independent numerical checks of the closed formulas of BianchiNine and of `approach` on single solutions.
import numpy as np
np.set_printoptions(precision=5, suppress=True, linewidth=140)
def V(b): e=np.exp(2*b); return .5*(e@e)-(e[0]*e[1]+e[1]*e[2]+e[2]*e[0])
def F(b): e=np.exp(2*b); return .5*np.array([(e[1]-e[2])**2-e[0]**2,(e[2]-e[0])**2-e[1]**2,(e[0]-e[1])**2-e[2]**2])
dw=lambda v: v@v-v.sum()**2
rng=np.random.default_rng(1)
# force = -1/2 G^{-1} grad V
b=rng.normal(size=3)*.4; h=1e-6
g=np.array([(V(b+h*np.eye(3)[i])-V(b-h*np.eye(3)[i]))/(2*h) for i in range(3)])
print('force + 1/2 Ginv gradV', F(b)+.5*(np.linalg.inv(np.eye(3)-1)@g), ' (G = I - ones)')
# wall reflections: betaOf(wallRefl i z) = reflect3
def beta(s,z): x,y=z.real,z.imag; return np.array([s*x/y,s*(1-x)/y,s*(x*(x-1)+y*y)/y])
r0=lambda z:-z.conjugate(); hf=lambda z:1-z.conjugate(); un=lambda z:1/z.conjugate()
W=[r0,lambda z:hf(r0(hf(z))),lambda z:un(hf(r0(hf(un(z)))))]
z=.37+1.41j
for i in range(3):
    v=beta(1.7,z); w=v+2*v[i]; w[i]=-v[i]; print('refl',i,np.abs(beta(1.7,W[i](z))-w).max())
# flows into the past with adaptive RK45
from scipy.integrate import solve_ivp
def run(b0,v0,T):
    f=lambda t,y:np.concatenate([-y[3:],-F(y[:3])])
    return solve_ivp(f,(0,T),np.concatenate([b0,v0]),method='DOP853',rtol=1e-12,atol=1e-13,dense_output=True)
def fix(b0,v0):  # shift all velocities by lam so that the constraint holds
    r=np.roots([-6,-4*v0.sum(),dw(v0)+V(b0)]); r=[x.real for x in r if abs(x.imag)<1e-12 and (v0+x.real).sum()>0]
    return v0+min(r,key=abs)
def report(name,b0,v0,Ts):
    v0=fix(b0,v0); s=run(b0,v0,Ts[-1]); print(name,'v0',v0,'constraint',dw(v0)+V(b0))
    for T in Ts:
        y=s.sol(T); b,v=y[:3],y[3:]; P=v.sum(); L=-b.sum()+1.5*np.log(P); u=(-b+.5*np.log(P))/L
        print(f'  t=-{T:<8g} constr/P^2 {(dw(v)+V(b))/P**2: .1e} len {L:9.2f} rescaled',u,'dewitt',round(dw(u),5),'v/P',v/P)
report('generic',np.array([-.6,-.9,-1.3]),np.array([-.2,.5,.9]),[5,20,60,200,600,2000,6000])
report('two equal (Taub)',np.array([-.6,-.6,-1.]),np.array([.3,.3,.8]),[5,20,60,200,600,2000,6000])
