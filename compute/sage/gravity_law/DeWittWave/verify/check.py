# Independent numeric check (finite differences in v, no polar algebra) of DeWittWave's closed formulas.
from mpmath import mp, mpf, mpc, diff, sqrt, exp, log, sin, cos, pi, fabs
mp.dps = 40
def beta(s,x,y): return (s*x/y, s*(1-x)/y, s*(x*(x-1)+y**2)/y)
def inv(v):
    s=sqrt(v[0]*v[1]+v[1]*v[2]+v[2]*v[0]); d=v[0]+v[1]; return s, v[0]/d, s/d
def G(a,b): return (1 if a==b else 0)-mpf(1)/2
def box(F,v):
    t=0
    for a in range(3):
        for b in range(3):
            n=[0,0,0]; n[a]+=1; n[b]+=1
            t+=G(a,b)*diff(lambda p,q,r:F((p,q,r)),v,tuple(n))
    return t
def hyp(psi,x,y): return -y**2*(diff(psi,(x,y),(2,0))+diff(psi,(x,y),(0,2)))
F=lambda v: exp(v[0]/3)*sin(v[1]*v[2]/5)+log(1+v[2]**2)*v[0]**3
print("max |polar_form lhs-rhs|, signs/constants -1/2,+1/2:")
for (s,x,y) in [(1.3,.2,1.1),(.7,.45,2.3),(2.1,-.8,.6)]:
    s,x,y=map(mpf,(s,x,y)); f=lambda a,b,c:F(beta(a,b,c))
    lhs=box(F,beta(s,x,y))
    rad=diff(lambda u:u**2*diff(lambda w:f(w,x,y),u),s)
    print(" ",mp.nstr(fabs(lhs-(-rad-(-y**2*(diff(f,(s,x,y),(0,2,0))+diff(f,(s,x,y),(0,0,2)))))/(2*s**2)),5), " size", mp.nstr(fabs(lhs),5))
    print("   round trip", [mp.nstr(p-q,3) for p,q in zip(inv(beta(s,x,y)),(s,x,y))])
s0=mpc(.5,9.5336952613)
print("separated solutions: |box| for (R,psi), psi=y^s0, sin(2 pi x) sqrt(y)K_{i gamma}(2 pi y)")
from mpmath import besselk
g=mpf('9.5336952613')
psis={'y^s0':lambda x,y:mpf(y)**s0,'sinK':lambda x,y:sin(2*pi*x)*sqrt(y)*besselk(mpc(0,g),2*pi*y)}
Rs={'s^-s0':lambda s:mpf(s)**(-s0),'s^(s0-1)':lambda s:mpf(s)**(s0-1),'WRONG s^s0':lambda s:mpf(s)**s0}
v=beta(mpf('1.3'),mpf('.2'),mpf('1.1'))
for pn,p in psis.items():
    for rn,R in Rs.items():
        def H(v,R=R,p=p):
            s,x,y=inv(v); return R(s)*p(x,y)
        print(" ",pn,rn,mp.nstr(fabs(box(H,v))/fabs(H(v)),5))
# s0 = 1/2 with the log
H=lambda v:(lambda s,x,y:(2+3*log(s))/sqrt(s)*sqrt(y))(*inv(v))
print(" s0=1/2, (2+3 log s) s^-1/2 sqrt y:",mp.nstr(fabs(box(H,v)),5))
s=mpf('1.7'); print("time_factor diff",mp.nstr(fabs(s**(-s0)-s**mpf(-.5)*exp(mpc(0,-g*log(s)))),5),"  opposite sign diff",mp.nstr(fabs(s**(-s0)-s**mpf(-.5)*exp(mpc(0,g*log(s)))),5))
print("gamma^2 vs 4pi^2-1/4:",mp.nstr(g**2,8),mp.nstr(4*pi**2-.25,8))
# null ray: first Fourier mode, v=(e, 1.5e, 1)
for e in ['1e-1','1e-2','1e-3']:
    e=mpf(e); s,x,y=inv((e,mpf(1.5)*e,mpf(1))); print(" null ray",e,mp.nstr(fabs(s**(-s0)*psis['sinK'](x,y)),5))
import random
random.seed(1); bad=0
for _ in range(20000):
    v=[random.uniform(-3,3) for _ in range(3)]
    q=sum(t*t for t in v)-sum(v)**2
    ch=0<v[0]<v[1]<v[2]
    if q<0 and sum(v)>0:
        a=float(v[0]+v[1])
        if a<=0: bad+=1; continue
        S=(v[0]*v[1]+v[1]*v[2]+v[2]*v[0])**.5; x=v[0]/a; y=S/a
        if ch!=(0<x<.5 and x*x+y*y>1): bad+=1
    elif ch: bad+=1
print("nappe/chamber counterexamples in 20000 random points:",bad)
