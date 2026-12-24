"""Quick test of the trace formula for the odd spectrum of the table (not a receipt).
r_j: odd level-one Maass forms, LMFDB table maass_rigor (level 1, symmetry 1), rounded to 8 digits, r_j < 45.
Hyperbolic side: periodic orbits of the Gauss map T, period n, multiplier mu, length l = 2 log mu, run r times:
   sum (-1)^(rn) l mu^(-r)/(1-(-1)^(rn) mu^(-2r)) g(r l).   Area term fixed at (1/24) int r tanh(pi r) h.
Only the elliptic/boundary terms are fitted."""
import numpy as np, itertools, math
from collections import defaultdict
odd=[9.53369526,12.17300832,14.35850952,16.13807317,16.64425920,18.18091783,19.48471385,20.10669468,21.47905754,22.19467398,
23.20139618,23.26371154,24.41971544,25.05085485,26.05691777,26.44699642,27.28438401,27.77592070,28.51027770,29.13758756,
29.54638812,30.27904850,30.40432705,31.05653396,31.91618247,32.01840643,32.93246557,33.49233128,33.57098963,34.18596993,
34.69531041,35.43166465,35.66639637,35.85867349,36.33112905,36.98881539,37.29558320,37.74392474,38.12090079,38.44200387,
38.86960710,39.43247711,39.82686792,40.27211126,40.85812756,40.88046730,40.99043682,41.75447366,42.15273288,42.48556225,
42.64636288,42.97865489,43.38568692,43.85938218,44.28210990,44.29496725,44.77704595]
odd=np.array(odd); S=9.0
r=np.linspace(-90,90,60001); dr=r[1]-r[0]
from math import pi
def psi_re(x,a):  # Re digamma(a+ix)
    z=a+1j*x; s=np.zeros_like(z)
    for k in range(12): s-=1/(z+k)
    z=z+12
    return (s+np.log(z)-1/(2*z)-1/(12*z**2)+1/(120*z**4)-1/(252*z**6)).real
# orbits
Lmax=6.0; orbs=defaultdict(int); seen=set()
def rec(w,p,q,pp,qq):  # matrix product of [[m,1],[1,0]]
    pass
def mu(w):
    M=np.eye(2)
    for m in w: M=M@np.array([[m,1.],[1.,0]])
    t=np.trace(M); d=(-1)**len(w)
    return (t+math.sqrt(t*t-4*d))/2
mumax=math.exp(Lmax/2)
def words(w):
    for m in range(1,int(mumax)+2):
        v=w+(m,)
        if mu(v)<=mumax*1.0001:
            yield v
            yield from words(v)
prim=[]
for w in words(()):
    n=len(w)
    if any(n%d==0 and w==w[:d]*(n//d) for d in range(1,n)): continue
    if w==min(w[i:]+w[:i] for i in range(n)): prim.append(w)
print(len(prim),"primitive T-orbits with length <=",Lmax)
def g(u,u0): return S/(2*math.sqrt(2*pi))*(math.exp(-S*S*(u-u0)**2/2)+math.exp(-S*S*(u+u0)**2/2))
def hyp(u0,sign=True):
    t=0
    for w in prim:
        m=mu(w); l=2*math.log(m); n=len(w); k=1
        while k*l<=Lmax:
            e=(-1)**(k*n) if sign else 1
            t+=e*l*m**(-k)/(1-(-1)**(k*n)*m**(-2.0*k))*g(k*l,u0); k+=1
    return t
U=np.linspace(0,4.6,185)
def K(r): return r*np.tanh(pi*r)/24+1/(16*np.cosh(pi*r))+np.cosh(pi*r/3)/(6*math.sqrt(3)*np.cosh(pi*r))-(psi_re(r,0.5)+1.5*math.log(2))/(4*pi)
Kr=K(r)
worst=[0,0]
for u0 in np.linspace(0,4.6,185):
    h=np.cos(r*u0)*np.exp(-r*r/(2*S*S))
    spec=np.sum(np.cos(odd*u0)*np.exp(-odd**2/(2*S*S)))
    base=np.sum(Kr*h)*dr
    for i,sg in enumerate((True,False)): worst[i]=max(worst[i],abs(spec-base-hyp(u0,sg)))

# other Gaussian widths than S = 9
for S in (2.0,3.0,4.0,5.0,6.5,8.0):
    w=0
    for u0 in np.linspace(0,3.5,71):
        h=np.cos(r*u0)*np.exp(-r*r/(2*S*S))
        w=max(w,abs(np.sum(np.cos(odd*u0)*np.exp(-odd**2/(2*S*S)))-np.sum(Kr*h)*dr-hyp(u0)))
    print("S",S,"max residual",w,"  size of the spectral side at u0=0:",np.sum(np.exp(-odd**2/(2*S*S))))
