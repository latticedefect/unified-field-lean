import numpy as np
from math import pi
from scipy.integrate import quad
# (1) int_0^oo sin(E s)/(s(s^2+t^2)) ds = pi (1-e^{-tE})/(2 t^2)
for E,t in((1.,1.),(3.,.5),(.2,2.)):
    a=quad(lambda s:E*np.sinc(E*s/pi)/(s*s+t*t),0,400,limit=4000)[0]
    print("identity",E,t,a,pi*(1-np.exp(-t*E))/(2*t*t))
# (2) circle L=2pi, one-point field with mode weights w_p, energies p (speed 1): C(x,tau)=sum w_p cos(px) sin(p tau).
P=np.arange(1,400001,dtype=float); 
def C(a,x,tau): 
    w=P**(-1-a)*np.exp(-(P/8e4)**2)   # smooth cutoff
    return tau/2+(w*np.cos(P*x)*np.sin(P*tau)).sum()  # tau/2: the zero mode
for a in(0.,.25,.5):
    n=[(P[:N]**(-1-a)).sum() for N in(10**3,10**4,10**5,4*10**5)]
    print("alpha",a,"commutator at (x,tau)=(1,.5),(2,1),(1,2):",[round(C(a,x,t),5) for x,t in((1,.5),(2,1),(1,2))],"norm^2 at cutoffs",[round(v,2) for v in n])
