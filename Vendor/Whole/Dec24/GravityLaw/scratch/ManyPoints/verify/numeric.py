import numpy as np, math
# 1. Isotropic: Gaussian field, spectral weight p^(-1-a) on modes p>=1, energy E=c p (speed c).
P=np.arange(1,4_000_001,dtype=float)
def ratio(c,a,r):
    w=P**(-1-a); tail=lambda f:0
    P0=P[-1]+.5
    T=(w*(1-np.exp(-c*P*r))).sum()+P0**(-a)/a       # tail: 1-e^{-cpr} ~ 1
    S=(w*(1-np.cos(P*r))).sum()+P0**(-a)/a          # tail: cos averages out
    return T/S
print("Isotropic ratio time fall / space fall; alpha, speed c, r=1e-2,1e-3,1e-4; limit c^a/cos(pi a/2)")
for a in (.25,.5,.75):
    for c in (1.,math.cos(math.pi*a/2)**(1/a)):
        print(a,round(c,4),[round(ratio(c,a,r),4) for r in (1e-2,1e-3,1e-4)],round(c**a/math.cos(math.pi*a/2),4))
# 2. distance bound, and coupling of folded Hecke images (N=2)
d=lambda z,w: math.acosh(1+abs(z-w)**2/(2*z.imag*w.imag))
def fold(z):
    while True:
        z=complex(z.real-round(z.real),z.imag); z=complex(abs(z.real),z.imag)
        if abs(z)<1-1e-15: z=z/abs(z)**2
        else: return z
rng=np.random.default_rng(0)
def pt():
    while True:
        z=complex(rng.uniform(0,.5),rng.uniform(.87,1)/rng.uniform(.02,1))
        if abs(z)>1: return z
m=0
for _ in range(200000):
    z,w=pt(),pt(); m=max(m,d(z,w)**2/(2*z.imag**2+2*w.imag**2))
print("max d^2/(2y^2+2y'^2) on table:",m)
z=(0.3+10j,0.1+7j)
print("V(z)=",2*d(*z)**2)
for name,f in (("2z",lambda u:2*u),("z/2",lambda u:u/2),("(z+1)/2",lambda u:(u+1)/2)):
    print(name,"unfolded V",2*d(f(z[0]),f(z[1]))**2,"V of table representatives",2*d(fold(f(z[0])),fold(f(z[1])))**2)
