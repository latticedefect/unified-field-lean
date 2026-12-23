# Quick test. zeros in the complex coupling of SU(2) plaquettes glued by characters (Migdal): faces a_d(b) = 2 I_d(b)/b
# open sheet: a_1^A ; torus: sum_d s^(d-1) a_d^A ; closed sphere (cube: A = 6): sum_d s^(d-1) d^2 a_d^A ; s = -1: one unit of 't Hooft flux
import numpy as np, sys
M=256; T=2*np.pi*np.arange(M)/M; c=np.cos(T); D=60; d=np.arange(1,D)
def a(b):
    b=np.atleast_1d(np.asarray(b,complex)); return (2*np.fft.fft(np.exp(b[:,None]*c),axis=1)/M)[:,1:D]/b[:,None]
def F(b,A,g,s):
    x=a(b)
    if g=='open': return x[:,0]**A
    w=(float(s)**(d-1))*(d**2. if g=='sphere' else 1.); return (w*x**A).sum(1)
def count(A,g,s,X,Y):   # argument principle on [-X,X] x [y0,Y]
    y0=.3; n=6000; t=np.linspace(0,1,n)
    p=np.concatenate([-X+2*X*t+1j*y0, X+1j*(y0+(Y-y0)*t), X-2*X*t+1j*Y, -X+1j*(Y-(Y-y0)*t)])
    f=F(p,A,g,s); r=np.angle(f[1:]/f[:-1]); return r.sum()/(2*np.pi), abs(r).max()
def axis(A,g,s,Y):      # sign changes on the axis (F is real there when A is even)
    t=np.linspace(.3,Y,40000); f=F(1j*t,A,g,s); re=f.real; im=abs(f.imag).max()/abs(f).max()
    return int((re[1:]*re[:-1]<0).sum()), im
X,Y=14.,14.6
print("region |Re b| < 14, 0.3 < Im b < 14.6: zeros with multiplicity, and simple zeros on the axis")
for g,ss in [('open',[1]),('torus',[1,-1]),('sphere',[1,-1])]:
    for s in ss:
        for A in [1,2,4,6,8]:
            if g!='open' and A==1: continue
            n,st=count(A,g,s,X,Y); k,im=axis(A,g,s,Y)
            print(f"{g:6s} flux={0 if s==1 else 1} A={A}: total {n:6.2f} (max step {st:.2f})  on axis: "+(f"all, {k or 4} points of multiplicity {A}" if g=="open" else str(k))+f"  Im/|F| on axis {im:.0e}")
