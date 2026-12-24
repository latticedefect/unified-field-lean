# Checks of the closed formulas of Bogoliubov against direct quadrature (definitions of Packets.lean / Gamma.lean).
import numpy as np, mpmath as mp
PI=np.pi
def bump(x):
    y=np.zeros_like(x); m=abs(x)<1; y[m]=np.exp(-1/(1-x[m]**2)); return y
def run(k0,om,d):
    # posPart/negPart of toU f by FFT on a uniform U grid (no cut in the phase); planck_average by quadrature in u
    L=1/d; Um=np.exp(k0*L); n=2**20; span=16*Um; dU=span/n; U=-span+dU*np.arange(n)+dU/2
    uu=-np.log(-U)/k0; g=bump(d*uu)*np.exp(-1j*om*uu)
    h=abs(np.fft.fft(g)*dU)**2           # |int g e^{-i q U}|^2 at q=2 pi fftfreq, so q=-k is ft g k
    q=2*PI*np.fft.fftfreq(n,dU); dq=2*PI/span
    P=np.sum((-q*h)[q<0])*dq/PI; N=np.sum((q*h)[q>0])*dq/PI
    u=np.linspace(-L,L,20001); du=u[1]-u[0]; f=bump(d*u)*np.exp(-1j*om*u)
    fp=np.gradient(f,du); kg=(1j*np.sum(np.conj(f)*fp-np.conj(fp)*f)*du).real
    ww=np.linspace(-60,60,12001)+1e-7
    F=np.array([np.sum(f[::5]*np.exp(1j*x*u[::5]))*du*5 for x in ww])
    pl=np.sum(abs(F)**2*ww/PI/np.expm1(np.clip(2*PI*ww/k0,-600,600)))*(ww[1]-ww[0])
    print(f"kappa={k0} om={om} d={d}: pos-neg={P-N:.6f} kg={kg:.6f} | neg={N:.6f} planck_average={pl:.6f} | neg/kg={N/kg:.6f} planck(om)={1/np.expm1(2*PI*om/k0):.6f}")
run(1.,.3,.5); run(1.,.3,.25); run(1.,.3,.15); run(2.,.5,.5)
nu=.3;k=1.7
G=lambda c: mp.quad(lambda t: mp.mpc(t)**(1j*nu)*mp.exp(-c*t),[0,1,5,20,60,120])
for ep in (.5,):
    print("modeFT_eq",G(mp.mpc(ep,k)),mp.mpc(ep,k)**(-(1+1j*nu))*mp.gamma(1+1j*nu))
for ep in (1e-2,1e-5):
    print("ratio",ep,(mp.mpc(ep,-k)/mp.mpc(ep,k))**0*mp.mpc(ep,-k)**(-(1+1j*nu))/mp.mpc(ep,k)**(-(1+1j*nu)),-mp.exp(-mp.pi*nu))
for D in (2.5,4.,7.):
    M,a=D/4,np.sqrt(D-1)/2; r=M+np.sqrt(M*M-a*a); rm=2*M-r
    print("rung",D,(r-rm)/2/(r*r+a*a),(D-2)/D/(D-1),a/(r*r+a*a),2/D/np.sqrt(D-1))
