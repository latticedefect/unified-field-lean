# Unpolarised solution, spectral in theta, RK4 in tau: energy law and velocity limit of target 4/5; vs C^3 periodic data.
import numpy as np
N=256; x=2*np.pi*np.arange(N)/N; k=np.fft.fftfreq(N,1/N)*1j; mask=abs(k.imag)<N/3
dx=lambda f:np.fft.ifft(np.fft.fft(f)*k*mask).real
d2=lambda f:np.fft.ifft(np.fft.fft(f)*k*k*mask).real
P=0.2*np.cos(x);Q=0.3*np.sin(x);p=0.5+0.2*np.sin(x);q=0.3*np.cos(x)
def rhs(t,u):
    P,Q,p,q=u;s=np.exp(-2*t);Px,Qx=dx(P),dx(Q)
    return np.array([p,q,s*d2(P)+np.exp(2*P)*(q*q-s*Qx**2),s*d2(Q)-2*(p*q-s*Px*Qx)])
def E(t,u):
    P,Q,p,q=u;s=np.exp(-2*t);g=s*(dx(P)**2+np.exp(2*P)*dx(Q)**2)
    return .5*np.mean(p*p+np.exp(2*P)*q*q+g)*2*np.pi, -np.mean(g)*2*np.pi
u=np.array([P,Q,p,q]);t=0;h=.002
for n in range(6001):
    if n%1000==0:
        e,de=E(t,u);P,Q,p,q=u;s=np.exp(-2*t)
        u2=u.copy(); 
        k1=rhs(t,u);k2=rhs(t+h/2,u+h/2*k1);k3=rhs(t+h/2,u+h/2*k2);k4=rhs(t+h,u+h*k3);v=u+h/6*(k1+2*k2+2*k3+k4)
        num=(E(t+h,v)[0]-e)/h
        print(f"t={t:5.1f} E={e:.8f} dE_formula={de:.3e} dE_numeric={num:.3e} P_t range=({p.min():.4f},{p.max():.4f}) max|e^P Q_t|={abs(np.exp(P)*q).max():.2e} max e^-t|P_x|={abs(np.exp(-t)*dx(P)).max():.2e} 1/2 int v^2={np.pi*np.mean(p*p):.8f}")
    k1=rhs(t,u);k2=rhs(t+h/2,u+h/2*k1);k3=rhs(t+h/2,u+h/2*k2);k4=rhs(t+h,u+h*k3);u=u+h/6*(k1+2*k2+2*k3+k4);t+=h
