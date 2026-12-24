"""Two quick tests of clauses of RootII (floating point, not proofs).
A. ClassicalLimit asks for the FOLDED solution when a solution crosses a wall. The lattice couples neighbours by dist(z_i, z_{i+1})^2 inside the
   tile. Vacuum Gowdy metric of Gowdy/Example.lean: P = f(tau) cos(theta), Q = 0, z = i e^{-P}; it crosses the wall |z| = 1.
   With u = log y the points on x = 0 are a flat chain u_i >= 0 with a hard wall at 0 and coupling (u_i - u_{i+1})^2.
   Compare that chain, started on the folded data, with the folded solution |P|. Control: P + 10 cannot reach the wall.
B. IsLimit.evolution + unitarity need overlaps <vac_0, V(tau,0) vac_0> that do not vanish as n -> infinity for small tau.
   Free analogue: modes phi_k'' + e^{-2 tau} w_k^2 phi_k = 0 on n+1 points, no zero mode."""
import numpy as np
ph = 2*np.pi*(np.arange(64)+.5)/64
j0 = lambda x: np.cos(x*np.sin(ph)).mean()
j1 = lambda x: (np.sin(x*np.sin(ph))*np.sin(ph)).mean()
f  = lambda t: 2*np.pi*j0(np.exp(-t))
fd = lambda t: 2*np.pi*j1(np.exp(-t))*np.exp(-t)
def chain(N, T, shift):
    th = 2*np.pi*(np.arange(N)+.5)/N; a = 2*np.pi/N
    P = f(0)*np.cos(th)+shift; V = fd(0)*np.cos(th)
    s = np.where(P>=0,1,-1); u = s*P; v = s*V
    st = int(np.ceil(T/(0.1*a))); dt = T/st
    F = lambda u,t: np.exp(-2*t)*(np.roll(u,1)+np.roll(u,-1)-2*u)/a**2
    for k in range(st):
        t = k*dt
        v = v+dt/2*F(u,t); u = u+dt*v
        m = u<0; u[m] = -u[m]; v[m] = -v[m]
        v = v+dt/2*F(u,t+dt)
    ref = np.abs(f(T)*np.cos(th)+shift)
    e = np.abs(u-ref); w = np.minimum(np.abs(th-np.pi/2),np.abs(th-3*np.pi/2))
    return e.max(), a*e.sum(), u[np.argmin(w)], ref[np.argmin(w)]
print("A. N, tau, wall-crossing: sup error, L1 error, u at the kink (chain, folded) | control sup error")
for T in (.25,1.):
    for N in (200,400,800,1600,3200):
        x = chain(N,T,0.); c = chain(N,T,10.)
        print(N,T,*("%.4f"%y for y in x),"|","%.1e"%c[0])
def logov(w, T):
    """RK4 on u'' = -e^{-2t} w^2 u, u(0) = 1, u'(0) = i w: the state exp(-A x^2/2), A = -i u'/u, starts as the ground state A = w."""
    u = np.ones_like(w)+0j; v = 1j*w; st = max(200,int(np.ceil(T*w.max()/0.01))); d = T/st
    G = lambda u,t: -np.exp(-2*t)*w**2*u
    for k in range(st):
        t = k*d
        a1,b1 = v,G(u,t); a2,b2 = v+d/2*b1,G(u+d/2*a1,t+d/2); a3,b3 = v+d/2*b2,G(u+d/2*a2,t+d/2); a4,b4 = v+d*b3,G(u+d*a3,t+d)
        u,v = u+d/6*(a1+2*a2+2*a3+a4), v+d/6*(b1+2*b2+2*b3+b4)
    A = -1j*v/u
    assert (A.real>0).all() and np.allclose(A.real*np.abs(u)**2, w, rtol=1e-6)   # Wronskian
    return 0.25*np.log(4*w*A.real/np.abs(w+A)**2)
print("B. n+1, tau, |<vac_0, V(tau,0) vac_0>| free analogue")
for T in (.05,.1,.5):
    for N in (11,41,161,641,2561):
        k = np.arange(1,(N-1)//2+1); w = N/np.pi*np.sin(np.pi*k/N)   # circle of length 2 pi
        tot = 2*sum(logov(w[i:i+64],T).sum() for i in range(0,len(w),64))
        print(N,T,"%.4e"%np.exp(tot))
