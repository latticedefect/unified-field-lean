# Quick tests, third pass.  A: distance bounds used for the coupling.  B: comm_exponent.  C: energy of a word, uniform in the number of points.
# D: generalised free field with many masses: commutator inside/outside the cone.
import numpy as np
rng=np.random.default_rng(1)
# A
x=rng.uniform(0,.5,(400000,2)); y=np.sqrt(1-x**2)+rng.exponential(1,(400000,2))**3
d=np.arccosh(1+((x[:,0]-x[:,1])**2+(y[:,0]-y[:,1])**2)/(2*y[:,0]*y[:,1]))
print("A max d^2/(2y^2+2w^2) = %.4f, max d^2/(8(y+w)) = %.4f"%((d**2/(2*(y**2).sum(1))).max(),(d**2/(8*y.sum(1))).max()))
# B
L=2.3;M=4096;s=np.arange(M)*L/M;k=np.fft.fftfreq(M,1/M)
def bump(q,r):
    c=np.cos(2*np.pi*(s-q)/L)-np.cos(2*np.pi*r/L);z=np.zeros(M);p=c>1e-9;z[p]=np.exp(-.02/c[p]);return z
h,f=bump(1.0,.3),bump(1.5,.35)
H,F=np.fft.fft(h)/M,np.fft.fft(f)/M;om=2*np.pi*abs(k)/L
G=lambda a,b,t:(abs(k)*np.conj(a)*b*np.exp(-1j*t*om)).sum()
Df=np.fft.ifft(2j*np.pi*k/L*np.fft.fft(f)).real
def sh(a):return np.fft.ifft(np.fft.fft(Df)*np.exp(-2j*np.pi*k*a/L)).real
for t in(.2,.4,.7):
    print("B",t,G(F,H,t)-G(H,F,-t),(h*(sh(t)-sh(-t))).sum()*L/M/(2j*np.pi))
# C: toy target (0,1) with Dirichlet walls, H=(g^2/2a)(sum -d^2 + g^-4 sum gap^2), a=L/N, insertion sin(3z), h=1.
def energies(N,m,g=1.,L=1.):
    q=np.arange(1,m+1)/(m+1);dq=1/(m+1)
    K=(2*np.eye(m)-np.eye(m,k=1)-np.eye(m,k=-1))/dq**2
    T=0
    for i in range(N):
        A=np.eye(1)
        for j in range(N):A=np.kron(A,K if j==i else np.eye(m))
        T=T+A
    z=np.stack([c.ravel() for c in np.meshgrid(*[q]*N,indexing='ij')])
    V=sum((z[i]-z[(i+1)%N])**2 for i in range(N));a=L/N
    Ham=g**2/(2*a)*(T+g**-4*np.diag(V));w,U=np.linalg.eigh(Ham);v=U[:,0]
    Ph=np.exp(1j*a*np.sin(3*z).sum(0));E=lambda u:(np.vdot(u,Ham@u)-w[0]*np.vdot(u,u)).real
    u1=Ph*v;u2=U@(np.exp(-.05*(w-w[0]))*(U.T@u1));u3=Ph*u2
    return E(u1),E(u3)
for N,m in((1,40),(2,24),(3,12)):
    e=energies(N,m);print("C N=%d energy of weyl.vac %.4f, weyl.evolve.weyl.vac %.4f; bounds g^2 L h^2 G^2/2 = 4.5, and 2E+2*4.5"%(N,*e))
# D
ms=1+np.sqrt(np.arange(1,41));wt=2.0**-np.arange(1,41)
for t in(.05,.1,.5,.6):
    v=sum(c*(np.conj(H2:=np.fft.fft(bump(.6,.12))/M)*(np.fft.fft(bump(1.2,.12))/M)*np.exp(-1j*np.sqrt(m*m+om**2)*t)/(2*np.sqrt(m*m+om**2))).sum() for m,c in zip(ms,wt))
    print("D tau",t,"(supports 0.36 apart) Im = %.3e"%v.imag)
