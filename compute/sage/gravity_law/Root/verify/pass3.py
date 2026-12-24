# Test C: the free compact analogue of the lattice theory (target a circle, insertion f(u)=cos u, bounded, no n-dependent factor).
# Hamiltonian at tau=0 divided by hbar: rate hbar/(2a) (sum p^2 + sum (du)^2/hbar^2); a=L/(n+1).
# Vacuum: mode k has <|u_k|^2> = hbar/(2 w_k), w_k = 2 sin(pi k/N); zero mode uniform on the circle.
import numpy as np
L=2*np.pi
def corr(N,hb):
    k=np.arange(1,N); w=2*np.sin(np.pi*k/N)
    r=np.arange(N)
    # G(r) = <(u_0-u_r)^2> = (hb/N) sum (1-cos)/w
    c=np.fft.fft(np.concatenate([[0],1/w])).real/N
    G=hb*(c[0]-c)
    cc=0.5*np.exp(-G/2)                       # <cos u_0 cos u_r>, zero mode uniform
    # expected square of Phi(h), h = 1
    return hb*c[0]/2, L**2*np.mean(cc)
for hb in (1.0,0.5,0.1):
    print("hbar",hb)
    for N in (2**6,2**10,2**14,2**18,2**22):
        v,p=corr(N,hb); print("  N=%8d  var u_i=%.4f  exp(-var/2)=%.4f  <Phi^2>/classical=%.4f"%(N,v,np.exp(-v/2),p/(L**2/2)))
    # extrapolated rate
    v1,p1=corr(2**18,hb);v2,p2=corr(2**22,hb)
    print("  power of N in <Phi^2>: %.5f   -hbar/(2 pi)=%.5f"%(np.log(p2/p1)/np.log(16),-hb/(2*np.pi)))
