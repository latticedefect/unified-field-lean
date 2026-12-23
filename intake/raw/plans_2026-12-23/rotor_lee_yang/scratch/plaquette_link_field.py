# Quick test. One SU(2) plaquette, all four links free, uniform field z*(1/2)Re tr on each link (NumPy, seconds):
# Z(b,z) = int exp(b h(U1U2U3^-1U4^-1) + z sum h(U_i)) = sum_d c_d(b) c_d(z)^4 / d^3, c_d(z) = 2 d I_d(z)/z
import numpy as np
M=256; T=2*np.pi*np.arange(M)/M
def c(z): I=np.fft.fft(np.exp(z*np.cos(T)))/M; d=np.arange(1,40); return 2*d*I[1:40]/z
d=np.arange(1,40)
def Z(b,z): return (c(b+0j)*c(z)**4/d**3).sum()
# independent check of the formula: direct sampling of Haar SU(2) = S^3
rng=np.random.default_rng(1); n=2_000_000
q=rng.normal(size=(4,n,4)); q/=np.linalg.norm(q,axis=2,keepdims=True)
def mul(a,b): return np.stack([a[:,0]*b[:,0]-(a[:,1:]*b[:,1:]).sum(1), *(a[:,:1]*b[:,1:]+b[:,:1]*a[:,1:]+np.cross(a[:,1:],b[:,1:])).T],1)
conj=q*np.array([1,-1,-1,-1])
h=mul(mul(q[0],q[1]),mul(conj[2],conj[3]))[:,0]; s=q[:,:,0].sum(0)
for b,z in [(2.,1.5),(3.,2j),(1.,1+2j)]:
    v=np.exp(b*h+z*s); print(f"check b={b} z={z}: formula {Z(b,z):.5f}  sampled {v.mean():.5f} +- {abs(v-v.mean()).std()/n**.5:.5f}")
t=np.linspace(.05,30,6000)
def zeros(b,R=8):
    out=[]
    for x in np.arange(0,5,.5):
        for y in np.arange(.5,R,.5):
            p,r=complex(x,y),complex(x,y)+1e-3; fp,fr=Z(b,p),Z(b,r)
            for _ in range(60):
                if fr==fp or abs(r)>12 or abs(r)<1e-2: break
                p,r,fp=r,r-fr*(r-p)/(fr-fp),fr; fr=Z(b,r)
                if abs(r-p)<1e-12: break
            if abs(r-p)<1e-8 and .1<abs(r)<R and r.imag>1e-6 and r.real>-1e-9 and all(abs(r-u)>1e-3 for u in out): out.append(r)
    return sorted(out,key=abs)
for b in [1e-6,.1,1.,3.,10.]:
    v=np.array([Z(b,1j*x) for x in t]); 
    print(f"beta={b:g}: min over 0<t<=30 of Z(it)*t^6 = {(v.real*t**6).min():.3e}, max|Im| {abs(v.imag).max():.1e}; zeros Re>=0, Im>0: "+", ".join(f"{w.real:.3f}+{w.imag:.3f}i" for w in zeros(b)[:4]))
