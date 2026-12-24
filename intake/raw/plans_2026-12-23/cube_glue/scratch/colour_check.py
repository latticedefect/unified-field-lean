# Quick test: colour_cube, baryon, meson and no_diquark of RH.ColourGlue against sampled Haar links of SU(3) (NumPy, seconds).
import numpy as np
rng=np.random.default_rng(5); N=300_000
def haar():
    z=(rng.normal(size=(N,3,3))+1j*rng.normal(size=(N,3,3)))/2**.5
    q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]
    return q/np.linalg.det(q)[:,None,None]**(1/3)*np.exp(2j*np.pi/3*rng.integers(0,3,N))[:,None,None]
dg=lambda a:a.conj().transpose(0,2,1)
U={}
def link(v,m):
    if (v,m) not in U: U[(v,m)]=haar()
    return U[(v,m)]
def sh(v,m): w=list(v); w[m]+=1; return tuple(w)
def face(v,m,n): return link(v,m)@link(sh(v,m),n)@dg(link(sh(v,n),m))@dg(link(v,n))
t=lambda a:np.einsum('nii->n',a)
o=(0,0,0,0)
top,s1,s2,s3,s4,base=[t(x) for x in (face(sh(o,2),0,1),face(o,0,2),face(sh(o,0),1,2),face(sh(o,1),0,2),face(o,1,2),face(o,0,1))]
E=lambda x:f"{x.mean():+.4f} +- {x.std()/N**.5:.4f}"
# orient the six faces outwards (or all inwards): flux 3 all round
print("cube, colour 3 outwards on all six faces:",E(top*s1*s2*np.conj(s3)*np.conj(s4)*np.conj(base)),"  1/81 =",round(1/81,4))
print("cube, one face with 3bar instead:",E(top*s1*s2*np.conj(s3)*np.conj(s4)*base),"  expect 0")
c=t(haar())
print("int chi^3 (three colours, baryon):",E(c**3),"  (1)   int chi^2:",E(c**2),"  (0)   int |chi|^2:",E(abs(c)**2),"  (1)")
