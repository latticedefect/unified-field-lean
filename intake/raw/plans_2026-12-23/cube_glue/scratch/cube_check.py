# Quick test: cube_flux and two_cubes of RH.CubeGlue against sampled Haar links on (Z)^4 (NumPy, seconds).
import numpy as np
rng=np.random.default_rng(3); N=1_000_000
def haar(): q=rng.normal(size=(N,4)); return q/np.linalg.norm(q,axis=1,keepdims=True)
def mul(a,b):
    r=np.empty_like(a); r[:,0]=a[:,0]*b[:,0]-(a[:,1:]*b[:,1:]).sum(1); r[:,1:]=a[:,:1]*b[:,1:]+b[:,:1]*a[:,1:]+np.cross(a[:,1:],b[:,1:]); return r
inv=lambda a:a*np.array([1.,-1,-1,-1])
def chi(k,h):
    p,c=np.ones(N),2*h
    if k==0: return p
    for _ in range(k-1): p,c=c,2*h*c-p
    return c
U={}
def link(v,m):
    if (v,m) not in U: U[(v,m)]=haar()
    return U[(v,m)]
def sh(v,m): w=list(v); w[m]+=1; return tuple(w)
def face(v,m,n): return mul(mul(link(v,m),link(sh(v,m),n)),mul(inv(link(sh(v,n),m)),inv(link(v,n))))[:,0]
o=(0,0,0,0)
def cube(v,r): # cube over face (0,1) at v in direction r: five outer faces, and the base
    return [face(v,0,r),face(v,1,r),face(sh(v,1),0,r),face(sh(v,0),1,r),face(sh(v,r),0,1)]
A=cube(o,2); B=cube(o,3); base=face(o,0,1)
def E(x): return f"{x.mean():+.4f} +- {x.std()/N**.5:.4f}"
pr=lambda fs,ks: np.prod([chi(k,h) for k,h in zip(ks,fs)],axis=0)
print("one cube, flux 1 on all six:",E(pr(A,[1]*5)*chi(1,base)),"  expect",1/16)
print("one cube, one face changed 1->3:",E(pr(A,[1]*5)*chi(3,base)),"  expect 0")
print("two cubes at right angles in 4D sharing the face, fluxes a=1,b=1,c=0,2:",E(pr(A,[1]*5)*pr(B,[1]*5)),E(pr(A,[1]*5)*pr(B,[1]*5)*chi(2,base)),"  expect",1/256)
g=haar()[:,0]
print("one cube, flux 2 on all six:",E(pr(A,[2]*5)*chi(2,base)),"  expect",round(1/81,5))
print("fluxes at one face, int chi_1^4 (four cubes, no flux on the face):",E(chi(1,g)**4),"  expect 2")
print("fluxes at one face, int chi_1 chi_1 chi_2 and chi_1 chi_1 chi_1:",E(chi(1,g)**2*chi(2,g)),E(chi(1,g)**3),"  expect 1, 0")
