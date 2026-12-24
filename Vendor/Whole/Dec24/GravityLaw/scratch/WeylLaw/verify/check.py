# Independent numerical test of WeylLaw's statements. Quick test, not a receipt.
import numpy as np, math
from math import pi, sqrt, log, ceil
xs=(np.arange(2000000)+.5)/4e6
print("area int dx/sqrt(1-x^2) on (0,1/2) =",np.mean(1/np.sqrt(1-xs**2))/2," pi/6 =",pi/6,"  area/(4pi)*24 =",pi/6/(4*pi)*24)
def rho(L,j): return L/(pi*j)**2
def q0(r):
    if r<=0: return 0
    m=np.arange(0,int(sqrt(r))+2); s=r-m*m; s=s[s>0]
    return int(np.ceil(np.sqrt(s)).sum())   # n>=0, n^2<s
def q1(r):
    m=np.arange(1,int(sqrt(max(r,0)))+2); s=r-m*m; s=s[s>0]
    return int((np.ceil(np.sqrt(s))-1).sum())
def up(M,J,L):
    c0=[0]+[q0(rho(L,j)) for j in range(1,J)]
    return sum(c0[j] for i in range(M) for j in range(1,J) if 4*M*M<(i+1)**2+(j+1)**2)
def lo(M,J,L):
    c1=[q1(rho(L,j+1)) for j in range(J)]
    return sum(c1[j] for i in range(M) for j in range(J) if 4*M*M<=i*i+j*j)
def upb(M,J,L): return L/(4*pi)*(pi/6+5/M)+M*(2*sqrt(L)/pi*(1+log(J))+2*J)
def lob(M,J,L): return L/(4*pi)*(pi/6-2/M-M/(J+1))-M*(2*sqrt(L)/pi*(1+log(J))+2*J)
# Dirichlet eigenvalues of -y^2 Lap on the tile, P2 finite elements on y=sqrt(1-x^2)+t
import scipy.sparse as sp, scipy.sparse.linalg as sl
def fem(nx,nt,Y=9.0):
    X=np.linspace(0,.5,2*nx+1); u=np.linspace(0,1,2*nt+1)
    t=(Y)*(np.exp(2.2*u)-1)/(np.exp(2.2)-1)
    idx=lambda i,j:i*(2*nt+1)+j
    N=(2*nx+1)*(2*nt+1); g,w=np.polynomial.legendre.leggauss(4)
    sh=lambda s:np.array([s*(s-1)/2,1-s*s,s*(s+1)/2]); ds=lambda s:np.array([s-.5,-2*s,s+.5])
    R=[];C=[];K=[];B=[]
    for a in range(nx):
        for b in range(nt):
            xe=X[2*a:2*a+3]; te=t[2*b:2*b+3]
            loc=np.array([idx(2*a+p,2*b+q) for p in range(3) for q in range(3)])
            ke=np.zeros((9,9)); me=np.zeros((9,9))
            for gi,wi in zip(g,w):
                x=sh(gi)@xe; jx=ds(gi)@xe
                for gj,wj in zip(g,w):
                    T=sh(gj)@te; jt=ds(gj)@te; c=sqrt(1-x*x); y=c+T
                    ph=np.outer(sh(gi),sh(gj)).ravel()
                    fx=np.outer(ds(gi)/jx,sh(gj)).ravel(); ft=np.outer(sh(gi),ds(gj)/jt).ravel()
                    gx=fx+ft*x/c   # d/dx at fixed y: t_x = x/sqrt(1-x^2)
                    W=wi*wj*jx*jt
                    ke+=W*(np.outer(gx,gx)+np.outer(ft,ft)); me+=W/y**2*np.outer(ph,ph)
            R+=list(np.repeat(loc,9)); C+=list(np.tile(loc,9)); K+=list(ke.ravel()); B+=list(me.ravel())
    K=sp.csr_matrix((K,(R,C)),(N,N)); B=sp.csr_matrix((B,(R,C)),(N,N))
    keep=np.array([idx(i,j) for i in range(1,2*nx) for j in range(1,2*nt)])
    return K[keep][:,keep].tocsc(),B[keep][:,keep].tocsc()
K,B=fem(24,90)
ev=np.sort(sl.eigsh(K,k=130,M=B,sigma=0,which='LM')[0]); r=np.sqrt(ev-.25)
print("first r_j (literature odd level one: 9.53370, 12.17301, 14.35851, 16.13807, 16.64426):",np.round(r[:8],4))
print(" T   N(T) T^2/24  loCount upCount(best over M<=6)  |N-T^2/24|  23T^(5/3)")
for T in (1,9,10,15,20,30,40,45):
    n=int((r<=T).sum()); U=1e9; Lw=0
    for M in range(1,7):
        L=T*T+1; J=ceil(M*sqrt(L)/pi); u=up(M,J,L); U=min(U,u); assert u<=upb(M,J,L)
        J=6*M*M+4; l=lo(M,J,T*T); Lw=max(Lw,l); assert l>=lob(M,J,T*T)
    assert Lw<=n<=U and abs(n-T*T/24)<=23*T**(5/3)
    print(T,n,round(T*T/24,2),Lw,U,round(abs(n-T*T/24),2),round(23*T**(5/3),1))
print("ratio of the two proved counts to T^2/24, M=ceil(T^(1/3)):")
for T in (1e3,1e4,3e5):
    M=ceil(T**(1/3)); L=T*T+1; J=ceil(M*sqrt(L)/pi)
    # vectorised by columns
    def cols(f,cond,JJ,jmin):
        s=0
        h=[cond(i) for i in range(M)]
        lowest=min(h); js=range(lowest,JJ); cs=np.array([f(j) for j in js]); tail=np.concatenate([np.cumsum(cs[::-1])[::-1],[0]])
        return sum(tail[min(k,JJ)-lowest] if k<JJ else 0 for k in h)
    # the high rows of upCount have rho<=1 -> cap at 40M rows and count exactly 1 per square with 0<rho<=1
    J1=min(J,int(M*30)); hi=lambda i:next(j for j in range(1,3*M) if 4*M*M<(i+1)**2+(j+1)**2)
    li=lambda i:next(j for j in range(1,3*M) if 4*M*M<=i*i+j*j)
    u=cols(lambda j:q0(rho(L,j)),hi,J1,1); l=cols(lambda j:q1(rho(T*T,j+1)),li,min(M*M,30*M),1)
    print(T,"lower/(T^2/24) =",l/(T*T/24)," upper, rows below 30M only =",u/(T*T/24)," bound on error/main:",23*T**(5/3)/(T*T/24))
print("weyl_bounds: 23/1104 =",23/1104," 1/48 =",1/48," T0=",1104**3)
