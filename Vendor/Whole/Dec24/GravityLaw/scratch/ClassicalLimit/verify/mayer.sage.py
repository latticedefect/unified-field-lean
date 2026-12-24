# det(1 -+ L_s) from the Lean's own matrix (basis (2/3 (z-1))^k), against the orbit product; the pole at 1/2; zeros.
from mpmath import *
import itertools, math
mp.dps=30
K=36
def mat(s):
    # column k: sum_m (z+m)^(-2s) (tz(1/(z+m)))^k, tz(1/w) = (2/3)(1/w - 1): binomial in 1/w -> Hurwitz zeta at z+1 with z=1+3t/2
    # Taylor coefficient i in t of zeta(a, 2+3t/2) = (3/2)^i (-1)^i (a)_i/i! zeta(a+i,2)
    H=[zeta(2*s+j,2) for j in range(2*K+1)]
    M=matrix(K,K)
    for k in range(K):
        for i in range(K):
            t=mpf(0)
            for j in range(k+1):
                a=2*s+j
                t+=binomial(k,j)*(-1)**(k-j)*rf(a,i)/factorial(i)*(mpf(-3)/2)**i*H[j+i]
            M[i,k]=t*(mpf(2)/3)**k
    return M
def dets(s):
    M=mat(s); I=eye(K)
    return det(I-M),det(I+M)
mp.dps=50
def prod(s,L):  # orbits of T^2: words of even length up to shift by two, primitive
    mumax=math.exp(L/2); out={}
    def tr(w):
        a,b,c,d=1,0,0,1
        for m in w: a,b,c,d=a*m+b,a,c*m+d,c
        return a+d
    p=mpf(1); cnt=0
    stack=[()]
    while stack:
        w=stack.pop()
        for m in range(1,int(mumax)+2):
            v=w+(m,)
            t=tr(v)
            if t>mumax*1.01: break
            stack.append(v)
            if len(v)%2: continue
            n=len(v)
            if any(n%d==0 and v==v[:d]*(n//d) for d in range(2,n,2)): continue
            if v!=min(v[i:]+v[:i] for i in range(0,n,2)): continue
            l=2*acosh(mpf(t)/2); cnt+=1
            for k in range(12): p*=1-exp(-(s+k)*l)
    return p,cnt
for s in (mpf(3),mpc(3,1)):
    a,b=dets(s); print("s=",nstr(s,5)," det-*det+ =",nstr(a*b,12))
    for L in (8,10,12):
        p,c=prod(s,L); print("   orbit product L<=",L,c,"orbits:",nstr(p,12))
for e in ('1e-3','1e-5','1e-7'):
    e=mpf(e)
    for sg in (1,-1):
        a,b=dets(mpf(1)/2+sg*e); print("near 1/2, eps=",nstr(sg*e,3),"(s-1/2)det- =",nstr(sg*e*a,10),"(s-1/2)det+ =",nstr(sg*e*b,10),"product det-det+ =",nstr(a*b,10))
for r in ('9.53369526135','12.17300832468','13.7797513519'):
    a,b=dets(mpc('0.5',r)); print("r=",r,"|det-|",nstr(abs(a),4),"|det+|",nstr(abs(b),4))
