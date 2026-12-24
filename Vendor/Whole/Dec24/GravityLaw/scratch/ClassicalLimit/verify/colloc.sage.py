# Second discretisation, independent of the Lean's matrix: L_s by interpolation at Chebyshev points of [0.2,1.8].
# f = sum_k c_k x^k through the nodes, L_s x^k = zeta(2s+k, z+1) (Hurwitz). det(1 -+ L_s) near the points where Gamma(2s-1) has poles,
# and at zeros of zeta/odd and even parameters.
from mpmath import *
mp.dps=60
def dets(s,N):
    x=[1+mpf("0.8")*cos(pi*(2*j+1)/(2*N)) for j in range(N)]
    V=matrix(N,N); A=matrix(N,N)
    for i in range(N):
        for k in range(N):
            V[i,k]=x[i]**k; A[i,k]=zeta(2*s+k,x[i]+1)
    d=det(V)
    return det(V-A)/d,det(V+A)/d
for N in (24,36):
    a,b=dets(mpf(3),N); print("N",N,"s=3: product",nstr(a*b,13))
    for s0 in ('0.5','0'):
        for e in ('1e-6','-1e-6'):
            e=mpf(e); a,b=dets(mpf(s0)+e,N); print(" s0",s0,"eps",nstr(e,2),"eps*det-",nstr(e*a,8),"det-",nstr(a,8),"eps*det+",nstr(e*b,8),"det+",nstr(b,8))
    for r in ('9.53369526135','12.17300832468','13.7797513519'):
        a,b=dets(mpc('0.5',r),N); print(" r",r,"|det-|",nstr(abs(a),4),"|det+|",nstr(abs(b),4))
