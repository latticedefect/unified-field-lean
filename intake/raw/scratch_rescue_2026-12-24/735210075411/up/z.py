# one-site integrals F_N(z) = int_{SU(N)} exp(z Re tr U) dU = sum_k det[I_{i-j+k}(z)], and U(N) (k = 0 only)
import sys
from mpmath import mp, mpf, mpc, besseli, det, matrix, findroot, diff, taylor, factorial
mp.dps=25
def F(N,z,su=True):
    K=range(-14,15) if su else [0]
    I={n:besseli(n,z) for n in range(-14-N,15+N)}
    return sum(det(matrix(N,N,) + matrix([[I[i-j+k] for j in range(N)] for i in range(N)])) for k in K)
name,N,su=sys.argv[1],int(sys.argv[2]),sys.argv[3]=='1'
if N==2 and su: print('check SU(2) vs I1(2z)/z at 1.3+.4i:', mp.nstr(F(2,mpc(1.3,.4))-besseli(1,2*mpc(1.3,.4))/mpc(1.3,.4),5))
# moments of Re tr U from the Taylor coefficients (contour sum)
M=32; r=mpf(1)
vals=[F(N,r*mp.expjpi(mpf(2)*m/M),su) for m in range(M)]
c=[mp.re(sum(vals[m]*mp.expjpi(-mpf(2)*m*n/M) for m in range(M))/M)*factorial(n) for n in range(5)]
m1,m2,m3,m4=c[1:]
print(name,'mean',mp.nstr(mp.chop(m1,1e-12),6),'var',mp.nstr(m2,8),'k3',mp.nstr(mp.chop(m3-3*m1*m2+2*m1**3,1e-12),8),'k4',mp.nstr(mp.chop(m4-3*m2**2-4*m1*m3+12*m1**2*m2-6*m1**4,1e-12),8))
roots=[]
for x in [0,.7,1.5,2.5,4]:
    for y in [1,2,3,4,5,6,7]:
        try: w=findroot(lambda t:F(N,t,su),mpc(x,y),tol=1e-15,maxsteps=25)
        except Exception: continue
        if abs(w)<8 and abs(F(N,w,su))<1e-12 and all(abs(w-u)>1e-6 for u in roots): roots.append(w)
print(name,'zeros |z|<8, Im>0:',[mp.nstr(mp.chop(w,1e-10),6) for w in sorted(roots,key=abs) if mp.im(w)>0][:6])
