# The Lean's own regularised matrix (Meromorphic.lean matE, arr_eq): detE(-1)(1/2), detE(1)(0) and the residues;
# also Gamma(2s-1) detE(c)(s) near the two points and at s=3 against the direct Fredholm determinant.
from mpmath import *
mp.dps=60
c0=mpf(-2)/3
def pc(i,x): return rf(x,i)/factorial(i)
def z1(i,w,s,j):  # pc_i(2s+j)*(zeta(2s+j+i)-1), limit value at the pole for i>=1
    if abs(w+i-1)<mpf(10)**-40: 
        return rf(w,i-1)/factorial(i)   # pc has the factor (w+i-1) cancelling the pole of zeta (value 1); -pc = 0 here
    return pc(i,w)*(zeta(w+i)-1)
def M(s,i,k):
    return fsum(binomial(k,j)*c0**(k-j)*(mpf(2)/3)**j*(mpf(-3)/2)**i*z1(i,2*s+j,s,j) for j in range(k+1))
def detE(c,s,N):
    A=matrix(N,N)
    for i in range(N):
        for k in range(N):
            d=1 if i==k else 0
            if i==0 and s==mpf(1)/2: A[i,k]=c*c0**k
            elif i==0 and s==0: A[i,k]=c*(-(mpf(2)/3)*k*c0**(k-1) if k else 0)
            elif i==0: A[i,k]=rgamma(2*s-1)*(d+c*M(s,i,k))
            else: A[i,k]=d+c*M(s,i,k)
    return det(A)
for N in (20,30,40):
    a=detE(-1,mpf(1)/2,N); b=detE(1,mpf(0),N)
    print(N,'detE(-1)(1/2)=',nstr(a,12),'residue at 1/2:',nstr(a/2,10),' detE(1)(0)=',nstr(b,12),'residue at 0:',nstr(-b/2,10))
e=mpf(10)**-8
print('near 1/2:',nstr(e*gamma(2*e)*detE(-1,mpf(1)/2+e,30),10),' near 0:',nstr(e*gamma(2*e-1)*detE(1,e,30),10))
print('detE(1)(1/2) (Lean: 0):',nstr(detE(1,mpf(1)/2,40),5))
r=mpf('9.53369526135'); print('odd wave 9.5337: |detE(1)|,|detE(-1)|',nstr(abs(detE(1,mpc(.5,r),40)),5),nstr(abs(detE(-1,mpc(.5,r),40)),5))
print('s=3 product det(1-L)det(1+L)=',nstr(gamma(5)**2*detE(-1,mpf(3),40)*detE(1,mpf(3),40),12))
