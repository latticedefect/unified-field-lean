# Quick test: Euler factor (1 - b X + X^2)^{-1} has coefficients with b(p^{k+1}) = b b(p^k) - b(p^{k-1}),
# and the unnormalized Hecke eigenvalue lam = sqrt(p)*b satisfies lam^2 <= 4p iff |b| <= 2 (Satake |alpha|=1).
import cmath, math
b=1.37; X=0.3
c=[1,b]
for k in range(1,30): c.append(b*c[k]-c[k-1])
series=sum(c[k]*X**k for k in range(31))
print("series",series,"closed",1/(1-b*X+X*X))
for p in [2,3,5]:
  for t in [1.9,2.0,2.1]:
    lam=t*math.sqrt(p); a=(t+cmath.sqrt(t*t-4))/2
    print(p,t,lam**2<=4*p+1e-12,abs(abs(a)-1)<1e-12)
