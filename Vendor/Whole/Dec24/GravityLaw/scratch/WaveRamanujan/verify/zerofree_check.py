# Quick test of euler_factor_ne_zero (ZeroFree.lean:46): with |Re lam_p| <= p+1 and b = lam/sqrt p,
# min over |u|-line Re u = sigma > 1 of |1 - b p^{-u} + p^{-2u}| stays > 0 (worst b = +-(p+1)/sqrt p).
import cmath, math
for p in [2,3,5,7,11]:
  for sig in [1.0001,1.1,1.5]:
    m=min(abs(1-b*p**(-complex(sig,t))+p**(-2*complex(sig,t))) for b in [(p+1)/math.sqrt(p),-(p+1)/math.sqrt(p),0.3]
          for t in [k*0.01 for k in range(-2000,2001)])
    print(p,sig,round(m,6),">0" if m>0 else "ZERO")
