from fractions import Fraction as F
from math import isqrt, gcd
def tdiv(a,b):  # Lean Int.div (T-rounding? Int `/` is ediv in Lean 4 core: floor toward -inf for b>0)
    q=a//b  # python floor; Lean Int.ediv for b>0: floor
    return q
def isRed(N,a,b):
    num=b*b+N
    if num % (4*a) != 0: return False
    c=tdiv(num,4*a)
    return a<=c and ((a!=c) or b>=0)
def content(N,a,b):
    c=tdiv(b*b+N,4*a); return gcd(a,gcd(abs(b),abs(c)))
def invU(N,a,b):
    c=tdiv(b*b+N,4*a)
    if b==0 and a==c: return F(1,2)
    if b==a and a==c: return F(1,3)
    return F(1)
def forms(N):
    out=[]
    for a in range(1,isqrt(N)+1):
        for j in range(2*a):
            b=j-a+1
            if isRed(N,a,b): out.append((a,b))
    return out
def traceRange(n): return [s for s in [i-2*n for i in range(4*n+1)] if s*s<=4*n]
L=[]  # (weight, e) over s
for s in traceRange(64):
    N=256-s*s
    if N==0: continue
    for (a,b) in forms(N):
        g=content(N,a,b); L.append((invU(N,a,b), N//(g*g), N, a, b))
def eulerSym(p,d):
    if d%p==0: return 0
    return 1 if pow(d%p,(p-1)//2,p)==1 else -1
def eichlerSym(p,e): return 1 if e%(p*p)==0 else eulerSym(p,-e)
def E(p): return F(p-1,12)+sum(w*F(1-eichlerSym(p,e),2) for (w,e,*_) in L)
print('entries',len(L),'distinct e',len(set(x[1] for x in L)),'weights',sorted(set(x[0] for x in L)))
hits=[p for p in range(5,1730) if E(p)==144]
print('p<1730 with E=144:',hits)
isprime=lambda n: n>1 and all(n%q for q in range(2,isqrt(n)+1))
print('composite hits',[p for p in hits if not isprime(p)])
# compare against direct definition for a few primes
import itertools
print(E(167),E(431),E(163),E(173),E(181))
# compressed: group by e with integer coefficient 12*w/2 ... 12*E = (p-1) + sum c_e (1 - chi_e)
from collections import Counter
C=Counter()
for (w,e,*_) in L: C[e]+=6*w
print({e:c for e,c in sorted(C.items())}); print(all(c.denominator==1 for c in C.values()))
import json; json.dump({'L':[(str(w),e,N,a,b) for (w,e,N,a,b) in L],'C':{e:int(c) for e,c in C.items()}},open('l64.json','w'))
