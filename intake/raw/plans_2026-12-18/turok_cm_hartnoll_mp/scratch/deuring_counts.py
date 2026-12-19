# Quick test: Deuring's count by trace. N_p(t) = #{(A,B) in F_p^2 : 4A^3+27B^2 != 0, a(y^2=x^3+Ax+B) = t}.
# Predicted: N_p(t) = (p-1)/2 * H(4p - t^2), H the Hurwitz class number (weights 1/2, 1/3 at the forms of x^2+y^2, x^2+xy+y^2).
from fractions import Fraction
from math import isqrt
def H(D):
    # Hurwitz class number of discriminant -D (D > 0, D = 0 or 3 mod 4)
    if D % 4 not in (0,3): return Fraction(0)
    tot=Fraction(0)
    b=D%2
    while b*b <= D//3:
        ac=(b*b+D)//4
        a=max(b,1)
        while a*a<=ac:
            if ac%a==0:
                c=ac//a
                if a==b or a==c or b==0: w=1
                else: w=2   # (a,b,c) and (a,-b,c)
                # weights
                if a==b==c: tot+=Fraction(1,3)
                elif a==c and b==0: tot+=Fraction(1,2)
                else: tot+=w
            a+=1
        b+=2
    return tot
def leg(r,p):
    r%=p
    if r==0: return 0
    return 1 if pow(r,(p-1)//2,p)==1 else -1
for p in [5,7,11,13,17,19,23,29,31,37,41,43]:
    N={}
    for A in range(p):
        for B in range(p):
            if (4*A**3+27*B*B)%p==0: continue
            t=-sum(leg(x**3+A*x+B,p) for x in range(p))
            N[t]=N.get(t,0)+1
    ok=all(Fraction(N.get(t,0))==Fraction(p-1,2)*H(4*p-t*t) for t in range(-2*isqrt(p),2*isqrt(p)+1) if t*t<4*p)
    print(p, ok, sorted((t,N[t],Fraction(p-1,2)*H(4*p-t*t)) for t in N)[:4])
