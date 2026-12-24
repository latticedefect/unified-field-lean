import random
from fractions import Fraction as Fr
def mul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return (a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0)
def st(a): return (a[0],-a[1],-a[2],-a[3])
def sc(r,a): return tuple(r*x for x in a)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
R=lambda: tuple(Fr(random.randint(-9,9),random.choice([1,2])) for _ in range(4))
ok=True
for _ in range(200):
    A,C,g=R(),R(),R()
    lhs=sub(sc(2*mul(C,st(g))[0],A), sc(2*mul(A,st(g))[0],C))
    rhs=sub(mul(mul(A,st(C)),g), mul(g,mul(st(A),C)))
    ok &= lhs==rhs
print("sandwich identity", ok)
om=(1,1,0,0)
for _ in range(5):
    m,n,r,s=[random.randint(-5,5) for _ in range(4)]
    q=(m+Fr(s,2),n+Fr(s,2),r+Fr(s,2),Fr(s,2))
    print((m,n,r,s), mul(om,q), (m-n, m+n+s, r, r+s))
