from fractions import Fraction as F
from math import isqrt,gcd
def hw(D): # Hurwitz class number: forms of disc -D weighted
    if D%4 not in(0,3): return F(0)
    t=F(0); b=D%2
    while 3*b*b<=D:
        ac=(b*b+D)//4; a=max(b,1)
        while a*a<=ac:
            if ac%a==0:
                c=ac//a; w=F(1)
                if a==b==c: w=F(1,3)
                elif b==0 and a==c: w=F(1,2)
                t+= w if (b==0 or a==b or a==c) else 2*w
            a+=1
        b+=2
    return t
H={D:hw(D) for D in range(1,257)}
def kron(D,p): # (-D/p), p odd
    r=pow(-D%p,(p-1)//2,p); return -1 if r==p-1 else r
def Hp(D,p):
    if D==0: return F(p-1,24)
    while D%(p*p)==0 and (D//(p*p))%4 in(0,3): D//=p*p
    k=kron(D,p)
    return F(0) if k==1 else (H[D] if k==-1 else H[D]/2)
def tr(m,p):
    s=isqrt(4*m); return sum(Hp(4*m-t*t,p) for t in range(-s,s+1))
P=[p for p in range(5,1740) if all(p%q for q in range(2,isqrt(p)+1))]
print([int(tr(2**k,167)) for k in range(7)], 'h=',tr(1,167))
print('Tr T64=144 at', [p for p in P if tr(64,p)==144])
print('least trace at p>1400:',min((tr(64,p),p) for p in P if p>1400))
print([int(tr(2**k,431)) for k in range(7)])
