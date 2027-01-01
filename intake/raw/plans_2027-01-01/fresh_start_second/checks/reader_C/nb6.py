# Tr T_64 on Brandt module at prime p: sum_{s^2<=256} H_p(256-s^2); H_p via embedding numbers
from fractions import Fraction as F
import math
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def h(D): # class number of primitive forms disc -D, D>0
    c=0;b=D%2
    while 3*b*b<=D:
        q=(b*b+D)//4;a=max(b,1)
        while a*a<=q:
            if q%a==0 and math.gcd(math.gcd(a,b),q//a)==1:
                c+=1 if (b==0 or a==b or a*a==q) else 2
            a+=1
        b+=2
    return c
def kron(a,p): # (a/p), p odd prime or 2
    if p==2: return 0 if a%2==0 else (1 if a%8 in(1,7) else -1)
    a%=p
    return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
def orders(D): # all f with D/f^2 a disc
    return [(D//(f*f),f) for f in range(1,int(D**.5)+1) if D%(f*f)==0 and (D//(f*f))%4 in(0,3)]
def w(D): return 3 if D==3 else 2 if D==4 else 1
def Hp(D,p): # Eichler: sum over orders of (1-(O/p)) h/(2w)... total weight 1/2*(1-(O/p))*h(O)/w(O), O with conductor prime to p
    t=F(0)
    for d,f in orders(D):
        # Eichler symbol {O/p}: 1 if p | conductor of O else kronecker of field disc ; conductor prime to p -> kron(-d,p)
        # check p^2 | d and d/p^2 disc => conductor divisible by p => symbol 1 -> 0
        if d%(p*p)==0 and (d//(p*p))%4 in(0,3): continue
        t+=F(1-kron(-d,p),1)*h(d)/(2*w(d))
    return t
def tr(m,p):
    t=F(0);s=0
    while s*s<=4*m:
        D=4*m-s*s; v=F(p-1,24) if D==0 else Hp(D,p)
        t+=v*(1 if s==0 else 2); s+=1
    return t
for p,ex in ((167,(15,4,20,18,38,60,144)),(197,None),(163,None),(173,None),(181,None),(263,None)):
    r=[tr(2**k,p) for k in range(7)]; print(p,[str(x) for x in r],ex)
mx=sum(Hp_bound for Hp_bound in [0])
val={}
B=40000
ps=[p for p in primes(6000) if p>2]
hit=[p for p in ps if tr(64,p)==144]; print("p<6000 with Tr T64=144:",hit)
print("max p with Tr<=144:",max(p for p in ps if tr(64,p)<=144), "main term (p-1)/12 <=144 => p<=1729")
