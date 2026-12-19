# Quick test: is tau(p) the Lefschetz (point-count) trace of Sym^10 over the j-line mod p?
# S(p) = sum over elliptic curves E/F_p (iso classes, weight 1/|Aut E|) of h_10(a_E, p), h_k = Sym^k trace.
# Predicted (Birch, Ihara; Eichler-Selberg + Deuring): S(p) = -1 - tau(p).
from fractions import Fraction
def tau_list(N):
    # q prod (1-q^n)^24
    c=[0]*(N+1); c[0]=1
    for n in range(1,N+1):
        for _ in range(24):
            for m in range(N,n-1,-1): c[m]-=c[m-n]
    return [0]+c[:N]  # tau(n) = coeff of q^n
T=tau_list(40)
def h(k,a,p):
    x,y=1,a
    if k==0: return 1
    for _ in range(k-1): x,y=y,a*y-p*x
    return y
def S(p,k=10):
    tot=Fraction(0)
    for A in range(p):
        for B in range(p):
            if (4*A**3+27*B**2)%p==0: continue
            n=sum(1 for x in range(p) for y in range(p) if (y*y-(x**3+A*x+B))%p==0)+1
            tot+=Fraction(h(k,p+1-n,p),p-1)
    return tot
for p in [5,7,11,13,17,19,23,29,31,37]:
    s=S(p); print(p, s, -1-T[p], s==-1-T[p])
