# Quick test: sum over the nonsingular y^2 = x^3+Ax+B mod p of h_k(a_E, p), divided by p-1.
# Birch: -1 - tr(T_p | S_{k+2}) for even k >= 2, 0 for odd k. No cusp forms of weight 4..10, 14: exactly -1.
# Rankin square: sum h_10^2 / (p-1) = p^11 + sum_{j=1}^{10} p^(10-j) (-1 - c_{2j+2}(p)).
def leg(r,p):
    r%=p
    return 0 if r==0 else (1 if pow(r,(p-1)//2,p)==1 else -1)
def h(k,a,q):
    if k==0: return 1
    x,y=1,a
    for _ in range(k-1): x,y=y,a*y-q*x
    return y
def coeffs(N):
    # tau and the unique normalised cusp forms of weight 16,18,20,22: Delta*E4, Delta*E6, Delta*E4^2, Delta*E4*E6
    def sigma(k,n): return sum(d**k for d in range(1,n+1) if n%d==0)
    E4=[1]+[240*sigma(3,n) for n in range(1,N+1)]
    E6=[1]+[-504*sigma(5,n) for n in range(1,N+1)]
    def mul(a,b): return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]
    c=[0]*(N+1); c[0]=1
    for n in range(1,N+1):
        for _ in range(24):
            for m in range(N,n-1,-1): c[m]-=c[m-n]
    D=[0]+c[:N]
    return {12:D,16:mul(D,E4),18:mul(D,E6),20:mul(mul(D,E4),E4),22:mul(mul(D,E4),E6)}
C=coeffs(40)
for p in [5,7,11,13,17,19,23]:
    tr=[]
    for A in range(p):
        for B in range(p):
            if (4*A**3+27*B*B)%p==0: continue
            tr.append(-sum(leg(x**3+A*x+B,p) for x in range(p)))
    bal={k: sum(h(k,a,p) for a in tr)//(p-1) for k in range(1,13)}
    sq=sum(h(10,a,p)**2 for a in tr)//(p-1)
    pred=p**11+sum(p**(10-j)*(-1-(C[2*j+2][p] if (2*j+2) in C else 0)) for j in range(1,11))
    print(p, {k:bal[k] for k in [1,2,3,4,5,6,7,8,9,10,11,12]}, 'tau', C[12][p], 'rankin', sq==pred, sq, p**11)
