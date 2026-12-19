# Quick test: the Lefschetz sum over F_q, q = p^n, is -1 - (alpha^n + beta^n), with alpha + beta = tau(p),
# alpha*beta = p^11: the whole tower of point sums is governed by tau's two Frobenius roots and the photon.
import itertools
def tau_list(N):
    c=[0]*(N+1); c[0]=1
    for n in range(1,N+1):
        for _ in range(24):
            for m in range(N,n-1,-1): c[m]-=c[m-n]
    return [0]+c[:N]
T=tau_list(10)
def h(k,a,q):
    if k==0: return 1
    x,y=1,a
    for _ in range(k-1): x,y=y,a*y-q*x
    return y
def field(p,n,modpoly):
    # elements: tuples of length n over Z/p; modpoly monic coeffs c0..c_{n-1} of x^n + ...
    els=list(itertools.product(range(p),repeat=n))
    def mul(a,b):
        r=[0]*(2*n-1)
        for i,ai in enumerate(a):
            if ai:
                for j,bj in enumerate(b): r[i+j]=(r[i+j]+ai*bj)%p
        for d in range(2*n-2,n-1,-1):
            c=r[d]
            if c:
                r[d]=0
                for i in range(n): r[d-n+i]=(r[d-n+i]-c*modpoly[i])%p
        return tuple(r[:n])
    def add(a,b): return tuple((x+y)%p for x,y in zip(a,b))
    zero=tuple([0]*n)
    sq={}
    for y in els:
        s=mul(y,y); sq[s]=sq.get(s,0)+1
    return els,mul,add,zero,sq
def tower(p,n,modpoly):
    q=p**n
    els,mul,add,zero,sq=field(p,n,modpoly)
    idx={e:i for i,e in enumerate(els)}
    cubes=[mul(mul(x,x),x) for x in els]
    four=tuple([4%p]+[0]*(n-1)); tw7=tuple([27%p]+[0]*(n-1))
    tot=0
    for A in els:
        A3=mul(mul(A,A),A); fA=mul(four,A3)
        Ax=[mul(A,x) for x in els]
        for B in els:
            if add(fA,mul(tw7,mul(B,B)))==zero: continue
            cnt=1+sum(sq.get(add(add(cubes[i],Ax[i]),B),0) for i in range(q))
            tot+=h(10,q+1-cnt,q)
    assert tot%(q-1)==0
    S=tot//(q-1)
    t,P=T[p],p**11
    s=[2,t]
    for _ in range(n-1): s.append(t*s[-1]-P*s[-2])
    return S, -1-s[n]
print('F_25 ', tower(5,2,[2,4]))      # x^2+4x+2 irreducible mod 5
print('F_49 ', tower(7,2,[3,1]))      # x^2+x+3 irreducible mod 7
print('F_125', tower(5,3,[1,1,0]))    # x^3+x+1 irreducible mod 5 (no roots)
