# X1152: Frobenius traces t_p on the transcendental lattice (good primes only: Delta mod p of degree 24, squarefree).
# Usage: python3 transcendental_traces.py p1 p2 ...   (see rank33_search/NOTES.md, "The curves, and where X1152 sits")
# Frobenius traces on the transcendental lattice of X1152: t_p = sum_T S_T - 17p, S_T = sum_x chi(disc)
import sys
def coeffs():
    from fractions import Fraction
    L=[32416,-828066,466548]; P=[103008,-1076788,-478380]; Q=[81622,-180205,82612]
    D=[-53374213248,239872553168,11566653808,-91335649060,-26666192028]
    E=[-24372268764,76235905664,-104259187849,118525002574,-47423161625]
    return L,P,Q,D,E
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def psc(c,a): return [c*x for x in a]
L,P,Q,D,E=coeffs()
B=padd(padd(pmul(P,E),pmul(Q,D)), pmul(pmul(P,Q), padd(padd(L,psc(-1,P)),psc(-1,Q))))
a1=L; a3=B; a2=padd(D,E); a4=pmul(D,E)
def pad(a,n): return a+[0]*(n+1-len(a))
a1,a2,a3,a4=pad(a1,2),pad(a2,4),pad(a3,6),pad(a4,8)
def ev(c,t,p):
    r=0
    for x in reversed(c): r=(r*t+x)%p
    return r
def tp(p):
    chi=[0]*p
    for y in range(1,p): chi[y*y%p]=1
    chi=[0 if v==0 else (1 if chi[v] else -1) for v in range(p)]
    tot=0
    fibs=[(ev(a1,t,p),ev(a2,t,p),ev(a3,t,p),ev(a4,t,p)) for t in range(p)]
    fibs.append((a1[2]%p,a2[4]%p,a3[6]%p,a4[8]%p))  # T = infinity
    for (A1,A2,A3,A4) in fibs:
        s=0
        for x in range(p):
            d=((A1*x+A3)**2+4*(x*x*x+A2*x*x+A4*x))%p
            s+=chi[d]
        tot+=s
    return tot-17*p
ps=[int(x) for x in sys.argv[1:]]
for p in ps:
    t=tp(p)
    sq=[e for e in (1,-1) if p+e*t>=0 and int((p+e*t)**0.5+0.5)**2==p+e*t]
    print(p,t, 'p+t' ,p+t,'p-t',p-t, 'square for eps', sq)
