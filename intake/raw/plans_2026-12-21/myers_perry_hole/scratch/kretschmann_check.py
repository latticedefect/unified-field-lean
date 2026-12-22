# quick test: K = R_abcd R^abcd of the equal-spin metric, from the metric by finite differences (exact Riemann formula),
# against K = psi * (r (r psi)'')'' with psi(r) = mu/((r^2+a^2)^m (r^2+a^2c^2)) at fixed c.  d = 2m+4.
import sys, math, itertools
from fractions import Fraction
m=int(sys.argv[1]); a,mu=0.7,1.3; n=2*(m+1); d=n+2; R=range(d); eta=[-1.0]+[1.0]*(d-1)
def rc(x):
    s=sum(v*v for v in x[2:]); z=x[1]; B=s+z*z-a*a; S=math.sqrt(B*B+4*a*a*z*z); r=math.sqrt((B+S)/2); return r,z/r,S
def hk(x):
    r,c,S=rc(x); P=r*r+a*a; k=[1.0,c]
    for i in range(m+1):
        u,v=x[2+2*i],x[3+2*i]; k+=[(r*u-a*v)/P,(r*v+a*u)/P]
    return mu*r/(P**m*S),k
def h(x):
    H,k=hk(x); return [[H*k[i]*k[j] for j in R] for i in R]
e=2e-3
def sh(x,*p):
    y=list(x)
    for i,t in p: y[i]+=t
    return h(y)
W1=[(-2,1/12),(-1,-8/12),(1,8/12),(2,-1/12)]
def K_num(x):
    d1=[[[sum(w*T[q][i][j] for q,(_,w) in enumerate(W1))/e for j in R] for i in R] for T in ([sh(x,(c,s*e)) for s,_ in W1] for c in R)]
    h0=h(x); d2={}
    for p in R:
        for q in range(p,d):
            if p==0: M=[[0.0]*d for _ in R]
            else:
                Ts=[(w1*w2,sh(x,(p,s*e),(q,t*e))) for s,w1 in W1 for t,w2 in W1]
                M=[[sum(w*T[i][j] for w,T in Ts)/(e*e) for j in R] for i in R]
            d2[p,q]=d2[q,p]=M
    H,k=hk(x); gi=[[(eta[i] if i==j else 0)-H*eta[i]*k[i]*eta[j]*k[j] for j in R] for i in R]
    G=[[[0.5*(d1[b][l][c]+d1[c][l][b]-d1[l][b][c]) for c in R] for b in R] for l in R]
    Gu=[[[sum(gi[l][s]*G[s][b][c] for s in R) for c in R] for b in R] for l in R]
    Rm={}
    for p,q,u,v in itertools.product(R,R,R,R):
        if p<q and u<v:
            t=0.5*(d2[q,u][p][v]+d2[p,v][q][u]-d2[p,u][q][v]-d2[q,v][p][u])+sum(Gu[l][q][u]*G[l][p][v]-Gu[l][q][v]*G[l][p][u] for l in R)
            Rm[p,q,u,v]=t; Rm[q,p,u,v]=-t; Rm[p,q,v,u]=-t; Rm[q,p,v,u]=t
    T=[[[[Rm.get((p,q,u,v),0.0) for v in R] for u in R] for q in R] for p in R]; low=T
    for _ in range(4):   # raise one index at a time, cycling the slots
        T=[[[[sum(gi[v][s]*T[s][p][q][u] for s in R) for v in R] for u in R] for q in R] for p in R]
    return sum(low[p][q][u][v]*T[p][q][u][v] for p in R for q in R for u in R for v in R)
def poly(r,c,k=14):           # Taylor coefficients in the shift t of psi(r+t)
    def mul(A,B): return [sum(A[i]*B[j-i] for i in range(j+1)) for j in range(k)]
    def inv(A):
        o=[1/A[0]]
        for j in range(1,k): o.append(-sum(A[i]*o[j-i] for i in range(1,j+1))/A[0])
        return o
    sq=[r*r,2*r,1.0]+[0.0]*(k-3); P=[sq[0]+a*a]+sq[1:]; S=[sq[0]+a*a*c*c]+sq[1:]; den=S
    for _ in range(m): den=mul(den,P)
    psi=[mu*v for v in inv(den)]; rr=[r,1.0]+[0.0]*(k-2); D2=lambda A:[(j+2)*(j+1)*A[j+2] if j+2<k else 0.0 for j in range(k)]
    return psi[0]*D2(mul(rr,D2(mul(rr,psi))))[0]
for x in ([0.0,0.0]+[0.61,0.47,0.33,-0.28,0.52,0.19][:n], [0.1,0.45]+[0.51,-0.37,0.43,0.22,-0.31,0.4][:n]):
    r,c,S=rc(x); A,B=K_num(x),poly(r,c); print(f"d={d} r={r:.3f} c={c:.3f}  from metric {A:.6f}  formula {B:.6f}  rel {abs(A-B)/abs(B):.1e}")
