import re
from fractions import Fraction as F
root='/Users/tomblackburn/Developer/unified-field-lean/Definitions/Def_RH_Thesis_Ramanujan167.lean'
s=open(root).read()
body=s[s.index('def brandt167'):]; body=body[body.index('!![')+3:]; body=body[:body.index(']')]
B=[[int(x) for x in r.split(',')] for r in body.split(';')]
m=[3]+[6]*10+[2]+[6]*3
assert len(B)==15 and all(len(r)==15 and sum(r)==3 for r in B)
def det(M):
    M=[[F(x) for x in r] for r in M]; d=F(1); n=len(M)
    for i in range(n):
        p=next((k for k in range(i,n) if M[k][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for k in range(i+1,n):
            f=M[k][i]/M[i][i]
            if f: M[k]=[a-f*b for a,b in zip(M[k],M[i])]
    return d
L=[[3*(i==j)-B[i][j] for j in range(15)] for i in range(15)]
mins=[int(det([[L[i][k] for k in range(15) if k!=j] for i in range(15) if i!=j])) for j in range(15)]
print('rooted tree counts',mins,'= 1089*m:',mins==[1089*x for x in m],'total',sum(mins),'=83*1089',83*1089)
# brute check of tree formula at small size: count maps f with every orbit reaching j
import itertools,random
random.seed(1)
A=[[random.randint(0,3) for _ in range(5)] for _ in range(5)]
N=max(sum(r) for r in A)
for r in range(5): A[r][r]+=N-sum(A[r])
tot=0;j=2;o=[i for i in range(5) if i!=j]
for f in itertools.product(range(5),repeat=4):
    g=dict(zip(o,f)); ok=True
    for i in o:
        x=i;c=0
        while x!=j and c<6: x=g[x];c+=1
        if x!=j: ok=False;break
    if ok:
        p=1
        for i in o:p*=A[i][g[i]]
        tot+=p
Q=[[N*(a==b)-A[a][b] for b in o] for a in o]
print('tree formula',tot==det(Q))
# genus 14 primes
def nu(p,c): return sum((x*x+ (c==3)*x+1)%p==0 for x in range(p))
P=[p for p in range(5,400) if all(p%q for q in range(2,int(p**.5)+1))]
print('genus 14:',[p for p in P if F(p+1,12)-F(nu(p,2),4)-F(nu(p,3),3)==14])
try:
    import sympy as sp
    a,b,c,t,r,M,x,aa=sp.symbols('a b c t r M x aa')
    T=(a+b+c)*(a*b+b*c+c*a)/(a*b*c)
    X=-4*(a*b+b*c+c*a)/c**2; Y=4*(a-b)*(a*b+b*c+c*a)*(a+c)*(b+c)/(a*b*c**3)
    print('sunrise map identity:',sp.simplify(Y**2-(X**3+(T**2-6*T-3)*X**2+16*T*X))==0)
    a2=t**2-6*t-3;a4=16*t
    print('disc:',sp.factor(16*a4**2*(a2**2-4*a4)))
    # order 6 point
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x1,y1=P;x2,y2=Q
        if sp.simplify(x1-x2)==0:
            if sp.simplify(y1+y2)==0:return None
            l=sp.cancel((3*x1**2+2*a2*x1+a4)/(2*y1))
        else:l=sp.cancel((y2-y1)/(x2-x1))
        x3=sp.cancel(l**2-a2-x1-x2);return(x3,sp.cancel(-y1-l*(x3-x1)))
    Pt=(4*t,4*t*(t-1)); print('on curve',sp.expand(Pt[1]**2-(Pt[0]**3+a2*Pt[0]**2+a4*Pt[0]))==0)
    Q=Pt;o=1
    while Q is not None and o<13: Q=add(Q,Pt);o+=1
    print('order',o)
    print('t=1:',sp.factor((a+b+c)*(a*b+b*c+c*a)-a*b*c))
    print('ISCO a=M:',sp.factor((r**2-6*M*r-3*M**2)**2-64*M**3*r))
except ImportError: print('no sympy')
