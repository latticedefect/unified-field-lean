# Independent numeric check of Kasner's closed formulas: Defs.lean's index conventions, concrete data, mpmath values at points.
from sympy import *
X=symbols('t x y z',real=True); t=X[0]
def geom(g):
    n=g.shape[0]; gi=g.inv(); r=range(n)
    G=[[[sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in r)/2 for j in r] for i in r] for k in r]
    R=lambda l,k,i,j: diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in r)
    Ric=Matrix(n,n,lambda k,j: sum(R(l,k,l,j) for l in r))
    return Ric, sum(gi[k,j]*Ric[k,j] for k in r for j in r)
bad=0
def chk(name,a,b,pt):
    global bad
    a=complex(N_(a,pt)); b=complex(N_(b,pt)); ok=abs(a-b)<1e-9*(1+abs(a)); bad+=not ok
    print(name,'pt',pt,'%.10g %.10g'%(a.real,b.real),'ok' if ok else 'BAD')
N_=lambda e,pt: sympify(e).subs(t,pt).evalf(30)
data=[(2+sin(t),[sin(t),t**2/3,cos(2*t)/2]),(-exp(t)-t**2,[t**3/5,exp(-t),log(1+t**2)])]
for Nl,b in data:
    g=diag(-Nl**2,*[exp(2*f) for f in b]); Ric,sc=geom(g); d=[diff(f,t) for f in b]; S=sum(d); n=diff(Nl,t)/Nl; V=exp(sum(b))
    dw=sum(v**2 for v in d)-S**2; aN=Nl if N_(Nl,1)>0 else -Nl
    for pt in (Rational(3,10),Rational(13,10)):
        chk('R00',Ric[0,0],sum(n*v-v**2-diff(v,t) for v in d),pt)
        for j in range(3): chk('Rjj',Ric[j+1,j+1],exp(2*b[j])/Nl**2*(diff(d[j],t)+d[j]*(S-n)),pt)
        chk('EH',sqrt(abs(N_(g.det(),pt)))*sc,diff(2*V*S/aN,t)+V/aN*dw,pt)
        chk('offdiag',sum(Ric[i,j]**2 for i in range(4) for j in range(4) if i!=j),0,pt)
def kas(u): D=1+u+u**2; return [-u/D,(1+u)/D,u*(1+u)/D]
def K(p): return geom(diag(-1,*[t**(2*q) for q in p]))[0]
p=[Rational(1,3),Rational(-2,5),Rational(7,4)]; R=K(p)
for pt in (Rational(1,2),2):
    chk('K00',R[0,0],(sum(p)-sum(q**2 for q in p))/t**2,pt)
    for j in range(3): chk('Kjj',R[j+1,j+1],p[j]*(sum(p)-1)*t**(2*p[j]-2),pt)
for u in (Rational(-3,2),0,Rational(1,3),1,Rational(7,2)):
    R=K(kas(u)); chk('vac u=%s'%u,sum(e**2 for e in R),0,Rational(17,10))
R=K([0,0,1]); chk('vac (0,0,1)',sum(e**2 for e in R),0,2)
# gauge free motion: null v vacuum, non-null v not
for v in ([2,2,-1],[1,1,1]):
    b=[Rational(1,5)+t*v[0],t*v[1],1+t*v[2]]; R,_=geom(diag(-exp(2*sum(b)),*[exp(2*f) for f in b]))
    print('gauge v',v,'dewitt',sum(a*a for a in v)-sum(v)**2,'|Ric|^2',N_(sum(e**2 for e in R),Rational(1,2)))
s,x,y=2.0,0.3,1.7; B=[s*x/y,s*(1-x)/y,s*(x*(x-1)+y*y)/y]
print('dewitt beta',sum(a*a for a in B)-sum(B)**2,-2*s*s)
G=Matrix(3,3,lambda i,j:(1 if i==j else 0)-1); a=Matrix([1,-2,5]); c=Matrix([3,4,Rational(1,2)])
print('pairD',(a.T*G.inv()*c)[0],a.dot(c)-sum(a)*sum(c)/2,'det',G.det()); print('bad',bad)
