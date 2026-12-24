# Independent check: Ricci from Defs.lean's formulas (sympy), the ODE iff, the Taub solution, the bounce, the exponents.
import sympy as sp
t,x,y,z=X=sp.symbols('t x y z',real=True)
def ricci(g):
    gi=sp.simplify(g.inv()); n=4
    G=[[[sum(gi[k,l]*(sp.diff(g[j,l],X[i])+sp.diff(g[i,l],X[j])-sp.diff(g[i,j],X[l])) for l in range(n))/2 for j in range(n)] for i in range(n)] for k in range(n)]
    def R(l,k,i,j): return sp.diff(G[l][j][k],X[i])-sp.diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(n))
    return sp.Matrix(4,4,lambda k,j: sum(R(l,k,l,j) for l in range(n)))
def metric(N,b):
    w=sp.Matrix([0,1,-z,0]); e=[sp.exp(2*c) for c in b]
    return sp.diag(-N**2,0,e[1],e[2])+e[0]*w*w.T
# general lapse: Ricci in terms of the ODE residuals
N=sp.Function('N')(t); b=[sp.Function('b%d'%i)(t) for i in range(3)]
Ric=ricci(metric(N,b)); d=lambda f:sp.diff(f,t)
W=N**2*sp.exp(2*b[0]-2*b[1]-2*b[2]); H=sum(map(d,b))-d(N)/N
r=[d(d(b[i]))+d(b[i])*H-s*W/2 for i,s in enumerate((-1,1,1))]
c=d(b[0])*d(b[1])+d(b[1])*d(b[2])+d(b[2])*d(b[0])-W/4
E=[sp.exp(2*f) for f in b]
exp=sp.zeros(4,4); exp[0,0]=-sum(r)+2*c
w=sp.Matrix([0,1,-z,0]); exp+=E[0]*r[0]/N**2*w*w.T; exp[2,2]+=E[1]*r[1]/N**2; exp[3,3]+=E[2]*r[2]/N**2
print('Ricci = combination of the ODE residuals:', sp.simplify(sp.expand(Ric-exp))==sp.zeros(4,4))
# Taub numerically, high precision, with wrong-constant control
def taubnum(k,s,c0,c1,v0,v1,fac=2):
    h=sp.log(fac*k/sp.cosh(2*k*(t-s)))/2
    return [h,c0+t*v0-h,c1+t*v1-h]
import itertools
Q=sp.Rational
for fac in (2,3):
  for (k,s,c0,c1,v0,v1) in [(Q(3,2),Q(1,3),Q(1,5),Q(-2,7),Q(9,4),1),(1,0,0,0,Q(-1,3),-3)]:
    bb=taubnum(k,s,c0,c1,v0,v1,fac); M=metric(sp.exp(sum(bb)),bb); R=ricci(M)
    mx=max(abs(sp.N(R[i,j].subs({t:tt,z:zz}),30)) for i in range(4) for j in range(4) for tt,zz in ((Q(1,7),Q(2,3)),(Q(-1,2),-1)))
    print('taub factor',fac,'k',k,'max |Ric|',sp.N(mx,5))
def kas(u):
    u=sp.sympify(u)
    D=1+u+u*u; return [-u/D,(1+u)/D,u*(1+u)/D]
print('kasner used here (compare the tree):',kas(sp.Symbol('u')))
for u in (Q(5,2),Q(7,5),2,3,Q(11,10)):
    v0,v1=-1/Q(u),-Q(u); vm=[1,v0-1,v1-1]; vp=[-1,v0+1,v1+1]
    p=[a/sum(vm) for a in vm]; q=[a/sum(vp) for a in vp]; n=[1,-1,-1]
    G=lambda a,b_: sum(i*j for i,j in zip(a,b_))-sum(a)*sum(b_)
    ref=[a-2*G(vm,n)/G(n,n)*m for a,m in zip(vm,n)]
    nxt=u-1 if u>=2 else 1/(Q(u)-1)
    print('u',u,'in=kasner u:',p==kas(Q(u)),' out perm of kasner(bkl u):',sorted(q)==sorted(kas(nxt)),' reflection:',ref==vp,' wrong-map control kasner(u+1):',sorted(q)==sorted(kas(u+1)))
