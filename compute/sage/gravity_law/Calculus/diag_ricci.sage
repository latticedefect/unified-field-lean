# Checks, from the definitions in Defs.lean, the closed Ricci formulas of g = diag(e_i exp(2 f_i)) in dimension 3
# (f_i free functions of all coordinates) and of the case f_i = f_i(x0) in dimension 4.
from sage.all import *
def ricci(g, X):
    n=len(X); gi=g.inverse()
    G={(k,i,j): sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(n))/2
       for k in range(n) for i in range(n) for j in range(n)}
    R=lambda l,k,i,j: diff(G[l,j,k],X[i])-diff(G[l,i,k],X[j])+sum(G[m,j,k]*G[l,i,m]-G[m,i,k]*G[l,j,m] for m in range(n))
    return {(k,j): sum(R(l,k,l,j) for l in range(n)) for k in range(n) for j in range(n)}
def closed(e,f,X,k,j):
    n=len(X); D=lambda a,i: diff(f[i],X[a]); H=lambda a,b,i: diff(f[i],X[b],X[a]); T=lambda a: sum(D(a,l) for l in range(n))
    E=lambda l,i: e[l]*e[i]*exp(2*f[i]-2*f[l])
    r=H(k,j,k)+H(j,k,j)-sum(H(j,k,l) for l in range(n))+D(j,k)*T(k)+D(k,j)*T(j)-2*D(j,k)*D(k,j)-sum(D(k,l)*D(j,l) for l in range(n))
    if k==j: r-=sum(E(l,j)*(H(l,l,j)+D(l,j)*(T(l)-2*D(l,l))) for l in range(n))
    return r
def run(n,e,arg):
    X=list(var(','.join('x%d'%i for i in range(n))))
    f=[function('f%d'%i)(*(X if arg=='all' else X[:1])) for i in range(n)]
    g=diagonal_matrix(SR,[e[i]*exp(2*f[i]) for i in range(n)])
    R=ricci(g,X)
    print(n,e,arg, all((R[k,j]-closed(e,f,X,k,j)).expand().simplify_full()==0 for k in range(n) for j in range(n)))
run(2,[-1,1],'all'); run(3,[-1,1,1],'all'); run(3,[1,1,1],'all'); run(4,[-1,1,1,1],'x0')
