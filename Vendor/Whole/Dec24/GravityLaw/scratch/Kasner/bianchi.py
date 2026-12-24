# Ricci tensor of diag(-N^2, exp(2 b_i)) from RH.GravityLaw's definitions, and the Einstein-Hilbert density.
from sympy import *
t,x,y,z=symbols('t x y z',positive=True); X=[t,x,y,z]
def ricci(g):
    n=4; gi=g.inv()
    G=[[[Rational(1,2)*sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(n)) for j in range(n)] for i in range(n)] for k in range(n)]
    def R(l,k,i,j): return diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(n))
    return Matrix(n,n,lambda k,j: simplify(sum(R(l,k,l,j) for l in range(n))))
N=Function('N',positive=True)(t); b=[Function('b%d'%i,real=True)(t) for i in range(3)]
g=diag(-N**2,*[exp(2*f) for f in b]); R=ricci(g)
d=[diff(f,t) for f in b]; S=sum(d); n=diff(N,t)/N
print('R00',simplify(R[0,0]-sum(n*v-v**2-diff(v,t) for v in d)))
for j in range(3): print('Rjj',simplify(R[j+1,j+1]-exp(2*b[j])/N**2*(diff(d[j],t)+d[j]*(S-n))))
print('off diagonal',[R[i,j] for i in range(4) for j in range(4) if i!=j])
sc=simplify(sum(g.inv()[i,i]*R[i,i] for i in range(4)))
V=exp(sum(b)); dw=sum(v**2 for v in d)-S**2
print('EH - d/dt(2 V S/N) - V/N dewitt =',simplify(N*V*sc-diff(2*V*S/N,t)-V/N*dw))
p=symbols('p0:3',real=True); g=diag(-1,*[t**(2*q) for q in p]); R=ricci(g)
print('Kasner R00',factor(simplify(R[0,0]))); print('Kasner Rjj',[factor(simplify(R[j+1,j+1]*t**(2-2*p[j]))) for j in range(3)])
