# Ricci tensor of -N^2 dt^2 + sum e^(2 b_i) (sigma^i)^2 from the definitions of Defs.lean, coordinates (t, theta, phi, psi).
from sympy import *
t,th,ph,ps=symbols('t theta phi psi'); X=[t,th,ph,ps]
N=Function('N')(t); b=[Function('b%d'%i)(t) for i in range(3)]
E=Matrix([[1,0,0,0],[0,cos(ps),sin(ps)*sin(th),0],[0,-sin(ps),cos(ps)*sin(th),0],[0,0,cos(th),1]])
D=diag(-N**2,*[exp(2*x) for x in b])
g=simplify(E.T*D*E); Ei=simplify(E.inv()); gi=simplify(Ei*D.inv()*Ei.T)
G=[[[sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(4))/2 for j in range(4)] for i in range(4)] for k in range(4)]
# connection matrices in the frame: W_c = sum_i Ei[i,c] (E Gamma_i Ei - dE_i Ei)
Gam=[Matrix(4,4,lambda k,j:G[k][i][j]) for i in range(4)]
om=[simplify((E*Gam[i]-diff(E,X[i]))*Ei) for i in range(4)]
W=[simplify(sum((om[i]*Ei[i,c] for i in range(4)),zeros(4))) for c in range(4)]
for c in range(4): print('W',c,W[c])
def riem(l,k,i,j): return diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(4))
Ric=Matrix(4,4,lambda k,j:sum(riem(l,k,l,j) for l in range(4)))
F=simplify(Ei.T*Ric*Ei)
e=[exp(2*x) for x in b]; d=[diff(x,t) for x in b]; S=sum(d)
V=(e[0]**2+e[1]**2+e[2]**2)/2-e[0]*e[1]-e[1]*e[2]-e[2]*e[0]; P=e[0]*e[1]*e[2]
print('off', [simplify(F[i,j]) for i in range(4) for j in range(4) if i!=j])
print('R00', simplify(F[0,0]-sum(diff(N,t)/N*x-x**2-diff(x,t) for x in d)))
for i in range(3):
    j,k=(i+1)%3,(i+2)%3
    print('R',i, simplify(F[i+1,i+1]-e[i]/N**2*(diff(d[i],t)+d[i]*(S-diff(N,t)/N)-N**2/P*((e[j]-e[k])**2-e[i]**2)/2)))
