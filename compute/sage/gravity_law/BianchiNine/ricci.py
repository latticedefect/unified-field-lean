# Ricci tensor of -N^2 dt^2 + sum e^(2 b_i) (sigma^i)^2 from the definitions of Defs.lean, coordinates (t, theta, phi, psi),
# at a point, for explicit functions N, b_i, to 30 digits; compared with the frame components of Vacuum.lean (ricFrame).
from sympy import *
t,th,ph,ps=symbols('t theta phi psi'); X=[t,th,ph,ps]
N=2+t+t**2/3; b=[t/2+t**2/5, t/7-t**2/3+Rational(1,3), -t/3+t**3/4]
pt={t:Rational(3,10),th:Rational(11,10),ph:Rational(1,5),ps:Rational(7,10)}
E=Matrix([[1,0,0,0],[0,cos(ps),sin(ps)*sin(th),0],[0,-sin(ps),cos(ps)*sin(th),0],[0,0,cos(th),1]])
Ei=Matrix([[1,0,0,0],[0,cos(ps),-sin(ps),0],[0,sin(ps)/sin(th),cos(ps)/sin(th),0],[0,-sin(ps)*cos(th)/sin(th),-cos(ps)*cos(th)/sin(th),1]])
D=diag(-N**2,*[exp(2*x) for x in b]); Di=diag(-1/N**2,*[exp(-2*x) for x in b])
g=E.T*D*E; gi=Ei*Di*Ei.T
ev=lambda f:f.subs(pt).evalf(40)
G=[[[sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(4))/2 for j in range(4)] for i in range(4)] for k in range(4)]
Gn=[[[ev(G[k][i][j]) for j in range(4)] for i in range(4)] for k in range(4)]
dG=[[[[ev(diff(G[k][i][j],X[m])) for m in range(4)] for j in range(4)] for i in range(4)] for k in range(4)]
Ric=Matrix(4,4,lambda k,j:sum(dG[l][j][k][l]-dG[l][l][k][j]+sum(Gn[m][j][k]*Gn[l][l][m]-Gn[m][l][k]*Gn[l][j][m] for m in range(4)) for l in range(4)))
F=Ei.subs(pt).evalf(40).T*Ric*Ei.subs(pt).evalf(40)
e=[exp(2*x) for x in b]; d=[diff(x,t) for x in b]; S=sum(d); P=e[0]*e[1]*e[2]
r=[sum(diff(N,t)/N*x-x**2-diff(x,t) for x in d)]
for i in range(3):
    j,k=(i+1)%3,(i+2)%3
    r.append(e[i]/N**2*(diff(d[i],t)+d[i]*(S-diff(N,t)/N)-N**2/P*((e[j]-e[k])**2-e[i]**2)/2))
print('frame Ricci minus ricFrame, largest entry:', max(abs(F[i,j]-(ev(r[i]) if i==j else 0)) for i in range(4) for j in range(4)).evalf(3))
print('ricFrame:', [ev(x).evalf(8) for x in r])
