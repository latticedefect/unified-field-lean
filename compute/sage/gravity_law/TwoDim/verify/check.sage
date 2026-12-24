# independent symbolic/numeric check of the TwoDim conventions, from the formulas of Defs.lean
var('x y t u a b c r k0'); X=[x,y]
def chris(g):
    h=g.inverse()
    return [[[sum(h[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(2))/2 for j in range(2)] for i in range(2)] for k in range(2)]
def riem(G,l,k,i,j):
    return diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(2))
def ric(g):
    G=chris(g); return matrix(2,2,lambda k,j: sum(riem(G,l,k,l,j) for l in range(2)))
def K(g):
    G=chris(g); return sum(g[0,l]*riem(G,l,1,0,1) for l in range(2))/g.det()
g=matrix(SR,[[2+x^2+y,x*y/3],[x*y/3,3+sin(x)+y^2]]); P={x:0.3,y:0.7}
R=ric(g); k=K(g)
print("1 generic Ric-Kg", [n((R[i,j]-k*g[i,j]).subs(P)) for i in range(2) for j in range(2)], "K", n(k.subs(P)), "R-2K", n((sum(g.inverse()[i,j]*R[i,j] for i in range(2) for j in range(2))-2*k).subs(P)))
gl=matrix(SR,[[-2-x^2,x*y/3],[x*y/3,3+y^2]]); print("1 Lorentz", [n((ric(gl)[i,j]-K(gl)*gl[i,j]).subs(P)) for i in range(2) for j in range(2)])
h=matrix(SR,[[1/(k0*y^2),0],[0,1/(k0*y^2)]])
print("2", (ric(h)+k0*h).simplify_full())
w=matrix(SR,[[1,0],[0,exp(2*x)]]); print("3 Einstein", (ric(w)+w).simplify_full())
phi=[y,exp(-x)]; J=matrix(2,2,lambda i,j: diff(phi[i],X[j])); print("3 pullback",(J.transpose()*h.subs({k0:1}).subs({y:exp(-x)})*J-w).simplify_full())
G=chris(h)
def geo(ga):
    s={x:ga[0],y:ga[1]}
    return [n((diff(ga[k],t,2)+sum(G[k][i][j].subs(s)*diff(ga[i],t)*diff(ga[j],t) for i in range(2) for j in range(2))).subs({t:0.4,a:1.3,b:-.2,c:.6,r:1.7,k0:2.5})) for k in range(2)]
print("4 vertical",geo([c+0*t,exp(a*t+b)])," circle",geo([c+r*tanh(a*t+b),r/cosh(a*t+b)]))
print("4 control (non-geodesic x=t,y=1)",geo([t,1+0*t]))
F=sin(x)*y^3+x^2*y; h1=h.subs({k0:1}); G1=chris(h1); hi=h1.inverse()
box=sum(hi[i,j]*(diff(F,X[i],X[j])-sum(G1[k][i][j]*diff(F,X[k]) for k in range(2))) for i in range(2) for j in range(2))
print("5", (box-y^2*(diff(F,x,2)+diff(F,y,2))).simplify_full())
print("6 area", numerical_integral(lambda s:1/sqrt(1-s^2),0,.5)[0], n(pi/6))
for th in [.4,.1,.01]:
    ph=asin(sqrt(3.)/(2*cos(th)));rad=sin(ph)/sin(ph-n(pi/3));cen=-rad*cos(th)
    A=numerical_integral(lambda s:1/sqrt(1-s^2)-1/sqrt(rad^2-(s-cen)^2),0,cos(ph))[0]; print("6 tri",th,A,n(pi/6-th))
