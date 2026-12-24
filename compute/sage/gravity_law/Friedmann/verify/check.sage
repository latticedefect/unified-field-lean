# Independent symbolic check, conventions of Defs.lean (christoffel, riemann, ricci = sum_l R^l_{k l j}).
def curv(g,X):
    n=len(X); gi=g.inverse()
    G=[[[sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(n))/2 for j in range(n)] for i in range(n)] for k in range(n)]
    def R(l,k,i,j): return diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(n))
    Ric=matrix(SR,n,n,lambda k,j:sum(R(l,k,l,j) for l in range(n)))
    return gi,R,Ric
z=lambda e:bool(SR(e).simplify_full()==0)
var('t x y s K L r H k rho'); X=[t,x,y,s]; a=function('a')(t)
w=1+K/4*(x^2+y^2+s^2); d=lambda i,j:1 if i==j else 0
g=diagonal_matrix(SR,[-a^2]+[a^2/w^2]*3)
gi,R,Ric=curv(g,X); a1=diff(a,t); a2=diff(a,t,2)
Rf=lambda i,j:0 if i!=j else (-3*(a*a2-a1^2)/a^2 if i==0 else (a*a2+a1^2+2*K*a^2)/(a^2*w^2))
print("ricci_flrw",all(z(Ric[i,j]-Rf(i,j)) for i in range(4) for j in range(4)))
S=sum(gi[i,i]*Ric[i,i] for i in range(4)); print("scalar",z(S-6*(a2+K*a)/a^3))
E=lambda i,j:Ric[i,j]-S*g[i,j]/2
Ef=lambda i,j:0 if i!=j else (3*(a1^2+K*a^2)/a^2 if i==0 else -(2*a*a2-a1^2+K*a^2)/(a^2*w^2))
print("einsteinTensor",all(z(E(i,j)-Ef(i,j)) for i in range(4) for j in range(4)))
# Einstein eqs mod Friedmann, T from (rho+P)uu+Pg, u=-|a|d eta
u=[a,0,0,0]; rr=rho/a^4
T=lambda i,j:(rr+rr/3)*u[i]*u[j]+rr/3*g[i,j]
var('A A1 A2')
sub=lambda e:e.subs({a2:A2}).subs({a1:A1}).subs({a:A})
e0=sub(Ef(0,0)+L*g[0,0]-k*T(0,0)); e1=sub(Ef(1,1)+L*g[1,1]-k*T(1,1))
C=A1^2-(L*A^4-3*K*A^2+k*rho)/3; Q=A2-(2*L*A^3-3*K*A)/3
print("G00 eq = 3C/A^2",z(e0-3*C/A^2)," Gii eq = (3C-... )",z(e1*A^2*w^2-(C-2*A*Q)))
# three-metric has constant curvature K
h=diagonal_matrix(SR,[1/w^2]*3); Y=[x,y,s]; hi,R3,Ric3=curv(h,Y)
print("gamma_K const curvature",all(z(R3(l,kk,i,j)-K*(d(l,i)*h[kk,j]-d(l,j)*h[kk,i])) for l in range(3) for kk in range(3) for i in range(3) for j in range(3)))
for nm,aa,KK,c in [("dS flat",-1/(H*t),0,3*H^2),("dS closed",1/(H*cos(t)),1,3*H^2),("AdS hyp",1/(H*cosh(t)),-1,-3*H^2)]:
    ww=w.subs(K=KK); gg=diagonal_matrix(SR,[-aa^2]+[aa^2/ww^2]*3); _,_,RR=curv(gg,X)
    pt={t:0.37,x:0.21,y:-0.4,s:0.3,H:1.3}
    print(nm,max(abs(RDF((RR[i,j]-c*gg[i,j]).subs(pt))) for i in range(4) for j in range(4)))
gg=diagonal_matrix(SR,[-1/(H*x)^2]+[1/(H*x)^2]*3); _,_,RR=curv(gg,X)
print("AdS half-space",all(z(RR[i,j]+3*H^2*gg[i,j]) for i in range(4) for j in range(4)))
# static: L=1,K=1 -> c^2=3/2, r=9/4; the constraint-only constant a=1,r=2 fails second order
print("static", [ (cc,rrr, -(L*cc^2-3*K*cc+rrr).subs(L=1,K=1), 2*cc-3) for cc,rrr in [(3/2,9/4),(1,2)]])
# inversion along the constraint and second-order
B1=-A1/A^2; B2=-A2/A^2+2*A1^2/A^3
A1s=(L*A^4-3*K*A^2+r)/3; A2s=(2*L*A^3-3*K*A)/3
print("inversion",z(A1s/A^4-(r/A^4-3*K/A^2+L)/3), z(-A2s/A^2+2*A1s/A^3-(2*r/A^3-3*K/A)/3))
