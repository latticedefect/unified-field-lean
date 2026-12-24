# quick test: Defs.lean formulas transcribed; both sides of each law of Covariance.lean at a rational point, n=3
import random
R=PolynomialRing(QQ,'x',3); 
xs=[var('x%d'%i) for i in range(3)]; N=range(3)
x,y,z=xs
g=matrix(SR,3,3,[-(1+x^2+y),x*z/3,y/5, x*z/3,2+y^2+z,x/4, y/5,x/4,1+z^2+x*y])
phi=[x+y^2/3+z*x/7, y+x*z/2+x^3/5, z+x*y/4+y^2/6]
f=x^2*y+z^3-x*z+y^2
pt={x:QQ(1)/3,y:QQ(1)/4,z:QQ(2)/5}
fwd={xs[i]:phi[i] for i in N}
q={xs[i]:SR(phi[i]).subs(pt) for i in N}
J=matrix(SR,3,3,lambda a,i:diff(phi[a],xs[i]))
h=J.T*g.subs(fwd)*J
def geom(g):
    gi=g.inverse()
    G=[[[sum(gi[k,l]*(diff(g[j,l],xs[i])+diff(g[i,l],xs[j])-diff(g[i,j],xs[l])) for l in N)/2 for j in N] for i in N] for k in N]
    return gi,G
def ev(e,p): return QQ(SR(e).subs(p))
def curv(g,p):
    gi,G=geom(g)
    Gp=[[[ev(G[k][i][j],p) for j in N] for i in N] for k in N]
    dG=[[[[ev(diff(G[k][i][j],xs[m]),p) for m in N] for j in N] for i in N] for k in N]
    Rm=lambda l,k,i,j: dG[l][j][k][i]-dG[l][i][k][j]+sum(Gp[m][j][k]*Gp[l][i][m]-Gp[m][i][k]*Gp[l][j][m] for m in N)
    RM=[[[[Rm(l,k,i,j) for j in N] for i in N] for k in N] for l in N]
    Ric=matrix(QQ,3,3,lambda k,j:sum(RM[l][k][l][j] for l in N))
    gp=g.apply_map(lambda e:ev(e,p),QQ); gip=gp.inverse()
    S=sum(gip[k,j]*Ric[k,j] for k in N for j in N)
    return Gp,RM,Ric,S,Ric-S*gp/2,gip,gp
A=curv(h,pt); B=curv(g,q); Jp=J.apply_map(lambda e:ev(e,pt),QQ)
print("det J",Jp.det(),"Ric(g) nonzero",B[2]!=0,"scalar",B[3])
print("chr",all(sum(Jp[c,k]*A[0][k][i][j] for k in N)==sum(Jp[a,i]*Jp[b,j]*B[0][c][a][b] for a in N for b in N)+ev(diff(phi[c],xs[j],xs[i]),pt) for c in N for i in N for j in N))
print("riem",all(sum(Jp[c,l]*A[1][l][k][i][j] for l in N)==sum(Jp[a,i]*Jp[b,j]*Jp[d,k]*B[1][c][d][a][b] for a in N for b in N for d in N) for c in N for k in N for i in N for j in N))
print("ric",A[2]==Jp.T*B[2]*Jp,"scal",A[3]==B[3],"ein",A[4]==Jp.T*B[4]*Jp)
def wave(D,f,p): return sum(D[5][i,j]*(ev(diff(f,xs[j],xs[i]),p)-sum(D[0][k][i][j]*ev(diff(f,xs[k]),p) for k in N)) for i in N for j in N)
print("wave",wave(A,SR(f).subs(fwd),pt)==wave(B,f,q),wave(B,f,q))
t=var('t'); ga=[QQ(1)/3+t+t^2,QQ(1)/4-2*t+t^3,QQ(2)/5+t/2-t^2]
def geo(D,c): return vector(QQ,[QQ(diff(c[k],t,t).subs(t=0))+sum(D[0][k][i][j]*QQ(diff(c[i],t).subs(t=0))*QQ(diff(c[j],t).subs(t=0)) for i in N for j in N) for k in N])
phg=[SR(phi[a]).subs({xs[i]:ga[i] for i in N}) for a in N]
print("geod",geo(B,phg)==Jp*geo(A,ga))
# Lie derivative: eta(phi)=J xi, d eta = d(J xi) J^-1
xi=vector(SR,[x*y+1,z^2-x,y+x*z]); w=J*xi
xp=xi.apply_map(lambda e:ev(e,pt)); ep=Jp*vector(QQ,xp)
dxi=matrix(QQ,3,3,lambda a,i:ev(diff(xi[a],xs[i]),pt)); de=matrix(QQ,3,3,lambda a,i:ev(diff(w[a],xs[i]),pt))*Jp.inverse()
def lie(g,gp,v,dv,p): return matrix(QQ,3,3,lambda i,j:sum(v[k]*ev(diff(g[i,j],xs[k]),p)+gp[k,j]*dv[k,i]+gp[i,k]*dv[k,j] for k in N))
print("lie",lie(h,A[6],xp,dxi,pt)==Jp.T*lie(g,B[6],ep,de,q)*Jp)
