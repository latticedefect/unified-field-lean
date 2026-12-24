# Exact Ricci tensor of -N^2dt^2+e^(2b1)(dx-z dy)^2+e^(2b2)dy^2+e^(2b3)dz^2 in the conventions of Defs.lean
from sage.all import *
t,x,y,z=var('t x y z'); X=[t,x,y,z]
N=function('N')(t); b=[function('b%d'%i)(t) for i in range(3)]
A,B,C=[exp(2*f) for f in b]
g=matrix(SR,[[-N**2,0,0,0],[0,A,-z*A,0],[0,-z*A,z**2*A+B,0],[0,0,0,C]])
h=g.inverse().apply_map(lambda e:e.simplify_full())
R4=range(4)
G=[[[sum(h[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in R4)/2 for j in R4] for i in R4] for k in R4]
G=[[[G[k][i][j].simplify_full() for j in R4] for i in R4] for k in R4]
for k in R4:
  for i in R4:
    for j in range(i,4):
      if G[k][i][j]!=0: print('Gamma',k,i,j,G[k][i][j])
Ric=matrix(SR,4,4,lambda k,j:sum(diff(G[l][j][k],X[l])-diff(G[l][l][k],X[j])+sum(G[m][j][k]*G[l][l][m]-G[m][l][k]*G[l][j][m] for m in R4) for l in R4))
d=[diff(f,t) for f in b]; dd=[diff(f,t,2) for f in b]; n=diff(N,t)/N; V=exp(2*b[0]-2*b[1]-2*b[2])/2
Y=[(dd[i]+d[i]*(sum(d)-n))/N**2+(V if i==0 else -V) for i in range(3)]
E=matrix(SR,4,4,0)
E[0,0]=sum(n*d[i]-d[i]**2-dd[i] for i in range(3)); E[1,1]=A*Y[0]; E[1,2]=E[2,1]=-z*A*Y[0]; E[2,2]=z**2*A*Y[0]+B*Y[1]; E[3,3]=C*Y[2]
print('Ricci - expected:', (Ric-E).apply_map(lambda e:e.canonicalize_radical().simplify_full()))
# constraint: R00 with the evolution equations substituted
s=E[0,0].subs({dd[i]: -d[i]*(sum(d)-n)-(V if i==0 else -V)*N**2 for i in range(3)})
print('R00 on shell:', (s-(2*(d[0]*d[1]+d[1]*d[2]+d[2]*d[0])-V*N**2)).simplify_full())
# Taub: b1=log(2k/cosh(2k(t-s)))/2
k,s0=var('k s0'); assume(k>0)
b1=log(2*k/cosh(2*k*(t-s0)))/2
print('Taub:', (diff(b1,t,2)+exp(4*b1)/2).simplify_full(), (diff(b1,t)**2+exp(4*b1)/4-k**2).simplify_full())
