# Independent check: Ricci from Defs.lean's formulas for explicit P,Q,lam, against the four equations' left sides.
var('t x s d')
X=[t,x,s,d]
P=t*sin(x)/3+cos(2*x)*exp(-t)+t^2/7; Q=cos(x)*t/2+sin(3*x)/5; L=t*x/4+sin(x+t)+t^2/9
def ricci_at(P,Q,L,pt):
    w=exp((t-L)/2)
    g=matrix(SR,[[-w*exp(-2*t),0,0,0],[0,w,0,0],[0,0,exp(P-t),exp(P-t)*Q],[0,0,exp(P-t)*Q,exp(-t)*(exp(P)*Q^2+exp(-P))]])
    gi=g.inverse()
    G=[[[sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(4))/2 for j in range(4)] for i in range(4)] for k in range(4)]
    N=lambda e: RealField(100)(SR(e).subs(pt).n(100))
    def riem(l,k,i,j): return diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(4))
    return matrix(4,4,lambda k,j: sum(N(riem(l,k,l,j)) for l in range(4)))
def table(P,Q,L,pt):
    N=lambda e: RealField(100)(SR(e).subs(pt).n(100))
    D=diff; S=exp(-t);W=exp((t-L)/2);E=exp(P)
    wP=D(P,t,2)-S^2*D(P,x,2)-E^2*(D(Q,t)^2-S^2*D(Q,x)^2)
    wQ=D(Q,t,2)-S^2*D(Q,x,2)+2*(D(P,t)*D(Q,t)-S^2*D(P,x)*D(Q,x))
    c=E/S/W/2
    a01=(D(L,x)-2*(D(P,x)*D(P,t)+E^2*D(Q,x)*D(Q,t)))/4
    M=[[(2*D(L,t)+D(L,t,2)-S^2*D(L,x,2))/4-(D(P,t)^2+E^2*D(Q,t)^2)/2,a01,0,0],
       [a01,(D(L,x,2)-D(L,t,2)/S^2)/4-(D(P,x)^2+E^2*D(Q,x)^2)/2,0,0],
       [0,0,c*wP,c*(Q*wP+wQ)],[0,0,c*(Q*wP+wQ),1/S/W/2*((E*Q^2-1/E)*wP+2*E*Q*wQ)]]
    return matrix(4,4,lambda i,j:N(M[i][j]))
for pt in [{t:0.3,x:1.1,s:0,d:0},{t:1.7,x:-0.4,s:2,d:1}]:
    A=ricci_at(P,Q,L,pt);B=table(P,Q,L,pt)
    print("max |Ricci - ric table|",max(abs(z) for z in (A-B).list()),"; size",max(abs(z) for z in A.list()))
