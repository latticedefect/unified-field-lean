# Independent check: curvature from Defs.lean's definitions, versus the closed formulas in Diagonal.lean, exact at random functions.
import random
ri=lambda a,b: random.randint(int(a),int(b))
random.seed(int(7))
def setup(n):
    x=[var('x%d'%i,domain='real') for i in range(n)]; return x
def chris(g,x):
    n=len(x); gi=g.inverse()
    return [[[1/2*sum(gi[k,l]*(diff(g[j,l],x[i])+diff(g[i,l],x[j])-diff(g[i,j],x[l])) for l in range(n)) for j in range(n)] for i in range(n)] for k in range(n)]
def riem(G,x,l,k,i,j):
    n=len(x)
    return diff(G[l][j][k],x[i])-diff(G[l][i][k],x[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(n))
def ric(G,x,k,j): return sum(riem(G,x,l,k,l,j) for l in range(len(x)))
def ev(z,pt): return RealField(120)(SR(z).subs(pt))
worst=0
for n,time in [(1,0),(2,0),(3,0),(4,0),(4,1),(5,1)]:
    x=setup(n)
    for trial in range(2):
        e=[random.choice([1,-1]) for _ in range(n)]
        def rf():
            if time: return QQ(ri(1,5))/7*x[0]^2+QQ(ri(-5,5))/3*sin(x[0])+QQ(ri(-5,5))/4*x[0]
            return sum(QQ(ri(-3,3))/5*a*b for a in x for b in x)+sum(QQ(ri(-3,3))/4*sin(a) for a in x)
        f=[rf() for _ in range(n)]
        g=diagonal_matrix(SR,[e[i]*exp(2*f[i]) for i in range(n)])
        G=chris(g,x); pt={a:QQ(ri(-9,9))/11 for a in x}
        d=lambda a,i: diff(f[i],x[a]); dd=lambda a,b,i: diff(f[i],x[a],x[b])
        rat=lambda k,i: e[k]*e[i]*exp(2*f[i]-2*f[k])
        for k in range(n):
          for i in range(n):
            for j in range(n):
              cl=(d(i,k) if j==k else 0)+(d(j,k) if i==k else 0)-(rat(k,i)*d(k,i) if i==j else 0)
              worst=max(worst,abs(ev(G[k][i][j]-cl,pt)))
              if time:
                cl=(d(0,k) if (j==k and i==0) else 0)+(d(0,k) if (i==k and j==0) else 0)-(e[0]*e[i]*exp(2*f[i]-2*f[0])*d(0,i) if (i==j and k==0) else 0)
                worst=max(worst,abs(ev(G[k][i][j]-cl,pt)))
        for k in range(n):
          for j in range(n):
            R=ev(ric(G,x,k,j),pt); N=range(n)
            F=dd(k,j,k)+dd(j,k,j)-sum(dd(j,k,l) for l in N)+d(j,k)*sum(d(k,l) for l in N)+d(k,j)*sum(d(j,l) for l in N)-2*d(j,k)*d(k,j)-sum(d(k,l)*d(j,l) for l in N)
            if j==k: F-=sum(rat(l,j)*(dd(l,l,j)+d(l,j)*(sum(d(l,m) for m in N)-2*d(l,l))) for l in N)
            worst=max(worst,abs(R-ev(F,pt)))
            if j!=k: H=sum(d(j,k)*d(k,l)+d(k,j)*d(j,l)-d(k,l)*d(j,l)-dd(k,j,l) for l in N if l not in(j,k))
            else: H=sum(d(j,j)*d(j,l)-d(j,l)^2-dd(j,j,l)-rat(l,j)*(dd(l,l,j)+d(l,j)*(sum(d(l,m) for m in N)-2*d(l,l))) for l in N if l!=j)
            worst=max(worst,abs(R-ev(H,pt)))
            if time:
              if k!=j: T=0
              elif j==0: T=sum(d(0,0)*d(0,l)-d(0,l)^2-dd(0,0,l) for l in N if l!=0)
              else: T=-(e[0]*e[j]*exp(2*f[j]-2*f[0])*(dd(0,0,j)+d(0,j)*(sum(d(0,m) for m in N)-2*d(0,0))))
              worst=max(worst,abs(R-ev(T,pt)))
    print("n",n,"time" if time else "general","max abs error so far",worst.n(20) if worst else 0)
# scaling, general nondiagonal symmetric metric n=3
x=setup(3); g=matrix(SR,[[2+x[0]^2,x[1]/3,x[2]*x[0]/5],[x[1]/3,3+x[2]^2,x[0]/4],[x[2]*x[0]/5,x[0]/4,2+x[1]^2]])
pt={x[0]:1/3,x[1]:2/5,x[2]:-1/7}
def curv(g):
    G=chris(g,x);R=matrix(3,3,lambda k,j: ev(ric(G,x,k,j),pt)); gi=g.subs(pt).inverse()
    return R,sum(gi[k,j]*R[k,j] for k in range(3) for j in range(3))
R1,s1=curv(g);R2,s2=curv(-5/2*g)
print("scaling: ricci err",(R1-R2).norm(),"scalar err",abs(s2-s1/(-5/2)),"scalar",s1.n(30),"christoffel/ricci symmetric err",(R1-R1.T).norm())
# sign convention: unit 2-sphere
y=setup(2); g=diagonal_matrix(SR,[1,sin(y[0])^2]); G=chris(g,y)
print("unit 2-sphere ricci",[[ric(G,y,k,j).full_simplify() for j in range(2)] for k in range(2)])
var('T X R S P'); M=matrix([[T,0,0,X],[0,R,0,0],[0,0,S,0],[X,0,0,P]]); q=T*P-X^2
I=matrix([[P/q,0,0,-X/q],[0,1/R,0,0],[0,0,1/S,0],[-X/q,0,0,T/q]])
print("rotating inverse", (M*I).apply_map(lambda z:z.full_simplify())==identity_matrix(4))
