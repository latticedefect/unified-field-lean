# Christoffel symbols, Riemann and Ricci components of the Kerr ansatz, from the thesis's metric, factored.
P=PolynomialRing(QQ,names=('r','a','c','h','h1','h2')); r,a,c,h,h1,h2=P.gens(); F=P.fraction_field()
S=r*r+a*a*c*c; A=r*r+a*a; v=1-c*c; D=A-h
g=matrix(F,4,4); g[0,0]=-1+h/S; g[0,3]=g[3,0]=-a*h*v/S; g[1,1]=S/D; g[2,2]=S/v; g[3,3]=v*(A+a*a*h*v/S)
gi=g.inverse()
def pd(e,k):
    f=F(e)
    if k==1: return f.derivative(r)+h1*f.derivative(h)+h2*f.derivative(h1)
    if k==2: return f.derivative(c)
    return F(0)
R4=range(4)
Gam={(k,i,j):F(sum(gi[k,l]*(pd(g[j,l],i)+pd(g[i,l],j)-pd(g[i,j],l)) for l in R4)/2) for k in R4 for i in R4 for j in R4}
Rm={(l,k,i,j):F(pd(Gam[l,j,k],i)-pd(Gam[l,i,k],j)+sum(Gam[m,j,k]*Gam[l,i,m]-Gam[m,i,k]*Gam[l,j,m] for m in R4)) for l in R4 for k in R4 for i in R4 for j in R4}
Ric={(k,j):F(sum(Rm[l,k,l,j] for l in R4)) for k in R4 for j in R4}
def show(n,T):
    print(n,len([1 for x in T.values() if x!=0]))
    for K,x in T.items():
        if x!=0: print(K, 'terms',len(x.numerator().monomials()), x.factor())
if not globals().get('QUIET'):
    show('Gamma',{K:x for K,x in Gam.items() if K[1]<=K[2]})
    show('Riem',{K:x for K,x in Rm.items() if K[2]<K[3]})
    show('Ric',Ric)
    vac={h1:h/r,h2:0}
    show('RiemVac',{K:F(x.subs(vac)) for K,x in Rm.items() if K[2]<K[3]})
