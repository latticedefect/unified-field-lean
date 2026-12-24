# Independent of check.sage: waveOpC is built from the metric matrix, its inverse and its Christoffel symbols (Defs.lean),
# then evaluated at points with 60 digits, against the Lean right-hand sides.
var('t r h f')
X=[t,r,h,f]
N=ComplexField(200)
def ev(e,P): return N(SR(e).subs({x:v for x,v in zip(X,P)}))
def box(M,a,Phi):
    S=r^2+a^2*cos(h)^2; D=r^2-2*M*r+a^2
    g=matrix(SR,[[-(1-2*M*r/S),0,0,-2*M*r*a*sin(h)^2/S],[0,S/D,0,0],[0,0,S,0],[-2*M*r*a*sin(h)^2/S,0,0,sin(h)^2*(r^2+a^2+2*M*r*a^2*sin(h)^2/S)]])
    dg=[[[diff(g[i,j],X[l]) for l in range(4)] for j in range(4)] for i in range(4)]
    d1=[diff(Phi,x) for x in X]; d2=[[diff(Phi,x,y) for y in X] for x in X]
    def at(P):
        G=matrix(N,4,4,lambda i,j:ev(g[i,j],P)); I=G.inverse()
        dG=[[[ev(dg[i][j][l],P) for l in range(4)] for j in range(4)] for i in range(4)]
        Ga=lambda k,i,j: sum(I[k,l]*(dG[j][l][i]+dG[i][l][j]-dG[i][j][l]) for l in range(4))/2
        p1=[ev(e,P) for e in d1]
        return ev(S,P)*sum(I[i,j]*(ev(d2[i][j],P)-sum(Ga(k,i,j)*p1[k] for k in range(4))) for i in range(4) for j in range(4))
    return at
def rel(x,y): return RR(abs(x-y)/(abs(x)+abs(y)+1))
def radial(M,a,w,m,R):
    D=r^2-2*M*r+a^2; return diff(D*diff(R,r),r)+((r^2+a^2)*w-a*m)^2/D*R
def angular(a,w,m,S): return diff(sin(h)*diff(S,h),h)/sin(h)-(a*w*sin(h)-m/sin(h))^2*S
print('target 1: mode, exterior / between horizons / a<0 / M<0 / superextremal')
for (M,a,P) in [(1,3/5,(3/10,3,11/10,7/10)),(1,3/5,(3/10,1,11/10,7/10)),(1,-4/5,(1/5,5/2,2,1)),(-1,1/2,(1/5,2,1/2,1)),(1,2,(1/5,-3,1/2,1))]:
    w=2/7+I/3; m=5/4-I/5; R=exp(I*r/2)/(r^2+1); S=cos(h)+2+I*sin(2*h)
    ph=exp(-I*w*t)*exp(I*m*f)
    print(rel(box(M,a,ph*R*S)(P), ev(ph*(S*radial(M,a,w,m,R)+R*angular(a,w,m,S)),P)))
# hidden symmetry with tL,tR from rp,rm
def fields(M,a):
    d=sqrt(M^2-a^2); rp=M+d; rm=M-d; tL=(rp+rm)/(4*pi*a); tR=(rp-rm)/(4*pi*a); q=sqrt(r^2-2*M*r+a^2)
    A=2*tL/tR*(M*r-a^2)/q; B=(r-M)/q/(2*pi*tR); e=exp(2*pi*tR*f); F=exp(2*pi*tL*f-t/(2*M))
    return dict(p=[A/e,q/e,B/e],z=[2*M*tL/tR,0,1/(2*pi*tR)],m=[A*e,-q*e,B*e],P=[-2*M*r/q/F,q/F,-a/q/F],Z=[-2*M,0,0],Q=[-2*M*r/q*F,-q*F,-a/q*F]),d,rp,rm,tL,tR
Y=[t,r,f]
act=lambda V,G: sum(V[i]*diff(G,Y[i]) for i in range(3))
op=lambda V,G: I*act(V,G)
def cas(p,z,m,G): return -op(z,op(z,G))+(op(p,op(m,G))+op(m,op(p,G)))/2
for (M,a) in [(1,3/5),(1,-4/5),(2,1/3)]:
    F,d,rp,rm,tL,tR=fields(M,a); P=(3/10,rp+7/5,11/10,2/5)
    G=exp(I*t/3+f/4)*(r^2+I*r*t+f^2*sin(r))
    com=lambda V,W: ev(op(V,op(W,G))-op(W,op(V,G)),P)
    print('M,a',M,a,'brackets',[rel(com(F[x],F[y]),ev(c*op(F[k],G),P)) for x,y,k,c in [('z','p','p',-I),('z','m','m',I),('m','p','z',-2*I),('Z','P','P',-I),('Z','Q','Q',I),('Q','P','Z',-2*I)]])
    print(' commute',max(rel(com(F[x],F[y]),0) for x in 'pzm' for y in 'PZQ'))
    H=lambda k,G:[2*M*k,0,a]
    near=lambda G: diff((r^2-2*M*r+a^2)*diff(G,r),r)-act(H(rp,0),act(H(rp,0),G))/((r-rp)*(rp-rm))+act(H(rm,0),act(H(rm,0),G))/((r-rm)*(rp-rm))
    c1=ev(cas(F['p'],F['z'],F['m'],G),P); print(' casimirs',rel(c1,ev(cas(F['P'],F['Z'],F['Q'],G),P)),rel(c1,ev(near(G),P)))
    G4=G*(cos(h)+h^2*r+I*f*h); S=r^2+a^2*cos(h)^2
    rhs=cas(F['p'],F['z'],F['m'],G4)+diff(G4,h,2)+cos(h)/sin(h)*diff(G4,h)+diff(G4,f,2)/sin(h)^2-(S+2*M*(r+2*M))*diff(G4,t,2)
    print(' full operator',rel(box(M,a,G4)(P),ev(rhs,P)))
    for s in [1/2+3*I/2, 2-I/3]:
        W=exp(s*(log((rp-rm)/(r-rm))+2*pi*(tL+tR)*f-t/(2*M)))
        print(' weight',s,rel(ev(cas(F['p'],F['z'],F['m'],W),P),ev(-s*(1-s)*W,P)),rel(ev(cas(F['P'],F['Z'],F['Q'],W),P),ev(-s*(1-s)*W,P)), 'azimuthal number', CC(-I*2*pi*(tL+tR)*s))
    for l in [0,1,2,3]:
        x=var('x'); L=diff((x^2-1)^l,x,l) if l else SR(1)
        W=L.subs(x=(r-M)/d)*L.subs(x=cos(h))
        print(' static l',l,rel(box(M,a,W)(P),0),rel(ev(cas(F['p'],F['z'],F['m'],W),P),ev(l*(l+1)*W,P)),'value',RR(real(ev(W,P))))
