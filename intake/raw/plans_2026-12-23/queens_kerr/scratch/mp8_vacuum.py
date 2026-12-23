# The even-dimensional Myers-Perry metric as defined in MyersPerry.lean, d = 2n + 2: its Ricci tensor by high-precision differences.
import mpmath as mp, sys
mp.mp.dps=50
def metric(n,mu,a,x):
    # coordinates x = (t, r, phi_1..phi_n, angles) ; direction cosines m_i, alpha from the n angles on the sphere S^n
    d=2*n+2; r=x[1]; ang=x[2+n:]
    def dirs(an):
        v=[];p=mp.mpf(1)
        for u in an: v.append(p*mp.cos(u)); p*=mp.sin(u)
        v.append(p); return v                       # n+1 entries: alpha = v[0], m_i = v[1..n]
    v=dirs(ang)
    J=[[mp.diff(lambda s,j=j,i=i: dirs([ang[l] if l!=j else s for l in range(n)])[i],ang[j]) for j in range(n)] for i in range(n+1)]
    m=v[1:]; Pi=mp.fprod(r*r+a[i]**2 for i in range(n)); F=1-mp.fsum(a[i]**2*m[i]**2/(r*r+a[i]**2) for i in range(n))
    g=mp.zeros(d); g[0,0]=-1; w=[1,0]+[a[i]*m[i]**2 for i in range(n)]+[0]*n; c=mu*r/(Pi*F)
    for i in range(d):
        for j in range(d): g[i,j]+=c*w[i]*w[j]
    g[1,1]+=Pi*F/(Pi-mu*r)
    for i in range(n):
        g[2+i,2+i]+=(r*r+a[i]**2)*m[i]**2
        for p in range(n):
            for q in range(n): g[2+n+p,2+n+q]+=(r*r+a[i]**2)*J[i+1][p]*J[i+1][q]
    for p in range(n):
        for q in range(n): g[2+n+p,2+n+q]+=r*r*J[0][p]*J[0][q]
    return g
def ricci(n,mu,a,x):
    d=2*n+2; h=mp.mpf(10)**-10; act=[1]+list(range(2+n,d))      # the metric depends on r and the angles only
    G=lambda y: metric(n,mu,a,y); sh=lambda y,i,e:[y[l]+(e if l==i else 0) for l in range(d)]
    def chris(y):
        gi=G(y)**-1; dg=[None]*d
        for i in act: dg[i]=(G(sh(y,i,h))-G(sh(y,i,-h)))/(2*h)
        D=lambda k,i,j: dg[k][i,j] if dg[k] is not None else 0
        return [[[mp.fsum(gi[i,l]*(D(k,l,j)+D(j,l,k)-D(l,j,k)) for l in range(d))/2 for k in range(d)] for j in range(d)] for i in range(d)]
    C=chris(x); H=mp.mpf(10)**-8; dC=[None]*d
    for i in act:
        A,B=chris(sh(x,i,H)),chris(sh(x,i,-H)); dC[i]=[[[(A[p][q][s]-B[p][q][s])/(2*H) for s in range(d)] for q in range(d)] for p in range(d)]
    dc=lambda l,p,q,s: dC[l][p][q][s] if dC[l] is not None else 0
    return max(abs(mp.fsum(dc(i,i,j,k)-dc(k,i,j,i)+mp.fsum(C[i][i][l]*C[l][j][k]-C[i][k][l]*C[l][j][i] for l in range(d)) for i in range(d))) for j in range(d) for k in range(j,d)), max(abs(dc(i,i,j,k)) for i in range(d) for j in range(d) for k in range(d))
f=mp.mpf
for n,mu,a,x in [(1,f(2),[f('0.7')],[0,f('2.3'),0,f('0.8')]),(3,f('9'),[f('0.9')]*3,[0,f('1.7'),0,0,0,f('0.8'),f('1.1'),f('0.6')]),(3,f('9'),[f('0.4'),f('0.9'),f('1.2')],[0,f('1.7'),0,0,0,f('0.8'),f('1.1'),f('0.6')])]:
    R,s=ricci(n,mu,a,x); print(f'd = {2*n+2}, spins {[mp.nstr(q,3) for q in a]}: largest |Ricci| = {mp.nstr(R,3)} against single terms of size {mp.nstr(s,3)}')
