# Independent check of the Lean statements: Ricci tensor by the formulas of Defs.lean, of the matrix of mpMetric (Metric.lean),
# hemi / thetaChart, nested central differences in 60 digits. Also horizon and Kerr conventions.
from mpmath import mp, mpf, matrix, inverse, sin, cos, sqrt
import random
mp.dps = 60
h = mpf(10)**-12
random.seed(5)
def metric(mu, a, chart, rot=1):
    n = len(a); D = 2+2*n
    def g(p):
        r = p[1]; y = p[2:2+n]
        if chart == 'theta':
            m=[sin(y[0])]; al=cos(y[0]); dm=[[cos(y[0])]]; da=[-sin(y[0])]
        else:
            m=list(y); al=sqrt(1-sum(t*t for t in y)); dm=[[mpf(i==j) for j in range(n)] for i in range(n)]; da=[-t/al for t in y]
        Pi=mpf(1)
        for x in a: Pi*=r*r+x*x
        F=1-sum(a[i]**2*m[i]**2/(r*r+a[i]**2) for i in range(n))
        G=matrix(D,D); G[0,0]=-1
        w=[mpf(1),mpf(0)]+[mpf(0)]*n+[rot*a[i]*m[i]**2 for i in range(n)]
        c=mu*r/(Pi*F)
        for i in range(D):
            for j in range(D): G[i,j]+=c*w[i]*w[j]
        if Pi!=mu*r: G[1,1]+=Pi*F/(Pi-mu*r)
        for i in range(n):
            q=r*r+a[i]**2
            for j in range(n):
                for k in range(n): G[2+j,2+k]+=q*dm[i][j]*dm[i][k]
            G[2+n+i,2+n+i]+=q*m[i]**2
        for j in range(n):
            for k in range(n): G[2+j,2+k]+=r*r*da[j]*da[k]
        return G
    return g,D
def shift(p,i,s): q=list(p); q[i]+=s; return q
def ricci(g,D,p):
    def dg(p): return [(g(shift(p,i,h))-g(shift(p,i,-h)))/(2*h) for i in range(D)]
    def Gam(p):
        gi=inverse(g(p)); d=dg(p)
        return [[[sum(gi[k,l]*(d[i][j,l]+d[j][i,l]-d[l][i,j]) for l in range(D))/2 for j in range(D)] for i in range(D)] for k in range(D)]
    G=Gam(p); dG=[]
    for i in range(D):
        A=Gam(shift(p,i,h)); B=Gam(shift(p,i,-h))
        dG.append([[[(A[k][x][y]-B[k][x][y])/(2*h) for y in range(D)] for x in range(D)] for k in range(D)])
    big=mpf(0)
    for k in range(D):
        for j in range(D):
            R=sum(dG[l][l][j][k]-dG[j][l][l][k] for l in range(D))
            R+=sum(G[m][j][k]*G[l][l][m]-G[m][l][k]*G[l][j][m] for l in range(D) for m in range(D))
            big=max(big,abs(R))
    return big
def pt(n,r,chart='hemi'):
    y=[mpf(random.randint(20,50))/100 for _ in range(n)] if chart=='hemi' else [mpf('1.1')]
    return [mpf('.3'),mpf(r)]+y+[mpf(random.randint(1,300))/100 for _ in range(n)]
for lab,mu,a,r,ch in [('n=1 theta','1.3',['.4'],'2.1','theta'),('n=1 theta r<0','1.3',['.4'],'-1.7','theta'),('n=1 inside','2.6',['.4'],'1.1','theta'),
  ('n=2','1.3',['.4','-.7'],'1.9','hemi'),('n=3 equal','5',['.6']*3,'1.6','hemi'),('n=3 general','5',['.6','-.3','1.1'],'1.6','hemi'),('n=3 general inside','40',['.6','-.3','1.1'],'1.2','hemi')]:
    a=[mpf(x) for x in a]; g,D=metric(mpf(mu),a,ch); p=pt(len(a),r,ch)
    print(lab,'D',D,'max|Ric|',mp.nstr(ricci(g,D,p),5),flush=True)
# control: a wrong power of r in the profile
g,D=metric(mpf('1.3'),[mpf('.4'),mpf('.7')],'hemi')
def bad(p):
    G=g(p); G[0,0]+=mpf('.01')*p[1]**-3; return G
print('control (perturbed g_tt) max|Ric|',mp.nstr(ricci(bad,D,pt(2,'1.9')),5))
# Killing generator: length formula, and nullity at a horizon radius
for n in (1,2,3):
    a=[mpf(random.randint(-9,9))/10 for _ in range(n)]
    for tune in (0,1):
        r=mpf('1.4'); Pi=mpf(1)
        for x in a: Pi*=r*r+x*x
        mu=Pi/r if tune else mpf('.8')
        g,D=metric(mu,a,'hemi'); p=pt(n,r); G=g(p); y=p[2:2+n]
        F=1-sum(a[i]**2*y[i]**2/(r*r+a[i]**2) for i in range(n))
        xi=[mpf(1),mpf(0)]+[mpf(0)]*n+[-x/(r*r+x*x) for x in a]
        q=sum(xi[i]*G[i,j]*xi[j] for i in range(D) for j in range(D))
        print('generator n',n,'at horizon' if tune else 'off horizon','g(xi,xi)',mp.nstr(q,8),'minus formula',mp.nstr(q+F*(Pi-mu*r)/Pi,3))
# Kerr of ErgoMetric.lean = theta chart with mu=2M, spin -a
M,a=mpf('.9'),mpf('.5'); g,D=metric(2*M,[-a],'theta'); p=pt(1,'2.3','theta'); G=g(p); r,t=p[1],p[2]
S=r*r+a*a*cos(t)**2
K={(0,0):-(1-2*M*r/S),(0,3):-2*M*r*a*sin(t)**2/S,(1,1):S/(r*r-2*M*r+a*a),(2,2):S,(3,3):sin(t)**2*(r*r+a*a+2*M*r*a*a*sin(t)**2/S)}
print('Kerr match', mp.nstr(max(abs(G[i,j]-K.get((min(i,j),max(i,j)),0)) for i in range(4) for j in range(4)),3))
