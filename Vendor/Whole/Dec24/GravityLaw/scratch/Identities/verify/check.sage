# exact check at a rational point, definitions transcribed from Defs.lean and Identities/*.lean; expressions are rational functions
import random
def run(n, sig, seed):
    random.seed(int(seed))
    R=PolynomialRing(QQ,n,'x'); x=R.gens(); N=4
    # truncated power series at 0: polynomials cut at total degree < N (N=4 suffices for 3 derivatives of g)
    def cut(f,d=N): return R({e:c for e,c in f.dict().items() if sum(e)<d})
    def rp(): return sum(QQ(random.randint(-3,3))/4*R.monomial(*[int(a) for a in e]) for d in range(1,4) for e in IntegerVectors(d,n))
    G=matrix(R,n,n)
    for i in range(n):
        for j in range(i,n): G[i,j]=G[j,i]=(sig[i] if i==j else 0)+rp()
    A0=G.apply_map(lambda f:R(f.constant_coefficient())); inv0=A0.inverse().change_ring(R)
    E=(inv0*(A0-G)); H=identity_matrix(R,n); P=H
    for _ in range(N-1): P=(P*E).apply_map(cut); H+=P
    H=(H*inv0).apply_map(cut)
    assert ((G*H).apply_map(cut)==identity_matrix(R,n))
    r=range(n); D=lambda i,f:f.derivative(x[i]); ev=lambda f:QQ(f.constant_coefficient())
    Ga={(k,i,j):cut(sum(H[k,l]*(D(i,G[j,l])+D(j,G[i,l])-D(l,G[i,j])) for l in r)/2) for k in r for i in r for j in r}
    Ri={(l,k,i,j):cut(D(i,Ga[l,j,k])-D(j,Ga[l,i,k])+sum(Ga[m,j,k]*Ga[l,i,m]-Ga[m,i,k]*Ga[l,j,m] for m in r)) for l in r for k in r for i in r for j in r}
    Rc=matrix(R,n,n,lambda k,j:sum(Ri[l,k,l,j] for l in r))
    S=cut(sum(H[k,j]*Rc[k,j] for k in r for j in r))
    e0=lambda M:M.apply_map(ev).change_ring(QQ)
    g=e0(G);h=e0(H);rc=e0(Rc);s=ev(S);ga={a:ev(b) for a,b in Ga.items()};ri={a:ev(b) for a,b in Ri.items()}
    low=lambda l,k,i,j:sum(g[l,m]*ri[m,k,i,j] for m in r)
    I=[(l,k,i,j) for l in r for k in r for i in r for j in r]; d=lambda a,b:1 if a==b else 0
    res={}
    res['sym']=all(low(l,k,i,j)==-low(k,l,i,j)==low(i,j,l,k) and ri[l,k,i,j]+ri[l,i,j,k]+ri[l,j,k,i]==0 for l,k,i,j in I) and rc==rc.transpose()
    cR=lambda m,l,k,i,j: ev(D(m,Ri[l,k,i,j]))+sum(ga[l,m,t]*ri[t,k,i,j]-ga[t,m,k]*ri[l,t,i,j]-ga[t,m,i]*ri[l,k,t,j]-ga[t,m,j]*ri[l,k,i,t] for t in r)
    res['bianchi2']=all(cR(m,l,k,i,j)+cR(i,l,k,j,m)+cR(j,l,k,m,i)==0 for l,k,i,j in I for m in r)
    cd=lambda T,m,k,j: ev(D(m,T[k,j]))-sum(ga[t,m,k]*ev(T[t,j])+ga[t,m,j]*ev(T[k,t]) for t in r)
    div=lambda T,j:sum(h[i,k]*cd(T,i,k,j) for i in r for k in r)
    Ei=(Rc-S*G/2).apply_map(cut)
    res['divG']=all(div(Ei,j)==0 for j in r); res['divRic_nonzero']=any(div(Rc,j)!=0 for j in r)
    res['contracted']=all(ev(D(j,S))==2*div(Rc,j) for j in r)
    res['nabla_g']=all(cd(G,m,k,j)==0 for m in r for k in r for j in r)
    f=rp(); det=cut(G.det()); d0=ev(det)
    wave=sum(h[i,j]*(ev(D(i,D(j,f)))-sum(ga[k,i,j]*ev(D(k,f)) for k in r)) for i in r for j in r)
    # d_i sqrt|det| / sqrt|det| = d_i det/(2 det)
    F=[cut(sum(H[i,j]*D(j,f) for j in r)) for i in r]
    res['wave']= wave==sum(ev(D(i,F[i]))+ev(D(i,det))/(2*d0)*ev(F[i]) for i in r)
    mix=h*rc
    if n==3: res['riem3']=all(ri[l,k,i,j]==d(l,i)*rc[k,j]-d(l,j)*rc[k,i]-g[k,i]*mix[l,j]+g[k,j]*mix[l,i]-s/2*(d(l,i)*g[k,j]-d(l,j)*g[k,i]) for l,k,i,j in I)
    if n==2: res['riem2']=all(ri[l,k,i,j]==s/2*(d(l,i)*g[k,j]-d(l,j)*g[k,i]) for l,k,i,j in I)
    print(n,sig,'R =',s.n(20),res)
for sd in (1,2):
    run(2,[1,1],sd); run(2,[-1,1],sd); run(3,[1,1,1],sd); run(3,[-1,1,1],sd)
run(4,[-1,1,1,1],3)
# round unit sphere, conformal chart 4/(1+|x|^2)^2: Ric=(n-1)g in this sign convention; then G+L g=0 with L=(n-1)(n-2)/2 and 2L/(n-2)=n-1
for n in (3,4):
    v=var(['y%d'%i for i in range(n)]); w=4/(1+sum(a^2 for a in v))^2; r=range(n); dl=lambda a,b:1 if a==b else 0
    Gam=lambda k,i,j:(dl(k,j)*w.diff(v[i])+dl(k,i)*w.diff(v[j])-dl(i,j)*w.diff(v[k]))/(2*w)
    pt={v[i]:QQ(i+1)/5 for i in r}
    Ric=lambda k,j:sum(Gam(l,j,k).diff(v[l])-Gam(l,l,k).diff(v[j])+sum(Gam(m,j,k)*Gam(l,l,m)-Gam(m,l,k)*Gam(l,j,m) for m in r) for l in r).subs(pt)
    print('sphere',n,all(bool(Ric(k,j)==(n-1)*w.subs(pt)*dl(k,j)) for k in r for j in r))
