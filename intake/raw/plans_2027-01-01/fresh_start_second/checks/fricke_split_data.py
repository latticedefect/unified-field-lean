import re, itertools, math
src=open('/Users/tomblackburn/Developer/unified-field-lean/Vendor/Whole/Jan01/LevelTheta/Orders167.lean').read()
def grab(name):
    s=src[src.index('def '+name):]; s=s[s.index(':=')+2:]
    depth=0; out=''
    for ch in s:
        out+=ch
        if ch=='[': depth+=1
        if ch==']':
            depth-=1
            if depth==0: break
    return out
gz=grab('Gz'); mats=re.findall(r'!!\[(.*?)\]',gz)
G=[[[int(v) for v in row.split(',')] for row in m.split(';')] for m in mats]
tv=grab('trv'); T=[[int(v) for v in r.split(',')] for r in re.findall(r'!\[([-\d, ]+)\]',tv)]
assert len(G)==15 and len(T)==15
qf=lambda i,x: sum(x[a]*G[i][a][b]*x[b] for a in range(4) for b in range(4))
def box(i,n):  # all x with qf = 2n via bound x_j^2 <= 2n * Ginv_jj
    import fractions
    from fractions import Fraction as F
    M=[[F(v) for v in r] for r in G[i]]
    # inverse
    A=[r[:]+[F(int(a==b)) for b in range(4)] for a,r in enumerate(M)]
    for c in range(4):
        p=next(r for r in range(c,4) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        A[c]=[v/A[c][c] for v in A[c]]
        for r in range(4):
            if r!=c: f=A[r][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    Y=[A[j][4+j] for j in range(4)]
    R=[int(math.isqrt(int(2*n*Y[j]))+1) for j in range(4)]
    return [x for x in itertools.product(*[range(-r,r+1) for r in R]) if qf(i,x)==2*n]
frob=[0,1,2,3,6,5,4,8,7,9,10,11,12,13,14]
units=[len(box(i,1)) for i in range(15)]
print('units',units)
trd=lambda i,x: sum(T[i][a]*x[a] for a in range(4))
pis={}
for i in range(15):
    if frob[i]!=i: continue
    c=[x for x in box(i,167) if trd(i,x)==0]
    pis[i]=min(c,key=lambda x:sum(abs(v) for v in x))
print('pi',pis)
def Gv(i,x,y): return sum(x[a]*G[i][a][b]*y[b] for a in range(4) for b in range(4))
def trBW(m):  # 12 * tr(B(m) W) * 167 : sum_i 12/|O^x| sum_{N x = m} ((x^T G pi)^2 - 167 m)
    s=0
    for i,pi in pis.items():
        s+= sum(Gv(i,x,pi)**2-167*m for x in box(i,m)) * (12//units[i])
    return s
def trB(m):
    return sum(sum(trd(i,x)**2-m for x in box(i,m))*(12//units[i]) for i in range(15))
print('12*dim',trB(1),'12*167*trW',trBW(1))
for p in (2,3,5,7):
    a,b=trB(p),trBW(p)
    print(p,'trT',a/12,'trTW/167',b/12/167,'parts',(a/12+b/12/167)/2,(a/12-b/12/167)/2)
import json; json.dump({str(k):v for k,v in pis.items()},open('/private/tmp/claude-501/s/508739689635/scratchpad/item1/pis.json','w'))

# ---- the prime over 167 in every order: P_i = {x : G_i x = 0 mod 167}
def hnf_rows(rows,n=4):
    rows=[list(r) for r in rows if any(r)]; out=[]
    for c in range(n):
        while True:
            nz=[r for r in rows if r[c]!=0]
            if len(nz)<=1: break
            nz.sort(key=lambda r:abs(r[c])); q0=nz[0]
            for r in nz[1:]:
                q=r[c]//q0[c]
                for t in range(n): r[t]-=q*q0[t]
            rows=[r for r in rows if any(r)]
        nz=[r for r in rows if r[c]!=0]
        if nz:
            r0=nz[0]; rows.remove(r0)
            if r0[c]<0: r0=[-v for v in r0]
            out.append(r0)
    return out
def det4(M):
    from fractions import Fraction as F
    M=[[F(v) for v in r] for r in M]; d=F(1)
    for c in range(4):
        p=next((r for r in range(c,4) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,4):
            f=M[r][c]/M[c][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return d
def radical(i):
    # kernel of G mod 167 lifted: solve over F_167, then add 167 Z^4
    p=167; A=[[v%p for v in r] for r in G[i]]
    # nullspace mod p
    M=[r[:] for r in A]; piv=[]; r=0
    for c in range(4):
        pr=next((k for k in range(r,4) if M[k][c]%p),None)
        if pr is None: continue
        M[r],M[pr]=M[pr],M[r]; inv=pow(M[r][c],-1,p); M[r]=[v*inv%p for v in M[r]]
        for k in range(4):
            if k!=r and M[k][c]: f=M[k][c]; M[k]=[(a-f*b)%p for a,b in zip(M[k],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(4) if c not in piv]; ker=[]
    for f in free:
        v=[0]*4; v[f]=1
        for k,c in enumerate(piv): v[c]=(-M[k][f])%p
        ker.append(v)
    gens=ker+[[p*int(a==b) for b in range(4)] for a in range(4)]
    return hnf_rows(gens)
def lll_basis(Bs,Gm):
    from fractions import Fraction as F
    B=[list(b) for b in Bs]
    ip=lambda x,y: sum(x[a]*Gm[a][b]*y[b] for a in range(4) for b in range(4))
    def gso():
        S=[];mu=[[F(0)]*4 for _ in range(4)]
        for a in range(4):
            v=[F(t) for t in B[a]]
            for b in range(a):
                mu[a][b]=F(ip(B[a],S[b]))/ip(S[b],S[b]); v=[x-mu[a][b]*y for x,y in zip(v,S[b])]
            S.append(v)
        return S,mu
    k=1
    while k<4:
        for j in range(k-1,-1,-1):
            S,mu=gso(); q=round(mu[k][j])
            if q: B[k]=[x-q*y for x,y in zip(B[k],B[j])]
        S,mu=gso()
        if ip(S[k],S[k])>=(F(3,4)-mu[k][k-1]**2)*ip(S[k-1],S[k-1]): k+=1
        else: B[k],B[k-1]=B[k-1],B[k]; k=max(k-1,1)
    return B
PB={};HG={};TP={}
for i in range(15):
    R=radical(i); assert abs(det4(R))==167**2
    R=lll_basis(R,G[i])
    H=[[sum(R[a][s]*G[i][s][t]*R[b][t] for s in range(4) for t in range(4)) for b in range(4)] for a in range(4)]
    assert all(v%167==0 for r in H for v in r)
    PB[i]=R; HG[i]=[[v//167 for v in r] for r in H]; TP[i]=[sum(T[i][s]*R[a][s] for s in range(4)) for a in range(4)]
    assert det4(HG[i])==167**2, det4(HG[i])
G0,T0=G,T
G=[HG[i] for i in range(15)]; T=[TP[i] for i in range(15)]
def trB167(m):  # 12 * tr B(167 m) / 167, elements of P_i of norm 167 m = scaled norm m
    tot=0
    for i in range(15):
        s=sum(trd(i,y)**2-167*m for y in box(i,m))
        assert (s*(12//units[i]))%167==0
        tot+=s*(12//units[i])//167
    return tot
G,T=G0,T0
trBp={m:trB(m) for m in (1,2,3,5,7)}
G=[HG[i] for i in range(15)]; T=[TP[i] for i in range(15)]
for m in (1,2,3,5,7):
    a=trBp[m]; b=trB167(m)
    print(m,'12trT',a,'12trTW',b,'W=-1 part',(a-b)/24,'W=+1 part',(a+b)/24)
print('Hz',HG); print('tp',TP); print('PB',PB)
json.dump({'PB':{str(i):PB[i] for i in PB},'HG':{str(i):HG[i] for i in HG},'TP':{str(i):TP[i] for i in TP},'units':units},open('pdata.json','w'))
