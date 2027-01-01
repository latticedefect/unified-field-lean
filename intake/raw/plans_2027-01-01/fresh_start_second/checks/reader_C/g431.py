import sys
def run(p):
    # F_p2 = F_p[t]/(t^2-nr)
    nr=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    add=lambda x,y:((x[0]+y[0])%p,(x[1]+y[1])%p)
    mul=lambda x,y:((x[0]*y[0]+nr*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    sc=lambda c,x:(c*x[0]%p,c*x[1]%p)
    def inv(x):
        n=pow((x[0]*x[0]-nr*x[1]*x[1])%p,-1,p); return (x[0]*n%p,-x[1]*n%p)
    def phi2(j): # coefficients cubic in X: X^3 + c2 X^2 + c1 X + c0
        j2=mul(j,j); j3=mul(j2,j)
        c3=(1,0)
        c2=add(add(sc(-1,j2),sc(1488,j)),(-162000%p,0))
        c1=add(add(sc(1488,j2),sc(40773375,j)),(8748000000%p,0))
        c0=add(add(j3,sc(-162000,j2)),add(sc(8748000000,j),(-157464000000000%p,0)))
        return [c0,c1,c2,c3]
    els=[(a,b) for a in range(p) for b in range(p)]
    def roots(c):
        # brute root finding with multiplicity
        r=[];c=list(c)
        while len(c)>1:
            f=None
            for x in els:
                v=(0,0)
                for co in reversed(c): v=add(mul(v,x),co)
                if v==(0,0): f=x;break
            if f is None: break
            r.append(f)
            # synthetic division
            n=[(0,0)]*(len(c)-1); carry=(0,0)
            for i in range(len(c)-1,0,-1):
                carry=add(c[i],mul(carry,f)); n[i-1]=carry
            c=n
        return r
    # start: supersingular j: p=3 mod 4 ->1728, p=2 mod 3 ->0
    st=(1728%p,0) if p%4==3 else (0,0)
    V=[st];E={};q=[st]
    while q:
        j=q.pop(); rs=roots(phi2(j)); E[j]=rs
        for x in rs:
            if x not in E and x not in q: q.append(x)
    V=sorted(E);n=len(V);ix={v:i for i,v in enumerate(V)}
    B=[[0]*n for _ in V]
    for v in V:
        for x in E[v]: B[ix[v]][ix[x]]+=1
    mm=lambda A,C:[[sum(a*b for a,b in zip(r,c)) for c in zip(*C)] for r in A]
    I=[[int(i==j) for j in range(n)] for i in range(n)]
    a,b=I,B;T=[sum(I[i][i] for i in range(n)),sum(B[i][i] for i in range(n))]
    for k in range(5):
        c=mm(B,b);c=[[c[i][j]-2*a[i][j] for j in range(n)] for i in range(n)];a,b=b,c;T.append(sum(b[i][i] for i in range(n)))
    asym=[(V[i],V[j],B[i][j],B[j][i]) for i in range(n) for j in range(i) if B[i][j]!=B[j][i]]
    # golden: rank of B^2+B-I
    Q=mm(B,B);Q=[[Q[i][j]+B[i][j]-I[i][j] for j in range(n)] for i in range(n)]
    P=(1<<61)-1;r=0;R=[[x%P for x in row] for row in Q]
    for c in range(n):
        pv=next((i for i in range(r,n) if R[i][c]),None)
        if pv is None: continue
        R[r],R[pv]=R[pv],R[r];iv=pow(R[r][c],-1,P);R[r]=[x*iv%P for x in R[r]]
        for i in range(n):
            if i!=r and R[i][c]: f=R[i][c];R[i]=[(x-f*y)%P for x,y in zip(R[i],R[r])]
        r+=1
    verts=set(x for e in asym for x in e[:2])
    print(p,p%12,"H",n,"Tr T_2^k",T,"golden dim",n-r,"asym vertices",len(verts),asym)
for p in map(int,sys.argv[1:]): run(p)
