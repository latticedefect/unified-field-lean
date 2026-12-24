import numpy as np, random
from fractions import Fraction as Q
random.seed(1); np.random.seed(1); R=range(4)
def inv(M):
    n=4;A=[list(M[i])+[Q(int(i==j)) for j in R] for i in R]
    for c in R:
        p=next(r for r in range(c,4) if A[r][c]!=0);A[c],A[p]=A[p],A[c]
        A[c]=[x/A[c][c] for x in A[c]]
        for r in R:
            if r!=c: A[r]=[x-A[r][c]*y for x,y in zip(A[r],A[c])]
    return [r[4:] for r in A]
eta=[[Q((-1 if i==0 else 1) if i==j else 0) for j in R] for i in R]
def ricci(g,d,dd):   # Defs.lean formulas; d[i][a][b], dd[i][j][a][b]
    G=inv(g)
    low=lambda l,i,j:d[i][j][l]+d[j][i][l]-d[l][i][j]
    dlow=lambda a,l,i,j:dd[a][i][j][l]+dd[a][j][i][l]-dd[a][l][i][j]
    dG=[[[-sum(G[k][s]*d[a][s][t]*G[t][l] for s in R for t in R) for l in R] for k in R] for a in R]
    C=[[[sum(G[k][l]*low(l,i,j) for l in R)/2 for j in R] for i in R] for k in R]
    dC=lambda a,k,i,j:sum(dG[a][k][l]*low(l,i,j)+G[k][l]*dlow(a,l,i,j) for l in R)/2
    return [[sum(dC(l,l,j,k)-dC(j,l,l,k)+sum(C[m][j][k]*C[l][l][m]-C[m][l][k]*C[l][j][m] for m in R) for l in R) for j in R] for k in R]
def sym(): 
    m=[[Q(random.randint(-5,5)) for _ in R] for _ in R]; return [[m[i][j]+m[j][i] for j in R] for i in R]
h=sym(); d=[sym() for _ in R]; dd=[[None]*4 for _ in R]
for i in R:
    for j in range(i,4): dd[i][j]=dd[j][i]=sym()
def sc(e,h,d,dd): return ([[eta[a][b]+e*h[a][b] for b in R] for a in R],[[[e*x for x in r] for r in m] for m in d],[[[[e*x for x in r] for r in m] for m in q] for q in dd])
def der(h,d,dd):
    e=Q(1,10**9); A=ricci(*sc(e,h,d,dd));B=ricci(*sc(-e,h,d,dd)); return [[float((A[k][j]-B[k][j])/(2*e)) for j in R] for k in R]
s=[-1,1,1,1]
lin=[[float(sum(s[a]*(dd[a][k][a][j]+dd[a][j][a][k]-dd[a][a][k][j]-dd[k][j][a][a]) for a in R)/2) for j in R] for k in R]
print("T1 max err",np.abs(np.array(der(h,d,dd))-np.array(lin)).max(), "scale",np.abs(lin).max())
# T2: h = sym grad of a cubic: ddh[i][j][a][b]=T[i,j,a;b]+T[i,j,b;a]
import itertools
T={}
for c in itertools.combinations_with_replacement(R,3):
    for b in R:
        v=Q(random.randint(-9,9))
        for p in itertools.permutations(c): T[p+(b,)]=v
ddx=[[[[T[i,j,a,b]+T[i,j,b,a] for b in R] for a in R] for j in R] for i in R]
print("T2 max",np.abs(der(h,d,ddx)).max())
# T5 : random static U jet
u=Q(3,7);du=[Q(0),Q(2),Q(-3),Q(5)];H=[[Q(0)]*4 for _ in R]
for i in (1,2,3):
    for j in range(i,4): H[i][j]=H[j][i]=Q(random.randint(-6,6))
I=lambda x:[[-2*x if a==b else Q(0) for b in R] for a in R]
print("T5 ricci lin",np.round(der(I(u),[I(x) for x in du],[[I(H[i][j]) for j in R] for i in R]),6).tolist(),"Lap",float(H[1][1]+H[2][2]+H[3][3]))
# T3,T4,T6
E=np.diag([-1,1,1,1.])
def symb(k,A): return np.outer(k,k)@E@A+A@E@np.outer(k,k)-(k@E@k)*A-np.trace(E@A)*np.outer(k,k)
bas=[]
for i in R:
    for j in range(i,4):
        m=np.zeros((4,4));m[i,j]=m[j,i]=1;bas.append(m)
def null(M):
    U,S,V=np.linalg.svd(M);r=(S>1e-9).sum();return V[r:].conj().T
def rot(n,z):
    K=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]]);M=np.eye(4);M[1:,1:]=np.cos(z)*np.eye(3)+np.sin(z)*K+(1-np.cos(z))*np.outer(n,n);return M
for sg in (1,-1):
    v=np.random.randn(3);k=np.r_[sg*np.linalg.norm(v),v];n=-v/k[0];a=.37
    S=np.array([symb(k,m).ravel() for m in bas]).T
    P=[sum(c*m for c,m in zip(col,bas)) for col in null(S).T]
    G=np.array([(np.outer(k,x)+np.outer(x,k)).ravel() for x in np.eye(4)]).T
    Pm=np.array([p.ravel() for p in P]).T
    Qp=np.eye(16)-G@np.linalg.pinv(G); L=rot(n,a)
    print("k0 sign",sg,"dimP",len(P),"dimG",np.linalg.matrix_rank(G),"L k=k",np.allclose(L@k,k))
    U,S2,_=np.linalg.svd(Qp@Pm);B=U[:,:(S2>1e-9).sum()]
    M=B.T@Qp@np.array([(L@b.reshape(4,4)@L.T).ravel() for b in B.T]).T
    print("  dim",B.shape[1],"arg/alpha",np.angle(np.linalg.eigvals(M))/a)
    w=np.random.randn(4);w[0]*=1.1
    kk=np.random.randn(4);SS=np.array([symb(kk,m).ravel() for m in bas]).T
    print("  off cone: dimP",null(SS).shape[1],"(gauge 4)")
