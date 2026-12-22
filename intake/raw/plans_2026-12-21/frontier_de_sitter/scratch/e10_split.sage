# Quick test (not a receipt): walls of eleven-dimensional supergravity = E10 = E8 + U with the five-planes' null root in U.
N = ['s1','s2','s3','x','y','u','v','f','w','z']
ip = lambda a,b: sum(s*t for s,t in zip(a,b)) - sum(a)*sum(b)/9
curv = vector(ZZ,[1,1,1,0,0,1,1,2,1,1]); flux = vector(ZZ,[1,1,1,1,1,0,0,0,1,0])
n1 = vector(ZZ,[1,1,1,0,1,1,0,1,0,0]); n2 = vector(ZZ,[1,1,1,1,0,0,1,1,0,0]); g3 = vector(ZZ,[1,1,1,0,0,1,1,0,1,0])
d = curv+flux
simple = [vector(ZZ,[1 if j==i+1 else -1 if j==i else 0 for j in range(10)]) for i in range(9)]+[vector(ZZ,[1,1,1]+[0]*7)]
G10 = matrix(ZZ,10,10,lambda i,j: ip(simple[i],simple[j])); print('E10 det',G10.det(),'signature',G10.change_ring(QQ).signature() if hasattr(G10,'signature') else '')
Lam = matrix(ZZ,simple)
# e isotropic with (e|d) = 1, orthogonal to the four flux roots if that is possible
cons=[d,flux,n1,n2,g3]
def solve(vs,rhs):
    A=matrix(ZZ,[[ip(s,v) for s in simple] for v in vs])
    try: x=A.solve_right(vector(ZZ,rhs)); 
    except ValueError: return None
    D,Uu,Vv=A.smith_form(); b=Uu*vector(ZZ,rhs); y=[]
    for k in range(10):
        if k<len(vs) and D[k,k]!=0:
            if b[k]%D[k,k]: return None
            y.append(b[k]//D[k,k])
        else: y.append(0)
    x=Vv*vector(ZZ,y); ker=A.right_kernel().matrix().LLL()
    return sum(a*b for a,b in zip(x,simple)),[sum(a*b for a,b in zip(r,simple)) for r in ker.rows()]
r=solve(cons,[1,0,0,0,0]); print('orthogonal to all four fluxes possible:', r is not None)
if r is None: r=solve([d],[1])
f0,ker=r; best=None
import itertools
for cc in itertools.product(range(-2,3),repeat=min(len(ker),5)):
    f=f0+sum(a*b for a,b in zip(cc,ker)); e=f-(ip(f,f)//2)*d; k=(max(abs(q) for q in e),sum(abs(q) for q in e))
    if best is None or k<best[0]: best=(k,e)
e=best[1]; assert ip(e,e)==0 and ip(e,d)==1; print('dual null vector',list(e),'products with flux,n1,n2,g:',[ip(e,q) for q in (flux,n1,n2,g3)])
A=matrix(ZZ,[[ip(s,d) for s in simple],[ip(s,e) for s in simple]]); K=A.right_kernel().matrix()
B=[vector(ZZ,r*Lam) for r in K.rows()]; G=matrix(ZZ,8,8,lambda i,j: ip(B[i],B[j])); print('orthogonal complement: det',G.det(),'even',all(G[i,i]%2==0 for i in range(8)),'positive',G.is_positive_definite())
sv=G.inverse() and pari(G).qfminim(2,None,flag=2); R=matrix(ZZ,sv[2]).columns(); roots=[sum(c*b for c,b in zip(r,B)) for r in R]; roots+= [-r for r in roots]; print('roots',len(roots))
h=vector(QQ,[1,3.1.exact_rational() if False else 31/10,57/10,1/7,1009/100,-17/13,23/9,2/11,-5/7,113/50]); pos=[r for r in roots if h.dot_product(vector(QQ,r))>0]; ps=set(map(tuple,pos))
simp=[r for r in pos if not any(tuple(r-q) in ps for q in pos)]; assert len(simp)==8
adj={i:[j for j in range(8) if j!=i and ip(simp[i],simp[j])==-1] for i in range(8)}
t=[i for i in adj if len(adj[i])==3][0]
def arm(a,b):
    o=[b]
    while True:
        nx=[k for k in adj[o[-1]] if k!=a and k not in o]
        if not nx: return o
        a,o=o[-1],o+nx
arms=sorted([arm(t,b) for b in adj[t]],key=len); a2,a13,a5=arms
order=[a13[1],a2[0],a13[0],t]+a5; S=[simp[i] for i in order]
C=matrix(ZZ,8,8,lambda i,j: ip(S[i],S[j])); print(C); print('E8 simple roots:'); [print(list(r)) for r in S]
print('delta',list(d))
for nme,t in (('flux',flux),('n1',n1),('n2',n2),('g',g3),('curv',curv)):
    p=t-ip(t,e)*d-ip(t,d)*e; print(nme,'E8 part',list(p),'norm',ip(p,p),'coords',list(C.inverse()*vector([ip(p,s) for s in S])))
