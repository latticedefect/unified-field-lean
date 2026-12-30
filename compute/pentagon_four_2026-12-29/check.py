import json,sys,math
from fractions import Fraction as Fr
F=(1+5**.5)/2
class Q:                      # a+b*phi, exact
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o):
        t=s.b*o.b; return Q(s.a*o.a+t,s.a*o.b+s.b*o.a+t)
    def inv(s):
        n=s.a*s.a+s.a*s.b-s.b*s.b; return Q((s.a+s.b)/n,-s.b/n)
    def sg(s):                # sign of (2a+b)+b*sqrt5
        u,v=2*s.a+s.b,s.b
        if u>=0 and v>=0: return int(u>0 or v>0)
        if u<=0 and v<=0: return -1
        d=u*u-5*v*v
        return (1 if d>0 else -1) if u>0 else (-1 if d>0 else 1)
    def eq(s,o): return s.a==o.a and s.b==o.b
    def f(s): return float(s.a)+float(s.b)*F
    def __repr__(s): return f"{s.a}+{s.b}φ"
O,I=Q(0),Q(1); p=Q(0,1)
# basis b1=(0,1), b2=(-sin72,cos72); b1.b2=(phi-1)/2
g=(p-I)*Q(Fr(1,2))
dot=lambda u,v:u[0]*v[0]+u[1]*v[1]+g*(u[0]*v[1]+u[1]*v[0])
cr=lambda u,v:u[0]*v[1]-u[1]*v[0]
sub=lambda u,v:(u[0]-v[0],u[1]-v[1]); add=lambda u,v:(u[0]+v[0],u[1]+v[1])
class M:                      # x -> A x + t, A by its columns
    def __init__(s,c1,c2,t): s.c1,s.c2,s.t=c1,c2,t
    def lin(s,v): return (s.c1[0]*v[0]+s.c2[0]*v[1],s.c1[1]*v[0]+s.c2[1]*v[1])
    def __call__(s,v): return add(s.lin(v),s.t)
    def __matmul__(s,o): return M(s.lin(o.c1),s.lin(o.c2),s(o.t))
    def iso(s): return dot(s.c1,s.c1).eq(I) and dot(s.c2,s.c2).eq(I) and dot(s.c1,s.c2).eq(g)
    def det(s): return cr(s.c1,s.c2)
z=(O,O); e1=(I,O); e2=(O,I)
V=[e1,e2,(O-I,p-I),(I-p,I-p),(p-I,O-I)]
idm=M(e1,e2,z); sig=M(e1,(p-I,O-I),z)
Rl=M((O-I,p-I),(I-p,I-p),z)                      # e1->V2, e2->V3 : turn by 144 about the centre
H1=(Q(Fr(1,2)),O); H2=(Q(0,Fr(-1,4)),O)
h=M(Rl.c1,Rl.c2,sub(H2,Rl(H1)))
G=[idm,sig,h,sig@h]
print("isometries:",[m.iso() for m in G],"dets:",[m.det() for m in G])
# centre of the turn: solve (1-R)c=t
a,b,c,d=I-h.c1[0],O-h.c2[0],O-h.c1[1],I-h.c2[1]; D=(a*d-b*c).inv()
piv=((h.t[0]*d-b*h.t[1])*D,(a*h.t[1]-c*h.t[0])*D)
cart=lambda v:(-v[1].f()*math.sin(2*math.pi/5),v[0].f()+v[1].f()*math.cos(2*math.pi/5))
P=cart(piv); print("pivot exact",piv,"cart",P,"|c|",math.hypot(*P),"1/(4phi)",1/(4*F),"dir deg",math.degrees(math.atan2(P[1],P[0])))
print("|c|^2 exact",dot(piv,piv)," 1/(16phi^2)=",((p*p).inv()*Q(Fr(1,16))))
print("vertex directions",[round(math.degrees(math.atan2(cart(v)[1],cart(v)[0])),3) for v in V])
w=(sig@h)@(sig@h); print("turn-reflect twice: linear part is identity:",w.c1[0].eq(I) and w.c1[1].eq(O) and w.c2[0].eq(O) and w.c2[1].eq(I),"shift",w.t,"length",math.hypot(*cart(w.t)),"dir",math.degrees(math.atan2(cart(w.t)[1],cart(w.t)[0])))
w0=(sig@Rl)@(sig@Rl); print("same with the pivot at the centre: shift",w0.t)
h5=h@h@h@h@h; print("five turns = identity:",h5.t[0].eq(O) and h5.t[1].eq(O))
def load(P): return [[tuple(Q(*c) for c in v) for v in poly] for poly in P]
C=json.load(open(sys.argv[1])); S=load(C['convex_pieces_Q_phi'])
def area(P):
    s=O
    for i in range(len(P)): s=s+cr(P[i],P[(i+1)%len(P)])
    return s
def convex(P):
    n=len(P); return all(cr(sub(P[(i+1)%n],P[i]),sub(P[(i+2)%n],P[(i+1)%n])).sg()>0 for i in range(n))
print("pieces",len(S),"all strictly convex, positive:",all(convex(P) for P in S))
t=O
for P in S: t=t+area(P)
print("4*area(S)",t*Q(4),"area(pentagon)",area(V),"equal",(t*Q(4)).eq(area(V)))
T=[]
for k,m in enumerate(G):
    for P in S:
        q=[m(v) for v in P]
        T.append((k,q if m.det().sg()>0 else q[::-1]))
inside=all(cr(sub(V[(i+1)%5],V[i]),sub(v,V[i])).sg()>=0 for _,P in T for v in P for i in range(5))
print("all copies inside the pentagon:",inside)
def sep(A,B):                 # some edge line of A has all of B on its outer side
    n=len(A)
    return any(all(cr(e,sub(v,A[i])).sg()<=0 for v in B) for i in range(n) for e in [sub(A[(i+1)%n],A[i])])
bb=[]
for _,P in T:
    c=[cart(v) for v in P]; bb.append((min(x for x,_ in c),max(x for x,_ in c),min(y for _,y in c),max(y for _,y in c)))
N=len(T); chk=bad=0; e=1e-9
for i in range(N):
    for j in range(i+1,N):
        x,y=bb[i],bb[j]
        if x[1]<y[0]-e or y[1]<x[0]-e or x[3]<y[2]-e or y[3]<x[2]-e: continue
        chk+=1
        if not(sep(T[i][1],T[j][1]) or sep(T[j][1],T[i][1])): bad+=1
print("pairs checked exactly",chk,"overlaps",bad)
# connectivity of one part
def comps(touch):
    par=list(range(len(S)))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for i in range(len(S)):
        for j in range(i+1,len(S)):
            x,y=bb[i],bb[j]
            if x[1]<y[0]-e or y[1]<x[0]-e or x[3]<y[2]-e or y[3]<x[2]-e: continue
            if touch(S[i],S[j]): par[f(i)]=f(j)
    return len({f(i) for i in range(len(S))})
def onseg(v,a,b):
    d=sub(b,a); w=sub(v,a)
    return cr(d,w).sg()==0 and dot(d,w).sg()>=0 and (dot(d,d)-dot(d,w)).sg()>=0
def pt(A,B): return any(onseg(v,B[i],B[(i+1)%len(B)]) for v in A for i in range(len(B))) or any(onseg(v,A[i],A[(i+1)%len(A)]) for v in B for i in range(len(A)))
def seg(A,B):
    for i in range(len(A)):
        a,b=A[i],A[(i+1)%len(A)]; d=sub(b,a)
        for k in range(len(B)):
            c,f=B[k],B[(k+1)%len(B)]
            if cr(d,sub(c,a)).sg()==0 and cr(d,sub(f,a)).sg()==0:
                s,u=dot(d,sub(c,a)),dot(d,sub(f,a)); L=dot(d,d)
                lo,hi=(s,u) if (u-s).sg()>=0 else (u,s)
                lo=lo if lo.sg()>0 else O; hi=hi if (L-hi).sg()>0 else L
                if (hi-lo).sg()>0: return True
    return False
print("components of one part, touching at a point allowed:",comps(pt)); print("components joined along an edge:",comps(seg))
