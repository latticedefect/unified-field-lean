import sys; sys.path.insert(0,sys.path[0])
from arr import *
import numpy as np, pickle, random
from pysat.solvers import Cadical153, Solver
k=int(sys.argv[1]); tlim=float(sys.argv[2]); t0=time.time()
MAPS=(SG,H,HI) if len(sys.argv)<4 or sys.argv[3]=="g" else (SG,H,HI,R,inv(R)); LS=closure(base,k,MAPS); LS=[l for l in LS if min(l[0].f()*v[0].f()+l[1].f()*v[1].f()+l[2].f() for v in V)<1e-9 and max(l[0].f()*v[0].f()+l[1].f()*v[1].f()+l[2].f() for v in V)>-1e-9]; fl=[tuple(x.f() for x in l) for l in LS]
# scale to unit normals in cartesian
def un(l):
    # l0*a+l1*b+l2 with a = y + x*C/S, b=-x/S
    nx=(l[0]*C72-l[1])/S72; ny=l[0]; n=math.hypot(nx,ny); return (nx/n,ny/n,l[2]/n)
UL=[un(l) for l in fl]
vc=[cart(v[0].f(),v[1].f()) for v in V]
E=1e-9
def split(poly,L):
    vals=[L[0]*x+L[1]*y+L[2] for x,y in poly]
    if min(vals)>-E or max(vals)<E: return None
    A,Bp=[],[]
    n=len(poly)
    for i in range(n):
        p1,v1=poly[i],vals[i]; p2,v2=poly[(i+1)%n],vals[(i+1)%n]
        if v1>-E: A.append(p1)
        if v1<E: Bp.append(p1)
        if (v1>E and v2<-E) or (v1<-E and v2>E):
            t=v1/(v1-v2); q=(p1[0]+t*(p2[0]-p1[0]),p1[1]+t*(p2[1]-p1[1])); A.append(q); Bp.append(q)
    return A,Bp
def area(P): return sum(P[i][0]*P[(i+1)%len(P)][1]-P[(i+1)%len(P)][0]*P[i][1] for i in range(len(P)))/2
def arrange(lines):
    cells=[vc]
    for L in lines:
        out=[]
        for c in cells:
            s=split(c,L)
            if s is None: out.append(c)
            else: out+=s
        cells=out
    return cells
def fm(m):
    return tuple(x.f() for x in m)
def capp(m,pt):
    b=-pt[0]/S72; a=pt[1]-b*C72
    return cart(m[0]*a+m[1]*b+m[4],m[2]*a+m[3]*b+m[5])
fS,fH,fHI=fm(SG),fm(H),fm(HI)
cen=lambda P:(sum(x for x,_ in P)/len(P),sum(y for _,y in P)/len(P))
C=arrange(UL)
SEED=int(sys.argv[4]) if len(sys.argv)>4 else 0
random.seed(SEED); random.shuffle(C)
arr=np.array(UL)
def sig(pt): return tuple((arr[:,0]*pt[0]+arr[:,1]*pt[1]+arr[:,2]>0).tolist())
idx={sig(cen(c)):i for i,c in enumerate(C)}
assert len(idx)==len(C)
hs=[un(tuple(x.f() for x in push(m,l))) for l in LS for m in (H,)]
sh=[un(tuple(x.f() for x in push(SG,push(H,l)))) for l in LS]
seen={}; 
for L in UL+hs+sh:
    s=1 if (L[0]>1e-9 or (abs(L[0])<1e-9 and L[1]>0)) else -1
    seen[tuple(round(s*x,7)+0.0 for x in L)]=L
Fc=arrange(list(seen.values()))
inP=lambda pt:all((vc[(i+1)%5][0]-vc[i][0])*(pt[1]-vc[i][1])-(vc[(i+1)%5][1]-vc[i][1])*(pt[0]-vc[i][0])>0 for i in range(5))
print('lines',len(UL),'cells',len(C),'fine',len(Fc),round(time.time()-t0,1),flush=True)
cl=set(); units=set()
for c in Fc:
    x=cen(c); xs=capp(fS,x)
    vs=[idx[sig(x)]+1,idx[sig(xs)]+1]
    y=capp(fHI,x); z=capp(fHI,xs)
    if inP(y): vs.append(idx[sig(y)]+1)
    if inP(z): vs.append(idx[sig(z)]+1)
    if not inP(capp(fH,x)): units.add(-(idx[sig(x)]+1))
    cl.add(tuple(sorted(vs)))
clauses=[[u] for u in units]
for vs in cl:
    clauses.append(sorted(set(vs)))
    for i in range(len(vs)):
        for j in range(i+1,len(vs)): clauses.append([-vs[i],-vs[j]])
s=Solver(name='cadical195',bootstrap_with=clauses)
print('rows',len(cl),'sat',s.solve(),round(time.time()-t0,1),flush=True)
# adjacency at points (incl. T contacts)
def key(q): return (round(q[0],7),round(q[1],7))
vm=defaultdict(set)
for i,c in enumerate(C):
    for q in c: vm[key(q)].add(i)
adj=[set() for _ in C]
for q,o in vm.items():
    for i in o: adj[i]|=o     # full line arrangement: every vertex is a vertex of all the cells round it
def comps(sel):
    S=set(sel); out=[]
    while S:
        a=S.pop(); q=[a]; K={a}
        while q:
            u=q.pop()
            for v in adj[u]:
                if v in S: S.discard(v); K.add(v); q.append(v)
        out.append(K)
    return out

# ---- exchanges from a known connected solution
SEEDR=int(sys.argv[6]); START=sys.argv[5]; OUT=sys.argv[7]; 
import pickle
random.seed(SEEDR); np.random.seed(SEEDR)
old=pickle.load(open(START,'rb'))[1]
cur=set(idx[sig(cen(c))] for c in old)
# edges between cells, with lengths
em=defaultdict(list)
for i,c in enumerate(C):
    n=len(c)
    for a in range(n):
        u,v=key(c[a]),key(c[(a+1)%n]); em[(min(u,v),max(u,v))].append(i)
nb=[[] for _ in C]
for (u,v),o in em.items():
    w=1.0+2.0*math.hypot(u[0]-v[0],u[1]-v[1])
    if len(o)==2: nb[o[0]].append((o[1],w)); nb[o[1]].append((o[0],w))
def cost(S): return sum(w for i in S for j,w in nb[i] if j not in S)
g=Solver(name='glucose4',bootstrap_with=clauses)
def conn(S):
    S=set(S); a=next(iter(S)); q=[a]; K={a}
    while q:
        u=q.pop()
        for v in adj[u]:
            if v in S and v not in K: K.add(v); q.append(v)
    return len(K)==len(S)
assert conn(cur)
ro=[[] for _ in C]; rows=[sorted(set(v-1 for v in vs)) for vs in cl]
for r,vs in enumerate(rows):
    for v in vs: ro[v].append(r)
def ball(x,n):
    F={x}; q=deque([x])
    while q and len(F)<n:
        u=q.popleft()
        rs=ro[u][:]; random.shuffle(rs)
        for r in rs:
            for v in rows[r]:
                if v not in F and len(F)<n: F.add(v); q.append(v)
    return F
def assign(S): return [ (i+1) if i in S else -(i+1) for i in range(len(C))]
LAM=float(sys.argv[9]); cc=cost(cur); best=cc; bestS=set(cur); T=float(sys.argv[8]) if len(sys.argv)>8 else 1.5; t1=time.time(); tries=acc=0
g.set_phases(assign(cur))
while time.time()-t1<tlim:
    fr=(time.time()-t1)/tlim; temp=T*(1-fr)+0.02
    i=random.choice(tuple(cur)); 
    if random.random()<.5:
        o=[j for j,_ in nb[i] if j not in cur]
        if not o: continue
        a=[random.choice(o)+1]
    else:
        if all(j in cur for j,_ in nb[i]): continue
        a=[-(i+1)]
    tries+=1
    x=abs(a[0])-1; F=ball(x,random.choice((8,15,30,60,120)))
    a=a+[(j+1) if j in cur else -(j+1) for j in range(len(C)) if j not in F]
    g.conf_budget(300)
    if not g.solve_limited(assumptions=a): continue
    m=g.get_model(); new={j for j in range(len(C)) if m[j]>0}
    n=cost(new)+LAM*(len(comps(new))-1)
    ok1=(len(comps(new))==1)
    if n<=cc or random.random()<math.exp((cc-n)/temp):
        if True:
            cur=new; cc=n; acc+=1; g.set_phases(assign(cur))
            if ok1 and cc<best-1e-9: best=cc; bestS=set(cur)
pickle.dump((k,[C[i] for i in bestS],UL,[tuple(x.key() for x in l) for l in LS]),open(OUT,'wb'))
print(SEEDR,'tries',tries,'accepted',acc,'cost',round(best,1),'cells',len(bestS),flush=True)
