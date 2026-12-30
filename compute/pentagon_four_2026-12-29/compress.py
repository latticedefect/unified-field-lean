import sys; sys.path.insert(0,sys.path[0])
from arr import *
import pickle,random
k,cells,UL,keys=pickle.load(open(sys.argv[1],'rb')); T0=time.time(); LIM=float(sys.argv[2])
# exact vertices: snap each float vertex to an exact intersection of two arrangement lines
LQ=[tuple(Q(*x) for x in l) for l in keys]
def kf(q): return (round(q[0],7),round(q[1],7))
ids={}
for c in cells:
    for q in c: ids.setdefault(kf(q),len(ids))
ex={}
for q,i in ids.items():
    on=[j for j,L in enumerate(UL) if abs(L[0]*q[0]+L[1]*q[1]+L[2])<1e-7]
    a=LQ[on[0]]
    for j in on[1:]:
        b=LQ[j]; d=a[0]*b[1]-a[1]*b[0]
        if not d.z(): break
    else: raise SystemExit('no crossing')
    d=d.inv(); ex[i]=((a[1]*b[2]-b[1]*a[2])*d,(b[0]*a[2]-a[0]*b[2])*d)
pos={i:q for q,i in ids.items()}
den=max(max(x.a.denominator,x.b.denominator) for v in ex.values() for x in v); print('cells',len(cells),'vertices',len(ex),'largest denominator',den)
def cr(a,b,c): 
    a,b,c=pos[a],pos[b],pos[c]; return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
P0=[[ids[kf(q)] for q in c] for c in cells]
P0=[p if sum(cr(p[0],p[i],p[i+1]) for i in range(1,len(p)-1))>0 else p[::-1] for p in P0]
def merge(a,b):   # share an edge u->v in a, v->u in b (after dropping straight vertices this needs equal edges)
    ea={(a[i],a[(i+1)%len(a)]):i for i in range(len(a))}
    for j in range(len(b)):
        e=(b[(j+1)%len(b)],b[j])
        if e in ea:
            i=ea[e]; r=a[i+1:]+a[:i+1]          # starts at v ... ends at u
            s=b[j+1:]+b[:j+1]                   # starts at u ... ends at v
            m=r+s[1:-1]
            n=len(m); keep=[]
            for t in range(n):
                x=cr(m[t-1],m[t],m[(t+1)%n])
                if x<-1e-9: return None
                if x>1e-9: keep.append(m[t])
            return keep if len(keep)>=3 else None
    return None
best=None
while time.time()-T0<LIM:
    P=[p[:] for p in P0]; random.shuffle(P); alive=dict(enumerate(P)); nxt=len(P)
    # edge map
    def edges(p): return [(p[i],p[(i+1)%len(p)]) for i in range(len(p))]
    M={}
    for i,p in alive.items():
        for e in edges(p): M[e]=i
    ch=True
    while ch:
        ch=False; E_=list(M.items()); random.shuffle(E_)
        for (u,v),i in E_:
            if M.get((u,v))!=i: continue
            j=M.get((v,u))
            if j is None or j==i: continue
            m=merge(alive[i],alive[j])
            if m is None: continue
            for x in (i,j):
                for e in edges(alive[x]): M.pop(e,None)
                del alive[x]
            alive[nxt]=m
            for e in edges(m): M[e]=nxt
            nxt+=1; ch=True
    R=list(alive.values()); s=(len(R),sum(len(p) for p in R))
    if best is None or s<best[0]: best=(s,R)
print('convex pieces',best[0][0],'corners',best[0][1],'triangles',best[0][1]-2*best[0][0])
SH=comp(SG,H)
out=[[app(SH,ex[i]) for i in p][::-1] for p in best[1]]
den=max(max(x.a.denominator,x.b.denominator) for p in out for v in p for x in v); print('denominator after moving to the port frame',den)
json=[[[[str(x.a),str(x.b)] for x in v] for v in p] for p in out]
import json as J; J.dump({'convex_pieces_Q_phi':[[[[str(x.a),str(x.b)] for x in ex[i]] for i in p] for p in best[1]],'port':json},open(sys.argv[3],'w'))
