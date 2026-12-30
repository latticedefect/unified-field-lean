import json,sys,math,random,time,pickle
from fractions import Fraction as Fr
sys.setrecursionlimit(10000)
TA=(5**.5-1)/2; S=math.sin(2*math.pi/5)
# exact Z[tau]/Q(tau) as pairs, tau^2=1-tau
def mul(x,y): return (x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def inv(x):
    n=x[0]*x[0]-x[0]*x[1]-x[1]*x[1]; return (Fr(x[0]-x[1])/n,Fr(-x[1])/n)
def pos(x):
    u,v=2*x[0]-x[1],x[1]
    if u>=0: return (u+v>0) if v>=0 else 5*v*v<u*u
    return u*u<5*v*v if v>=0 else False
def nn(x): return x==(0,0) or pos(x)
def fl(x): return x[0]+x[1]*TA
def det(u,v): return sub(mul(u[0],v[1]),mul(u[1],v[0]))
def psub(u,v): return (sub(u[0],v[0]),sub(u[1],v[1]))
def side(a,b,c): return det(psub(b,a),psub(c,a))
def rot(w): p,q=w; return ((-q[0],-q[1]),(p[0]+q[1],p[1]+q[0]-q[1]))
def refl(w): p,q=w; return ((p[0]+q[1],p[1]+q[0]-q[1]),(-q[0],-q[1]))
CEN=((0,0),(0,2))
def turn(w):
    r=rot(rot(psub(w,CEN))); return (add(CEN[0],r[0]),add(CEN[1],r[1]))
TR=[lambda w:w,turn,refl,lambda w:refl(turn(w))]
def area(p):
    s=(0,0)
    for i in range(len(p)): s=add(s,det(p[i],p[(i+1)%len(p)]))
    return s
def orient(p): return p[::-1] if not nn(area(p)) else p
PENT=[((8,0),(0,0))]
for _ in range(4): PENT.append(rot(PENT[-1]))
def cart(w): return ((fl(w[0])+fl(w[1])*TA/2)/8, fl(w[1])*S/8)
raw=json.load(open(sys.argv[1]))['port']
def conv(x):
    a,b=Fr(x[0]),Fr(x[1]); u,v=8*(a+b),8*b; assert u.denominator==1 and v.denominator==1; return (int(u),int(v))
atoms=[[(conv(v[0]),conv(v[1])) for v in p] for p in raw]
# drop exactly straight corners
def clean(p):
    ch=True
    while ch:
        ch=False
        for i in range(len(p)):
            if side(p[i-1],p[i],p[(i+1)%len(p)])==(0,0): p=p[:i]+p[i+1:]; ch=True; break
    return p
atoms=[orient(clean(p)) for p in atoms]
cells=[orient([t(w) for w in p]) for t in TR for p in atoms]
CF=[[cart(w) for w in c] for c in cells]
print('atoms',len(atoms),'cells',len(cells),flush=True)
E=1e-9
def fside(a,b,x): return (b[0]-a[0])*(x[1]-a[1])-(b[1]-a[1])*(x[0]-a[0])
def clip(poly,a,b):    # keep left side; edges carry labels: poly=list of (pt,label of edge pt->next)
    n=len(poly); v=[fside(a,b,p[0]) for p in poly]; out=[]
    return v
def cutregion(R,a,b,lab):
    # R list of (point,label): label is the ctx line of the edge leaving the point.  returns part with side>=0
    v=[fside(a,b,p) for p,_ in R]; n=len(R); out=[]
    for i in range(n):
        p,l=R[i]; j=(i+1)%n; q=R[j][0]
        if v[i]>=-E:
            if v[i]<=E and v[j]<-E: out.append((p,lab))
            elif v[j]<-E:
                out.append((p,l)); t=v[i]/(v[i]-v[j]); out.append(((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])),lab))
            else: out.append((p,l))
        elif v[j]>E:
            t=v[i]/(v[i]-v[j]); out.append(((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])),l))
    return out
def farea(P): return sum(P[i][0]*P[(i+1)%len(P)][1]-P[(i+1)%len(P)][0]*P[i][1] for i in range(len(P)))/2 if len(P)>2 else 0
def clipf(P,a,b):
    v=[fside(a,b,p) for p in P]
    if min(v)>=-E: return P
    if max(v)<=E: return []
    out=[];n=len(P)
    for i in range(n):
        p,q=P[i],P[(i+1)%n]
        if v[i]>=-E: out.append(p)
        if (v[i]>E and v[(i+1)%n]<-E) or (v[i]<-E and v[(i+1)%n]>E):
            t=v[i]/(v[i]-v[(i+1)%n]); out.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
    return out
def meet(l,m):     # exact grid point of two lines or None
    (a,b),(c,d)=l,m; u,w=psub(b,a),psub(d,c); D=det(u,w)
    if D==(0,0): return None
    t=mul(det(psub(c,a),w),inv(D)); r=[]
    for k in(0,1):
        x=add(a[k],mul(t,u[k]))
        if Fr(x[0]).denominator!=1 or Fr(x[1]).denominator!=1: return None
        r.append((int(x[0]),int(x[1])))
    return tuple(r)
def align(ctx,idx,u,v):
    A,B=ctx[idx]; w,z=psub(v,u),psub(B,A)
    assert side(A,B,u)==(0,0)
    k=0 if z[0]!=(0,0) else 1
    r=mul(w[k],inv(z[k])); d=math.lcm(Fr(r[0]).denominator,Fr(r[1]).denominator); n=(int(r[0]*d),int(r[1]*d))
    assert pos(n) and all(mul((d,0),w[i])==mul(n,z[i]) for i in(0,1)); return (idx,d,n)
def fan(u,c):
    for f in range(1,len(c)-1):
        if nn(side(c[f],c[f+1],u)) and nn(side(c[f+1],c[0],u)) and nn(side(c[0],c[f],u)): return f
    return None
stat=dict(split=0,leaf=0,surv=0,stuck=0)
def build(ctx,R,items,surv,depth):
    # ctx oldest first here; index is converted at the leaf.  items: (cell,clipped)
    stat['surv']+=len(surv)
    if len(items)==1:
        o=items[0][0]; c=cells[o]; labs=sorted(set(l for _,l in R))
        best=None
        ctr=(sum(p[0] for p,_ in R)/len(R),sum(p[1] for p,_ in R)/len(R))
        allabs=labs if len(labs)>=3 else labs
        for i in range(len(allabs)):
            for j in range(i+1,len(allabs)):
                for k in range(j+1,len(allabs)):
                    L=[ctx[allabs[i]],ctx[allabs[j]],ctx[allabs[k]]]
                    P=[meet(L[0],L[1]),meet(L[1],L[2]),meet(L[2],L[0])]
                    if None in P: continue
                    # vertex P[0]=L0^L1, P[1]=L1^L2, P[2]=L2^L0 ; edges P2->P0 on L0, P0->P1 on L1, P1->P2 on L2
                    T=P; idx=[allabs[j],allabs[k],allabs[i]]
                    s=side(*T)
                    if s==(0,0): continue
                    if not pos(s): T=[P[0],P[2],P[1]]; idx=[allabs[i],allabs[k],allabs[j]]
                    f=[fan(u,c) for u in T]
                    if None in f: continue
                    n=len(ctx)
                    try: ea=[align(ctx,idx[0],T[0],T[1]),align(ctx,idx[1],T[1],T[2]),align(ctx,idx[2],T[2],T[0])]
                    except AssertionError: continue
                    stat['leaf']+=1
                    return ('L',o,T,[(n-1-e[0],e[1],e[2]) for e in ea],f)
        # split the region further along a line through two grid points inside the owner
        cand=[]
        pts=[]
        for q in range(len(R)):
            g=meet(ctx[R[q-1][1]],ctx[R[q][1]])
            if g is not None: pts.append(g)
        pts+= [w for w in c if all(fside(cart(ctx[l][0]),cart(ctx[l][1]),cart(w))>-E for l in labs)]
        for i in range(len(pts)):
            for j in range(len(pts)):
                if i!=j and pts[i]!=pts[j]: cand.append((pts[i],pts[j]))
        random.shuffle(cand)
        if len(cand)<3 or depth>60:
            cand+=[(c[i],c[j]) for i in range(len(c)) for j in range(i)]
        tot=farea([p for p,_ in R]); sc=[]
        for a,b in cand[:60]:
            l=farea(clipf([p for p,_ in R],cart(a),cart(b)))
            if l>1e-10 and tot-l>1e-10: sc.append((abs(l-tot/2),a,b))
        if not sc: stat['stuck']+=1; return ('X',o,labs)
        _,a,b=min(sc,key=lambda t:t[0])
    else:
        cl={}
        pool=[]
        for o,P in items:
            c=cells[o]
            for i in range(len(c)): pool.append((c[i],c[(i+1)%len(c)]))
        random.shuffle(pool); sc=None; seen=set()
        for a,b in pool[:70 if len(items)>30 else 200]:
            fa,fb=cart(a),cart(b); nl=nr=cut=0
            for o,P in items:
                v=[fside(fa,fb,p) for p in P]; L_=max(v)>1e-8; R_=min(v)<-1e-8
                nl+=L_; nr+=R_; cut+=L_ and R_
            if nl==0 or nr==0: continue
            s=cut*3.0+abs(nl-nr)*(.35 if len(items)>12 else .8)
            if sc is None or s<sc[0]: sc=(s,a,b)
        if sc is None: raise SystemExit(('no split',len(items)))
        _,a,b=sc
    fa,fb=cart(a),cart(b); lab=len(ctx); stat['split']+=1
    def part(x,y,fx,fy):
        c2=ctx+[(x,y)]
        R2=cutregion(R,fx,fy,lab)
        it=[]
        for o,P in items:
            Q=clipf(P,fx,fy)
            if farea(Q)>1e-11: it.append((o,Q))
        sv=[o for o in surv if any(not nn(side(y,x,w)) for w in cells[o])]
        return build(c2,R2,it,sv,depth+1)
    return ('S',a,b,part(a,b,fa,fb),part(b,a,fb,fa))
ctx0=[(PENT[i],PENT[(i+1)%5]) for i in range(5)][::-1]   # Lean's initial list is newest-first
best=None; t0=time.time(); seed=int(sys.argv[3])
while best is None or time.time()-t0<float(sys.argv[4]):
    random.seed(seed); seed+=1000
    stat.update(split=0,leaf=0,surv=0,stuck=0)
    R=[(cart(PENT[i]),4-i) for i in range(5)]
    T=build(ctx0,R,[(i,CF[i]) for i in range(len(cells))],list(range(len(cells))),0)
    k=(stat['stuck'],stat['surv'])
    if best is None or k<best[0]: best=(k,dict(stat),T); print(best[1],round(time.time()-t0,1),flush=True)
pickle.dump((atoms,cells,best[2],best[1]),open(sys.argv[2],'wb'))
