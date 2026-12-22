# quick test 1: a fixed-point-free pairing of the code coordinates that maps each code to itself (so the signed quarter turn J keeps
# Construction A);  quick test 2: E8 roots under exp(theta J);  quick test 3: the light loop r1 -> r2 -> r1, rotation -2a int P^m/X.
import re, math, itertools
src=open('Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean').read()
def gen(name):
    b=src.split('def '+name+' :')[1].split('!![')[1].split(']')[0]; return [[int(t) for t in re.findall(r'\d',r)] for r in b.split(';')]
def span(G):
    B=[]
    for r in G:
        v=int(''.join(map(str,r)),2)
        for b in B: v=min(v,v^b)
        if v: B.append(v)
    return B
def inside(B,r):
    v=int(''.join(map(str,r)),2)
    for b in B: v=min(v,v^b)
    return v==0
pair=lambda n:[i^1 for i in range(n)]
psl=[23 if x==0 else (-pow(x,-1,23))%23 for x in range(23)]+[0]
for name,cands in (('hamGen',{'pairs':pair(8)}),('d16Gen',{'pairs':pair(16)}),('golayGen',{'pairs':pair(24),'x->-1/x mod 23':psl})):
    G=gen(name); B=span(G)
    for nm,s in cands.items():
        ok=all(inside(B,[r[s[i]] for i in range(len(r))]) for r in G); ff=all(s[i]!=i and s[s[i]]==i for i in range(len(s)))
        print(name,len(G),'x',len(G[0]),nm,'fixed-point free involution',ff,' code kept',ok)
B=span(gen('hamGen')); words={w for w in itertools.product((0,1),repeat=8) if inside(B,w)}
roots=[y for y in itertools.product(range(-2,3),repeat=8) if sum(t*t for t in y)==4 and tuple(t%2 for t in y) in words]
J=lambda y:[(-y[i^1] if i%2==0 else y[i^1]) for i in range(8)]
R=set(roots); print('E8 roots',len(R),' J keeps them',all(tuple(J(y)) in R for y in R))
good=[]
for t in range(0,360):
    c,s=math.cos(math.radians(t)),math.sin(math.radians(t))
    if all(all(abs(v-round(v))<1e-9 for v in [c*p+s*q for p,q in zip(y,J(y))]) and tuple(round(c*p+s*q) for p,q in zip(y,J(y))) in R for y in roots[:60]): good.append(t)
print('angles (degrees) keeping the roots:',good)
m,r0=3,0.5; a=math.sqrt(7)/2; mu=32.0
P=lambda r:r*r+a*a; X=lambda r:P(r)**(m+1)-mu*r; print('d=10: X(r0)=',X(r0),' |w|^2 at r0:',P(r0))
def turn(r1,r2,N=4000):   # substitution in log(r-r0)
    lo,hi=math.log(r2-r0),math.log(r1-r0); h=(hi-lo)/N; f=lambda u:P(r0+math.exp(u))**m/X(r0+math.exp(u))*math.exp(u)
    return -2*a*h/3*(f(lo)+f(hi)+sum((4 if i%2 else 2)*f(lo+i*h) for i in range(1,N)))
r1=1.5; print('turn from r1=1.5:',[(r2,round(math.degrees(turn(r1,r2)),2)) for r2 in (1.2,0.9,0.7,0.6,0.55,0.51,0.501)])
for k in (1,2,3,4,8):
    lo,hi=r0+1e-9,r1-1e-9
    for _ in range(60):
        mid=(lo+hi)/2
        if turn(r1,mid,400)<-k*math.pi/2: lo=mid
        else: hi=mid
    print(' quarter turns',k,' turning radius',round(hi,6))
