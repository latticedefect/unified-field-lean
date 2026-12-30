import math,sys,time
from fractions import Fraction as Fr
from collections import defaultdict,deque
PH=(1+5**.5)/2
class Q:
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __neg__(s): return Q(-s.a,-s.b)
    def __mul__(s,o):
        t=s.b*o.b; return Q(s.a*o.a+t,s.a*o.b+s.b*o.a+t)
    def inv(s):
        n=s.a*s.a+s.a*s.b-s.b*s.b; return Q((s.a+s.b)/n,-s.b/n)
    def z(s): return s.a==0 and s.b==0
    def f(s): return float(s.a)+float(s.b)*PH
    def key(s): return (s.a,s.b)
O,I=Q(0),Q(1); p=Q(0,1)
V=[(I,O),(O,I),(O-I,p-I),(I-p,I-p),(p-I,O-I)]
# affine maps as (m00,m01,m10,m11,t0,t1)
def app(m,v): return (m[0]*v[0]+m[1]*v[1]+m[4],m[2]*v[0]+m[3]*v[1]+m[5])
def comp(m,n):
    t=app(m,(n[4],n[5])); return (m[0]*n[0]+m[1]*n[2],m[0]*n[1]+m[1]*n[3],m[2]*n[0]+m[3]*n[2],m[2]*n[1]+m[3]*n[3],t[0],t[1])
def inv(m):
    d=(m[0]*m[3]-m[1]*m[2]).inv(); a,b,c,e=m[3]*d,-(m[1]*d),-(m[2]*d),m[0]*d
    return (a,b,c,e,-(a*m[4]+b*m[5]),-(c*m[4]+e*m[5]))
ID=(I,O,O,I,O,O); SG=(I,p-I,O,O-I,O,O)
R=(O-I,I-p,p-I,I-p,O,O)
H1=(Q(Fr(1,2)),O); H2=(Q(0,Fr(-1,4)),O); r=app(R,H1)
H=(R[0],R[1],R[2],R[3],H2[0]-r[0],H2[1]-r[1]); HI=inv(H)
def norm(l):
    f=l[0] if not l[0].z() else l[1]; f=f.inv(); return (l[0]*f,l[1]*f,l[2]*f)
def lkey(l): return tuple(x.key() for x in l)
def through(u,v):
    a=u[1]-v[1]; b=v[0]-u[0]; return norm((a,b,-(a*u[0]+b*u[1])))
def push(m,l):   # image line under m : l(m^-1 x)
    n=inv(m); return norm((l[0]*n[0]+l[1]*n[2],l[0]*n[1]+l[1]*n[3],l[0]*n[4]+l[1]*n[5]+l[2]))
base=[through(V[i],V[(i+1)%5]) for i in range(5)]+[norm((O,I,O))]
def closure(lines,k,maps=(SG,H,HI)):
    D={lkey(l):l for l in lines}; new=list(D.values())
    for _ in range(k):
        nn=[]
        for l in new:
            for m in maps:
                q=push(m,l)
                if lkey(q) not in D: D[lkey(q)]=q; nn.append(q)
        new=nn
    return list(D.values())
S72,C72=math.sin(2*math.pi/5),math.cos(2*math.pi/5)
def cart(a,b): return (-b*S72,a+b*C72)
