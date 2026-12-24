import itertools, random
def omul(x,y):
    x0,x1,x2,x3,x4,x5,x6,x7=x; y0,y1,y2,y3,y4,y5,y6,y7=y
    return (x0*y0-x1*y1-x2*y2-x3*y3-x4*y4-x5*y5-x6*y6-x7*y7,
     x0*y1+y0*x1+(x2*y3-x3*y2+x4*y5-x5*y4-x6*y7+x7*y6),
     x0*y2+y0*x2+(-x1*y3+x3*y1+x4*y6-x6*y4+x5*y7-x7*y5),
     x0*y3+y0*x3+(x1*y2-x2*y1+x4*y7-x7*y4-x5*y6+x6*y5),
     x0*y4+y0*x4+(-x1*y5+x5*y1-x2*y6+x6*y2-x3*y7+x7*y3),
     x0*y5+y0*x5+(x1*y4-x4*y1-x2*y7+x7*y2+x3*y6-x6*y3),
     x0*y6+y0*x6+(x1*y7-x7*y1+x2*y4-x4*y2-x3*y5+x5*y3),
     x0*y7+y0*x7+(-x1*y6+x6*y1+x2*y5-x5*y2+x3*y4-x4*y3))
def conj(x): return (x[0],)+tuple(-t for t in x[1:])
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def smul(x,y):
    a,b=x; c,d=y
    return (sub(omul(a,c),omul(conj(d),b)), add(omul(d,a),omul(b,conj(c))))
def E(k,s=1): return tuple(s if i==k else 0 for i in range(8))
Z=(0,)*8
def sed(i,s=1):  # basis element i in 0..15
    return (E(i,s),Z) if i<8 else (Z,E(i-8,s))
def sadd(x,y): return (add(x[0],y[0]),add(x[1],y[1]))
zero=(Z,Z)
found=[]
for i,j,k,l in itertools.product(range(1,16),repeat=4):
    if i<j and k<l:
        for s in (1,-1):
            x=sadd(sed(i),sed(j)); y=sadd(sed(k),sed(l,s))
            if smul(x,y)==zero: found.append((i,j,k,l,s))
print(len(found), found[:6])
R=lambda: tuple(random.randint(-5,5) for _ in range(8))
ok=True
for _ in range(300):
    x=(R(),R()); y=(R(),R())
    if smul(smul(x,y),x)!=smul(x,smul(y,x)): ok=False
print("sed flexible:",ok)
ok=True
for _ in range(300):
    x=(R(),R())
    if smul(smul(x,x),x)!=smul(x,smul(x,x)): ok=False
print("sed power-assoc x2x=xx2:",ok)
# norm multiplicative?
def n(x): return sum(t*t for t in x[0])+sum(t*t for t in x[1])
x=(R(),R()); y=(R(),R()); print("norm mult sample:", n(smul(x,y))==n(x)*n(y))
