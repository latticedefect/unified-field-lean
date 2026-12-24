# trace by trace: cyclic even words up to shift by two (all periods), against SL2(Z) classes = sum over f of narrow class numbers
from sage.all import pari, divisors, ZZ
def tr(w):
    a,b,c,d=1,0,0,1
    for m in w: a,b,c,d=a*m+b,a,c*m+d,c
    return a+d
T=60; cnt={}
stack=[()]
while stack:
    w=stack.pop()
    for m in range(1,T+1):
        v=w+(m,); t=tr(v)
        if t>T: break
        stack.append(v)
        if len(v)%2==0 and v==min(v[i:]+v[:i] for i in range(0,len(v),2)): cnt[t]=cnt.get(t,0)+1
def narrow(D):
    h=int(pari(D).qfbclassno())
    # is there a unit of norm -1:  x^2 - D y^2 = -4
    u=pari(D).quadunit(); return h if int(u.norm())==-1 else 2*h
bad=[]
for t in range(3,T+1):
    D=t*t-4; tot=0
    for f in range(1,t):
        if D%(f*f)==0 and (D//(f*f))%4 in (0,1): tot+=narrow(D//(f*f))
    if tot!=cnt.get(t,0): bad.append((t,tot,cnt.get(t,0)))
print("traces 3..",T,"mismatches:",bad,"counts",[cnt[t] for t in range(3,15)])
