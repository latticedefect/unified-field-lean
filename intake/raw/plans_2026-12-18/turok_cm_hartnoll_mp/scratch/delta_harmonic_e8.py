# Quick test: Delta as the harmonic theta series of E8. P8 = sum_roots (r.x)^8 - c |x|^8, c fixed by harmonicity;
# theta_P(q) = sum_{x in E8} P8(x) q^{x.x/2} should be a multiple of Delta (weight 4 + 8 = 12, cusp form).
from fractions import Fraction
import itertools
def e8_vectors(maxnorm2):   # doubled coordinates y = 2x: all even or all odd, sum = 0 mod 4, |y|^2 = 4|x|^2 <= 4*maxnorm2
    out={}
    B=int((4*maxnorm2)**0.5)
    def rec(prefix,s2,par):
        if len(prefix)==8:
            if sum(prefix)%4==0:
                out.setdefault(s2,[]).append(tuple(prefix))
            return
        for v in range(-B,B+1):
            if v%2!=par: continue
            if s2+v*v>4*maxnorm2: continue
            rec(prefix+[v],s2+v*v,par)
    rec([],0,0); rec([],0,1)
    return out
vec=e8_vectors(10)
roots=vec[8]   # |y|^2 = 8  <=> |x|^2 = 2
assert len(roots)==240
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def I8(y):  # sum_r (r.x)^8 with x = y/2, r = r'/2: (r'.y/4)^8
    return sum(Fraction(dot(r,y),4)**8 for r in roots)
# harmonicity: Laplacian of sum_r (r.x)^8 = 56 sum_r |r|^2 (r.x)^6 = 112 sum_r (r.x)^6 ; Laplacian |x|^8 = 8*(8+6)|x|^6 = 112 |x|^6
# for E8 (a 7-design): sum_r (r.x)^6 = 240 * E[(r.x)^6] = 240 * |r|^6 |x|^6 * 15/(8*10*12) = 240*8*15/960 |x|^6 = 30*|x|^6? compute c numerically instead
import random
def lap_coeffs():
    # find c with Laplacian(I8 - c|x|^8)=0 by comparing on a random vector: Lap I8 = 112 sum_r (r.x)^6, Lap |x|^8 = 112|x|^6
    x=[random.randint(-5,5) for _ in range(8)]
    s6=sum(Fraction(dot(r,x),2)**6 for r in roots); n6=Fraction(dot(x,x))**3
    return s6/n6
c=lap_coeffs()
print('c =',c)
def P8(y):
    x2=Fraction(dot(y,y),4)
    return I8(y)-c*x2**4
tau=[0,1,-24,252,-1472,4830]
for n in range(1,6):
    S=sum(P8(y) for y in vec.get(8*n,[]))
    print(n, len(vec.get(8*n,[])), S, S/tau[n] if tau[n] else None)
