# Rational points of small height on the canonical model of LMFDB 24.96.3.iz.1 = Xns+(24). Usage: python3 xns24_points.py N
from math import gcd
def F(x,y,z):
    return (x**4-2*x**3*y-x**2*y**2+2*x*y**3+2*x**3*z-2*x**2*y*z-2*x*y**2*z+2*y**3*z-x**2*z**2+2*x*y*z**2+2*y**2*z**2-2*x*z**3+2*y*z**3)
N=int(__import__('sys').argv[1])
pts=set()
for z in range(0,N+1):
    for x in range(-N,N+1):
        for y in range(-N,N+1):
            if (x,y,z)==(0,0,0): continue
            if z==0 and (x<0 or (x==0 and y<0)): continue
            if gcd(gcd(x,y),z)!=1: continue
            if F(x,y,z)==0: pts.add((x,y,z))
print(sorted(pts))
