"""Quick test (not a receipt): the energy terms of arXiv:2612.30255 eq. 4.15 as walls of the eleven-dimensional billiard.
Ten scale factors L_i = exp(-b_i): three of space, then x y u v f w z. A term of energy density rho has det(g) rho = exp(-2 w.b).
Form on walls (inverse DeWitt metric in ten dimensions): (w|w') = sum w w' - (sum w)(sum w')/9."""
from fractions import Fraction as Fr
from itertools import product
N = ['s1','s2','s3','x','y','u','v','f','w','z']; ix = {n:i for i,n in enumerate(N)}
def wall(**p):  # density = prod L^(-2 p): det(g) = exp(-2 sum b)
    w = [Fr(1)]*10
    for k,e in p.items(): w[ix[k]] -= Fr(e)
    return w
ip = lambda a,b: sum(s*t for s,t in zip(a,b)) - sum(a)*sum(b)/9
T = {'curvature F^2/(XY)^2': wall(x=1,y=1,f=-1), 'sourced flux 1/(UVFZ)^2': wall(u=1,v=1,f=1,z=1),
     'flux n1 1/(XVWZ)^2': wall(x=1,v=1,w=1,z=1), 'flux n2 1/(YUWZ)^2': wall(y=1,u=1,w=1,z=1),
     'flux g 1/(XYFZ)^2': wall(x=1,y=1,f=1,z=1), 'OM5 tension 1/(XYUVZ)': wall(x=Fr(1,2),y=Fr(1,2),u=Fr(1,2),v=Fr(1,2),z=Fr(1,2)),
     'E8 wall 1/(Z X^2 U^2)': wall(x=1,u=1,z=Fr(1,2)), 'wall b 1/(Z X^2 Y^2)': wall(x=1,y=1,z=Fr(1,2)),
     'exact flux 1/(XYWZ)^2': wall(x=1,y=1,w=1,z=1)}
K = list(T)
for a in K: print(f"{a:26s} {[str(t) for t in T[a]]} norm {ip(T[a],T[a])}  sum/3 {sum(T[a])/3}")
print('\nGram matrix'); [print(f"{a:26s}", [str(ip(T[a],T[b])) for b in K]) for a in K]
g, m = T[K[0]], T[K[1]]; d = [s+t for s,t in zip(g,m)]
print('\ncurvature + sourced flux =', [str(t) for t in d], 'norm', ip(d,d), ' tension is half of it:', [t/2 for t in d]==T[K[5]])
S = {'d_x (u over x)': ('x','u'), 'd_y (v over y)': ('y','v'), 'd_w (f over w)': ('f','w')}
for n,(p,q) in S.items():
    r = [Fr(0)]*10; r[ix[q]] += 1; r[ix[p]] -= 1; print(n, 'symmetry root norm', ip(r,r), 'with', [str(ip(r,T[k])) for k in K[:5]])
