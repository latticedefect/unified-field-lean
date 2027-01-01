# threshold of a point defect in the FCC crystal: 12 / (Watson integral), by the midpoint rule with Richardson
from math import cos,pi
def W(n):
    c=[cos(pi*(i+.5)/n) for i in range(n)]
    return sum(1/(3-a*b-b*d-d*a) for a in c for b in c for d in c)*3/n**3
w=[W(n) for n in (20,40,80)]
r=[2*w[1]-w[0],2*w[2]-w[1]]
print(w,r,'V_c',12/r[1])
