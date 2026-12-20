# §11's Ad_t, t = -1/2(1 + e1 + e2 + e3), written in the tree's octonion table (RH.Connect.Octavians.Oct.mul, where
# {1, e1, e2, e3} is a quaternion line): is it an automorphism, of order 3, and does it permute the tree's 240 unit
# octavians Omega (doubled coordinates)?
import sys
h = QQ(1)/2
def mul(x, y):
    x0,x1,x2,x3,x4,x5,x6,x7 = x; y0,y1,y2,y3,y4,y5,y6,y7 = y
    return vector(QQ, [x0*y0 - x1*y1 - x2*y2 - x3*y3 - x4*y4 - x5*y5 - x6*y6 - x7*y7,
      x0*y1 + y0*x1 + (x2*y3 - x3*y2 + x4*y5 - x5*y4 - x6*y7 + x7*y6),
      x0*y2 + y0*x2 + (- x1*y3 + x3*y1 + x4*y6 - x6*y4 + x5*y7 - x7*y5),
      x0*y3 + y0*x3 + (x1*y2 - x2*y1 + x4*y7 - x7*y4 - x5*y6 + x6*y5),
      x0*y4 + y0*x4 + (- x1*y5 + x5*y1 - x2*y6 + x6*y2 - x3*y7 + x7*y3),
      x0*y5 + y0*x5 + (x1*y4 - x4*y1 - x2*y7 + x7*y2 + x3*y6 - x6*y3),
      x0*y6 + y0*x6 + (x1*y7 - x7*y1 + x2*y4 - x4*y2 - x3*y5 + x5*y3),
      x0*y7 + y0*x7 + (- x1*y6 + x6*y1 + x2*y5 - x5*y2 + x3*y4 - x4*y3)])
conj = lambda x: vector(QQ, [x[0]] + [-c for c in x[1:]])
# run from the repository root: sage intake/raw/plans_2026-12-20/lisi_triality/scratch/adt_tree_octavians.sage
import re
src = open('Definitions/Def_RH_Lattice_Octavians.lean').read()
i = src.index('def Omega : List (Oct ℤ) := ['); j = src.index(']', i + 30)
Om = [vector(QQ, [int(c) for c in m.split(',')]) for m in re.findall(r'⟨([-0-9, ]+)⟩', src[i:j])]
print("Omega size", len(Om))
S = set(tuple(v) for v in Om)
for name, t in [("t = -1/2(1+e1+e2+e3)", vector(QQ, [-h, -h, -h, -h, 0, 0, 0, 0])),
                ("t = -1/2(1+e1+e3+e5)", vector(QQ, [-h, -h, 0, -h, 0, -h, 0, 0]))]:
    Ad = lambda x: mul(mul(t, x), conj(t))
    E = [vector(QQ, [1 if i == j else 0 for i in range(8)]) for j in range(8)]
    A = matrix(QQ, [Ad(e) for e in E])
    aut = all(Ad(mul(x, y)) == mul(Ad(x), Ad(y)) for x, y in [(vector(QQ, [randint(-3, 3) for _ in range(8)]), vector(QQ, [randint(-3, 3) for _ in range(8)])) for _ in range(30)])
    t3 = mul(t, mul(t, t))
    pres = all(tuple(A.transpose()*v) in S for v in Om)   # Ad acts on coordinate vectors by A^T
    tunit = tuple(2*t) in S
    print(name, " t^3:", t3, " automorphism:", aut, " Ad^3 = 1:", A^3 == 1, " 2t in Omega:", tunit, " Ad permutes Omega:", pres)
    print(A)
