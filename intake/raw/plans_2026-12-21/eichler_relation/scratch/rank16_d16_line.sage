# Quick test, continued: a line of (E8+E8)/3 whose neighbour (old roots + new roots/3, as in
# RH.EichlerRelation.e8e8_eichler_line) is D16+. Classes of E8/3E8 with Q = (1/2)-norm/2: Q = 1 is 240 root classes
# plus 1920 classes of minimal (1/2)-norm 8; Q = 2 is 2160 classes of (1/2)-norm 4. The record's p = 3 count puts
# D16+ on the pairs (2160-orbit, 1920-orbit): v1 of (1/2)-norm 4, v2 of (1/2)-norm 8 in a non-root class.
from itertools import product
words = set()
for a in product([0, 1], repeat=3):
    for b in [0, 1]:
        words.add(tuple((sum(a[k]*((x >> k) & 1) for k in range(3)) + b) % 2 for x in range(8)))
E = {}
for c in words:
    choices = [[-3, -1, 1, 3] if c[i] else [-4, -2, 0, 2, 4] for i in range(8)]
    for x in product(*choices):
        n2 = sum(t*t for t in x)
        if n2 <= 20: E.setdefault(n2, []).append(x)
print("E8 shells x.x = 0..20:", {k: len(v) for k, v in sorted(E.items())})
def dot(x, y): return sum(s*t for s, t in zip(x, y))
def L16(nn):
    out = []
    for a in E:
        if nn - a in E: out += [x + y for x in E[a] for y in E[nn - a]]
    return out
roots = L16(4)
small = L16(0) + L16(4) + L16(8) + L16(12)
cls4 = set(tuple(t % 3 for t in x) for x in E[4])
v1 = E[8][0]
v2 = next(x for x in E[16] if tuple(t % 3 for t in x) not in cls4)
u0 = v1 + v2
print("v1 =", v1, " v2 =", v2, " (1/2)u0.u0 =", dot(u0, u0) // 2)
old = [r for r in roots if (dot(r, u0) // 2) % 3 == 0]
new = set()
for sgn in (1, -1):
    for y in small:
        z = tuple(sgn*a + 3*b for a, b in zip(u0, y))
        if dot(z, z) == 36: new.add(tuple(QQ(t)/3 for t in z))
R = [tuple(QQ(t) for t in r) for r in old] + sorted(new)
seen = [False]*len(R); comps = 0
for s in range(len(R)):
    if seen[s]: continue
    comps += 1; stack = [s]; seen[s] = True
    while stack:
        a = stack.pop()
        for b in range(len(R)):
            if not seen[b] and dot(R[a], R[b]) != 0: seen[b] = True; stack.append(b)
print("old", len(old), "new", len(new), "total", len(R), "| root-graph components:", comps, "->", "D16 (so D16+)" if comps == 1 else "E8+E8")
