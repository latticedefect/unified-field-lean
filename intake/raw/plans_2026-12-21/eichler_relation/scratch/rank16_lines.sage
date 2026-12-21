# Quick test of RH.EichlerRelation.e8e8_eichler_line at p = 3: build the neighbour's roots from the theorem's
# description (old roots: roots of L with (1/2) r.u0 = 0 mod 3; new roots: z/3 with z in +-u0 + 3L and (1/2) z.z = 18)
# and check |roots| = 480 and whether the root system is connected (D16) or two E8's (E8 + E8).
from itertools import product, combinations
words = set()
for a in product([0, 1], repeat=3):
    for b in [0, 1]:
        words.add(tuple((sum(a[k]*((x >> k) & 1) for k in range(3)) + b) % 2 for x in range(8)))
words = sorted(words)
def shell8(nn):     # vectors of cA (Construction A of RM(1,3)) with x.x = nn, for nn <= 8
    out = []
    for c in words:
        sup = [i for i in range(8) if c[i]]
        for x in product(range(-3, 4), repeat=8):
            pass
        break
    return out
# enumerate cA vectors with x.x <= 8 directly: entries in {-2..2}, x mod 2 a word
E = {0: [], 4: [], 8: []}
for x in product(range(-2, 3), repeat=8):
    n2 = sum(t*t for t in x)
    if n2 in E and tuple(t % 2 for t in x) in words:
        E[n2].append(x)
print("E8 shells (x.x = 0, 4, 8):", [len(E[k]) for k in (0, 4, 8)])
Z8 = (0,)*8
def L16(nn):
    out = []
    for a in (0, 4, 8):
        b = nn - a
        if b in E:
            out += [x + y for x in E[a] for y in E[b]]
    return out
roots = L16(4)
small = L16(0) + L16(4) + L16(8)
def dot(x, y): return sum(s*t for s, t in zip(x, y))
def neighbour_roots(u0):
    old = [r for r in roots if (dot(r, u0) // 2) % 3 == 0]
    new = set()
    for sgn in (1, -1):
        for y in small:
            z = tuple(sgn*a + 3*b for a, b in zip(u0, y))
            if dot(z, z) == 36:
                new.add(tuple(QQ(t)/3 for t in z))
    return old, sorted(new)
def components(R):
    R = list(R); idx = {r: i for i, r in enumerate(R)}
    seen = [False]*len(R); comps = 0
    for s in range(len(R)):
        if seen[s]: continue
        comps += 1; stack = [s]; seen[s] = True
        while stack:
            a = stack.pop()
            for b in range(len(R)):
                if not seen[b] and dot(R[a], R[b]) != 0:
                    seen[b] = True; stack.append(b)
    return comps
for name, u0 in [("mixed line u0 = ((2,2,0^6), (2,0^7))", (2, 2) + (0,)*6 + (2,) + (0,)*7),
                 ("split line u0 = ((2,2,2,0^5), 0^8)", (2, 2, 2) + (0,)*5 + Z8)]:
    hiso = dot(u0, u0) // 2
    old, new = neighbour_roots(u0)
    R = [tuple(QQ(t) for t in r) for r in old] + new
    print(name, "| (1/2)u0.u0 =", hiso, "| old", len(old), "new", len(new), "total", len(R),
          "| components of the root graph:", components(R), "->", "D16" if components(R) == 1 else "E8+E8")
# scan mixed lines u0 = (v1, v2), v1, v2 nonzero mod 3, (1/2)u0.u0 = 0 mod 3
import random
random.seed(int(1))
reps = {2: E[4], 4: E[8]}
found = {}
for h1, h2 in [(2, 4), (4, 2)]:
    for trial in range(int(12)):
        v1 = random.choice(reps[h1]); v2 = random.choice(reps[h2])
        if all(t % 3 == 0 for t in v1) or all(t % 3 == 0 for t in v2): continue
        u0 = v1 + v2
        old, new = neighbour_roots(u0)
        R = [tuple(QQ(t) for t in r) for r in old] + new
        c = components(R)
        found.setdefault(c, 0); found[c] += 1
        if c == 1 and 'D16' not in found:
            found['D16'] = (u0, len(old), len(new))
print("mixed lines tried, by number of root components:", {k: v for k, v in found.items() if k != 'D16'})
print("a D16 line:", found.get('D16'))
