"""Witness tables for IcosianLevels.lean (quick test, then the tables the kernel checks).

Coordinates as in GoldenIcosian: a Q8 is four pairs (a, b) meaning (a + b phi)/2; mulRaw is the product of the doubled
values.  The 120 units are listed in the order of GoldenIcosian.units; the ten neighbours at 3 are 1 + u for the ten units
of trace 1 in RH.QueensKerr.nbrUnits.

F1: for every neighbour a and unit k there are a neighbour b = sig[a][k] and a unit v = vu[a][k] with
    mulRaw (nbr a) (unit k) = mulRaw (unit v) (nbr b); for each k, a -> sig[a][k] is a permutation.
F2: for every neighbour a there are b = tau[a] and a unit w = wu[a] with mulRaw (nbr b) (nbr a) = 6 (unit w)
    (doubled: the conjugate of a is w-times a neighbour); tau is a permutation.
"""
import json, sys

def cm(x, y):
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def neg(x): return (-x[0], -x[1])

def mulRaw(p, q):
    return (
        sub(sub(sub(cm(p[0], q[0]), cm(p[1], q[1])), cm(p[2], q[2])), cm(p[3], q[3])),
        sub(add(add(cm(p[0], q[1]), cm(p[1], q[0])), cm(p[2], q[3])), cm(p[3], q[2])),
        add(add(sub(cm(p[0], q[2]), cm(p[1], q[3])), cm(p[2], q[0])), cm(p[3], q[1])),
        add(sub(add(cm(p[0], q[3]), cm(p[1], q[2])), cm(p[2], q[1])), cm(p[3], q[0])),
    )

def cnj(p): return (p[0], neg(p[1]), neg(p[2]), neg(p[3]))
def sc(k, p): return tuple((k * z[0], k * z[1]) for z in p)

zero = (0, 0); one = (2, 0); hf = (1, 0); phiH = (0, 1); phiInvH = (-1, 1)
def sgn(s, z): return z if s else neg(z)
bools = [True, False]
type1 = [(one, zero, zero, zero), (neg(one), zero, zero, zero), (zero, one, zero, zero), (zero, neg(one), zero, zero),
         (zero, zero, one, zero), (zero, zero, neg(one), zero), (zero, zero, zero, one), (zero, zero, zero, neg(one))]
type2 = [(sgn(a, hf), sgn(b, hf), sgn(c, hf), sgn(d, hf)) for a in bools for b in bools for c in bools for d in bools]
evenPerms = [[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
type3 = []
for s in evenPerms:
    for s1 in bools:
        for s2 in bools:
            for s3 in bools:
                vals = [zero, sgn(s1, hf), sgn(s2, phiInvH), sgn(s3, phiH)]
                type3.append(tuple(vals[i] for i in s))
units = type1 + type2 + type3
assert len(units) == 120 and len(set(units)) == 120

nbrUnits = [((1,0),(1,0),(1,0),(1,0)), ((1,0),(1,0),(1,0),(-1,0)), ((1,0),(1,0),(-1,0),(1,0)), ((1,0),(1,0),(-1,0),(-1,0)),
            ((1,0),(1,-1),(0,0),(0,1)), ((1,0),(1,-1),(0,0),(0,-1)), ((1,0),(0,1),(1,-1),(0,0)), ((1,0),(0,1),(-1,1),(0,0)),
            ((1,0),(0,0),(0,1),(1,-1)), ((1,0),(0,0),(0,1),(-1,1))]
nbr = [(add(u[0], one), u[1], u[2], u[3]) for u in nbrUnits]

e1 = ((1, 0), zero, zero, zero)
# units: u * conj u = conj u * u = 4 (doubled), neighbours: 12
assert all(mulRaw(u, cnj(u)) == sc(4, e1) == mulRaw(cnj(u), u) for u in units)
assert all(mulRaw(a, cnj(a)) == sc(12, e1) == mulRaw(cnj(a), a) for a in nbr)

uidx = {u: k for k, u in enumerate(units)}
sig = [[None] * 120 for _ in range(10)]
vu = [[None] * 120 for _ in range(10)]
for a in range(10):
    for k in range(120):
        lhs = mulRaw(nbr[a], units[k])
        hits = [(b, v) for b in range(10) for v in range(120) if mulRaw(units[v], nbr[b]) == lhs]
        assert len(hits) == 1, (a, k, hits)
        sig[a][k], vu[a][k] = hits[0]
for k in range(120):
    assert sorted(sig[a][k] for a in range(10)) == list(range(10))

tau = [None] * 10; wu = [None] * 10
for a in range(10):
    hits = [(b, w) for b in range(10) for w in range(120) if mulRaw(nbr[b], nbr[a]) == sc(6, units[w])]
    assert len(hits) == 1, (a, hits)
    tau[a], wu[a] = hits[0]
assert sorted(tau) == list(range(10))

print("units closed under conj-inverse: ok; neighbours norm 3: ok")
print("F1 unique witnesses for all 1200 (a, k); each sig(., k) a permutation")
print("F2 tau =", tau, "w =", wu)
print("sig fixed by unit 0 (identity)?", all(sig[a][0] == a for a in range(10)))

def lean_rows(t): return "[" + ",\n    ".join("[" + ", ".join(map(str, r)) + "]" for r in t) + "]"
out = sys.argv[1] if len(sys.argv) > 1 else None
if out:
    with open(out, "w") as f:
        json.dump({"sig": sig, "vu": vu, "tau": tau, "wu": wu}, f)
    with open(out.replace(".json", ".lean.txt"), "w") as f:
        f.write("def sigTab : List (List ℕ) :=\n  " + lean_rows(sig) + "\n\n")
        f.write("def vuTab : List (List ℕ) :=\n  " + lean_rows(vu) + "\n\n")
        f.write("def tauTab : List ℕ := " + str(tau) + "\n\n")
        f.write("def wuTab : List ℕ := " + str(wu) + "\n")
