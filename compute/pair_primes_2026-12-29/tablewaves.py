"""The pairs test on the table's own waves: odd level-one Maass forms from the LMFDB (mirror_maass.py), a(n) for n <= 1000.
Usage: python3 -I tablewaves.py maass_mirror.json
First Hecke's rules are checked on the data; then for each rule of pairing the pooled means over all forms are compared with
a shuffled control (each prime paired with a random prime of the same form), which carries the data's own one-prime law."""
import json, math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pairs import chi
forms = json.load(open(sys.argv[1]))
N = min(len(f["a"]) for f in forms)
primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
print(f"{len(forms)} forms, r from {forms[0]['r']:.4f} to {forms[-1]['r']:.4f}; a(n) for n <= {N}; {len(primes)} primes; largest rigorous error {max(f['err'] for f in forms):.1e}")
# Hecke's rules
def a(f, n): return f["a"][n - 1]
mult = sq = ram = 0.0
for f in forms:
    for m in range(2, 32):
        for n in range(2, N // m + 1):
            if math.gcd(m, n) == 1 and m * n <= N: mult = max(mult, abs(a(f, m * n) - a(f, m) * a(f, n)))
    for p in primes:
        if p * p <= N: sq = max(sq, abs(a(f, p * p) - (a(f, p) ** 2 - 1)))
        if p * p * p <= N: sq = max(sq, abs(a(f, p ** 3) - (a(f, p) * a(f, p * p) - a(f, p))))
    ram = max(ram, max(abs(a(f, p)) for p in primes))
print(f"Hecke: max |a(mn) - a(m)a(n)| (coprime) {mult:.1e}; max |a(p^2) - a(p)^2 + 1|, |a(p^3) - a(p)a(p^2) + a(p)| {sq:.1e}; max |a(p)| {ram:.4f} (Ramanujan: 2)")
idx = {p: i for i, p in enumerate(primes)}
xs = [[a(f, p) for p in primes] for f in forms]
def ang(x): return math.acos(max(-1.0, min(1.0, x / 2)))
def measure(pairs):
    n = len(pairs)
    return n, sum(chi(1, u) * chi(1, v) for u, v in pairs) / n, sum(chi(2, u) * chi(2, v) for u, v in pairs) / n, sum(math.cos(ang(u) - ang(v)) for u, v in pairs) / n, sum((u * v) ** 4 for u, v in pairs) / n
def rule(name, sel):
    pr = [(x[i], x[j]) for x in xs for i, j in sel]
    rnd = random.Random(7); ctrl = []
    for x in xs:
        for i, j in sel: ctrl.append((x[i], x[rnd.randrange(len(primes))]))
    n, c11, c22, cd, m4 = measure(pr); _, k11, k22, kd, k4 = measure(ctrl)
    se = 1 / math.sqrt(n)
    print(f"{name:22s} pairs {n:6d}  C11 {c11:+.4f} (ctrl {k11:+.4f})  C22 {c22:+.4f} (ctrl {k22:+.4f})  +-{se:.4f}   cos(dtheta) {cd:.4f} (ctrl {kd:.4f})   m4 {m4:.2f} (ctrl {k4:.2f})")
allx = [v for x in xs for v in x]
print(f"one prime, pooled: <chi1> {sum(allx)/len(allx):+.4f} <chi2> {sum(chi(2,v) for v in allx)/len(allx):+.4f} <chi4> {sum(chi(4,v) for v in allx)/len(allx):+.4f}  (+-{1/math.sqrt(len(allx)):.4f}); <cos(dtheta)> over independent pairs (Haar) 0.7205")
L = len(primes)
rule("neighbours p_i, p_i+1", [(i, i + 1) for i in range(L - 1)])
rule("p_i, p_i+10", [(i, i + 10) for i in range(L - 10)])
for h in (2, 4, 6):
    rule(f"p, p+{h}", [(idx[p], idx[p + h]) for p in primes if p + h in idx])
rule("p, 2p+1", [(idx[p], idx[2 * p + 1]) for p in primes if 2 * p + 1 in idx])
# clock detector, form by form
best = []
for f, x in zip(forms, xs):
    lg = [math.log(p) for p in primes]; b = (0.0, 0.0); g = 0.01
    while g <= 60.0:
        c = sum(u * math.cos(g * l) for u, l in zip(x, lg)) / L
        if abs(c) > abs(b[1]): b = (g, c)
        g += 0.01
    best.append((f["r"], b[0], b[1]))
mx = max(abs(c) for _, _, c in best)
print(f"clock detector over g in (0, 60]: the best single beam per form fits to |<chi1 . 2cos(g log p)>| between {min(abs(c) for _,_,c in best):.3f} and {mx:.3f}; a beam on its own clock gives 2, noise for {L} primes about {2.5/math.sqrt(L):.2f}")
near = [(round(r, 2), round(g, 2)) for r, g, c in best if abs(g - r) < 0.5]
print(f"forms whose best clock is within 0.5 of their own r: {len(near)} of {len(best)} {near[:6]}")
