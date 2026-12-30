"""Does the odd waves' forced central zero give their one-prime tilt? The explicit formula against all 2,202 LMFDB level-one waves.
Usage: python3 -I centralzero.py <maass_odd.json> <maass_even.json>

An odd wave's swap is Lambda(w) = -Lambda(2 - w) (HeckeWave.fe), so Lambda vanishes at the centre (HeckeWave.lambda_one); an
even wave's swap is +. Explicit formula, for an even test function g with h(r) = int g(x) e^{irx} dx:
  sum over zeros h(gamma) = (archimedean term) - 2 sum_n Lambda(n) c(n) n^{-1/2} g(log n),  c(p) = lambda(p).
Two predictions for the mean of lambda(p) over a parity class:
 (N) naive: one zero at gamma = 0 and nothing else moved. It adds h(0) = int g to the left, the same as a shift
     E lambda(p) = -1/sqrt(p) at every p (odd), 0 (even).
 (K) the forced zero with the zeros around it (Katz-Sarnak, Iwaniec-Luo-Sarnak): W_odd = 1 - sin(2 pi x)/(2 pi x) + delta(x),
     W_even = 1 + sin(2 pi x)/(2 pi x). With D = phi^(0) + phi(0)/2 - P, P = sum_p lambda(p) 2 log p / (sqrt(p) log C) phi^(log p/log C),
     the mean of P is -/+ (1/2) int_{|u|>1} phi^: E lambda(p) = -/+ 1/(2 sqrt(p)) for p > C and 0 for p < C,
     C = (t/(2 pi))^2 the analytic conductor at the centre (the gamma factor Gamma_R(s + e + it) Gamma_R(s + e - it)).
     Below the conductor the zeros pushed off the forced one cancel it; above it, half of it is left, and the even waves mirror it.
Printed: sqrt(p) lambda(p) averaged over (form, prime) in bins of v = log p / log C, for each parity, with (K)'s value; then the
plain mean of lambda(p) over everything and by p/r against both predictions."""
import json, math, sys


def load(path):
    S = json.load(open(path))
    N = min(len(f["a"]) for f in S)
    primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
    return S, primes


def stats(xs):
    n = len(xs)
    m = sum(xs) / n
    sd = math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1)) if n > 1 else float("nan")
    return m, sd / math.sqrt(n), n


sets = {"odd": load(sys.argv[1]), "even": load(sys.argv[2])}
sign = {"odd": -1, "even": +1}
vb = [0, .25, .5, .75, .9, 1.0, 1.1, 1.25, 1.5, 2, 3, 5, 1e9]
print("1. sqrt(p) lambda(p) by v = log p / log C, C = (t/2pi)^2.  (K) predicts 0 for v < 1 and -1/2 (odd), +1/2 (even) for v > 1;")
print("   (N) predicts -1 (odd), 0 (even) everywhere.")
rows = {}
for name, (S, primes) in sets.items():
    bins = [[] for _ in vb[:-1]]
    for f in S:
        a, t = f["a"], f["r"]
        lc = math.log((t / (2 * math.pi)) ** 2)
        for p in primes:
            v = math.log(p) / lc
            for b in range(len(vb) - 1):
                if vb[b] <= v < vb[b + 1]:
                    bins[b].append(math.sqrt(p) * a[p - 1])
                    break
    rows[name] = [stats(x) if len(x) > 30 else None for x in bins]
print(f"   {'v':>13}   {'odd':>17} {'n':>6}   {'even':>17} {'n':>6}   {'odd - even':>17}   (K) odd/even/diff")
for b in range(len(vb) - 1):
    o, e = rows["odd"][b], rows["even"][b]
    if o and e:
        k = 0.5 if vb[b] >= 1 else 0.0
        print(f"   [{vb[b]:4.3g},{vb[b + 1]:5.3g})   {o[0]:+.3f} +-{o[1]:.3f} {o[2]:6d}   {e[0]:+.3f} +-{e[1]:.3f} {e[2]:6d}   "
              f"{o[0] - e[0]:+.3f} +-{math.hypot(o[1], e[1]):.3f}   {-k:+.1f}/{k:+.1f}/{-2 * k:+.1f}")

print("2. the plain mean of lambda(p): observed against (N) and (K), summed over the same (form, prime) pairs")
pb = [0, .25, .5, 1, 1.5, 2, 3, 4, 6, 8, 12, 20, 1e9]
for name, (S, primes) in sets.items():
    s = sum(f["a"][p - 1] for f in S for p in primes)
    n = len(S) * len(primes)
    pn = sum((sign[name] - 1) / 2 / math.sqrt(p) for f in S for p in primes)        # -1/sqrt p (odd), 0 (even)
    pk = sum(sign[name] * 0.5 / math.sqrt(p) for f in S for p in primes if p > (f["r"] / (2 * math.pi)) ** 2)
    print(f"   {name:4}: observed {s / n:+.4f} +-{1 / math.sqrt(n):.4f}   (N) {pn / n:+.4f}   (K) {pk / n:+.4f}")
    acc = [[0.0, 0.0, 0.0, 0] for _ in pb[:-1]]
    for f in S:
        a, t = f["a"], f["r"]
        C = (t / (2 * math.pi)) ** 2
        for p in primes:
            x = p / t
            for b in range(len(pb) - 1):
                if pb[b] <= x < pb[b + 1]:
                    acc[b][0] += a[p - 1]
                    acc[b][1] += (sign[name] - 1) / 2 / math.sqrt(p)
                    acc[b][2] += sign[name] * 0.5 / math.sqrt(p) if p > C else 0.0
                    acc[b][3] += 1
                    break
    for b in range(len(pb) - 1):
        o, pn_, pk_, n = acc[b]
        if n > 200:
            print(f"      p/r in [{pb[b]:4.3g},{pb[b + 1]:5.3g})  observed {o / n:+.4f} +-{1 / math.sqrt(n):.4f}   (N) {pn_ / n:+.4f}   (K) {pk_ / n:+.4f}")

print("3. sqrt(p) lambda(p) by y = p/C = p (2 pi/t)^2 (y = 1 is where K_{2it}(4 pi sqrt p), the archimedean kernel, turns from")
print("   oscillating to decaying). (K) predicts 0 below y = 1 and -/+ 1/2 above.")
yb = [0, .05, .1, .2, .35, .5, .7, .85, 1, 1.2, 1.5, 2, 3, 4, 5, 7, 10, 20, 50, 1e9]
rows = {}
for name, (S, primes) in sets.items():
    bins = [[] for _ in yb[:-1]]
    for f in S:
        a, t = f["a"], f["r"]
        C = (t / (2 * math.pi)) ** 2
        for p in primes:
            y = p / C
            for b in range(len(yb) - 1):
                if yb[b] <= y < yb[b + 1]:
                    bins[b].append(math.sqrt(p) * a[p - 1])
                    break
    rows[name] = [stats(x) if len(x) > 30 else None for x in bins]
print(f"   {'y':>13}   {'odd':>17} {'n':>6}   {'even':>17} {'n':>6}   {'(odd - even)/2':>17}   (K)")
for b in range(len(yb) - 1):
    o, e = rows["odd"][b], rows["even"][b]
    if o and e:
        print(f"   [{yb[b]:4.3g},{yb[b + 1]:5.3g})   {o[0]:+.3f} +-{o[1]:.3f} {o[2]:6d}   {e[0]:+.3f} +-{e[1]:.3f} {e[2]:6d}   "
              f"{(o[0] - e[0]) / 2:+.3f} +-{math.hypot(o[1], e[1]) / 2:.3f}   {-0.5 if yb[b] >= 1 else 0.0:+.1f}")

print("4. fine grid: (even - odd)/2 of sqrt(p) lambda(p) (positive = odd below, even above) against sqrt(y) = 2 pi sqrt(p)/t, bins of 1/8.")
print("   Kuznetsov's parity-split term c carries K_{2it}(4 pi sqrt(p)/c), which turns from oscillating to decaying at sqrt(y) = c")
print("   (RH.TrappedLight.coefficient_edge with the prime read at height 1/c); averaged over p its Kloosterman sum S(1, -p; c) is")
print("   mu(c)^2/phi(c): peaks expected just below sqrt(y) = 1, 2, 3, 5, 6, 7, ..., none at 4, 8, 9.")
mu2 = lambda c: all(c % (q * q) for q in range(2, c + 1))
phi = lambda c: sum(1 for x in range(1, c + 1) if math.gcd(x, c) == 1)
acc = {}
for name, (S, primes) in sets.items():
    for f in S:
        a, t = f["a"], f["r"]
        C = (t / (2 * math.pi)) ** 2
        for p in primes:
            d = acc.setdefault(int(math.sqrt(p / C) * 8), [[], []])
            d[0 if name == "odd" else 1].append(math.sqrt(p) * a[p - 1])
for k in sorted(acc):
    o, e = acc[k]
    if len(o) + len(e) < 400 or len(o) < 30 or len(e) < 30:
        continue
    mo, so, _ = stats(o)
    me, se, _ = stats(e)
    m, s = (me - mo) / 2, math.hypot(so, se) / 2
    lo = k / 8
    c = round(lo + 1 / 8)
    note = f"   <- just below c = {c}, mean Kloosterman weight {mu2(c) / phi(c):.3f}" if abs(lo + 1 / 8 - c) < 1e-9 else ""
    print(f"   [{lo:5.3f},{lo + 1 / 8:5.3f})  {m:+.3f} +-{s:.3f} (n={len(o) + len(e):6d}) {'*' if abs(m / s) > 3 else ' '}{note}")

print("5. the log-scale average of (even - odd)/2 of sqrt(p) lambda(p) over a range of y, every interval of log y weighted alike")
print("   (24 bins per factor of 10); Katz-Sarnak / ILS give 0 below the conductor and 1/2 above it.")
for lo_y, hi_y in ((0.1, 1.0), (1.0, 10.0), (10.0, 100.0)):
    nb = 24
    edges = [lo_y * (hi_y / lo_y) ** (i / nb) for i in range(nb + 1)]
    bins = [[[], []] for _ in range(nb)]
    for name, (S, primes) in sets.items():
        for f in S:
            a, t = f["a"], f["r"]
            C = (t / (2 * math.pi)) ** 2
            for p in primes:
                y = p / C
                if lo_y <= y < hi_y:
                    b = min(int(nb * math.log(y / lo_y) / math.log(hi_y / lo_y)), nb - 1)
                    bins[b][0 if name == "odd" else 1].append(math.sqrt(p) * a[p - 1])
    used = [(stats(e), stats(o)) for o, e in bins if len(o) > 30 and len(e) > 30]
    m = sum((e[0] - o[0]) / 2 for e, o in used) / len(used)
    s = math.sqrt(sum((e[1] ** 2 + o[1] ** 2) / 4 for e, o in used)) / len(used)
    print(f"   y in [{lo_y:g}, {hi_y:g}): {m:+.3f} +-{s:.3f}  ({len(used)} of {nb} bins filled)   Katz-Sarnak: {0.5 if lo_y >= 1 else 0.0:+.1f}")
