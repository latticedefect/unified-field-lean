"""What links a table wave's latitudes at two nearby primes: the angle its own clock at the infinite place turns between them.
Usage: python3 -I clockturn.py <maass.json>   (a list of {"label", "r", "err", "a": [a(1), ..., a(N)]}, sorted by r)

A level-one Maass form with Laplace eigenvalue 1/4 + r^2 has archimedean parameter ir: at the infinite place it is a beam
n^{ir}, a clock of rate r in log n. Between primes p < q that clock turns by the angle r log(q/p).

1. Collapse: the forms are split into a low-r half and a high-r half, and C11 = mean a(p)a(q) over pairs q - p <= 60 is
   binned (a) by the clock turn r log(q/p) and (b) by h/p with r left out. If the clock sets the link, the two halves agree
   in (a) and disagree in (b); the chi-square of the half-difference is printed for each.
2. Fade: at small clock turn (< 0.5), C11 and sqrt(p) C11 by p range; a constant sqrt(p) C11 is a 1/sqrt(p) law.
"""
import json, math, sys

forms = json.load(open(sys.argv[1]))
N = min(len(f["a"]) for f in forms)
primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
S = set(primes)
half = len(forms) // 2
lo, hi = forms[:half], forms[half:]
print(f"{len(forms)} forms, a(n) for n <= {N}; low r {lo[0]['r']:.2f}-{lo[-1]['r']:.2f}, high r {hi[0]['r']:.2f}-{hi[-1]['r']:.2f}")
H = range(2, 62, 2)


def curve(fs, var, bins):
    acc = [[0.0, 0] for _ in bins[:-1]]
    for f in fs:
        A, r = f["a"], f["r"]
        for h in H:
            for p in primes:
                if p + h in S:
                    x = var(r, p, h)
                    for b in range(len(bins) - 1):
                        if bins[b] <= x < bins[b + 1]:
                            acc[b][0] += A[p - 1] * A[p + h - 1]
                            acc[b][1] += 1
                            break
    return [(s / n if n else float("nan"), n) for s, n in acc]


def collapse(name, var, bins):
    cl, ch = curve(lo, var, bins), curve(hi, var, bins)
    print(name)
    d2 = k = 0
    for b in range(len(bins) - 1):
        (ml, nl), (mh, nh) = cl[b], ch[b]
        if nl > 50 and nh > 50:
            z = (ml - mh) / math.sqrt(1 / nl + 1 / nh)
            d2 += z * z
            k += 1
            print(f"  [{bins[b]:6.3g},{bins[b + 1]:6.3g})  low {ml:+.4f} (n={nl:6d})  high {mh:+.4f} (n={nh:6d})  diff/se {z:+.1f}")
    print(f"  chi2 of the low-high difference = {d2:.1f} on {k} bins")


collapse("1a. against the clock turn r log(q/p):", lambda r, p, h: r * math.log((p + h) / p),
         [0, .25, .5, .75, 1, 1.5, 2, 3, 4, 6, 8, 12, 16, 1e9])
collapse("1b. against h/p (r left out):", lambda r, p, h: h / p,
         [0, .005, .01, .02, .03, .05, .08, .12, .2, .35, .6, 1e9])

print("2. fade: pairs q - p <= 60 with clock turn < 0.5, by p range")
edges = sorted(set([2] + [e for e in (150, 350, 600, 1000, 2000, 4000, 8000, 16000, 32000) if e < N] + [N + 1]))
for a_, b_ in zip(edges, edges[1:]):
    s = n = 0
    sp = 0.0
    for f in forms:
        A, r = f["a"], f["r"]
        for i, p in enumerate(primes):
            if not (a_ <= p < b_):
                continue
            for q in primes[i + 1:]:
                if q - p > 60 or r * math.log(q / p) >= 0.5:
                    break
                s += A[p - 1] * A[q - 1]
                n += 1
                sp += math.sqrt(p)
    if n:
        m, se, rp = s / n, 1 / math.sqrt(n), sp / n
        print(f"  p in [{a_:>6},{b_:>6})  C11 {m:+.4f} +-{se:.4f} (n={n:7d})   sqrt(p) C11 {m * rp:+.2f} +-{se * rp:.2f}")
