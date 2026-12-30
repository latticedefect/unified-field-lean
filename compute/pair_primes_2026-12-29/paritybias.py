"""One prime: a wave's mean latitude tilts with the sign of its swap.
Usage: python3 -I paritybias.py <maass_odd.json> <maass_even.json>

A level-one Maass form of parity e has the swap Lambda(1 - s) = (-1)^e Lambda(s): minus for the odd forms (the table's waves,
HeckeWave.fe), plus for the even. The mean of a(p) = 2 cos(theta_p) over forms and primes, binned by p/r, for each parity, and
for each the low-r and high-r halves. Sato-Tate (Haar) gives 0."""
import json, math, sys

bins = [0, .25, .5, 1, 1.5, 2, 3, 4, 6, 8, 12, 20, 1e9]
for path, name in ((sys.argv[1], "odd, swap -"), (sys.argv[2], "even, swap +")):
    S = json.load(open(path))
    N = min(len(f["a"]) for f in S)
    primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
    half = len(S) // 2
    acc = [[[0.0, 0] for _ in bins[:-1]] for _ in range(3)]
    tot = [0.0, 0]
    for k, f in enumerate(S):
        a, r = f["a"], f["r"]
        for p in primes:
            tot[0] += a[p - 1]
            tot[1] += 1
            x = p / r
            for b in range(len(bins) - 1):
                if bins[b] <= x < bins[b + 1]:
                    for t in (acc[0], acc[1] if k < half else acc[2]):
                        t[b][0] += a[p - 1]
                        t[b][1] += 1
                    break
    print(f"{name}: {len(S)} forms, {len(primes)} primes; mean a(p) {tot[0] / tot[1]:+.4f} +-{1 / math.sqrt(tot[1]):.4f}")
    print("  by p/r: all, low-r half, high-r half")
    for b in range(len(bins) - 1):
        s, n = acc[0][b]
        if n > 200:
            part = lambda t: f"{t[b][0] / t[b][1]:+.3f}" if t[b][1] > 100 else "   -  "
            print(f"  [{bins[b]:5.3g},{bins[b + 1]:5.3g})  {s / n:+.4f} +-{1 / math.sqrt(n):.4f} (n={n:6d})   low {part(acc[1])}  high {part(acc[2])}")
