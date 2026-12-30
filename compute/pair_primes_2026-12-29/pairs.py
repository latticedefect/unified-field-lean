"""Are a wave's latitudes at two primes as unlinked as two Haar links?  Pure Python, no packages.
Input: lines "p cos(theta_p)" (tau.txt from tau.gp), or the tree's LMFDB odd level-one Maass forms.
Observables use chi_k(theta) (the SU(2) characters, x = 2 cos theta): chi1 = x, chi2 = x^2 - 1.
Haar, independent: E[chi_j chi_k] = 0 (j,k >= 1), E cos(theta - theta') = (8/(3 pi))^2 = 0.7205, E[(chi1 chi1')^4] = 4.
Locked (theta' = theta): E[chi_j chi_k] = delta_jk, E cos(theta - theta') = 1, E[(chi1 chi1')^4] = 14."""
import json, math, random, sys
def chi(k, x):
    a, b = 1.0, x
    if k == 0: return 1.0
    for _ in range(k - 1): a, b = b, x * b - a
    return b
def stats(pairs, name):
    n = len(pairs)
    if n < 3: return
    c11 = sum(chi(1, a) * chi(1, b) for a, b in pairs) / n
    c22 = sum(chi(2, a) * chi(2, b) for a, b in pairs) / n
    c12 = sum(chi(1, a) * chi(2, b) for a, b in pairs) / n
    def ang(x): return math.acos(max(-1.0, min(1.0, x / 2)))
    cd = sum(math.cos(ang(a) - ang(b)) for a, b in pairs) / n
    m4 = sum((a * b) ** 4 for a, b in pairs) / n
    se = 1 / math.sqrt(n)
    print(f"{name:34s} pairs {n:7d}  C11 {c11:+.4f} C22 {c22:+.4f} C12 {c12:+.4f} (+-{se:.4f})  cos(dtheta) {cd:.4f}  m4 {m4:.3f}")
def one_point(xs, name):
    n = len(xs)
    print(f"{name:34s} primes {n:7d}  <chi1> {sum(xs)/n:+.4f} <chi2> {sum(chi(2,x) for x in xs)/n:+.4f} <chi4> {sum(chi(4,x) for x in xs)/n:+.4f}  (+-{1/math.sqrt(n):.4f})")
def rules(ps, xs, name):
    idx = {p: i for i, p in enumerate(ps)}
    one_point(xs, name + " one prime")
    stats([(xs[i], xs[i + 1]) for i in range(len(ps) - 1)], name + " neighbours p_i, p_i+1")
    stats([(xs[i], xs[i + 10]) for i in range(len(ps) - 10)], name + " p_i, p_i+10")
    for h in (2, 4, 6):
        stats([(xs[i], xs[idx[p + h]]) for i, p in enumerate(ps) if p + h in idx], name + f" p, p+{h}")
    stats([(xs[i], xs[idx[2 * p + 1]]) for i, p in enumerate(ps) if 2 * p + 1 in idx], name + " p, 2p+1")
    rnd = random.Random(1); sh = xs[:]; rnd.shuffle(sh)
    stats(list(zip(xs, sh)), name + " shuffled (control)")
def clock(ps, xs, name, gmax=60.0, dg=0.02):
    """Clock detector: the best single beam 2 cos(g log p) against the latitudes, g in (0, gmax]."""
    lg = [math.log(p) for p in ps]; n = len(ps); best = (0.0, 0.0)
    g = dg
    while g <= gmax:
        c = sum(x * math.cos(g * l) for x, l in zip(xs, lg)) / n
        if abs(c) > abs(best[1]): best = (g, c)
        g += dg
    print(f"{name:34s} best clock g {best[0]:.2f}: <chi1 . 2cos(g log p)> {best[1]:+.4f}   (a beam on its own clock: 2.0; no clock: ~{2.5/math.sqrt(n):.3f})")
if __name__ == "__main__":
    tau = [l.split(None, 1) for l in open(sys.argv[1])]
    ps = [int(p) for p, _ in tau]; xs = [2 * float(c.replace(" ", "")) for _, c in tau]
    print("== Ramanujan's Delta (the tree's E8 shells, tauQ_hecke): latitudes of tau(p), p <", ps[-1] + 1)
    rules(ps, xs, "Delta")
    k = [i for i, p in enumerate(ps) if p < 30000]
    clock([ps[i] for i in k], [xs[i] for i in k], "Delta, p < 30000")
    g = 9.533695261353557
    bx = [2 * math.cos(g * math.log(p)) for p in ps]
    print("== A beam on the clock g = 9.5337 (the first table wave's r), same primes")
    rules(ps, bx, "beam")
    d = json.load(open(sys.argv[2]))
    print("== The table's own waves: LMFDB odd level-one Maass forms, rigorous, primes < 100")
    pool = []
    for f in d["forms"]:
        a = f["a"]; pr = [p for p in range(2, len(a) + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
        xs2 = [float(a[p - 1]) for p in pr]
        stats([(xs2[i], xs2[i + 1]) for i in range(len(pr) - 1)], f"wave r={float(f['r']):.3f} neighbours")
        pool += [(xs2[i], xs2[i + 1]) for i in range(len(pr) - 1)]
        clock(pr, xs2, f"wave r={float(f['r']):.3f}", gmax=40.0, dg=0.01)
    stats(pool, "five waves pooled, neighbours")
