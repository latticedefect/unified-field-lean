# compute/sage/one_class_bound/one_class_bound.py
# Usage (repository root): sage -python -I compute/sage/one_class_bound/one_class_bound.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("What does E8's one-class genus give for the Hecke eigenvalue on the degree-8 harmonic? For each isotropic "
            "line x of F_p^8 (p = 3, 5) the Kneser neighbour's roots are the old roots (roots r of E8 with r.x = 0 mod p) "
            "and the new roots z/p (z in E8 of norm 2p^2, z mod p in x minus 0) (RH.E8Jitterbug.neighbour_roots). "
            "S_l = sum over them of (w_0 + i w_1)^8 in doubled coordinates, the summand of RH.E8Jitterbug.jitter; "
            "lambda_p = sum_l S_l / S(E8), S(E8) = 30720. The direction note (turok_cm_hartnoll_mp/NOTES.md, "
            "2026-12-20) reads: at rank 8 the genus is one class, so there is nowhere for an eigenvalue outside "
            "the Ramanujan range to sit.")
HYPOTHESIS = ("The direction note's reading: the one class alone confines lambda_p to the Ramanujan window "
              "[p^5 + p^4 + p^2 + p, p^5 + p^4 + 4p^3 + p^2 + p]. Measured as: the bound the one class gives term by term, "
              "N_p * max_l |S_l| / S(E8) (each neighbour is a copy of E8, so each term is a value of the same harmonic "
              "sum on a rotated frame), lies inside that window. Checks that must hold for the run to mean anything: "
              "(a) every neighbour has 240 roots; (b) lambda_p = p^5 + p^4 + p^2 + p + tau(p)^2/p^8 "
              "(RH.HeckeTau.jitter_eq_sym2 divided by 30720(p - 1)); (c) the old roots give exactly "
              "p^5 + p^4 + p^3 + p^2 + p + 1 and the new roots (tau(p^2) - p^8)/p^8 (RH.E8Jitterbug.old_part, jitter_eq).")
REFUTES = ("the term-by-term bound N_p * max_l |S_l| / S(E8) above the top of the Ramanujan window (the one class then "
           "gives only a window of width about 2 N_p, and the Ramanujan range needs cancellation between neighbours). "
           "If a check (a)-(c) fails the run is inconclusive.")
NODES = []   # intake only (RH.E8Jitterbug, RH.HeckeTau)
# -----------------------------------------------------------------------------------------
import os, sys, time, subprocess, datetime, platform, json, math
from fractions import Fraction as F
from itertools import product
from sage.all import delta_qexp
from sage.version import version as SAGE_VERSION

NAME = "one_class_bound"
DATE = datetime.date.today().isoformat()
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(OUT, exist_ok=True)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "log.txt"), "w")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()
PRIMES = [3, 5]
params = {"primes": PRIMES, "coordinates": "doubled (y = 2v; all even or all odd; sum y = 0 mod 4)",
          "harmonic": "(y_0 + i y_1)^8"}
results = {}
checks = {}

tau = [int(c) for c in delta_qexp(PRIMES[-1] ** 2 + 1).list()]

def shell_dbl(N):
    """E8 in doubled coordinates: all even or all odd, sum = 0 mod 4, sum of squares 8N (RH.E8Jitterbug.shell N)."""
    out = []
    def rec(pre, rem, par):
        if len(pre) == 8:
            if rem == 0 and sum(pre) % 4 == 0: out.append(tuple(pre))
            return
        m = math.isqrt(rem)
        for a in range(-m, m + 1):
            if a % 2 == par and a * a <= rem: rec(pre + [a], rem - a * a, par)
    rec([], 8 * N, 0); rec([], 8 * N, 1)
    return out

def g8(y):
    """(y_0 + i y_1)^8 as an exact Gaussian integer (re, im): RH.E8Harmonic.dotU y ^ 8."""
    a, b = 1, 0
    for _ in range(8): a, b = a * y[0] - b * y[1], a * y[1] + b * y[0]
    return a, b

R = shell_dbl(1)
gR = [g8(r) for r in R]
SE = sum(a for a, _ in gR)
print(f"E8 roots: {len(R)}, S(E8) = {SE} (imaginary part {sum(b for _, b in gR)})")
checks["E8: 240 roots, S(E8) = 30720"] = len(R) == 240 and SE == 30720

for p in PRIMES:
    tp = time.time()
    Z = shell_dbl(p * p)
    Np = (p ** 4 - 1) * (p ** 3 + 1) // (p - 1)
    def norm_line(x):
        for c in x:
            if c:
                inv = pow(c, -1, p); return tuple((inv * t) % p for t in x)
    newS, newC = {}, {}
    for z in Z:
        rz = tuple(c % p for c in z)
        if any(rz):
            l = norm_line(rz); a, b = g8(z)
            s = newS.get(l, (0, 0)); newS[l] = (s[0] + a, s[1] + b); newC[l] = newC.get(l, 0) + 1
    iso_lines = [x for x in product(range(p), repeat=8)
                 if any(x) and sum(c * c for c in x) % p == 0 and norm_line(x) == x]
    count240 = True; tot = F(0); totI = F(0); oldTot = F(0); newTot = F(0)
    ratios = []; attained = 0; newMax = F(0)
    for x in iso_lines:
        oa = ob = 0; c = 0
        for r, (a, b) in zip(R, gR):
            if sum(u * v for u, v in zip(r, x)) % p == 0: oa += a; ob += b; c += 1
        na, nb = newS.get(x, (0, 0)); nc = newC.get(x, 0)
        if c + nc != 240: count240 = False
        re = F(oa) + F(na, p ** 8); im = F(ob) + F(nb, p ** 8)
        tot += re; totI += im; oldTot += oa; newTot += F(na, p ** 8)
        if re * re + im * im == SE * SE: attained += 1
        ratios.append(math.hypot(float(re), float(im)) / SE)
        nmag = F(abs(na), p ** 8)
        if nmag > newMax: newMax = nmag
    lam = tot / SE
    lam_formula = F(p ** 5 + p ** 4 + p ** 2 + p) + F(tau[p] ** 2, p ** 8)
    main5 = p ** 5 + p ** 4 + p ** 3 + p ** 2 + p
    fluct = lam - main5
    trsym2 = fluct / p ** 3
    ram_lo, ram_hi = p ** 5 + p ** 4 + p ** 2 + p, p ** 5 + p ** 4 + 4 * p ** 3 + p ** 2 + p
    termwise = F(Np) if attained > 0 else F(Np * max(ratios)).limit_denominator(10 ** 6)
    print(f"p = {p}: |shell p^2| = {len(Z)} (240 sigma_3(p^2) = {240 * (1 + p ** 3 + p ** 6)}), isotropic lines "
          f"{len(iso_lines)}, N_p = {Np}, every neighbour 240 roots: {count240}")
    print(f"  lambda_p = {lam} = {float(lam):.6f} (imaginary part {totI}); formula {lam_formula}")
    print(f"  old roots / S(E8) = {oldTot / SE}, new roots / S(E8) = {newTot / SE} = (tau(p^2) - p^8)/p^8 = "
          f"{F(tau[p * p] - p ** 8, p ** 8)}")
    print(f"  per-neighbour |S_l|/S(E8): max {max(ratios):.6f}, min {min(ratios):.6f}, mean {sum(ratios) / len(ratios):.6f}; "
          f"neighbours with |S_l| = S(E8) exactly: {attained}")
    print(f"  term-by-term one-class bound |lambda_p| <= {termwise}; Ramanujan window [{ram_lo}, {ram_hi}]; "
          f"fluctuation lambda_p - (p^5 + ... + p) = {float(fluct):.4f}, tr Sym^2 = {float(trsym2):.4f}; "
          f"largest single new-root sum / S(E8) = {float(newMax / SE):.4f}; {time.time() - tp:.1f} s")
    results[f"p = {p}: N_p, |shell p^2|, lambda_p"] = [Np, len(Z), str(lam)]
    results[f"p = {p}: old / S(E8), new / S(E8)"] = [str(oldTot / SE), str(newTot / SE)]
    results[f"p = {p}: max, min, mean of |S_l|/S(E8); count with |S_l| = S(E8)"] = [
        round(max(ratios), 6), round(min(ratios), 6), round(sum(ratios) / len(ratios), 6), attained]
    results[f"p = {p}: one-class bound on |lambda_p|; Ramanujan window"] = [str(termwise), [ram_lo, ram_hi]]
    results[f"p = {p}: fluctuation lambda_p - (p^5+p^4+p^3+p^2+p), tr Sym^2 = fluctuation/p^3"] = [
        str(fluct), round(float(trsym2), 6)]
    checks[f"(a) p = {p}: every neighbour has 240 roots"] = count240 and len(iso_lines) == Np
    checks[f"(b) p = {p}: lambda_p = p^5 + p^4 + p^2 + p + tau(p)^2/p^8"] = lam == lam_formula and totI == 0
    checks[f"(c) p = {p}: old = p^5+...+1, new = (tau(p^2) - p^8)/p^8"] = (
        oldTot / SE == main5 + 1 and newTot / SE == F(tau[p * p] - p ** 8, p ** 8))
    checks[f"hypothesis p = {p}: term-by-term one-class bound inside the Ramanujan window"] = termwise <= ram_hi

results["checks"] = checks
for k_, v_ in checks.items():
    print(f"check {k_}: {v_}")
aux = [v for k, v in checks.items() if not k.startswith("hypothesis")]
hyp = [v for k, v in checks.items() if k.startswith("hypothesis")]
VERDICT = "inconclusive" if not all(aux) else ("positive" if all(hyp) else "negative")

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\nTom, 2026-12-21: \"Work it out\", then \"File it\" (what E8's one-class genus gives for "
            f"bounding T_p on the degree-8 harmonic; the direction is in "
            f"`intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/NOTES.md`).\n\n"
            f"## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python -I {sys.argv[0]}`\n"
            f"- sage: SageMath version {SAGE_VERSION}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
            f"were written before the run and are uncommitted at it)\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time() - t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k_, v_ in results.items():
        if k_ != "checks":
            f.write(f"| {k_} | {v_} |\n")
    f.write("\n| check | holds |\n|---|---|\n")
    for k_, v_ in checks.items():
        f.write(f"| {k_} | {v_} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
