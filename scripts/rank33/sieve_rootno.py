#!/opt/homebrew/bin/python3
"""sieve_rootno.py: root numbers of fibers E_{a/b} of the rank-17 fibration of X_1152, by factoring the discriminant.

The discriminant of the model is 2^8 23^2 F(a,b) with F irreducible of degree 24 (job A), so the polynomial gives no
splitting: Delta(a,b) is trial-divided to 2^20 in PARI, the cofactor goes to GMP-ECM (Sage's `ecm`) at the 20-, 25-, 30-
and 35-digit levels (B1 = 11e3, 5e4, 2.5e5, 1e6; curves 74, 214, 430, CURVES35 = 300), a composite left of at most 85
digits goes to PARI's factor (quadratic sieve, 20 minutes), every factor is tested by PARI ispseudoprime, and when every factor is a (BPSW-probable) prime PARI gets them by addprimes and returns ellrootno and the
conductor. A cofactor still composite after the 35-digit level is "unfactored"; for it the root number is also given
under the assumption that it has exactly two prime factors (all its primes are multiplicative when it is prime to c4, so
the product of their local root numbers is (-1)^omega times the Jacobi symbol (-c6 | M)): column w_if_2, not a result.

Input: lines "a b" on stdin (or a file argument). Output TSV on stdout, in input order:
  a b w status disc_digits n_primes largest_prime_digits unfactored_digits w_if_2 conductor_digits seconds
Options: --procs N (parallel candidates, default 8), --curves35 N (default 300).
"""
import math, os, re, subprocess, sys, time
from multiprocessing import Pool

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GP = "/opt/homebrew/bin/gp"
ECM = "/var/tmp/sage-10.9-current/local/bin/ecm"
FAMILY = os.path.join(ROOT, "scripts/rank33/sieve_family.gp")
CURVES35 = 300
MPQS_DIGITS = 85


def gp(code, timeout=3600):
    r = subprocess.run([GP, "-q", "-s", "512000000", "-D", "nbthreads=1"], input=f'read("{FAMILY}");\n' + code,
                       capture_output=True, text=True, timeout=timeout, cwd=ROOT)
    return r.stdout


def ispseudoprime(n):
    return gp(f"print(ispseudoprime({n}))").strip() == "1"


def ecm_one(n, B1, curves):
    """Run up to `curves` curves at B1 on n, stop at the first factor. Returns (factor or None, curves used)."""
    r = subprocess.run([ECM, "-one", "-c", str(curves), str(B1)], input=f"{n}\n", capture_output=True, text=True)
    used = len(re.findall(r"^Step 1 took", r.stdout, re.M))
    m = re.search(r"^Found (?:probable )?(?:prime|composite) factor of +\d+ digits: (\d+)", r.stdout, re.M)
    if m:
        f = int(m.group(1))
        if 1 < f < n and n % f == 0:
            return f, max(used, 1)
    return None, max(used, 1)


LEVELS = [(11000, 74), (50000, 214), (250000, 430), (1000000, None)]


def factor_ecm(n, level=0, used_at_level=0):
    """Split n into probable primes by ECM. Returns (primes, unfactored composites)."""
    if n == 1:
        return [], []
    if ispseudoprime(n):
        return [n], []
    for li in range(level, len(LEVELS)):
        B1, curves = LEVELS[li]
        if curves is None:
            curves = CURVES35
        left = curves - (used_at_level if li == level else 0)
        while left > 0:
            f, used = ecm_one(n, B1, left)
            left -= used
            if f:
                p1, c1 = factor_ecm(f, li, 0)
                p2, c2 = factor_ecm(n // f, li, curves - left)
                return p1 + p2, c1 + c2
    if len(str(n)) <= MPQS_DIGITS:  # small enough for PARI's quadratic sieve, within 20 minutes
        out = gp(f"iferr(F = alarm(1200, factor({n})); print(F[,1]~), e, print(\"timeout\"))", timeout=1300).strip()
        if out.startswith("["):
            ps = [int(x) for x in out.strip("[]").split(",")]
            if all(ispseudoprime(p) for p in ps):
                return ps, []
    return [], [n]


def one(ab):
    a, b = ab
    t0 = time.time()
    out = gp(f"""E = ellinit(fam_fiber({a}, {b})); D = abs(E.disc); F = factor(D, 2^20); M = D; s = "";
for (i = 1, #F~, if (F[i,1] < 2^20, M /= F[i,1]^F[i,2]; s = concat(s, Str(F[i,1], " "))));
print(#Str(D)); print(s); print(M); print(E.c4); print(E.c6);""").split("\n")
    disc_digits = int(out[0])
    small = [int(x) for x in out[1].split()]
    M = int(out[2])
    c4, c6 = int(out[3]), int(out[4])
    big, comp = factor_ecm(M)
    primes = sorted(set(small + big))
    largest = max(len(str(p)) for p in primes) if primes else 0
    if not comp:
        r = gp(f"""addprimes({big if big else []}); E = ellinit(fam_fiber({a}, {b}));
print(ellrootno(E)); print(#Str(ellglobalred(E)[1]));""").split("\n")
        w, Nd = int(r[0]), int(r[1])
        row = [a, b, w, "factored", disc_digits, len(primes), largest, 0, "", Nd]
    else:
        C = 1
        for c in comp:
            C *= c
        w2 = ""
        if all(math.gcd(c, c4) == 1 for c in comp):
            # w = -1 (infinity) * prod over the known primes of the local root numbers * prod over the cofactor's primes
            r = gp(f"""E = ellinit(fam_fiber({a}, {b})); P = {primes}; w = -1;
for (i = 1, #P, w *= ellrootno(E, P[i])); print(w * kronecker(-E.c6, {C}));""").split("\n")
            if len(comp) == 1 and r[0].strip() in ("1", "-1"):
                w2 = int(r[0])  # (-1)^omega = +1 for omega = 2
        row = [a, b, "", "unfactored", disc_digits, len(primes), largest, len(str(C)), w2, ""]
    row.append(round(time.time() - t0, 1))
    return row


def set_curves35(n):  # worker processes are spawned afresh, so the option is passed to each
    global CURVES35
    CURVES35 = n


def main():
    global CURVES35
    args = sys.argv[1:]
    procs = 8
    src = sys.stdin
    while args:
        x = args.pop(0)
        if x == "--procs":
            procs = min(8, int(args.pop(0)))
        elif x == "--curves35":
            CURVES35 = int(args.pop(0))
        else:
            src = open(x)
    pairs = [tuple(int(t) for t in l.split()[:2]) for l in src if l.strip() and not l.startswith("#")]
    with Pool(procs, initializer=set_curves35, initargs=(CURVES35,)) as pool:
        for row in pool.imap(one, pairs):
            print("\t".join(str(x) for x in row), flush=True)


if __name__ == "__main__":
    main()
