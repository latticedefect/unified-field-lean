# Quick test (not a receipt): (1) the hole of q, radii [1/2, q/2], has log-length log q and covers r > 0 modulo q^Z;
# (2) modulo both 2^Z and 3^Z, an interval of log-length 0.01 already covers every r tried.
import math, random
random.seed(3)
for q in (2, 3, 7, 167):
    ok = all(0.5 <= r * q ** (-math.floor(math.log(2 * r) / math.log(q))) <= q / 2 for r in (random.uniform(1e-6, 1e6) for _ in range(2000)))
    print('hole', q, 'log-length', round(math.log(q / 2) - math.log(0.5), 9), '= log q', round(math.log(q), 9), '| covers modulo q:', ok)
lo, hi = math.log(1.0), math.log(1.0) + 0.01
worst = 0
for _ in range(300):
    r = random.uniform(1e-3, 1e3); found = None
    for i in sorted(range(-400, 401), key=abs):
        t = math.log(r) + i * math.log(2); j = math.ceil((lo - t) / math.log(3))
        if t + j * math.log(3) <= hi: found = (i, j); break
    worst = max(worst, abs(found[0]) if found else 10 ** 9)
print('modulo 2 and 3 together, an interval of log-length 0.01 covers all 300 radii tried; smallest |power of 2| that works, worst case over the radii:', worst)
