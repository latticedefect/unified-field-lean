# Generates BubbleChain/Values.lean and Chains.lean: the moments Q(k,a) = ∫ R13^k (1-u)^a by the recursion of Powers.lean,
# and the expansion of u (rest + weight R)^n. Run: sage -python gen_moments.py 6

import sympy as sp, sys
from math import comb, factorial
Z = {m: sp.Symbol(f'z{m}') for m in range(2, 12)}
S = sp.Symbol('s'); Rs = sp.Symbol('R')
memo = {}; deps = {}; kind = {}
def zeta_terms(k):
    L = S**3 * Rs - S - S**2 / 2
    D = sp.expand(sp.cancel(((S**3 * Rs)**k - L**k) / S))
    return sorted(sp.Poly(D, Rs, S).terms())
def Q(k, a):
    if (k, a) in memo: return memo[(k, a)]
    if k == 0:
        v = sp.Rational(1, a + 1); d = []; kind[(k,a)] = 'zero'
    else:
        N = a + 1 - 3 * k
        if N >= 1:
            d = [(k - 1, 3 * k - 1 + l) for l in range(N)]
            v = -sp.Rational(k, N) * sum(Q(*x) for x in d); kind[(k,a)] = 'up'
        elif N <= -1:
            M = -N
            d = [(k - 1, a + l) for l in range(M)]
            v = -sp.Rational(k, M) * sum(Q(*x) for x in d); kind[(k,a)] = 'down'
        else:
            zt = zeta_terms(k)
            d = [(c, e) for (c, e), co in zt]
            v = (-1) ** k * factorial(k) * Z[k + 1] + sum(co * Q(c, e) for (c, e), co in zt); kind[(k,a)] = 'zeta'
    memo[(k, a)] = sp.expand(v); deps[(k, a)] = d
    return memo[(k, a)]

p = sp.Rational(4, 9) - S / 3 - S ** 2 / 6
beta = sp.Rational(4, 3) - 2 * S + S ** 3 / 3
def chain_terms(n):
    return sorted(sp.Poly(sp.expand((1 - S) * (p + beta * Rs) ** n), Rs, S).terms())

def q(x):
    x = sp.Rational(x)
    return f"({x.p} : ℝ)" if x.q == 1 else f"({x.p} / {x.q} : ℝ)"
def val_str(v):
    v = sp.expand(v)
    parts = [q(v.subs({z: 0 for z in Z.values()}))]
    for m in sorted(Z):
        c = v.coeff(Z[m])
        if c != 0: parts.append(f"{q(c)} * zr {m}")
    return " + ".join(parts)
def list_str(terms, ind="      "):
    items = [f"({q(co)}, {k}, {a})" for (k, a), co in terms]
    lines = []; cur = ""
    for it in items:
        if len(cur) + len(it) > 100:
            lines.append(cur); cur = ""
        cur += it + ", "
    lines.append(cur)
    body = ("\n" + ind).join(l.rstrip() for l in lines).rstrip(", ").rstrip(",")
    return "[" + body + "]"
def nm(k, a): return f"rmoment_{k}_{a}"
def dep_lemmas(ks):
    return ", ".join(sorted({nm(*x) for x in ks if x[0] > 0}))

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
chains = {n: chain_terms(n) for n in range(2, NMAX + 1)}
vals = {n: sp.expand(sum(co * Q(k, a) for (k, a), co in chains[n])) for n in chains}
for n in vals: print(n, vals[n], file=sys.stderr)

SIMP = "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil"
out = []
for (k, a) in sorted(memo):
    if k == 0: continue
    v = memo[(k, a)]; d = deps[(k, a)]
    dl = dep_lemmas(d)
    extra = (", " + dl) if dl else ""
    head = f"theorem {nm(k,a)} : rmoment {k} {a} = {val_str(v)} := by\n"
    if kind[(k, a)] == 'up':
        body = (f"  rw [rmoment_up (k := {k}) (a := {a}) (by norm_num) (by norm_num)]\n"
                f"  norm_num [Finset.sum_range_succ, rmoment_zero{extra}] <;> ring\n")
    elif kind[(k, a)] == 'down':
        body = (f"  rw [rmoment_down (k := {k}) (a := {a}) (by norm_num) (by norm_num)]\n"
                f"  norm_num [Finset.sum_range_succ, rmoment_zero{extra}] <;> ring\n")
    else:
        zt = zeta_terms(k)
        body = (f"  rw [rmoment_zeta' {k} {a} (by norm_num) (by norm_num)\n"
                f"    {list_str(zt)}\n"
                f"    (fun u hu => by\n"
                f"      have hs : 1 - u ≠ 0 := by linarith [hu.2]\n"
                f"      rw [log_eq_R3 hu]\n"
                f"      simp only [{SIMP}, term]\n"
                f"      field_simp\n"
                f"      ring)]\n"
                f"  simp only [{SIMP}, termVal]\n"
                f"  norm_num [Nat.factorial, rmoment_zero{extra}] <;> ring\n")
    out.append(head + body)
open('/private/tmp/claude-501/s/508739689635/scratchpad/bc/values_body.lean', 'w').write("\n".join(out))
ch = []
words = {2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six'}
for n in chains:
    used = dep_lemmas([x for x, _ in chains[n]])
    ch.append(f"theorem chain_{words[n]} : chain {n} = {val_str(vals[n])} := by\n"
              f"  rw [chain_list {n}\n    {list_str(chains[n], '      ')}\n"
              f"    (fun u => by simp only [{SIMP}, term, rest, weight]; ring)]\n"
              f"  simp only [{SIMP}, termVal]\n"
              f"  norm_num [rmoment_zero, {used}] <;> ring\n")
open('/private/tmp/claude-501/s/508739689635/scratchpad/bc/chains_body.lean', 'w').write("\n".join(ch))
print(len(out), "value lemmas;", {k: sum(1 for x in memo if x[0]==k) for k in range(7)})
