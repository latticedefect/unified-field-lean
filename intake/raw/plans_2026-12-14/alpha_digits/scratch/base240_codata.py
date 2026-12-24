# Quick test (2026-12-24), not a receipt. Question: are the digits c = (1, -2, 16, -8, -97, 113, 35, -26) of
# RH.AlphaDigits (delta = sum c_k / 240^k) independent of the measured value of alpha?
# Method: f(beta) = 137 + delta + sum_{k>=1} sigma_k beta^-k, sigma_k = Tr B_2(167)^k from RH.AlphaDigits.sigma_values
# (the tail beyond k = 16 is below 4e-27). For each CODATA central value v, read as an exact decimal, the delta that makes
# v the fixed point is v - 137 - sum sigma_k v^-k; its balanced base-240 digits are printed beside the file's digits.
# Run: /usr/bin/python3 base240_codata.py > base240_codata.out
from decimal import Decimal as D, getcontext

getcontext().prec = 60
sig = [15, 4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994, 54582398]
digits = [1, -2, 16, -8, -97, 113, 35, -26]
codata = {'2010': ('137.035999074', '0.000000044'), '2014': ('137.035999139', '0.000000031'),
          '2018': ('137.035999084', '0.000000021'), '2022': ('137.035999177', '0.000000021')}


def res(b):
    return sum(D(sig[k]) / b ** k for k in range(1, 17))


def delta(n):
    return sum(D(digits[k]) / D(240) ** (k + 1) for k in range(n))


def fixed(d):
    b = D('137.036')
    for _ in range(40):
        b = 137 + d + res(b)
    return b


def balanced240(x, n=8):
    out = []
    for _ in range(n):
        x *= 240
        d = x.to_integral_value(rounding='ROUND_HALF_EVEN')
        out.append(int(d))
        x -= d
    return out


def q(x, n=21):
    return str(x.quantize(D(10) ** -n))


fp = fixed(delta(8))
print('resolvent term at the fixed point :', q(res(fp)))
print('delta (8 digits)                  :', q(delta(8)))
print('fixed point with the first n digits of delta:')
for n in range(9):
    c = (abs(D(digits[n - 1])) / D(240) ** n) if n else D(0)
    print(f'  n={n}: {q(fixed(delta(n)))}   digit {n} = {digits[n - 1] if n else "-":>4}  contributes {float(c):.1e}')
print('one unit of digit k, against the 2018 and 2022 uncertainty 2.1e-8:')
for k in range(1, 9):
    u = D(1) / D(240) ** k
    print(f'  k={k}: {float(u):.2e}   uncertainty = {float(D("0.000000021") / u):.3g} units')
print('against CODATA:')
for y, (v, u) in codata.items():
    for n in (3, 8):
        d = fixed(delta(n)) - D(v)
        print(f'  {y}: {v}({u[-2:]})  fixed point with {n} digits - value = {float(d):+.3e} = {float(d / D(u)):+.2e} sigma')
print('balanced base-240 digits of the delta each CODATA central value needs, read as an exact decimal:')
for y, (v, u) in codata.items():
    b = D(v)
    need = b - 137 - res(b)
    print(f'  {y}: delta needed {q(need, 22)}  digits {balanced240(need)}')
print("  the file's digits:                                    ", digits)
