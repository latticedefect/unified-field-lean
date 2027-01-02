# The bubble chain from the tree's loop: derived, and the Lean to prove it (2027-01-01)

Tom: "Derive them" (the vacuum-polarisation chain of chapter 9, orders 4–7, from the tree's proved loop), after "just derive it
form our number theory".

## Derived (this day; numbers, exact to 140 digits, not Lean)

The graph with `n` bubbles is `chain n = ∫₀^∞ e^{−2η} (2·loop(η/2))ⁿ dη` (chapter 9's page, `scripts/thesis9view.py`), with the
tree's one-loop function `RH.RunningElectron.loop` (`Vendor/Whole/Dec26/ScratchAlpha/RunningElectron.lean`) in its closed form
`loop_eq`: `2·loop(φ) = (φ coth φ − 1)(1 − coth²φ/3) + 1/9`. With `u = e^{−η}` this is `∫₀¹ u (A(u) + B(u) log u)ⁿ du`,
`A = c²/3 − 8/9`, `B = c(c² − 3)/6`, `c = (1 + u)/(1 − u)`, so each `chain n` is a rational combination of `1, ζ(2), …, ζ(n + 1)`.
Found by PSLQ on 80- and 170-digit quadrature (`intake/raw/plans_2027-01-01/bubble_chain/`), each relation stable between the two:

| loops | bubbles | `chain n` | value |
|---|---|---|---|
| 1 | 0 | `1/2` | Schwinger |
| 2 | 1 | `119/36 − 2ζ(2)` | 0.015687421859102682610725222 |
| 3 | 2 | `−943/324 − (8/45)ζ(2) + (8/3)ζ(3)` | 0.002558524936517345199267463 |
| 4 | 3 | `151849/40824 + (32/63)ζ(3) − 4ζ(4)` (Laporta's set 17) | 0.000876865858889990697913749 |
| 5 | 4 | `−3689383/656100 − (128/675)ζ(3) − (43856/31185)ζ(4) + (64/9)ζ(5)` | 0.000470905716031721157570891 |
| 6 | 5 | `428632663/42987672 + (39344/35721)ζ(4) + (83360/22113)ζ(5) − (400/27)ζ(6)` | 0.000344687272054183606781718 |
| 7 | 6 | `−23973913987/1169170200 − (512/14175)ζ(4) − (1119488/280665)ζ(5) − (15136640/1378377)ζ(6) + (320/9)ζ(7)` | 0.000318119338166718325212609 |

Orders 2–4 agree with the published values (Petermann's one-bubble term; the two-bubble term of `C₃`; Laporta's set 17 to all 36
printed digits). The leading zeta of order `n + 1` has coefficient `−2, 8/3, −4, 64/9, −400/27, 320/9`. From order 6 on, `ζ(2)` and
`ζ(3)` drop out. The family is a small part of each coefficient (4.8% of `C₂`, 0.2% of `C₃`, 0.05% of `C₄`).

Also derived from number theory the same day: Laporta's `B₃ = (8√3π/3)·L(f, 2)` with `f = η(τ)²η(2τ)²η(3τ)²η(6τ)²`, the one cusp form
of weight 4 and level 6 (the level of `X₁(6)`, join 917): `L(f, 2) = 0.509710423366722309863368…` from the `q`-expansion alone, and
the Bessel moment `∫₀^∞ I₀K₀⁵ t dt = π² L(f, 2)/2` to 45 digits (`bessel_b3.py`, `lvalues_f46.sage`).

## The Lean (fixed statements first, then one part at a time)

1. **[done, join 946: `Vendor/Whole/Jan01/BubbleChain/Chain.lean`, `RH.BubbleChain.chain_step_one`]** `chain n` on `RH.RunningElectron.loop`; `chain_zero : chain 0 = 1/2` (`integral_exp_neg_Ioi_zero`); integrability of every
   `chain n`; the substitution `u = e^{−η}` giving `∫₀¹ u (A + B log u)ⁿ`.
2. **[done, join 955: `Moments.lean`, `chain_step_two`]** The moments: `∫₀^∞ ηᵏ e^{−mη} dη = k!/m^{k+1}` (`integral_rpow_mul_exp_neg_mul_Ioi`), and `∫₀¹ (−log u)ᵏ/(1 − u) du = k! ζ(k + 1)`
   by summing the moments (`lintegral_tsum`).
3. **[done for `n = 1`, join 955: `One.lean`, `split_one`]** The regular split of `u (A + B log u)ⁿ`: each term with a pole of order `i` at
   `u = 1` is written with `Rₖᵢ = ((log u)ᵏ − its Taylor polynomial of degree i − 1 at u = 1)/(1 − u)ⁱ`; the leftover Laurent terms have only
   negative powers and so cancel. (Subtracting the Taylor part of `log u` alone, as first written here, does not make the pieces
   integrable.) For `n ≥ 2` the pieces with `k ≥ 2` need a Taylor bound for `(log u)ᵏ` at `u = 1` and the integration by parts
   `V(k, i) = −(k/(i − 1)) Σ_{j<i} V(k − 1, j) + ∫ P_{k,i}` (checked on `k = 1`).
   **[done for every `n`, join 964: `Powers.lean`, `loop_split`]** A simpler split replaced that: with `R = R₁₃`,
   `A + B log u = rest s + weight s · R`, both polynomials in `s = 1 − u`, so `u (A + B log u)ⁿ` is a polynomial in `R` and `s` and
   no Taylor bound for `(log u)ᵏ` is needed. The moments `Q(k, a) = ∫ Rᵏ sᵃ` go by parts to the row below (`rmoment_up`,
   `rmoment_down`), and `ζ(k + 1)` enters only at `a = 3k − 1` (`rmoment_zeta`).
4. **[done, join 955: `chain_one`, `chain_one_pi`]** `chain_one : chain 1 = 119/36 − 2ζ(2) = 119/36 − π²/3`.
5. **[done, join 964: `Chains.lean`, `chain_two`, `chain_three`, `chain_three_pi`]** `chain_two`, `chain_three` (set 17).
6. **[done, join 964: `chain_four`, `chain_five`, `chain_six`, with the 105 moments of `Values.lean`]** Orders 5–7.

Cost as planned: part 1 about an hour; part 2 a few hours; part 3 the real work, growing with `n`. As done: all six in one session
on 2027-01-01, part 3 by the split `rest + weight · R` and one recursion in place of a Taylor bound per power. Yield: the chain members of `C₂` to `C₇` proved in closed
form from the tree's own loop, the first QED coefficients (of one family) in Lean.

After the six steps (join 976, `Running.lean`): the chain is the `n`-th power of the running of `α` through Dirac's sea, `e^{−10/3} n!/(2·6ⁿ) ≤ chain n ≤ n!/(2·6ⁿ)`, and the family's series in `α` has no sum.
Then (joins 996, 997): the zeta integral is Planck's in every dimension (`Planck.lean`), and `chain n · 2·6ⁿ/n! → e^{−10/3}` (`Growth.lean`, `chain_sharp`).

Not in reach this way: the rest of `C₄` (the other 890 graphs), `C₅`, `C₇` in full; the rational coefficients in front of the
periods come from the diagrams, not from number theory.
