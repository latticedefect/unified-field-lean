# TowerShape: τ's tower over every 𝔽_{pⁿ}, by the tiling at every level (Ihara's route, elementary)

Tom 2026-12-29: "Prove TowerShape". `RH.WeilES.TowerShape p` (`Vendor/Whole/Dec29/WeilES/EichlerShimura12.lean`): there are
`γ₁γ₂ = p¹¹` with `towerSum p n = −(pⁿ − 1)(1 + γ₁ⁿ + γ₂ⁿ)` for every `n ≥ 1`. With `towerOne` it is `TowerLefschetz p`
(`RH.EichlerSelberg.towerLefschetz_iff_shape`). Take `γ₁, γ₂` the roots of `X² − τ(p)X + p¹¹`; then
`γ₁ⁿ + γ₂ⁿ = τ(pⁿ) − p¹¹τ(pⁿ⁻²)` (`RH.TurokCmHartnollMp`'s `tau_prime_pow`). Write `q = pⁿ`, `c(t)` the number of models
`(A, B) ∈ 𝔽_q²` with trace `t`, `h_w(t, q)` the `Sym^w` trace, `H` the Hurwitz class number, `O_n^{(w)} = Σ_{t² < 4q, p ∤ t} h_w H(4q − t²)`.

## The argument

1. **Curves.** `towerSum = Σ_t c(t) h₁₀(t, q)`. Split `p ∤ t` (ordinary) from `p ∣ t` (supersingular).
   * Ordinary: `c(t) = (q − 1)/2 · H(4q − t²)` (Deuring over `𝔽_q`).
   * Supersingular: every trace has `t² ∈ {0, q, 4q}` (`p ≥ 5`), and on that set `h₁₀ = 2q⁴h₂ + q³h₄`. With the fibre-product
     counts `towerSumK p n 2 = towerSumK p n 4 = −(q − 1)` (`Vendor/Whole/Dec29/WeilES/EisensteinWeights.lean`, `FourthMoment.lean`,
     every `n`):
   `towerSum p n = (q − 1)/2 · G_n − (q − 1)(2q⁴ + q³)`, `G_n = O^{(10)} − 2q⁴O^{(2)} − q³O^{(4)}`.
2. **Class numbers.** `G_n = 4q⁴ + 2q³ − 2 − 2(γ₁ⁿ + γ₂ⁿ)`, which is TowerShape. By induction in steps of two:
   * the Hurwitz relation `H(p²N) + (−N/p) H(N) + p H(N/p²) = (p + 1) H(N)` splits the `p ∣ t` terms of the full class sums
     `A_n^{(w)} = weightedClassSum q w` into lower levels: `A_n = O_n + p^w(p + 1)A_{n−2} − p^w O_{n−2} − p^{2w+1}A_{n−4}` (n ≥ 3);
   * Eichler–Selberg at level `pⁿ` (weights 4, 6, 12) gives `A_n − p^{w+1}A_{n−2}`, so `G_n − p¹⁰G_{n−2}` is the target's;
   * bases `n = 1, 2` by the same polynomial identity at the supersingular traces.
3. **Deuring over 𝔽_q, exact.** Upper bound `c(t) ≤ (q − 1)/2 · H(4q − t²)` for `p ∤ t`: the lifting proof of the `𝔽_p` case
   (`Vendor/Whole/Dec29/DeuringCount/`), with only `multiplierMemMaximal` needed (no `t = 0`). Lower bound by counting:
   * `p ∣ a(A, B)` iff the Hasse invariant vanishes (`RH.FreyStitch.natCard_points`, `Vendor/Whole/Dec14/FreyStitch/Deuring.lean`;
     `H_q = Π H_p^{pⁱ}` as in `HasseForms.lean`); the supersingular models are `(q − 1)·M_q`, `M_q` the supersingular `j` in `𝔽_q`,
     at most `d_p = ⌊p/12⌋ + {0, 1, 1, 2}` (degree of the Hasse polynomial in `j`);
   * `n` even: Kronecker–Hurwitz at level `pⁿ` and the Hurwitz relation give `Σ_{p∤t} H(4q − t²)/2 = q − d_p`, so every bound is
     an equality and all `d_p` supersingular `j` lie in `𝔽_q`; at `n = 2` this puts them in `𝔽_{p²}` (the Hasse polynomial
     divides `X^{p²} − X`);
   * `n` odd: they lie in `𝔽_q ∩ 𝔽_{p²} = 𝔽_p`, `M_q = M_p = H(4p)/2`, and `Σ_{p∤t} H(4q − t²)/2 = q − H(4p)/2`; equality again, and
     the weight-2 count then forces every supersingular trace to be `0`.
4. **Supersingular traces, `n` even**: `t² ∈ {0, q, 4q}`. Either: `j ≠ 0, 1728` are quadratic twists of a curve over `𝔽_{p²}`
   whose trace there is in `{0, ±p, ±2p}`; `j = 0, 1728` by Jacobi sums in `ℤ[ζ₃]`, `ℤ[i]` with `p` inert. Or: `[p] = ε∘Frob²`
   (FLT, `Vendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean`) gives `Frob_q = u∘[p^{n/2}]`, `u ∈ Aut(E)`, and the trace on
   the Tate module is `p^{n/2}(ζ + ζ̄)`.

Checked by brute force before any Lean (exact arithmetic): ordinary Deuring and the supersingular trace sets over
`𝔽_{25}, 𝔽_{49}, 𝔽_{125}, 𝔽_{121}`; `Σ h₁₀/#Aut = −1 − (γ₁ⁿ + γ₂ⁿ)` in each; the Hurwitz relation for `p ≤ 13`, `N < 120`;
Kronecker–Hurwitz and Eichler–Selberg in weights 4, 6, 12 at every `n ≤ 130`.

## Pieces
| piece | where | status |
|---|---|---|
| Kronecker–Hurwitz and Eichler–Selberg (weights 4, 6, 12) at every level | `Vendor/Whole/Dec29/EichlerSelbergLevel/` | **proved** (`classSum_zero_level`, `classSum_two_level`, `classSum_four_level`, `tau_level`) |
| Hurwitz relation at `p²` | `Vendor/Whole/Dec29/HurwitzP2/` | **proved** (`RH.HurwitzP2.hurwitzH_p2`) |
| Deuring over `𝔽_q`, upper bound for `p ∤ t` | `Vendor/Whole/Dec29/DeuringQ/` | **proved** (`RH.DeuringQ.deuringUpperQ`) |
| Hasse over `𝔽_q`, supersingular count, traces | `Vendor/Whole/Dec29/SupersingularQ/` | **proved** (`hss`, `ss_sum_even`, `ss_sum_odd`) |
| assembly: class identity induction, the counting, `towerShape` | `Vendor/Whole/Dec29/TowerShape/` | **proved** (`RH.TowerShape.towerLefschetz`, `towerShape`) |
