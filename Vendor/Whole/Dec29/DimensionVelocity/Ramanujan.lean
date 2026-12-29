import Vendor.Whole.Dec29.DimensionVelocity.Spread
import Vendor.Whole.Dec20.LisiTriality.DefectAll
import Vendor.Whole.Dec18.TurokCmHartnollMp.DeltaEuler
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8ThetaModular

/-!
# Every view of every shell of `E₈` is round plus Ramanujan's `τ(n)`

Tom, 2026-12-29: "okay what does it prove wire?", after `Spread.lean`: the projection of `ℝ⁸` that keeps `A` dimensions and hides `B` has
mean velocity `(A − B)/(A + B)` and variance `(1 − v²)/5` on the 240 roots. Those two numbers are fixed by the dimensions; the first number a
view of `E₈` can vary is the fourth moment of the velocity, of degree 8 in the vectors. This file shows that it is where `Δ` sits.

**Used by name.** The six monomial classes of the degree-8 shell sums and `sum_peval` (`RH.LisiTriality`, `ShellClasses.lean`); the four
relations `rel1`, `rel2` (triality), `relN` (`|y|⁸`), `relH` (the harmonic theta series `∑ (y₀ + iy₁)⁸ = 30720 τ(n)`) and `moment_eq` of
`DefectAll.lean`; Lisi's triality `sum_e8ShellDbl_tri`, `two_mul_tri_explicit`, and `msum_mixed`; `RH.E8Modular.e8Count_eq` (`θ_{E₈} = E₄`, so
`|S_n| = 240 σ₃(n)`); `RH.HeckeTau.tau_mul_of_coprime` (Mordell) and `tau_isBigO` (Hecke's bound); `RH.BoostRotation`'s `angle_of_ramanujan`,
`decay_ratio`, `cosh_rapidity`; `vel`, `vel_eq`, `quad_eq` of `Spread.lean`.

**1. All six class values.** `DefectAll` pinned one combination, `∑ y₀⁸`. Two more relations from the triality, on monomials that straddle its two
blocks (`rel5`, on `y₀⋯y₇`, and `relX`, on `y₂²y₃²y₄y₅y₆y₇`, whose right side vanishes by parity), make the six relations independent, and
**`classVal_closed`**: every class value on the shell of norm `2n` is `rnd c · |S_n| · n⁴ + ram c · τ(n)`. The round constants `rnd` are `4096` times the
sphere's moments of the monomials (`round_moments`); `ram` are the constants of `Δ`. So **`msum_closed`**: every degree-8 monomial summed over every
shell is a round part plus `τ(n)` times a constant.

**2. Every view.** For every real `8 × 8` matrix `M`, `quartic_shell`: `∑_{S_n} (yᵀMy)⁴ = |S_n| n⁴ R(M) + τ(n) H(M)`, the same two numbers `R(M)`, `H(M)` on
every shell; **`quartic_departure`**: the departure from the round part on `S_n` is `τ(n)` times the departure on the roots. For an orthogonal projection
`P`, with the velocity of `Spread.lean`, **`velocity_departure`** and **`mean_departure`**: the mean fourth power of the velocity on `S_n` differs from the
round value by `r(n) = τ(n)/(n⁴ σ₃(n))` times its difference on the roots, for every view at once.

**3. The number theory of `r`.** **`ratio_mul`**: `r` is multiplicative (Mordell's `τ`, and `σ₃`). **`ratio_tendsto`**: `r(n) → 0` (Hecke's bound
`τ(n) = O(n⁶)` against `n⁴ σ₃(n) ≥ n⁷`), so every view of the large shells of `E₈` is round. **`ratio_prime`**: at a prime, `r(p) = λ/(q + 1)` with
`q = p³` and `λ = τ(p)/p⁴`, the decay per step of a Hecke step of degree `p³ + 1` in `RH.BoostRotation`; **`ramanujan_iff_view`**: Ramanujan's
conjecture for `τ` at `p` (Deligne), `|τ(p)| ≤ 2 p^{11/2}`, holds exactly when every view of the shell `p` is round to within the time dilation
`sech(3 · ½ log p)`, and exactly when `r(p) = cos θ / cosh(3 · ½ log p)` for an angle `θ`: rotation over boost, with `E₄`'s eigenvalue `σ₃(p)` the boost.

**Test for triviality.** The two new relations are triality relations of the same kind as `rel1` and `rel2`; the number theory enters only through `relH`,
which is the harmonic theta series of `E8HarmonicTheta.lean` (a modular form of weight 12 with no constant term, so a multiple of `Δ`). That every
degree-8 shell sum is two-dimensional, round plus `Δ`, is Venkov's theorem for `E₈` in degree 8; the tree had it for one polynomial, `y₀⁸`. Deligne's
bound itself is not proved here: `ramanujan_iff_view` is an equivalence. Not vacuous: `ratio_two_three` gives `r(2) = −1/6`, `r(3) = 1/9` from the
counted shells, and on shells 2 and 3 a computation over random views agrees to eight digits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality RH.BoostRotation

/-! ## 1. Two more relations from the triality -/

/-- `(y₀ − y₁ + y₂ + y₃)(y₀ − y₁ − y₂ − y₃)(y₀ + y₁ + y₂ − y₃)(y₀ + y₁ − y₂ + y₃)(−y₄ + y₅ + y₆ + y₇)(−y₄ + y₅ − y₆ − y₇)(−y₄ − y₅ + y₆ − y₇)(−y₄ − y₅ − y₆ + y₇)`: the product of the eight coordinates of `2 t y`. -/
def P5 : Poly8 := [
  (1, ![4, 0, 0, 0, 4, 0, 0, 0]),
  (-2, ![4, 0, 0, 0, 2, 2, 0, 0]),
  (-2, ![4, 0, 0, 0, 2, 0, 2, 0]),
  (-2, ![4, 0, 0, 0, 2, 0, 0, 2]),
  (-8, ![4, 0, 0, 0, 1, 1, 1, 1]),
  (1, ![4, 0, 0, 0, 0, 4, 0, 0]),
  (-2, ![4, 0, 0, 0, 0, 2, 2, 0]),
  (-2, ![4, 0, 0, 0, 0, 2, 0, 2]),
  (1, ![4, 0, 0, 0, 0, 0, 4, 0]),
  (-2, ![4, 0, 0, 0, 0, 0, 2, 2]),
  (1, ![4, 0, 0, 0, 0, 0, 0, 4]),
  (-2, ![2, 2, 0, 0, 4, 0, 0, 0]),
  (4, ![2, 2, 0, 0, 2, 2, 0, 0]),
  (4, ![2, 2, 0, 0, 2, 0, 2, 0]),
  (4, ![2, 2, 0, 0, 2, 0, 0, 2]),
  (16, ![2, 2, 0, 0, 1, 1, 1, 1]),
  (-2, ![2, 2, 0, 0, 0, 4, 0, 0]),
  (4, ![2, 2, 0, 0, 0, 2, 2, 0]),
  (4, ![2, 2, 0, 0, 0, 2, 0, 2]),
  (-2, ![2, 2, 0, 0, 0, 0, 4, 0]),
  (4, ![2, 2, 0, 0, 0, 0, 2, 2]),
  (-2, ![2, 2, 0, 0, 0, 0, 0, 4]),
  (-2, ![2, 0, 2, 0, 4, 0, 0, 0]),
  (4, ![2, 0, 2, 0, 2, 2, 0, 0]),
  (4, ![2, 0, 2, 0, 2, 0, 2, 0]),
  (4, ![2, 0, 2, 0, 2, 0, 0, 2]),
  (16, ![2, 0, 2, 0, 1, 1, 1, 1]),
  (-2, ![2, 0, 2, 0, 0, 4, 0, 0]),
  (4, ![2, 0, 2, 0, 0, 2, 2, 0]),
  (4, ![2, 0, 2, 0, 0, 2, 0, 2]),
  (-2, ![2, 0, 2, 0, 0, 0, 4, 0]),
  (4, ![2, 0, 2, 0, 0, 0, 2, 2]),
  (-2, ![2, 0, 2, 0, 0, 0, 0, 4]),
  (-2, ![2, 0, 0, 2, 4, 0, 0, 0]),
  (4, ![2, 0, 0, 2, 2, 2, 0, 0]),
  (4, ![2, 0, 0, 2, 2, 0, 2, 0]),
  (4, ![2, 0, 0, 2, 2, 0, 0, 2]),
  (16, ![2, 0, 0, 2, 1, 1, 1, 1]),
  (-2, ![2, 0, 0, 2, 0, 4, 0, 0]),
  (4, ![2, 0, 0, 2, 0, 2, 2, 0]),
  (4, ![2, 0, 0, 2, 0, 2, 0, 2]),
  (-2, ![2, 0, 0, 2, 0, 0, 4, 0]),
  (4, ![2, 0, 0, 2, 0, 0, 2, 2]),
  (-2, ![2, 0, 0, 2, 0, 0, 0, 4]),
  (-8, ![1, 1, 1, 1, 4, 0, 0, 0]),
  (16, ![1, 1, 1, 1, 2, 2, 0, 0]),
  (16, ![1, 1, 1, 1, 2, 0, 2, 0]),
  (16, ![1, 1, 1, 1, 2, 0, 0, 2]),
  (64, ![1, 1, 1, 1, 1, 1, 1, 1]),
  (-8, ![1, 1, 1, 1, 0, 4, 0, 0]),
  (16, ![1, 1, 1, 1, 0, 2, 2, 0]),
  (16, ![1, 1, 1, 1, 0, 2, 0, 2]),
  (-8, ![1, 1, 1, 1, 0, 0, 4, 0]),
  (16, ![1, 1, 1, 1, 0, 0, 2, 2]),
  (-8, ![1, 1, 1, 1, 0, 0, 0, 4]),
  (1, ![0, 4, 0, 0, 4, 0, 0, 0]),
  (-2, ![0, 4, 0, 0, 2, 2, 0, 0]),
  (-2, ![0, 4, 0, 0, 2, 0, 2, 0]),
  (-2, ![0, 4, 0, 0, 2, 0, 0, 2]),
  (-8, ![0, 4, 0, 0, 1, 1, 1, 1]),
  (1, ![0, 4, 0, 0, 0, 4, 0, 0]),
  (-2, ![0, 4, 0, 0, 0, 2, 2, 0]),
  (-2, ![0, 4, 0, 0, 0, 2, 0, 2]),
  (1, ![0, 4, 0, 0, 0, 0, 4, 0]),
  (-2, ![0, 4, 0, 0, 0, 0, 2, 2]),
  (1, ![0, 4, 0, 0, 0, 0, 0, 4]),
  (-2, ![0, 2, 2, 0, 4, 0, 0, 0]),
  (4, ![0, 2, 2, 0, 2, 2, 0, 0]),
  (4, ![0, 2, 2, 0, 2, 0, 2, 0]),
  (4, ![0, 2, 2, 0, 2, 0, 0, 2]),
  (16, ![0, 2, 2, 0, 1, 1, 1, 1]),
  (-2, ![0, 2, 2, 0, 0, 4, 0, 0]),
  (4, ![0, 2, 2, 0, 0, 2, 2, 0]),
  (4, ![0, 2, 2, 0, 0, 2, 0, 2]),
  (-2, ![0, 2, 2, 0, 0, 0, 4, 0]),
  (4, ![0, 2, 2, 0, 0, 0, 2, 2]),
  (-2, ![0, 2, 2, 0, 0, 0, 0, 4]),
  (-2, ![0, 2, 0, 2, 4, 0, 0, 0]),
  (4, ![0, 2, 0, 2, 2, 2, 0, 0]),
  (4, ![0, 2, 0, 2, 2, 0, 2, 0]),
  (4, ![0, 2, 0, 2, 2, 0, 0, 2]),
  (16, ![0, 2, 0, 2, 1, 1, 1, 1]),
  (-2, ![0, 2, 0, 2, 0, 4, 0, 0]),
  (4, ![0, 2, 0, 2, 0, 2, 2, 0]),
  (4, ![0, 2, 0, 2, 0, 2, 0, 2]),
  (-2, ![0, 2, 0, 2, 0, 0, 4, 0]),
  (4, ![0, 2, 0, 2, 0, 0, 2, 2]),
  (-2, ![0, 2, 0, 2, 0, 0, 0, 4]),
  (1, ![0, 0, 4, 0, 4, 0, 0, 0]),
  (-2, ![0, 0, 4, 0, 2, 2, 0, 0]),
  (-2, ![0, 0, 4, 0, 2, 0, 2, 0]),
  (-2, ![0, 0, 4, 0, 2, 0, 0, 2]),
  (-8, ![0, 0, 4, 0, 1, 1, 1, 1]),
  (1, ![0, 0, 4, 0, 0, 4, 0, 0]),
  (-2, ![0, 0, 4, 0, 0, 2, 2, 0]),
  (-2, ![0, 0, 4, 0, 0, 2, 0, 2]),
  (1, ![0, 0, 4, 0, 0, 0, 4, 0]),
  (-2, ![0, 0, 4, 0, 0, 0, 2, 2]),
  (1, ![0, 0, 4, 0, 0, 0, 0, 4]),
  (-2, ![0, 0, 2, 2, 4, 0, 0, 0]),
  (4, ![0, 0, 2, 2, 2, 2, 0, 0]),
  (4, ![0, 0, 2, 2, 2, 0, 2, 0]),
  (4, ![0, 0, 2, 2, 2, 0, 0, 2]),
  (16, ![0, 0, 2, 2, 1, 1, 1, 1]),
  (-2, ![0, 0, 2, 2, 0, 4, 0, 0]),
  (4, ![0, 0, 2, 2, 0, 2, 2, 0]),
  (4, ![0, 0, 2, 2, 0, 2, 0, 2]),
  (-2, ![0, 0, 2, 2, 0, 0, 4, 0]),
  (4, ![0, 0, 2, 2, 0, 0, 2, 2]),
  (-2, ![0, 0, 2, 2, 0, 0, 0, 4]),
  (1, ![0, 0, 0, 4, 4, 0, 0, 0]),
  (-2, ![0, 0, 0, 4, 2, 2, 0, 0]),
  (-2, ![0, 0, 0, 4, 2, 0, 2, 0]),
  (-2, ![0, 0, 0, 4, 2, 0, 0, 2]),
  (-8, ![0, 0, 0, 4, 1, 1, 1, 1]),
  (1, ![0, 0, 0, 4, 0, 4, 0, 0]),
  (-2, ![0, 0, 0, 4, 0, 2, 2, 0]),
  (-2, ![0, 0, 0, 4, 0, 2, 0, 2]),
  (1, ![0, 0, 0, 4, 0, 0, 4, 0]),
  (-2, ![0, 0, 0, 4, 0, 0, 2, 2]),
  (1, ![0, 0, 0, 4, 0, 0, 0, 4])]

/-- `(y₀ + y₁ + y₂ − y₃)²(y₀ + y₁ − y₂ + y₃)²(−y₄ + y₅ + y₆ + y₇)(−y₄ + y₅ − y₆ − y₇)(−y₄ − y₅ + y₆ − y₇)(−y₄ − y₅ − y₆ + y₇)`: `(2ty)₂²(2ty)₃²(2ty)₄(2ty)₅(2ty)₆(2ty)₇`, across the two blocks of the triality. -/
def PX : Poly8 := [
  (1, ![4, 0, 0, 0, 4, 0, 0, 0]),
  (-2, ![4, 0, 0, 0, 2, 2, 0, 0]),
  (-2, ![4, 0, 0, 0, 2, 0, 2, 0]),
  (-2, ![4, 0, 0, 0, 2, 0, 0, 2]),
  (-8, ![4, 0, 0, 0, 1, 1, 1, 1]),
  (1, ![4, 0, 0, 0, 0, 4, 0, 0]),
  (-2, ![4, 0, 0, 0, 0, 2, 2, 0]),
  (-2, ![4, 0, 0, 0, 0, 2, 0, 2]),
  (1, ![4, 0, 0, 0, 0, 0, 4, 0]),
  (-2, ![4, 0, 0, 0, 0, 0, 2, 2]),
  (1, ![4, 0, 0, 0, 0, 0, 0, 4]),
  (4, ![3, 1, 0, 0, 4, 0, 0, 0]),
  (-8, ![3, 1, 0, 0, 2, 2, 0, 0]),
  (-8, ![3, 1, 0, 0, 2, 0, 2, 0]),
  (-8, ![3, 1, 0, 0, 2, 0, 0, 2]),
  (-32, ![3, 1, 0, 0, 1, 1, 1, 1]),
  (4, ![3, 1, 0, 0, 0, 4, 0, 0]),
  (-8, ![3, 1, 0, 0, 0, 2, 2, 0]),
  (-8, ![3, 1, 0, 0, 0, 2, 0, 2]),
  (4, ![3, 1, 0, 0, 0, 0, 4, 0]),
  (-8, ![3, 1, 0, 0, 0, 0, 2, 2]),
  (4, ![3, 1, 0, 0, 0, 0, 0, 4]),
  (6, ![2, 2, 0, 0, 4, 0, 0, 0]),
  (-12, ![2, 2, 0, 0, 2, 2, 0, 0]),
  (-12, ![2, 2, 0, 0, 2, 0, 2, 0]),
  (-12, ![2, 2, 0, 0, 2, 0, 0, 2]),
  (-48, ![2, 2, 0, 0, 1, 1, 1, 1]),
  (6, ![2, 2, 0, 0, 0, 4, 0, 0]),
  (-12, ![2, 2, 0, 0, 0, 2, 2, 0]),
  (-12, ![2, 2, 0, 0, 0, 2, 0, 2]),
  (6, ![2, 2, 0, 0, 0, 0, 4, 0]),
  (-12, ![2, 2, 0, 0, 0, 0, 2, 2]),
  (6, ![2, 2, 0, 0, 0, 0, 0, 4]),
  (-2, ![2, 0, 2, 0, 4, 0, 0, 0]),
  (4, ![2, 0, 2, 0, 2, 2, 0, 0]),
  (4, ![2, 0, 2, 0, 2, 0, 2, 0]),
  (4, ![2, 0, 2, 0, 2, 0, 0, 2]),
  (16, ![2, 0, 2, 0, 1, 1, 1, 1]),
  (-2, ![2, 0, 2, 0, 0, 4, 0, 0]),
  (4, ![2, 0, 2, 0, 0, 2, 2, 0]),
  (4, ![2, 0, 2, 0, 0, 2, 0, 2]),
  (-2, ![2, 0, 2, 0, 0, 0, 4, 0]),
  (4, ![2, 0, 2, 0, 0, 0, 2, 2]),
  (-2, ![2, 0, 2, 0, 0, 0, 0, 4]),
  (4, ![2, 0, 1, 1, 4, 0, 0, 0]),
  (-8, ![2, 0, 1, 1, 2, 2, 0, 0]),
  (-8, ![2, 0, 1, 1, 2, 0, 2, 0]),
  (-8, ![2, 0, 1, 1, 2, 0, 0, 2]),
  (-32, ![2, 0, 1, 1, 1, 1, 1, 1]),
  (4, ![2, 0, 1, 1, 0, 4, 0, 0]),
  (-8, ![2, 0, 1, 1, 0, 2, 2, 0]),
  (-8, ![2, 0, 1, 1, 0, 2, 0, 2]),
  (4, ![2, 0, 1, 1, 0, 0, 4, 0]),
  (-8, ![2, 0, 1, 1, 0, 0, 2, 2]),
  (4, ![2, 0, 1, 1, 0, 0, 0, 4]),
  (-2, ![2, 0, 0, 2, 4, 0, 0, 0]),
  (4, ![2, 0, 0, 2, 2, 2, 0, 0]),
  (4, ![2, 0, 0, 2, 2, 0, 2, 0]),
  (4, ![2, 0, 0, 2, 2, 0, 0, 2]),
  (16, ![2, 0, 0, 2, 1, 1, 1, 1]),
  (-2, ![2, 0, 0, 2, 0, 4, 0, 0]),
  (4, ![2, 0, 0, 2, 0, 2, 2, 0]),
  (4, ![2, 0, 0, 2, 0, 2, 0, 2]),
  (-2, ![2, 0, 0, 2, 0, 0, 4, 0]),
  (4, ![2, 0, 0, 2, 0, 0, 2, 2]),
  (-2, ![2, 0, 0, 2, 0, 0, 0, 4]),
  (4, ![1, 3, 0, 0, 4, 0, 0, 0]),
  (-8, ![1, 3, 0, 0, 2, 2, 0, 0]),
  (-8, ![1, 3, 0, 0, 2, 0, 2, 0]),
  (-8, ![1, 3, 0, 0, 2, 0, 0, 2]),
  (-32, ![1, 3, 0, 0, 1, 1, 1, 1]),
  (4, ![1, 3, 0, 0, 0, 4, 0, 0]),
  (-8, ![1, 3, 0, 0, 0, 2, 2, 0]),
  (-8, ![1, 3, 0, 0, 0, 2, 0, 2]),
  (4, ![1, 3, 0, 0, 0, 0, 4, 0]),
  (-8, ![1, 3, 0, 0, 0, 0, 2, 2]),
  (4, ![1, 3, 0, 0, 0, 0, 0, 4]),
  (-4, ![1, 1, 2, 0, 4, 0, 0, 0]),
  (8, ![1, 1, 2, 0, 2, 2, 0, 0]),
  (8, ![1, 1, 2, 0, 2, 0, 2, 0]),
  (8, ![1, 1, 2, 0, 2, 0, 0, 2]),
  (32, ![1, 1, 2, 0, 1, 1, 1, 1]),
  (-4, ![1, 1, 2, 0, 0, 4, 0, 0]),
  (8, ![1, 1, 2, 0, 0, 2, 2, 0]),
  (8, ![1, 1, 2, 0, 0, 2, 0, 2]),
  (-4, ![1, 1, 2, 0, 0, 0, 4, 0]),
  (8, ![1, 1, 2, 0, 0, 0, 2, 2]),
  (-4, ![1, 1, 2, 0, 0, 0, 0, 4]),
  (8, ![1, 1, 1, 1, 4, 0, 0, 0]),
  (-16, ![1, 1, 1, 1, 2, 2, 0, 0]),
  (-16, ![1, 1, 1, 1, 2, 0, 2, 0]),
  (-16, ![1, 1, 1, 1, 2, 0, 0, 2]),
  (-64, ![1, 1, 1, 1, 1, 1, 1, 1]),
  (8, ![1, 1, 1, 1, 0, 4, 0, 0]),
  (-16, ![1, 1, 1, 1, 0, 2, 2, 0]),
  (-16, ![1, 1, 1, 1, 0, 2, 0, 2]),
  (8, ![1, 1, 1, 1, 0, 0, 4, 0]),
  (-16, ![1, 1, 1, 1, 0, 0, 2, 2]),
  (8, ![1, 1, 1, 1, 0, 0, 0, 4]),
  (-4, ![1, 1, 0, 2, 4, 0, 0, 0]),
  (8, ![1, 1, 0, 2, 2, 2, 0, 0]),
  (8, ![1, 1, 0, 2, 2, 0, 2, 0]),
  (8, ![1, 1, 0, 2, 2, 0, 0, 2]),
  (32, ![1, 1, 0, 2, 1, 1, 1, 1]),
  (-4, ![1, 1, 0, 2, 0, 4, 0, 0]),
  (8, ![1, 1, 0, 2, 0, 2, 2, 0]),
  (8, ![1, 1, 0, 2, 0, 2, 0, 2]),
  (-4, ![1, 1, 0, 2, 0, 0, 4, 0]),
  (8, ![1, 1, 0, 2, 0, 0, 2, 2]),
  (-4, ![1, 1, 0, 2, 0, 0, 0, 4]),
  (1, ![0, 4, 0, 0, 4, 0, 0, 0]),
  (-2, ![0, 4, 0, 0, 2, 2, 0, 0]),
  (-2, ![0, 4, 0, 0, 2, 0, 2, 0]),
  (-2, ![0, 4, 0, 0, 2, 0, 0, 2]),
  (-8, ![0, 4, 0, 0, 1, 1, 1, 1]),
  (1, ![0, 4, 0, 0, 0, 4, 0, 0]),
  (-2, ![0, 4, 0, 0, 0, 2, 2, 0]),
  (-2, ![0, 4, 0, 0, 0, 2, 0, 2]),
  (1, ![0, 4, 0, 0, 0, 0, 4, 0]),
  (-2, ![0, 4, 0, 0, 0, 0, 2, 2]),
  (1, ![0, 4, 0, 0, 0, 0, 0, 4]),
  (-2, ![0, 2, 2, 0, 4, 0, 0, 0]),
  (4, ![0, 2, 2, 0, 2, 2, 0, 0]),
  (4, ![0, 2, 2, 0, 2, 0, 2, 0]),
  (4, ![0, 2, 2, 0, 2, 0, 0, 2]),
  (16, ![0, 2, 2, 0, 1, 1, 1, 1]),
  (-2, ![0, 2, 2, 0, 0, 4, 0, 0]),
  (4, ![0, 2, 2, 0, 0, 2, 2, 0]),
  (4, ![0, 2, 2, 0, 0, 2, 0, 2]),
  (-2, ![0, 2, 2, 0, 0, 0, 4, 0]),
  (4, ![0, 2, 2, 0, 0, 0, 2, 2]),
  (-2, ![0, 2, 2, 0, 0, 0, 0, 4]),
  (4, ![0, 2, 1, 1, 4, 0, 0, 0]),
  (-8, ![0, 2, 1, 1, 2, 2, 0, 0]),
  (-8, ![0, 2, 1, 1, 2, 0, 2, 0]),
  (-8, ![0, 2, 1, 1, 2, 0, 0, 2]),
  (-32, ![0, 2, 1, 1, 1, 1, 1, 1]),
  (4, ![0, 2, 1, 1, 0, 4, 0, 0]),
  (-8, ![0, 2, 1, 1, 0, 2, 2, 0]),
  (-8, ![0, 2, 1, 1, 0, 2, 0, 2]),
  (4, ![0, 2, 1, 1, 0, 0, 4, 0]),
  (-8, ![0, 2, 1, 1, 0, 0, 2, 2]),
  (4, ![0, 2, 1, 1, 0, 0, 0, 4]),
  (-2, ![0, 2, 0, 2, 4, 0, 0, 0]),
  (4, ![0, 2, 0, 2, 2, 2, 0, 0]),
  (4, ![0, 2, 0, 2, 2, 0, 2, 0]),
  (4, ![0, 2, 0, 2, 2, 0, 0, 2]),
  (16, ![0, 2, 0, 2, 1, 1, 1, 1]),
  (-2, ![0, 2, 0, 2, 0, 4, 0, 0]),
  (4, ![0, 2, 0, 2, 0, 2, 2, 0]),
  (4, ![0, 2, 0, 2, 0, 2, 0, 2]),
  (-2, ![0, 2, 0, 2, 0, 0, 4, 0]),
  (4, ![0, 2, 0, 2, 0, 0, 2, 2]),
  (-2, ![0, 2, 0, 2, 0, 0, 0, 4]),
  (1, ![0, 0, 4, 0, 4, 0, 0, 0]),
  (-2, ![0, 0, 4, 0, 2, 2, 0, 0]),
  (-2, ![0, 0, 4, 0, 2, 0, 2, 0]),
  (-2, ![0, 0, 4, 0, 2, 0, 0, 2]),
  (-8, ![0, 0, 4, 0, 1, 1, 1, 1]),
  (1, ![0, 0, 4, 0, 0, 4, 0, 0]),
  (-2, ![0, 0, 4, 0, 0, 2, 2, 0]),
  (-2, ![0, 0, 4, 0, 0, 2, 0, 2]),
  (1, ![0, 0, 4, 0, 0, 0, 4, 0]),
  (-2, ![0, 0, 4, 0, 0, 0, 2, 2]),
  (1, ![0, 0, 4, 0, 0, 0, 0, 4]),
  (-4, ![0, 0, 3, 1, 4, 0, 0, 0]),
  (8, ![0, 0, 3, 1, 2, 2, 0, 0]),
  (8, ![0, 0, 3, 1, 2, 0, 2, 0]),
  (8, ![0, 0, 3, 1, 2, 0, 0, 2]),
  (32, ![0, 0, 3, 1, 1, 1, 1, 1]),
  (-4, ![0, 0, 3, 1, 0, 4, 0, 0]),
  (8, ![0, 0, 3, 1, 0, 2, 2, 0]),
  (8, ![0, 0, 3, 1, 0, 2, 0, 2]),
  (-4, ![0, 0, 3, 1, 0, 0, 4, 0]),
  (8, ![0, 0, 3, 1, 0, 0, 2, 2]),
  (-4, ![0, 0, 3, 1, 0, 0, 0, 4]),
  (6, ![0, 0, 2, 2, 4, 0, 0, 0]),
  (-12, ![0, 0, 2, 2, 2, 2, 0, 0]),
  (-12, ![0, 0, 2, 2, 2, 0, 2, 0]),
  (-12, ![0, 0, 2, 2, 2, 0, 0, 2]),
  (-48, ![0, 0, 2, 2, 1, 1, 1, 1]),
  (6, ![0, 0, 2, 2, 0, 4, 0, 0]),
  (-12, ![0, 0, 2, 2, 0, 2, 2, 0]),
  (-12, ![0, 0, 2, 2, 0, 2, 0, 2]),
  (6, ![0, 0, 2, 2, 0, 0, 4, 0]),
  (-12, ![0, 0, 2, 2, 0, 0, 2, 2]),
  (6, ![0, 0, 2, 2, 0, 0, 0, 4]),
  (-4, ![0, 0, 1, 3, 4, 0, 0, 0]),
  (8, ![0, 0, 1, 3, 2, 2, 0, 0]),
  (8, ![0, 0, 1, 3, 2, 0, 2, 0]),
  (8, ![0, 0, 1, 3, 2, 0, 0, 2]),
  (32, ![0, 0, 1, 3, 1, 1, 1, 1]),
  (-4, ![0, 0, 1, 3, 0, 4, 0, 0]),
  (8, ![0, 0, 1, 3, 0, 2, 2, 0]),
  (8, ![0, 0, 1, 3, 0, 2, 0, 2]),
  (-4, ![0, 0, 1, 3, 0, 0, 4, 0]),
  (8, ![0, 0, 1, 3, 0, 0, 2, 2]),
  (-4, ![0, 0, 1, 3, 0, 0, 0, 4]),
  (1, ![0, 0, 0, 4, 4, 0, 0, 0]),
  (-2, ![0, 0, 0, 4, 2, 2, 0, 0]),
  (-2, ![0, 0, 0, 4, 2, 0, 2, 0]),
  (-2, ![0, 0, 0, 4, 2, 0, 0, 2]),
  (-8, ![0, 0, 0, 4, 1, 1, 1, 1]),
  (1, ![0, 0, 0, 4, 0, 4, 0, 0]),
  (-2, ![0, 0, 0, 4, 0, 2, 2, 0]),
  (-2, ![0, 0, 0, 4, 0, 2, 0, 2]),
  (1, ![0, 0, 0, 4, 0, 0, 4, 0]),
  (-2, ![0, 0, 0, 4, 0, 0, 2, 2]),
  (1, ![0, 0, 0, 4, 0, 0, 0, 4])]

theorem P5_deg : ∀ t ∈ P5, ∑ k, t.2 k = 8 := by decide +kernel
theorem PX_deg : ∀ t ∈ PX, ∑ k, t.2 k = 8 := by decide +kernel
theorem P5_coefs : coefs P5 = ![0, 0, 16, -96, 144, 64, 128] := by decide +kernel
theorem PX_coefs : coefs PX = ![0, 0, 16, -32, -48, -64, -128] := by decide +kernel

set_option maxRecDepth 100000 in
theorem P5_eval (y : Fin 8 → ℤ) :
    peval P5 y = (y 0 - y 1 + y 2 + y 3) * (y 0 - y 1 - y 2 - y 3) * (y 0 + y 1 + y 2 - y 3) * (y 0 + y 1 - y 2 + y 3) *
      ((-y 4 + y 5 + y 6 + y 7) * (-y 4 + y 5 - y 6 - y 7) * (-y 4 - y 5 + y 6 - y 7) * (-y 4 - y 5 - y 6 + y 7)) := by
  simp [peval, P5, mono, Fin.prod_univ_eight]
  ring

set_option maxRecDepth 100000 in
theorem PX_eval (y : Fin 8 → ℤ) :
    peval PX y = (y 0 + y 1 + y 2 - y 3) ^ 2 * (y 0 + y 1 - y 2 + y 3) ^ 2 *
      ((-y 4 + y 5 + y 6 + y 7) * (-y 4 + y 5 - y 6 - y 7) * (-y 4 - y 5 + y 6 - y 7) * (-y 4 - y 5 - y 6 + y 7)) := by
  simp [peval, PX, mono, Fin.prod_univ_eight]
  ring

/-- From the triality, `∑ ∏ᵢ (2ty)ᵢ = 256 ∑ ∏ᵢ yᵢ`. -/
theorem rel5 (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval P5 y = 256 * classVal n 5 := by
  have hc : classVal n 5 = ∑ y ∈ e8ShellDbl n, y 0 * y 1 * y 2 * y 3 * (y 4 * y 5 * y 6 * y 7) := by
    rw [classVal_of_ne n (by decide)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [mono, rep, Fin.prod_univ_eight]
    ring
  rw [hc, ← sum_e8ShellDbl_tri n (fun y => y 0 * y 1 * y 2 * y 3 * (y 4 * y 5 * y 6 * y 7)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := two_mul_tri_explicit ((mem_e8ShellDbl n y).1 hy).1
  rw [P5_eval, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  ring

/-- From the triality, across its two blocks: `∑ (2ty)₂²(2ty)₃²(2ty)₄(2ty)₅(2ty)₆(2ty)₇ = 256 ∑ y₂²y₃²y₄y₅y₆y₇ = 0`. -/
theorem relX (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval PX y = 0 := by
  have hz : ∑ y ∈ e8ShellDbl n, y 2 ^ 2 * y 3 ^ 2 * (y 4 * y 5 * y 6 * y 7) = 0 := by
    have h := msum_mixed n (α := ![0, 0, 2, 2, 1, 1, 1, 1]) (i := 4) (j := 0) (by decide) (by decide)
    rw [msum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [mono, Fin.prod_univ_eight]
    ring
  have key : ∑ y ∈ e8ShellDbl n, peval PX y = 256 * ∑ y ∈ e8ShellDbl n, y 2 ^ 2 * y 3 ^ 2 * (y 4 * y 5 * y 6 * y 7) := by
    rw [← sum_e8ShellDbl_tri n (fun y => y 2 ^ 2 * y 3 ^ 2 * (y 4 * y 5 * y 6 * y 7)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨-, -, h2, h3, h4, h5, h6, h7⟩ := two_mul_tri_explicit ((mem_e8ShellDbl n y).1 hy).1
    rw [PX_eval, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
    ring
  rw [key, hz, mul_zero]

/-! ## 2. All six class values -/

/-- The round constants: `4096` times the sphere's moments of `y₀⁸, y₀⁶y₁², y₀⁴y₁⁴, y₀⁴y₁²y₂², y₀²y₁²y₂²y₃², y₀⋯y₇` (`round_moments`). -/
def rnd : Fin 7 → ℚ := ![32, 32 / 7, 96 / 35, 32 / 35, 32 / 105, 0, 0]

/-- The constants of `Δ`. -/
def ram : Fin 7 → ℚ := ![-384, 384 / 7, 3456 / 7, -640 / 7, 384 / 7, 128, 0]

/-- The round constants are the sphere's: `4096 · (∏ (aₖ − 1)‼)/(8 · 10 · 12 · 14)` for the monomial `∏ yₖ^{aₖ}`, the first `4096 · sphereMoment 8 8`. -/
theorem round_moments :
    (∀ c : Fin 5, rnd (Fin.castLE (by norm_num) c) * 13440 = 4096 * ((∏ k, (rep (Fin.castLE (by norm_num) c) k - 1).doubleFactorial : ℕ) : ℚ)) ∧
      rnd 0 = 4096 * sphereMoment 8 8 ∧ rnd 5 = 0 := by
  refine ⟨fun c => ?_, by rw [sphereMoment_eight_eight]; norm_num [rnd], rfl⟩
  fin_cases c <;> simp [rnd, rep, Fin.prod_univ_eight, Nat.doubleFactorial] <;> norm_num

/-- **Every class value on every shell is round plus `τ(n)`.** -/
theorem classVal_closedC (n : ℕ) (c : Fin 7) :
    (classVal n c : ℂ) = (rnd c : ℂ) * (e8ShellDbl n).card * n ^ 4 + (ram c : ℂ) * RH.LeechLock.tau n := by
  have e1 := rel1 n
  have e2 := rel2 n
  have eN := relN n
  have eH := relH n
  have e5 := rel5 n
  have eX := relX n
  rw [sum_peval n P1 P1_deg, P1_coefs] at e1
  rw [sum_peval n P2 P2_deg, P2_coefs] at e2
  rw [sum_peval n PN PN_deg, PN_coefs] at eN
  rw [sum_peval n PRe PRe_deg, PRe_coefs] at eH
  rw [sum_peval n P5 P5_deg, P5_coefs] at e5
  rw [sum_peval n PX PX_deg, PX_coefs] at eX
  simp only [Fin.sum_univ_seven, classVal_six, mul_zero, add_zero] at e1 e2 eN eH e5 eX
  simp at e1 e2 eN eH e5 eX
  have e1' := congrArg (Int.cast : ℤ → ℂ) e1
  have e2' := congrArg (Int.cast : ℤ → ℂ) e2
  have eN' := congrArg (Int.cast : ℤ → ℂ) eN
  have e5' := congrArg (Int.cast : ℤ → ℂ) e5
  have eX' := congrArg (Int.cast : ℤ → ℂ) eX
  push_cast at e1' e2' eN' e5' eX' eH
  fin_cases c
  · simp only [rnd, ram]; push_cast
    linear_combination (-7 / 1920 : ℂ) * e1' + (7 / 640 : ℂ) * e2' + (1 / 128 : ℂ) * eN' + (-1 / 80 : ℂ) * eH
  · simp only [rnd, ram]; push_cast
    linear_combination (-1 / 13440 : ℂ) * e1' + (-1 / 128 : ℂ) * e2' + (1 / 896 : ℂ) * eN' + (1 / 560 : ℂ) * eH +
      (-1 / 64 : ℂ) * e5' + (3 / 64 : ℂ) * eX'
  · simp only [rnd, ram]; push_cast
    linear_combination (1 / 22400 : ℂ) * e1' + (-21 / 3200 : ℂ) * e2' + (3 / 4480 : ℂ) * eN' + (9 / 560 : ℂ) * eH +
      (-1 / 80 : ℂ) * e5' + (3 / 80 : ℂ) * eX'
  · simp only [rnd, ram]; push_cast
    linear_combination (1 / 67200 : ℂ) * e1' + (19 / 9600 : ℂ) * e2' + (1 / 4480 : ℂ) * eN' + (-1 / 336 : ℂ) * eH +
      (1 / 960 : ℂ) * e5' + (-1 / 320 : ℂ) * eX'
  · simp only [rnd, ram]; push_cast
    linear_combination (1 / 201600 : ℂ) * e1' + (-7 / 9600 : ℂ) * e2' + (1 / 13440 : ℂ) * eN' + (1 / 560 : ℂ) * eH +
      (1 / 480 : ℂ) * e5' + (-1 / 160 : ℂ) * eX'
  · simp only [rnd, ram]; push_cast
    linear_combination (-1 / 480 : ℂ) * e2' + (1 / 240 : ℂ) * eH + (-1 / 192 : ℂ) * e5'
  · simp [rnd, ram, classVal_six]

/-- `τ(n)` as a rational number, `(32 |S_n| n⁴ − ∑ y₀⁸)/384` (`tauQ_eq`, from `moment_eq`). -/
def tauQ (n : ℕ) : ℚ := (32 * (e8ShellDbl n).card * n ^ 4 - ∑ y ∈ e8ShellDbl n, ((y 0 : ℤ) : ℚ) ^ 8) / 384

theorem tauQ_eq (n : ℕ) : ((tauQ n : ℚ) : ℂ) = RH.LeechLock.tau n := by
  have h := moment_eq n
  unfold tauQ
  push_cast at h ⊢
  linear_combination (-1 / 384 : ℂ) * h

theorem tauQ_hecke (n : ℕ) : ((tauQ n : ℚ) : ℂ) = RH.HeckeTau.tau n := (tauQ_eq n).trans (leechTau_eq n)

theorem tauQ_one : tauQ 1 = 1 := by
  have h : ∑ y ∈ e8ShellDbl 1, ((y 0 : ℤ) : ℚ) ^ 8 = 7296 := by exact_mod_cast e8ShellDbl_moment_one
  unfold tauQ
  rw [h, e8ShellDbl_card_one]
  norm_num

/-- **Every class value on every shell is round plus `τ(n)`**, over `ℚ`. -/
theorem classVal_closed (n : ℕ) (c : Fin 7) :
    (classVal n c : ℚ) = rnd c * (e8ShellDbl n).card * n ^ 4 + ram c * tauQ n := by
  have h := classVal_closedC n c
  rw [← tauQ_eq] at h
  exact_mod_cast h

/-- **Every degree-8 monomial, summed over every shell, is round plus `τ(n)`.** -/
theorem msum_closed (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 8) :
    (msum n α : ℚ) = rnd (cls α) * (e8ShellDbl n).card * n ^ 4 + ram (cls α) * tauQ n := by
  rw [msum_eq_classVal n α hdeg]
  exact classVal_closed n _

/-! ## 3. Every view -/

/-- The quadratic form of a real matrix on a vector of the lattice. -/
def qf (M : Matrix (Fin 8) (Fin 8) ℝ) (y : Fin 8 → ℤ) : ℝ := ∑ a, ∑ b, M a b * ((y a : ℝ) * y b)

/-- The weight of four pairs of coordinates. -/
def wt (M : Matrix (Fin 8) (Fin 8) ℝ) (q : Fin 4 → Fin 8 × Fin 8) : ℝ := ∏ j, M (q j).1 (q j).2

/-- The exponents of four pairs of coordinates. -/
def expo (q : Fin 4 → Fin 8 × Fin 8) (k : Fin 8) : ℕ := #{j | (q j).1 = k} + #{j | (q j).2 = k}

theorem prod_coord (f : Fin 4 → Fin 8) (y : Fin 8 → ℤ) : ∏ j, (y (f j) : ℝ) = ∏ k, (y k : ℝ) ^ #{j | f j = k} := by
  have h := Finset.prod_fiberwise' (univ : Finset (Fin 4)) f (fun k => (y k : ℝ))
  simp only [Finset.prod_const] at h
  exact h.symm

theorem mono_expo (q : Fin 4 → Fin 8 × Fin 8) (y : Fin 8 → ℤ) :
    ((mono (expo q) y : ℤ) : ℝ) = ∏ j, ((y (q j).1 : ℝ) * y (q j).2) := by
  rw [Finset.prod_mul_distrib, prod_coord (fun j => (q j).1), prod_coord (fun j => (q j).2), ← Finset.prod_mul_distrib]
  simp [mono, expo, pow_add]

theorem expo_deg (q : Fin 4 → Fin 8 × Fin 8) : ∑ k, expo q k = 8 := by
  simp only [expo, Finset.sum_add_distrib]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun j => (q j).1) (s := univ) (t := univ) (fun _ _ => mem_univ _),
    ← Finset.card_eq_sum_card_fiberwise (f := fun j => (q j).2) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  simp

theorem qf_pow (M : Matrix (Fin 8) (Fin 8) ℝ) (y : Fin 8 → ℤ) :
    qf M y ^ 4 = ∑ q : Fin 4 → Fin 8 × Fin 8, wt M q * (mono (expo q) y : ℝ) := by
  have h1 : qf M y = ∑ p : Fin 8 × Fin 8, M p.1 p.2 * ((y p.1 : ℝ) * y p.2) := by
    rw [qf, ← Finset.univ_product_univ, Finset.sum_product]
  rw [h1, show (∑ p : Fin 8 × Fin 8, M p.1 p.2 * ((y p.1 : ℝ) * y p.2)) ^ 4 =
      ∏ _i : Fin 4, ∑ p : Fin 8 × Fin 8, M p.1 p.2 * ((y p.1 : ℝ) * y p.2) from (Fin.prod_const 4 _).symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mono_expo, wt, ← Finset.prod_mul_distrib]

theorem shell_qf_pow (M : Matrix (Fin 8) (Fin 8) ℝ) (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, qf M y ^ 4 = ∑ q : Fin 4 → Fin 8 × Fin 8, wt M q * (msum n (expo q) : ℝ) := by
  simp_rw [qf_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, msum]
  push_cast
  rfl

/-- The round part of a view, the same on every shell. -/
def rndQ (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 4 → Fin 8 × Fin 8, wt M q * (rnd (cls (expo q)) : ℝ)

/-- The part of a view that `Δ` carries, the same on every shell. -/
def ramQ (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 4 → Fin 8 × Fin 8, wt M q * (ram (cls (expo q)) : ℝ)

/-- **Every quartic of every view on every shell**: `∑_{S_n} (yᵀMy)⁴ = |S_n| n⁴ R(M) + τ(n) H(M)`. -/
theorem quartic_shell (M : Matrix (Fin 8) (Fin 8) ℝ) (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, qf M y ^ 4 = (e8ShellDbl n).card * n ^ 4 * rndQ M + (tauQ n : ℝ) * ramQ M := by
  rw [shell_qf_pow, rndQ, ramQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := congrArg (Rat.cast : ℚ → ℝ) (msum_closed n (expo q) (expo_deg q))
  push_cast at h
  rw [h]
  ring

/-- **The departure from round on the shell `n` is `τ(n)` times the departure on the roots**, for every real matrix. -/
theorem quartic_departure (M : Matrix (Fin 8) (Fin 8) ℝ) (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, qf M y ^ 4 - (e8ShellDbl n).card * n ^ 4 * rndQ M =
      (tauQ n : ℝ) * (∑ y ∈ e8ShellDbl 1, qf M y ^ 4 - 240 * rndQ M) := by
  have h1 := quartic_shell M 1
  rw [e8ShellDbl_card_one, tauQ_one] at h1
  rw [quartic_shell M n, h1]
  push_cast
  ring

/-- A vector of the lattice as a real vector. -/
def yR (y : Fin 8 → ℤ) : Fin 8 → ℝ := fun a => (y a : ℝ)

theorem norm_shell {n : ℕ} {y : Fin 8 → ℤ} (hy : y ∈ e8ShellDbl n) : dotProduct (yR y) (yR y) = 8 * n := by
  have h := ((mem_e8ShellDbl n y).1 hy).2
  have h' : ∑ i, ((y i : ℤ) : ℝ) ^ 2 = 8 * n := by exact_mod_cast h
  simpa [yR, dotProduct, sq] using h'

theorem qf_eq (M : Matrix (Fin 8) (Fin 8) ℝ) (y : Fin 8 → ℤ) : qf M y = dotProduct (yR y) (M.mulVec (yR y)) := (quad_eq M (yR y)).symm

/-- On the shell `n` the velocity under `P` is `yᵀ(2P − 1)y/(8n)`. -/
theorem vel_shell {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} {y : Fin 8 → ℤ} (hy : y ∈ e8ShellDbl n) :
    vel P (yR y) = qf ((2 : ℝ) • P - 1) y / (8 * n) := by
  rw [hP.vel_eq (norm_shell hy), qf_eq]
  congr 1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_shell hy]

/-- The round fourth moment of the velocity of a view. -/
def rndV (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := rndQ ((2 : ℝ) • P - 1) / 4096

/-- **Every view of every shell is round plus `τ(n)`**: the fourth powers of the velocities on `S_n`, against the round value, are `τ(n)/n⁴` times
the same on the roots. -/
theorem velocity_departure {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    ∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 4 - (e8ShellDbl n).card * rndV P =
      (tauQ n : ℝ) / n ^ 4 * (∑ y ∈ e8ShellDbl 1, vel P (yR y) ^ 4 - 240 * rndV P) := by
  have hs : ∀ m : ℕ, m ≠ 0 → ∑ y ∈ e8ShellDbl m, vel P (yR y) ^ 4 = (∑ y ∈ e8ShellDbl m, qf ((2 : ℝ) • P - 1) y ^ 4) / (4096 * m ^ 4) := by
    intro m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [vel_shell hP hy]
    field_simp
    ring
  have hd := quartic_departure ((2 : ℝ) • P - 1) n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hs n hn, hs 1 one_ne_zero, rndV]
  field_simp
  linear_combination hd

theorem card_shell {n : ℕ} (hn : n ≠ 0) : ((e8ShellDbl n).card : ℝ) = 240 * ArithmeticFunction.sigma 3 n := by
  have hset : {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} = ↑(e8ShellDbl n) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_e8ShellDbl]
    exact Iff.rfl
  have h := RH.E8Modular.e8Count_eq n hn
  rw [RH.Thesis.PackingE8.e8Count, hset, Set.ncard_coe_finset] at h
  exact_mod_cast h

/-- The ratio `τ(n)/(n⁴ σ₃(n))`. -/
def ratio (n : ℕ) : ℝ := (tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n)

/-- **The mean fourth power of the velocity on `S_n`, against the round value, is `τ(n)/(n⁴ σ₃(n))` times the same on the roots**, for every view. -/
theorem mean_departure {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    (∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 4) / (e8ShellDbl n).card - rndV P =
      ratio n * ((∑ y ∈ e8ShellDbl 1, vel P (yR y) ^ 4) / 240 - rndV P) := by
  have h := velocity_departure hP hn
  have hc := card_shell hn
  have hs : (0 : ℝ) < ArithmeticFunction.sigma 3 n := by exact_mod_cast ArithmeticFunction.sigma_pos 3 n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hc] at h
  have hS2 : ∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 4 = 240 * ArithmeticFunction.sigma 3 n * rndV P +
      (tauQ n : ℝ) / n ^ 4 * (∑ y ∈ e8ShellDbl 1, vel P (yR y) ^ 4 - 240 * rndV P) := by linarith
  rw [ratio, hc, hS2]
  field_simp
  ring

/-- **On the second and third shells the departure is `−1/6` and `1/9` of the roots'**, for every view: `τ(2) = −24`, `τ(3) = 252`. -/
theorem ratio_two_three : tauQ 2 = -24 ∧ tauQ 3 = 252 ∧ ratio 2 = -1 / 6 ∧ ratio 3 = 1 / 9 := by
  have m2 : ∑ y ∈ e8ShellDbl 2, ((y 0 : ℤ) : ℚ) ^ 8 = 1115136 := by exact_mod_cast e8ShellDbl_moment_two
  have m3 : ∑ y ∈ e8ShellDbl 3, ((y 0 : ℤ) : ℚ) ^ 8 = 17321472 := by exact_mod_cast e8ShellDbl_moment_three
  have t2 : tauQ 2 = -24 := by unfold tauQ; rw [m2, e8ShellDbl_card_two]; norm_num
  have t3 : tauQ 3 = 252 := by unfold tauQ; rw [m3, e8ShellDbl_card_three]; norm_num
  have s2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
  have s3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
  refine ⟨t2, t3, ?_, ?_⟩
  · rw [ratio, t2, s2]; norm_num
  · rw [ratio, t3, s3]; norm_num

/-! ## 4. The number theory of the ratio -/

theorem tauQ_mul {m n : ℕ} (h : m.Coprime n) : tauQ (m * n) = tauQ m * tauQ n := by
  have e := RH.HeckeTau.tau_mul_of_coprime h
  rw [← tauQ_hecke, ← tauQ_hecke, ← tauQ_hecke] at e
  exact_mod_cast e

/-- **The ratio is multiplicative**: Mordell's `τ` over `n⁴ σ₃(n)`. -/
theorem ratio_mul {m n : ℕ} (h : m.Coprime n) : ratio (m * n) = ratio m * ratio n := by
  unfold ratio
  rw [tauQ_mul h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [show ((m : ℝ) * n) ^ 4 * ((ArithmeticFunction.sigma 3 m : ℝ) * ArithmeticFunction.sigma 3 n) =
      ((m : ℝ) ^ 4 * ArithmeticFunction.sigma 3 m) * (n ^ 4 * ArithmeticFunction.sigma 3 n) by ring, mul_div_mul_comm]

theorem sigma_three_ge {n : ℕ} (hn : n ≠ 0) : (n : ℝ) ^ 3 ≤ ArithmeticFunction.sigma 3 n := by
  have h : n ^ 3 ≤ ArithmeticFunction.sigma 3 n := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d => d ^ 3) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)
  exact_mod_cast h

/-- **Every view of the large shells is round** (Hecke's bound `τ(n) = O(n⁶)`). -/
theorem ratio_tendsto : Filter.Tendsto ratio Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := RH.HeckeTau.tau_isBigO.bound
  have hb : ∀ᶠ n : ℕ in Filter.atTop, ‖ratio n‖ ≤ |C| * (1 / (n : ℝ)) := by
    filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn h1
    have hn0 : n ≠ 0 := by omega
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hs := sigma_three_ge hn0
    have ht : |(tauQ n : ℝ)| ≤ |C| * (n : ℝ) ^ 6 := by
      have e : ‖RH.HeckeTau.tau n‖ = |(tauQ n : ℝ)| := by
        rw [← tauQ_hecke, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      have e6 : ‖((n : ℝ) ^ (6 : ℝ))‖ = (n : ℝ) ^ 6 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact_mod_cast Real.rpow_natCast (n : ℝ) 6
      rw [← e]
      calc ‖RH.HeckeTau.tau n‖ ≤ C * ‖((n : ℝ) ^ (6 : ℝ))‖ := hn
        _ ≤ |C| * (n : ℝ) ^ 6 := by rw [e6]; gcongr; exact le_abs_self C
    rw [Real.norm_eq_abs, ratio, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n ^ 4 * ArithmeticFunction.sigma 3 n), div_le_iff₀ (by positivity)]
    calc |(tauQ n : ℝ)| ≤ |C| * (n : ℝ) ^ 6 := ht
      _ = |C| * (1 / n) * (n ^ 4 * n ^ 3) := by field_simp
      _ ≤ |C| * (1 / n) * (n ^ 4 * ArithmeticFunction.sigma 3 n) := by gcongr
  refine squeeze_zero_norm' hb ?_
  simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul |C|)

/-- At a prime, `σ₃(p) = p³ + 1`. -/
theorem sigma_three_prime {p : ℕ} (hp : p.Prime) : (ArithmeticFunction.sigma 3 p : ℝ) = (p : ℝ) ^ 3 + 1 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]
  ring

/-- **At a prime the ratio is the decay per step of a Hecke step of degree `p³ + 1`**: `r(p) = λ/(q + 1)`, `q = p³`, `λ = τ(p)/p⁴`. -/
theorem ratio_prime {p : ℕ} (hp : p.Prime) : ratio p = ((tauQ p : ℝ) / p ^ 4) / ((p : ℝ) ^ 3 + 1) := by
  rw [ratio, sigma_three_prime hp, div_div]

/-- **Ramanujan's conjecture for `τ` at `p` is the statement that every view of the shell `p` is round to within the time dilation of the step**, and
that its departure is rotation over boost, `cos θ / cosh(3 · ½ log p)`. -/
theorem ramanujan_iff_view {p : ℕ} (hp : p.Prime) :
    (|(tauQ p : ℝ)| ≤ 2 * √((p : ℝ) ^ 11) ↔ |ratio p| ≤ 1 / Real.cosh (rapidity ((p : ℝ) ^ 3))) ∧
      (|(tauQ p : ℝ)| ≤ 2 * √((p : ℝ) ^ 11) ↔ ∃ θ : ℝ, ratio p = Real.cos θ / Real.cosh (rapidity ((p : ℝ) ^ 3))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set q : ℝ := (p : ℝ) ^ 3 with hq_def
  have hq : 0 < q := by positivity
  have hsq : √((p : ℝ) ^ 11) = (p : ℝ) ^ 4 * √q := by
    rw [hq_def, show (p : ℝ) ^ 11 = ((p : ℝ) ^ 4) ^ 2 * (p : ℝ) ^ 3 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hc : 1 / Real.cosh (rapidity q) = 2 * √q / (q + 1) := by rw [cosh_rapidity hq, one_div_div]
  have hp4 : (0 : ℝ) < (p : ℝ) ^ 4 := by positivity
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  set lam : ℝ := (tauQ p : ℝ) / (p : ℝ) ^ 4 with hlam
  have hr : ratio p = lam / (q + 1) := ratio_prime hp
  have key : |(tauQ p : ℝ)| ≤ 2 * √((p : ℝ) ^ 11) ↔ |lam| ≤ 2 * √q := by
    rw [hsq, hlam, abs_div, abs_of_pos hp4, div_le_iff₀ hp4]
    constructor <;> intro h <;> nlinarith
  have first : |(tauQ p : ℝ)| ≤ 2 * √((p : ℝ) ^ 11) ↔ |ratio p| ≤ 1 / Real.cosh (rapidity q) := by
    rw [key, hr, hc, abs_div lam (q + 1), abs_of_pos hq1, div_le_div_iff_of_pos_right hq1]
  refine ⟨first, ⟨fun h => ?_, fun ⟨θ, hθ⟩ => ?_⟩⟩
  · obtain ⟨θ, hθ⟩ := angle_of_ramanujan hq (key.1 h)
    exact ⟨θ, by rw [hr, hθ, decay_ratio hq]⟩
  · refine first.2 ?_
    rw [hθ, abs_div, abs_of_pos (Real.cosh_pos _)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) (Real.cosh_pos _).le

end RH.DimensionVelocity
