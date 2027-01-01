import Vendor.Whole.Dec25.CongruentNumbers.PointCount

/-!
# A root number of order sixteen, read at `5`, where the curve is the Schwarzschild epoch

Mined from OpenAI's release of 31 December 2026, paper XV.B ("Periods and signed leading terms of algebraic Hecke
L-functions"), §6 and Lemma 6.2. There `A_D : y² = x³ + Dx` over `ℚ(i)`, `D = 1 − i`, has the point `(i, 1)`; its two Hecke
factors have simple central zeros whose derivatives have arguments `±π/16`. The phase is fixed by two point counts over `𝔽₅`,
one at each prime over `5`: with `i ≡ 2`, `D ≡ 4` and `#A_D(𝔽₅) = 8`, Frobenius `−1 − 2J`; with `i ≡ −2`, `D ≡ 3` and
`#A_D(𝔽₅) = 10`, Frobenius `−2 − J`; their product `5i` gives `W⁴ = η(5) = i`, so the root number has order `16`.

Proved here, by exact arithmetic in `ℤ[i]` and `ZMod 5`:
* `point_on_curve`: `1² = i³ + (1 − i) i` in `ℤ[i]`;
* `reductions`: `2² = 3² = −1` in `ZMod 5`, and `1 − 2 = 4`, `1 − 3 = 3`: the two reductions of `D`;
* `first_is_epoch`: the first reduction `y² = x³ + 4x` is `y² = x³ − x` over `𝔽₅`, the tree's Schwarzschild epoch;
* `card_first`, `card_second`: `#(y² = x³ + 4x)(𝔽₅) = 8`, `#(y² = x³ + 3x)(𝔽₅) = 10`, through the tree's
  `RH.CongruentNumber.card_shortCurve`; `epoch_trace_five`: the epoch's trace at `5` is `−2`;
* `frobenius_factors`: with `J² = −1`, `F² + 2F + 5 = (F + 1 + 2J)(F + 1 − 2J)` and `F² + 4F + 5 = (F + 2 + J)(F + 2 − J)`, the
  characteristic polynomials `F² − (6 − #)F + 5` of the two counts;
* `frobenius_norms`, `frobenius_product`: `−1 − 2i` and `−2 − i` have norm `5` and traces `−2`, `−4`, and
  `(−1 − 2i)(−2 − i) = 5i`.

What it teaches: at one of the two primes over `5` the quartic twist `A_D` is the Schwarzschild epoch, with Frobenius
`−1 − 2i`, the tree's Gaussian Frobenius (`RH.GaussianFrobenius`); the order-sixteen root number is read off that count and its
partner's.

Not proved here: the Hecke character, its conductor `(1 + i)⁷`, the root number `W` and `W⁴ = i`, the simplicity of the zeros
and the phase `π/16` (XV.B's theta-series estimate), and the choice of sign `−1 − 2J` over `−1 + 2J` (the differential of
Frobenius is zero).
-/

set_option autoImplicit false

namespace RH.EpochTwist

open RH.CongruentNumber

/-- `i` in the Gaussian integers. -/
def gI : GaussianInt := ⟨0, 1⟩

/-- **`(i, 1)` lies on `y² = x³ + (1 − i)x`.** -/
theorem point_on_curve : (1 : GaussianInt) ^ 2 = gI ^ 3 + (1 - gI) * gI := by decide

/-- **The two reductions at `5`**: `i ↦ 2` or `i ↦ 3 = −2` (both square to `−1`), and `D = 1 − i ↦ 4` or `3`. -/
theorem reductions :
    (2 : ZMod 5) ^ 2 = -1 ∧ (3 : ZMod 5) ^ 2 = -1 ∧ (1 - 2 : ZMod 5) = 4 ∧ (1 - 3 : ZMod 5) = 3 := by decide

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem ringChar_five : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num

/-- **The first reduction is the Schwarzschild epoch**: `y² = x³ + 4x` is `y² = x³ − x` over `𝔽₅`. -/
theorem first_is_epoch : shortCurve (4 : ZMod 5) 0 = shortCurve (-1) 0 := rfl

instance first_isElliptic : (shortCurve (4 : ZMod 5) 0).IsElliptic :=
  ⟨by rw [isUnit_iff_ne_zero]; simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; decide⟩

instance second_isElliptic : (shortCurve (3 : ZMod 5) 0).IsElliptic :=
  ⟨by rw [isUnit_iff_ne_zero]; simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; decide⟩

/-- **`#(y² = x³ + 4x)(𝔽₅) = 8`.** -/
theorem card_first : (Nat.card (shortCurve (4 : ZMod 5) 0).toAffine.Point : ℤ) = 8 := by
  rw [card_shortCurve ringChar_five]
  decide

/-- **`#(y² = x³ + 3x)(𝔽₅) = 10`.** -/
theorem card_second : (Nat.card (shortCurve (3 : ZMod 5) 0).toAffine.Point : ℤ) = 10 := by
  rw [card_shortCurve ringChar_five]
  decide

/-- **The Schwarzschild epoch has trace `−2` at `5`**: `8 = 5 + 1 − (−2)`. -/
theorem epoch_trace_five : trace (shortCurve (4 : ZMod 5) 0) = -2 := by
  have h := card_first
  rw [trace, ZMod.card]
  omega

/-- **The characteristic polynomials of the two counts factor over `ℤ[J]`, `J² = −1`.** -/
theorem frobenius_factors {R : Type*} [CommRing R] {J : R} (hJ : J ^ 2 = -1) (F : R) :
    F ^ 2 - (6 - 8) * F + 5 = (F + 1 + 2 * J) * (F + 1 - 2 * J) ∧
      F ^ 2 - (6 - 10) * F + 5 = (F + 2 + J) * (F + 2 - J) := by
  constructor
  · linear_combination (4 : R) * hJ
  · linear_combination hJ

/-- **`−1 − 2i` and `−2 − i` have norm `5`; their traces are `−2` and `−4`.** -/
theorem frobenius_norms :
    Zsqrtd.norm (⟨-1, -2⟩ : GaussianInt) = 5 ∧ Zsqrtd.norm (⟨-2, -1⟩ : GaussianInt) = 5 ∧
      2 * (⟨-1, -2⟩ : GaussianInt).re = -2 ∧ 2 * (⟨-2, -1⟩ : GaussianInt).re = -4 := by
  decide

/-- **`(−1 − 2i)(−2 − i) = 5i`**: the arithmetic Frobenius at the ideal `(5)`. -/
theorem frobenius_product : (⟨-1, -2⟩ : GaussianInt) * ⟨-2, -1⟩ = ⟨0, 5⟩ := by decide

end RH.EpochTwist

#print axioms RH.EpochTwist.point_on_curve
#print axioms RH.EpochTwist.reductions
#print axioms RH.EpochTwist.first_is_epoch
#print axioms RH.EpochTwist.card_first
#print axioms RH.EpochTwist.card_second
#print axioms RH.EpochTwist.epoch_trace_five
#print axioms RH.EpochTwist.frobenius_factors
#print axioms RH.EpochTwist.frobenius_norms
#print axioms RH.EpochTwist.frobenius_product
