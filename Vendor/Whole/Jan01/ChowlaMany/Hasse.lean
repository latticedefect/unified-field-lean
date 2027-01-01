import Vendor.Whole.Jan01.ChowlaMany.Legendre
import Vendor.Whole.Dec29.WeilFamily.JLine
import Vendor.Whole.Dec14.FreyStitch.SpinCircle

/-!
# The triple in degree two at the Hasse bound

Tom, 2027-01-01: "tripple".

`L(m) = Σ_y χ(y(y − 1)(y − m))` is minus the trace of Frobenius of Legendre's curve. Depressing the cubic
(`x(x − 1)(x − m) = (x − s)³ + A(x − s) + B`, `s = (1 + m)/3`, `legendre_depressed`; `4A³ + 27B² = −m²(m − 1)²`, `legendre_discr`)
puts it on the tree's short curve: `L(m) = −a(y² = x³ + Ax + B)` (`legendreSum_eq_neg_trace`, with
`RH.WeilFamily.traceOfFrobenius_shortW`), and Hasse (`RH.FreyStitch.hasse_bound`, from P2M's Hasse theorem) gives `L(m)² ≤ 4q`
(`legendreSum_sq_le`). So for three distinct shifts and `q` prime to 6 (`tripleQuad_sq_le`):

`|Σ_f μ(f + β₀) μ(f + β₁) μ(f + β₂)| ≤ 2 q^{3/2}` over the `q²` monic quadratics,

the Weil constant, against `RH.ChowlaMany.chowla_three_point`'s `96(⌊√q⌋ + 1)q + 120q` at `n = 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaMany

variable {F : Type} [Field F]

/-- The depressed Legendre cubic: `A = m − (1 + m)²/3`. -/
def legA (m : F) : F := m - (1 + m) ^ 2 / 3

/-- The depressed Legendre cubic: `B = s(s − 1)(s − m)`, `s = (1 + m)/3`. -/
def legB (m : F) : F := (1 + m) / 3 * ((1 + m) / 3 - 1) * ((1 + m) / 3 - m)

theorem legendre_depressed (h3 : (3 : F) ≠ 0) (m x : F) :
    x * (x - 1) * (x - m) = (x - (1 + m) / 3) ^ 3 + legA m * (x - (1 + m) / 3) + legB m := by
  unfold legA legB
  field_simp
  ring

theorem legendre_discr (h3 : (3 : F) ≠ 0) (m : F) :
    4 * legA m ^ 3 + 27 * legB m ^ 2 = -(m ^ 2 * (m - 1) ^ 2) := by
  unfold legA legB
  field_simp
  ring

theorem legendre_discr_ne_zero (h3 : (3 : F) ≠ 0) {m : F} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    4 * legA m ^ 3 + 27 * legB m ^ 2 ≠ 0 := by
  rw [legendre_discr h3]
  exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.2 h1)))

variable [Fintype F] [DecidableEq F]

/-- **`L(m)` is minus the trace of Frobenius** of `y² = x³ + Ax + B`, Legendre's curve depressed. -/
theorem legendreSum_eq_neg_trace (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {m : F} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    legendreSum m = -(RH.TowerCancellation.shortW (legA m) (legB m)).traceOfFrobenius := by
  rw [RH.WeilFamily.traceOfFrobenius_shortW hF _ _ (legendre_discr_ne_zero h3 h0 h1), neg_neg, legendreSum]
  exact Fintype.sum_equiv (Equiv.subRight ((1 + m) / 3)) _ _ fun x => by
    show quadraticChar F (x * (x - 1) * (x - m)) =
      quadraticChar F ((x - (1 + m) / 3) ^ 3 + legA m * (x - (1 + m) / 3) + legB m)
    rw [legendre_depressed h3]

/-- **Hasse for Legendre's sum**: `L(m)² ≤ 4q`. -/
theorem legendreSum_sq_le (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {m : F} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    legendreSum m ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have : (RH.TowerCancellation.shortW (legA m) (legB m)).IsElliptic :=
    RH.RankinPower.isElliptic_shortW h2 _ _ (legendre_discr_ne_zero h3 h0 h1)
  have hh := RH.FreyStitch.hasse_bound (RH.TowerCancellation.shortW (legA m) (legB m))
  rw [legendreSum_eq_neg_trace hF h3 h0 h1, neg_sq, ← Nat.card_eq_fintype_card]
  exact hh

/-- **Three-point Chowla in degree 2 at the Hasse bound**: for distinct `β₀, β₁, β₂` and `q` prime to 6,
`(Σ_f μ(f + β₀) μ(f + β₁) μ(f + β₂))² ≤ 4q³`, i.e. `|Σ| ≤ 2q^{3/2}`. -/
theorem tripleQuad_sq_le (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {β₀ β₁ β₂ : F} (h01 : β₀ ≠ β₁)
    (h02 : β₀ ≠ β₂) (h12 : β₁ ≠ β₂) :
    tripleQuad β₀ β₁ β₂ ^ 2 ≤ 4 * (Fintype.card F : ℤ) ^ 3 := by
  have hu : β₁ - β₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have h0 : (β₂ - β₀) / (β₁ - β₀) ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm h02)) hu
  have h1 : (β₂ - β₀) / (β₁ - β₀) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hu]
    intro h; exact h12 (by linear_combination -h)
  rw [tripleQuad_legendre hF h01]
  have hL := legendreSum_sq_le hF h3 h0 h1
  have hχ := quadraticChar_sq_one hu
  have e : ((Fintype.card F : ℤ) * quadraticChar F (β₁ - β₀) * legendreSum ((β₂ - β₀) / (β₁ - β₀))) ^ 2 =
      (Fintype.card F : ℤ) ^ 2 * legendreSum ((β₂ - β₀) / (β₁ - β₀)) ^ 2 := by
    rw [mul_pow, mul_pow, hχ]; ring
  rw [e]
  have hq : (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hL hq]

end RH.ChowlaMany

#print axioms RH.ChowlaMany.legendreSum_eq_neg_trace
#print axioms RH.ChowlaMany.legendreSum_sq_le
#print axioms RH.ChowlaMany.tripleQuad_sq_le
