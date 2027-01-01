import Vendor.Whole.Jan01.ChowlaMany.Many
import Vendor.Whole.Dec30.TwinPrime.ParityInput
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# Three-point Chowla in degree two is Legendre's curve; the three shifts permute as its points of order two

Tom, 2027-01-01: "tripple", "triality".

Over `𝔽_q`, `q` odd, on the `q²` monic quadratics `f = X² + bX + c` with constant shifts `β₀, β₁, β₂`:

`Σ_f μ(f + β₀) μ(f + β₁) μ(f + β₂) = q Σ_x χ((x − 4β₀)(x − 4β₁)(x − 4β₂))` (`tripleQuad_eq`),

and for `β₀ ≠ β₁` this is `q χ(β₁ − β₀) L(m)`, `m = (β₂ − β₀)/(β₁ − β₀)`, `L(m) = Σ_y χ(y(y − 1)(y − m))` (`tripleQuad_legendre`).
Legendre's curve `E_m : y² = x(x − 1)(x − m)` has `q + L(m)` affine points (`legendre_points`), so `L(m) = −a_q(E_m)` and the
three-point correlation in degree 2 is `−q χ(β₁ − β₀) a_q(E_m)`, the trace of Frobenius of one elliptic curve, exactly. At two points
the same sum is the constant `−q` (`RH.TwinPrime.chowla_quadratic`); the third point turns the constant into a curve. In every degree
the bound is `RH.ChowlaMany.chowla_three_point`.

The roots `0, 1, m` of the cubic are the shifts `β₀, β₁, β₂`, moved and scaled. The sum is symmetric in the shifts
(`tripleQuad_swap01`, `tripleQuad_swap12`), and the two transpositions act on the modulus as `m ↦ 1 − m` and `m ↦ 1/m`
(`modulus_swap01`, `modulus_swap12`): the anharmonic group `S₃ = GL₂(𝔽₂)` on the three points of order two of `E_m`. It changes
`L` by a quadratic character only (`legendreSum_one_sub`, `legendreSum_inv`) and fixes Legendre's `j` over every field
(`jLegendre_one_sub`, `jLegendre_inv`, `shifts_fix_j`, with the tree's `RH.CMCorners.jLegendre`; over `ℂ` the tree had
`RH.Vesica.jLegendre_anharmonic`).

On triality. The tree's triality (`Dec28/TrialityJoin`) is `D₄`'s outer automorphism behind the triple product `L(π × π × π)` at one
prime, `(α + β)³ = Sym³ + 2(α + β)`: it multiplies three copies at the same `p` and never moves the argument. The `S₃` that acts on
three shifts is the one here, on the three nonzero points of `E_m[2] ≅ (ℤ/2)²`. Triality's `S₃ = Out(Spin(8))` acts on the centre
`Z(Spin(8)) ≅ (ℤ/2)²` through the same `GL₂(𝔽₂)`; that identification is stated in words and is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaMany

open Polynomial

/-! ### Legendre's `j` under the anharmonic group, over every field -/

theorem jLegendre_one_sub {K : Type*} [Field K] (m : K) :
    RH.CMCorners.jLegendre (1 - m) = RH.CMCorners.jLegendre m := by
  unfold RH.CMCorners.jLegendre
  congr 1 <;> ring

theorem jLegendre_inv {K : Type*} [Field K] {m : K} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    RH.CMCorners.jLegendre (1 / m) = RH.CMCorners.jLegendre m := by
  have h1' : m - 1 ≠ 0 := sub_ne_zero.2 h1
  unfold RH.CMCorners.jLegendre
  field_simp
  ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Legendre's character sum -/

/-- `L(m) = Σ_y χ(y(y − 1)(y − m))`. Legendre's curve `y² = x(x − 1)(x − m)` has `q + L(m)` affine points (`legendre_points`):
`L(m) = −a_q`. -/
def legendreSum (m : F) : ℤ := ∑ y : F, quadraticChar F (y * (y - 1) * (y - m))

/-- **The points of Legendre's curve**: `#{(x, y) : y² = x(x − 1)(x − m)} = q + L(m)`. -/
theorem legendre_points (hF : ringChar F ≠ 2) (m : F) :
    (Nat.card {p : F × F // p.2 ^ 2 = (X * (X - 1) * (X - C m) : F[X]).eval p.1} : ℤ) =
      Fintype.card F + legendreSum m := by
  have h := P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount_sub_card (X * (X - 1) * (X - C m) : F[X]) hF
  unfold P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount at h
  rw [h, legendreSum]
  simp

/-- **`m ↦ 1 − m`**: `L(1 − m) = χ(−1) L(m)`. -/
theorem legendreSum_one_sub (m : F) : legendreSum (1 - m) = quadraticChar F (-1) * legendreSum m := by
  rw [legendreSum, legendreSum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun y : F => 1 - y)
    (Finite.injective_iff_bijective.1 fun y y' h => by simpa using h) _ _ fun y => ?_
  show _ = quadraticChar F (-1) * quadraticChar F ((1 - y) * (1 - y - 1) * (1 - y - m))
  rw [← map_mul]
  congr 1
  ring

/-- **`m ↦ 1/m`**: `L(1/m) = χ(m) L(m)` for `m ≠ 0`. -/
theorem legendreSum_inv {m : F} (hm : m ≠ 0) : legendreSum (1 / m) = quadraticChar F m * legendreSum m := by
  rw [legendreSum, legendreSum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun y : F => m * y)
    (Finite.injective_iff_bijective.1 fun y y' h => mul_left_cancel₀ hm h) _ _ fun y => ?_
  show _ = quadraticChar F m * quadraticChar F (m * y * (m * y - 1) * (m * y - m))
  have e : m * y * (m * y - 1) * (m * y - m) = m ^ 2 * (m * (y * (y - 1) * (y - 1 / m))) := by
    field_simp
  rw [e, map_mul (quadraticChar F) (m ^ 2), quadraticChar_sq_one' hm, one_mul, map_mul (quadraticChar F) m]
  linear_combination -(quadraticChar F (y * (y - 1) * (y - 1 / m))) * quadraticChar_sq_one hm

/-! ### The three-point sum over the monic quadratics -/

/-- `Σ_f μ(f + β₀) μ(f + β₁) μ(f + β₂)` over the `q²` monic quadratics `f = X² + bX + c`. -/
def tripleQuad (β₀ β₁ β₂ : F) : ℤ :=
  ∑ bc : F × F, RH.TwinPrime.polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 + C β₀ : F[X]) *
    RH.TwinPrime.polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 + C β₁ : F[X]) *
    RH.TwinPrime.polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 + C β₂ : F[X])

theorem tripleQuad_swap01 (β₀ β₁ β₂ : F) : tripleQuad β₁ β₀ β₂ = tripleQuad β₀ β₁ β₂ := by
  unfold tripleQuad
  exact Finset.sum_congr rfl fun bc _ => by ring

theorem tripleQuad_swap12 (β₀ β₁ β₂ : F) : tripleQuad β₀ β₂ β₁ = tripleQuad β₀ β₁ β₂ := by
  unfold tripleQuad
  exact Finset.sum_congr rfl fun bc _ => by ring

/-- **The three-point sum in degree 2 is one cubic character sum**:
`Σ_f μ(f + β₀) μ(f + β₁) μ(f + β₂) = q Σ_x χ((x − 4β₀)(x − 4β₁)(x − 4β₂))`. -/
theorem tripleQuad_eq (hF : ringChar F ≠ 2) (β₀ β₁ β₂ : F) :
    tripleQuad β₀ β₁ β₂ =
      Fintype.card F * ∑ x : F, quadraticChar F ((x - 4 * β₀) * (x - 4 * β₁) * (x - 4 * β₂)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hshift : ∀ b c h : F, (X ^ 2 + C b * X + C c + C h : F[X]) = X ^ 2 + C b * X + C (c + h) := by
    intro b c h; rw [C_add]; ring
  unfold tripleQuad
  simp only [hshift, RH.TwinPrime.polyMoebius_quad hF]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : F, ∑ c : F, quadraticChar F (b ^ 2 - 4 * (c + β₀)) *
      quadraticChar F (b ^ 2 - 4 * (c + β₁)) * quadraticChar F (b ^ 2 - 4 * (c + β₂)) =
      ∑ x : F, quadraticChar F ((x - 4 * β₀) * (x - 4 * β₁) * (x - 4 * β₂)) := by
    intro b
    have hb : Function.Bijective fun c : F => b ^ 2 - 4 * c :=
      Finite.injective_iff_bijective.1 fun c c' hc => mul_left_cancel₀ h4 (by linear_combination -hc)
    refine Fintype.sum_bijective _ hb _ _ fun c => ?_
    show _ = quadraticChar F ((b ^ 2 - 4 * c - 4 * β₀) * (b ^ 2 - 4 * c - 4 * β₁) * (b ^ 2 - 4 * c - 4 * β₂))
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun b _ => hinner b]
  simp

/-- **The cubic is Legendre's**: for `β₀ ≠ β₁`, `Σ_x χ((x − 4β₀)(x − 4β₁)(x − 4β₂)) = χ(β₁ − β₀) L((β₂ − β₀)/(β₁ − β₀))`. -/
theorem cubic_legendre (hF : ringChar F ≠ 2) {β₀ β₁ : F} (h01 : β₀ ≠ β₁) (β₂ : F) :
    ∑ x : F, quadraticChar F ((x - 4 * β₀) * (x - 4 * β₁) * (x - 4 * β₂)) =
      quadraticChar F (β₁ - β₀) * legendreSum ((β₂ - β₀) / (β₁ - β₀)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hu : β₁ - β₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have h8 : 8 * (β₁ - β₀) ≠ 0 :=
    mul_ne_zero (by rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2) hu
  rw [legendreSum, Finset.mul_sum]
  symm
  refine Fintype.sum_bijective (fun y : F => 4 * β₀ + 4 * (β₁ - β₀) * y)
    (Finite.injective_iff_bijective.1 fun y y' h => mul_left_cancel₀ (mul_ne_zero h4 hu) (add_left_cancel h))
    _ _ fun y => ?_
  show _ = quadraticChar F ((4 * β₀ + 4 * (β₁ - β₀) * y - 4 * β₀) * (4 * β₀ + 4 * (β₁ - β₀) * y - 4 * β₁) *
    (4 * β₀ + 4 * (β₁ - β₀) * y - 4 * β₂))
  have e : (4 * β₀ + 4 * (β₁ - β₀) * y - 4 * β₀) * (4 * β₀ + 4 * (β₁ - β₀) * y - 4 * β₁) *
      (4 * β₀ + 4 * (β₁ - β₀) * y - 4 * β₂) =
      (8 * (β₁ - β₀)) ^ 2 * ((β₁ - β₀) * (y * (y - 1) * (y - (β₂ - β₀) / (β₁ - β₀)))) := by
    field_simp
    ring
  rw [e, map_mul (quadraticChar F) ((8 * (β₁ - β₀)) ^ 2), quadraticChar_sq_one' h8, one_mul,
    map_mul (quadraticChar F) (β₁ - β₀)]

/-- **Three-point Chowla in degree 2 is the trace of Frobenius of Legendre's curve**: for `β₀ ≠ β₁`,
`Σ_f μ(f + β₀) μ(f + β₁) μ(f + β₂) = q χ(β₁ − β₀) L(m)`, `m = (β₂ − β₀)/(β₁ − β₀)`, with `q + L(m)` the affine points of
`y² = x(x − 1)(x − m)` (`legendre_points`). -/
theorem tripleQuad_legendre (hF : ringChar F ≠ 2) {β₀ β₁ : F} (h01 : β₀ ≠ β₁) (β₂ : F) :
    tripleQuad β₀ β₁ β₂ =
      Fintype.card F * quadraticChar F (β₁ - β₀) * legendreSum ((β₂ - β₀) / (β₁ - β₀)) := by
  rw [tripleQuad_eq hF, cubic_legendre hF h01, mul_assoc]

/-! ### The three shifts permute as the anharmonic group -/

/-- The modulus of the ordered shifts: `m = (β₂ − β₀)/(β₁ − β₀)`, the third root when the first two are sent to `0`, `1`. -/
def modulus (β₀ β₁ β₂ : F) : F := (β₂ - β₀) / (β₁ - β₀)

/-- Swapping the last two shifts is `m ↦ 1/m`. -/
theorem modulus_swap12 (β₀ β₁ β₂ : F) : modulus β₀ β₂ β₁ = 1 / modulus β₀ β₁ β₂ := by
  unfold modulus; rw [one_div_div]

/-- Swapping the first two shifts is `m ↦ 1 − m`. -/
theorem modulus_swap01 {β₀ β₁ : F} (h01 : β₀ ≠ β₁) (β₂ : F) : modulus β₁ β₀ β₂ = 1 - modulus β₀ β₁ β₂ := by
  have hu : β₁ - β₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have hu' : β₀ - β₁ ≠ 0 := sub_ne_zero.2 h01
  unfold modulus
  field_simp
  ring

/-- **Permuting three distinct shifts fixes Legendre's `j`**: both transpositions of the shifts keep `j(m)`, so all six
orderings of `β₀, β₁, β₂` give one curve up to twist. -/
theorem shifts_fix_j {β₀ β₁ β₂ : F} (h01 : β₀ ≠ β₁) (h02 : β₀ ≠ β₂) (h12 : β₁ ≠ β₂) :
    RH.CMCorners.jLegendre (modulus β₁ β₀ β₂) = RH.CMCorners.jLegendre (modulus β₀ β₁ β₂) ∧
      RH.CMCorners.jLegendre (modulus β₀ β₂ β₁) = RH.CMCorners.jLegendre (modulus β₀ β₁ β₂) := by
  have hu : β₁ - β₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have h0 : modulus β₀ β₁ β₂ ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm h02)) hu
  have h1 : modulus β₀ β₁ β₂ ≠ 1 := by
    unfold modulus
    rw [Ne, div_eq_one_iff_eq hu]
    intro h; exact h12 (by linear_combination -h)
  exact ⟨by rw [modulus_swap01 h01, jLegendre_one_sub], by rw [modulus_swap12, jLegendre_inv h0 h1]⟩

end RH.ChowlaMany

#print axioms RH.ChowlaMany.legendre_points
#print axioms RH.ChowlaMany.legendreSum_one_sub
#print axioms RH.ChowlaMany.legendreSum_inv
#print axioms RH.ChowlaMany.tripleQuad_eq
#print axioms RH.ChowlaMany.tripleQuad_legendre
#print axioms RH.ChowlaMany.shifts_fix_j
