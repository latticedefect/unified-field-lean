import Vendor.Whole.Dec30.TwinLink.CoxeterStack

/-!
# The three-fold screw makes E8 an Eisenstein lattice, and its axis is `(1, 1, 1)`

Tom, 2026-12-30: "what about icosin and the abc", "prove it".

The screw `C¹⁰` of E8's Coxeter element is the stacking `A → B → C` on the Hurwitz side (`CoxeterStack.lean`): `C¹⁰ = x ↦ x ω⁴`,
`C²⁰ = x ↦ x ω²`, `C¹⁰ + C²⁰ = −1`. This file reads it as a ring of scalars.

* **`screw_norm`**: `(1 − C¹⁰)(1 − C²⁰) = 3`, in both orders: Eisenstein's `(1 − ω)(1 − ω̄) = 3`, on E8 itself. With E8Fold's
  `c10_no_fixed_vendored` (no vector is fixed by the screw) E8 is a module over `ℤ[ω]` without torsion, so free of rank 4.
* **`screw_det`**: `|det(1 − C¹⁰)| = 81 = 3⁴`: the screw's prime `1 − ω` cuts E8 down by `3` in each of its four Eisenstein
  directions.
* **`screw_icosian`**: on the icosians `1 − C¹⁰` is `x ↦ x (1 + ω)`, since `ω⁴ = −ω`, and `|1 + ω|² = 3`.
* **`omega_axis`**: `ω = ½(1 + i + j + k)`, and conjugating by it turns the pure quaternions about `(1, 1, 1)`:
  `ω (x i + y j + z k) ω̄ = z i + x j + y k`, the cyclic shift `ABC → BCA` of the coordinates (`RH.AbcStacking.factor_cycle`,
  `hand_cycle` read it). `omega_sq_value`: `ω² = ½(−1 + i + j + k)`, the Bianchi order's `ζ₃` (`RH.ColourLattice.eisEmbed_z`).

**What was there**, used by name: `RH.Connect.E8Fold.coxE8_pow_thirty_vendored`, `c10_sum_vendored`; `stack_readings`
(`CoxeterStack.lean`); `omega6_sq`, `ico_eq_foldHom` (join 470); `R_re_vendored` and the other three coordinates of `R`.

**Triviality check.** `screw_norm` is `1 − (C¹⁰ + C²⁰) + C³⁰ = 1 + 1 + 1`; `screw_det` takes determinants of it with
`det C = ±1`. The content is the reading: the screw is a complex structure on E8 whose prime of norm 3 has index `3⁴`, and the
unit that carries it points along the stacking axis `(1, 1, 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell
open scoped Matrix

local notation "φ" => Real.goldenRatio
local notation "Cox" => RH.Connect.E8Fold.coxE8

/-- In any ring, two elements with `x + y = −1` and `x y = y x = 1` have `(1 − x)(1 − y) = 3` both ways, and
`1 − y = −y (1 − x)`: the arithmetic of `ω, ω̄`. -/
theorem eis_norm {A : Type*} [Ring A] (x y : A) (hs : x + y = -1) (h1 : x * y = 1) (h2 : y * x = 1) :
    (1 - x) * (1 - y) = 3 ∧ (1 - y) * (1 - x) = 3 ∧ 1 - y = -(y * (1 - x)) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (1 - x) * (1 - y) = 1 - (x + y) + x * y := by noncomm_ring
      _ = 3 := by rw [hs, h1]; norm_num
  · calc (1 - y) * (1 - x) = 1 - (x + y) + y * x := by noncomm_ring
      _ = 3 := by rw [hs, h2]; norm_num
  · rw [mul_sub, mul_one, h2]; abel

theorem screw_inverse : Cox ^ 10 * Cox ^ 20 = 1 ∧ Cox ^ 20 * Cox ^ 10 = 1 := by
  constructor
  · rw [← pow_add, show 10 + 20 = 30 by norm_num]; exact RH.Connect.E8Fold.coxE8_pow_thirty_vendored
  · rw [← pow_add, show 20 + 10 = 30 by norm_num]; exact RH.Connect.E8Fold.coxE8_pow_thirty_vendored

/-- **The screw's norm is 3**: `(1 − C¹⁰)(1 − C²⁰) = 3 = (1 − C²⁰)(1 − C¹⁰)`. -/
theorem screw_norm : (1 - Cox ^ 10) * (1 - Cox ^ 20) = 3 ∧ (1 - Cox ^ 20) * (1 - Cox ^ 10) = 3 :=
  ⟨(eis_norm _ _ RH.Connect.E8Fold.c10_sum_vendored screw_inverse.1 screw_inverse.2).1,
    (eis_norm _ _ RH.Connect.E8Fold.c10_sum_vendored screw_inverse.1 screw_inverse.2).2.1⟩

/-- For any `8 × 8` integer matrix with `M³⁰ = 1` and `M¹⁰ + M²⁰ = −1`, `|det(1 − M¹⁰)| = 81`. -/
theorem eis_det (M : Matrix (Fin 8) (Fin 8) ℤ) (h30 : M ^ 30 = 1) (hs : M ^ 10 + M ^ 20 = -1) :
    ((1 - M ^ 10).det).natAbs = 81 := by
  have i1 : M ^ 10 * M ^ 20 = 1 := by rw [← pow_add, show 10 + 20 = 30 by norm_num, h30]
  have i2 : M ^ 20 * M ^ 10 = 1 := by rw [← pow_add, show 20 + 10 = 30 by norm_num, h30]
  obtain ⟨n1, -, e⟩ := eis_norm _ _ hs i1 i2
  have hC : (Matrix.det M).natAbs = 1 := by
    have h := congrArg Matrix.det h30
    rw [Matrix.det_pow, Matrix.det_one] at h
    have h' := congrArg Int.natAbs h
    rw [Int.natAbs_pow, Int.natAbs_one] at h'
    exact (Nat.pow_eq_one.1 h').resolve_right (by norm_num)
  have h3 : (3 : Matrix (Fin 8) (Fin 8) ℤ).det = 3 ^ 8 := by
    rw [← Matrix.diagonal_ofNat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := congrArg Matrix.det n1
  rw [Matrix.det_mul, e, Matrix.det_neg, Matrix.det_mul, Matrix.det_pow, h3] at h
  have h' := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_pow, hC, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul] at h'
  have h81 : ((1 - M ^ 10).det).natAbs ^ 2 = 81 ^ 2 := by rw [pow_two, h']; first | norm_num | decide
  exact Nat.pow_left_injective (by norm_num) h81

/-- **`|det(1 − C¹⁰)| = 81 = 3⁴`.** -/
theorem screw_det : ((1 - Cox ^ 10).det).natAbs = 81 :=
  eis_det _ RH.Connect.E8Fold.coxE8_pow_thirty_vendored RH.Connect.E8Fold.c10_sum_vendored

/-- A matrix that acts on the icosians as right multiplication by `q`: then `1 − M` acts as right multiplication by `1 − q`. -/
theorem right_mult_sub (M : Matrix (Fin 8) (Fin 8) ℤ) (q : Quaternion ℝ)
    (hM : ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (M *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * q) (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ ((1 - M) *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * (1 - q) := by
  have e1 : R φ (ico (coxW *ᵥ ((1 - M) *ᵥ v))) = R φ (ico (coxW *ᵥ v)) - R φ (ico (coxW *ᵥ (M *ᵥ v))) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    exact map_sub RH.Connect.H4Fold.foldHom (coxW *ᵥ v) (coxW *ᵥ (M *ᵥ v))
  rw [e1, hM, mul_sub, mul_one]

/-- `ω⁴ = −ω`. -/
theorem omega6_pow_four : R φ omega6 ^ 4 = -R φ omega6 := by
  have e : R φ omega6 ^ 4 = (R φ omega6 * R φ omega6) * (R φ omega6 * R φ omega6) := by noncomm_ring
  have e2 : (R φ omega6 - 1) * (R φ omega6 - 1) = R φ omega6 * R φ omega6 - 2 * R φ omega6 + 1 := by noncomm_ring
  rw [e, omega6_sq, e2, omega6_sq]; noncomm_ring

/-- `|1 + ω|² = 3`. -/
theorem normSq_one_add_omega : Quaternion.normSq (1 + R φ omega6) = 3 := by
  rw [Quaternion.normSq_def']
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_one,
    Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored,
    cv, omega6]
  norm_num

/-- **On the icosians `1 − C¹⁰` is `x ↦ x (1 + ω)`**, `ω⁴ = −ω`, and `|1 + ω|² = 3`. -/
theorem screw_icosian (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ ((1 - Cox ^ 10) *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * (1 + R φ omega6) ∧
    R φ omega6 ^ 4 = -R φ omega6 ∧ Quaternion.normSq (1 + R φ omega6) = 3 := by
  refine ⟨?_, omega6_pow_four, normSq_one_add_omega⟩
  rw [right_mult_sub _ _ (fun w => (stack_readings w).1) v, omega6_pow_four, sub_neg_eq_add]

/-- **`ω = ½(1 + i + j + k)` turns the pure quaternions about `(1, 1, 1)`**: `ω (x i + y j + z k) ω̄ = z i + x j + y k`. -/
theorem omega_axis :
    R φ omega6 = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ ∧
    ∀ q : Quaternion ℝ, q.re = 0 → R φ omega6 * q * star (R φ omega6) = ⟨0, q.imK, q.imI, q.imJ⟩ := by
  have hw : R φ omega6 = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
    ext <;> simp only [R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, cv, omega6] <;> norm_num
  refine ⟨hw, fun q hq => ?_⟩
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, cv, omega6, hq] <;> push_cast <;> ring

/-- **`ω² = ½(−1 + i + j + k)`**, the root of `X² + X + 1` that the Bianchi order calls `ζ₃`. -/
theorem omega_sq_value : R φ omega6 ^ 2 = ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
  rw [pow_two]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, R_re_vendored, R_imI_vendored,
    R_imJ_vendored, R_imK_vendored, cv, omega6] <;> norm_num

end RH.TwinLink
