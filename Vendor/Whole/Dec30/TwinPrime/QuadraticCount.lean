import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.QuadricLines
import Vendor.Whole.Dec30.TwinPrime.Pellet

/-!
# The twin prime count of `𝔽_q[t]` in degree 2

For `q` odd, the number of monic quadratics `f = X² + bX + c` over `𝔽_q` with `f` and `f + 1` both irreducible is

  `N₂(q, 2) = q (q − 2 + χ₋₄(q)) / 4`.

This is the formula `intake/raw/plans_2026-11-22/hecke_touch/scratch/twin_ff_exact.py` found by computer at every prime
`5 ≤ q < 400`, now proved for every finite field of odd characteristic. The error term against the main term `q²/4` is
`q (χ₋₄(q) − 2) / 4`: the character of `ℚ(i)` evaluated at `q`.

**Used by name.**
* `RH.TwinPrime.twin_quadratic_iff` (`Pellet.lean`): `f`, `f + 1` are both irreducible iff `d = b² − 4c` and `d − 4`
  are both non-squares.
* `RH.PlaneJoins.jacobsthal` and `RH.PlaneJoins.sum_char_affine` (`Vendor/Whole/Dec24/PlaneJoins/QuadricLines.lean`,
  the quadric counts): `Σ_s χ(s (d − s)) = χ(−1) ν(d)` and `Σ_s χ(u s + t) = 0`.
* Mathlib: `quadraticChar_sum_zero`, `quadraticChar_dichotomy`, `quadraticChar_neg_one` (`χ(−1) = χ₋₄(q)`).

**The proof.**
* `four_card_nonsq_pair`: `4 · #{d : χ(d) = χ(d − 4) = −1} = q − 2 + χ(−1)`. Pointwise,
  `4 [χ(d) = χ(d − 4) = −1] = (1 − χ(d))(1 − χ(d − 4))`, except at `d = 0`, where the right side is `1 − χ(−1)`.
  The sums of `χ(d)` and `χ(d − 4)` vanish, and `Σ χ(d) χ(d − 4) = χ(−1) · Σ χ(d (4 − d)) = −1` is the Jacobsthal sum.
* **`card_twin_quadratic`**: for each `b`, `c ↦ b² − 4c` is a bijection of `𝔽_q`, so
  `4 · #{(b, c) : X² + bX + c, X² + bX + c + 1 both irreducible} = q (q − 2 + χ(−1))`.
* **`card_twin_quadratic_chi4`**: the same with `χ(−1) = χ₋₄(q)`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `X² + bX + c` is monic of degree `2`. -/
theorem quad_monic_natDegree (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).Monic ∧ (X ^ 2 + C b * X + C c : F[X]).natDegree = 2 := by
  have e : (X ^ 2 + C b * X + C c : F[X]) = C 1 * X ^ 2 + C b * X + C c := by simp
  rw [e]
  exact ⟨leadingCoeff_quadratic one_ne_zero, natDegree_quadratic one_ne_zero⟩

/-- `disc(X² + bX + c) = b² − 4c`. -/
theorem discr_quad (b c : F) : (X ^ 2 + C b * X + C c : F[X]).discr = b ^ 2 - 4 * c := by
  have hd : (X ^ 2 + C b * X + C c : F[X]).degree = 2 := by
    rw [degree_eq_natDegree (quad_monic_natDegree b c).1.ne_zero, (quad_monic_natDegree b c).2]; rfl
  rw [discr_of_degree_eq_two hd]
  simp [coeff_X, coeff_C, coeff_X_pow]

variable (hF : ringChar F ≠ 2)
include hF

/-- **`4 · #{d : χ(d) = χ(d − 4) = −1} = q − 2 + χ(−1)`**, from the Jacobsthal sum. -/
theorem four_card_nonsq_pair :
    4 * ((univ.filter fun d : F => quadraticChar F d = -1 ∧ quadraticChar F (d - 4) = -1).card : ℤ) =
      Fintype.card F - 2 + quadraticChar F (-1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have e4 : (4 : F) = 2 ^ 2 := by norm_num
  have h4 : (4 : F) ≠ 0 := by rw [e4]; exact pow_ne_zero 2 h2
  have hχ4 : quadraticChar F 4 = 1 := by rw [e4]; exact quadraticChar_sq_one' h2
  have hpt : ∀ d : F, 4 * (if quadraticChar F d = -1 ∧ quadraticChar F (d - 4) = -1 then (1 : ℤ) else 0) =
      (1 - quadraticChar F d) * (1 - quadraticChar F (d - 4)) -
        (if d = 0 then 1 - quadraticChar F (-1) else 0) := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      rw [show (0 : F) - 4 = -1 * 4 by ring, map_mul, hχ4, quadraticChar_zero]
      simp
    by_cases hd4 : d = 4
    · subst hd4
      simp [hχ4, h4]
    have hd4' : d - 4 ≠ 0 := sub_ne_zero.mpr hd4
    rcases quadraticChar_dichotomy hd0 with h | h <;>
      rcases quadraticChar_dichotomy hd4' with h' | h' <;> simp [h, h', hd0]
  have hA : ∑ d : F, quadraticChar F d = 0 := quadraticChar_sum_zero hF
  have hB : ∑ d : F, quadraticChar F (d - 4) = 0 := by
    have := RH.PlaneJoins.sum_char_affine hF (one_ne_zero (α := F)) (-4)
    simpa [sub_eq_add_neg] using this
  have hC : ∑ d : F, quadraticChar F d * quadraticChar F (d - 4) = -1 := by
    have hj := RH.PlaneJoins.jacobsthal hF (4 : F)
    rw [RH.PlaneJoins.nuQ, if_neg h4] at hj
    have e : ∀ d : F, quadraticChar F d * quadraticChar F (d - 4) =
        quadraticChar F (-1) * quadraticChar F (d * (4 - d)) := by
      intro d; rw [← map_mul, ← map_mul]; congr 1; ring
    rw [Finset.sum_congr rfl fun d _ => e d, ← Finset.mul_sum, hj, ← mul_assoc, ← map_mul]
    norm_num
  have hD : ∑ d : F, (if d = 0 then 1 - quadraticChar F (-1) else 0) = 1 - quadraticChar F (-1) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  push_cast
  rw [Finset.sum_congr rfl fun d _ => hpt d]
  have e : ∀ d : F, (1 - quadraticChar F d) * (1 - quadraticChar F (d - 4)) -
      (if d = 0 then 1 - quadraticChar F (-1) else 0) =
      1 - quadraticChar F d - quadraticChar F (d - 4) + quadraticChar F d * quadraticChar F (d - 4) -
        (if d = 0 then 1 - quadraticChar F (-1) else 0) := fun d => by ring
  rw [Finset.sum_congr rfl fun d _ => e d]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hA, hB, hC, hD]
  ring

open Classical in
/-- **The twin prime count of `𝔽_q[t]` in degree 2**: `4 · N₂(q, 2) = q (q − 2 + χ(−1))`, where `N₂(q, 2)` counts the
monic quadratics `X² + bX + c` (one for each `(b, c)`) with `f` and `f + 1` both irreducible. -/
theorem card_twin_quadratic :
    4 * ((univ.filter fun bc : F × F => IsTwinPairFq (X ^ 2 + C bc.1 * X + C bc.2 : F[X])).card : ℤ) =
      Fintype.card F * (Fintype.card F - 2 + quadraticChar F (-1)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  set P : F → Prop := fun d => quadraticChar F d = -1 ∧ quadraticChar F (d - 4) = -1 with hP
  have hiff : ∀ bc : F × F, IsTwinPairFq (X ^ 2 + C bc.1 * X + C bc.2 : F[X]) ↔ P (bc.1 ^ 2 - 4 * bc.2) := by
    intro bc
    obtain ⟨hm, hd⟩ := quad_monic_natDegree bc.1 bc.2
    rw [twin_quadratic_iff hF hm hd, discr_quad]
  rw [Finset.filter_congr fun bc _ => hiff bc, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  have hinner : ∀ b : F, ∑ c : F, ((if P (b ^ 2 - 4 * c) then 1 else 0 : ℕ) : ℤ) =
      ∑ d : F, ((if P d then 1 else 0 : ℕ) : ℤ) := by
    intro b
    have hb : Function.Bijective fun c : F => b ^ 2 - 4 * c :=
      Finite.injective_iff_bijective.1 fun c c' h => mul_left_cancel₀ h4 (by linear_combination -h)
    exact Fintype.sum_bijective _ hb _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_comm (4 : ℤ), mul_assoc, ← Nat.cast_sum, ← Finset.card_filter, four_card_nonsq_pair hF]

open Classical in
/-- **`4 · N₂(q, 2) = q (q − 2 + χ₋₄(q))`**, the formula of `twin_ff_exact.py`. -/
theorem card_twin_quadratic_chi4 :
    4 * ((univ.filter fun bc : F × F => IsTwinPairFq (X ^ 2 + C bc.1 * X + C bc.2 : F[X])).card : ℤ) =
      Fintype.card F * (Fintype.card F - 2 + ZMod.χ₄ (Fintype.card F)) := by
  rw [card_twin_quadratic hF, quadraticChar_neg_one hF]

end RH.TwinPrime
