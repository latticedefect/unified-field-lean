import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh6.Sectors
import Vendor.Whole.Dec26.LightCoupling.OneUnit

/-!
# Thesis chapter 6 (September text), §6.10: `α⁻¹` is an algebraic number

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Items 170–171 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md`.

The chapter (receipt 15, block 7): clearing denominators in `(β − 122 − δ)P(β) = βP′(β)`, `P = charpoly B₂(167)`, gives an
integer polynomial of degree 16 whose largest real root is `α⁻¹`; with `δ = 0` it is monic,
`z¹⁶ − 141z¹⁵ + 527z¹⁴ + ⋯ − 39825z − 3294`, so the geometry-only value `137.031867…` is an algebraic integer.

**The join.** The Banach equation is the tree's: `RH.DressedLight.steps` is `Tr[B(βI − B)⁻¹]` (`steps_eq_trace`), and
`RH.OneUnit.steps_eq_shares` writes it as `βΣ1/(β − λ) − 15`. With the characteristic polynomial split over the tree's
spectrum (`charpoly_prod`, from `RH.ThesisCh6.Sectors.roots_eq_spec`) the sum `Σ 1/(β − λ)` is `P′(β)/P(β)`
(`Sectors.sum_inv_sub_roots`), so every solution of `β = 122 + δ + 15 + steps β` is a root of
`F_δ = (X − (122 + δ))P − XP′` (`root_of_fixed`). Applied to the tree's fixed point `RH.AlphaDigits.alpha_theorem` with the
thesis digits: `alpha_is_root`. At `δ = 0`, `F₀` is the chapter's printed integer polynomial (`F0Z_eq`, from the tree's
`RH.ThesisCh4.charpoly_eq`), monic of degree 16, with `−141 = −(122 + σ₁ + H)` and constant term
`−3294 = −(137 − H)·|det B₂(167)|`; the geometry-only fixed point (the tree's `RH.GapSurvival.alpha167`) is a root, so an
algebraic integer (`geometry_isIntegral`). The thesis `δ` has denominator `240⁸/2` (`delta_denominator`).

**Not here:** the irreducibility of the degree-16 polynomial and the interlacing of its other fifteen roots with the
spectrum (the chapter's "Banach uniqueness read algebraically"); uniqueness itself is `RH.AlphaDigits.fixed_unique`.

**Physics logic (the chapter's; speculative reading, beyond the derivation).** The fine-structure constant, in this reading, is not a transcendental fit parameter but
one specified algebraic number; what the base-240 digits do is choose the rational shift `δ` of the charge conjugate to the
scale (`122 → 122 + δ`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh6.Algebraic

open Matrix Polynomial
open RH.GapSurvival (spec167 abs_spec167_le)

/-- The characteristic polynomial of `B₂(167)` over `ℝ`. -/
def P : ℝ[X] := RH.ThesisCh4.BR.charpoly

/-- **`P` splits over the tree's spectrum.** -/
theorem charpoly_prod : ((Finset.univ.val.map spec167).map fun a => X - C a).prod = P := by
  rw [P, ← RH.ThesisCh6.Sectors.roots_eq_spec]
  apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
  rw [RH.ThesisCh6.Sectors.roots_eq_spec, Matrix.charpoly_natDegree_eq_dim]; simp

/-- `Σ 1/(β − λ) = P′(β)/P(β)` for `β > 3`. -/
theorem sum_inv_eq {β : ℝ} (hβ : 3 < β) : ∑ i, 1 / (β - spec167 i) = P.derivative.eval β / P.eval β := by
  have hs : ∀ t ∈ Finset.univ.val.map spec167, t ≠ β := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
    have := (abs_le.1 (abs_spec167_le i)).2; linarith
  have h := RH.ThesisCh6.Sectors.sum_inv_sub_roots _ hs
  rw [charpoly_prod, Multiset.map_map] at h
  rw [← h]; rfl

theorem eval_P_ne_zero {β : ℝ} (hβ : 3 < β) : P.eval β ≠ 0 := by
  rw [← charpoly_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨i, -, h0⟩ := Multiset.mem_map.1 h
  simp only [Function.comp, eval_sub, eval_X, eval_C] at h0
  have := (abs_le.1 (abs_spec167_le i)).2; linarith

-- `F_δ = (X − (122 + δ))P − XP′` is written out in each statement (a `def` of it does not unfold by `rfl` here).

/-- The algebra of the root: if `β = 137 + δ + (βQ′(β)/Q(β) − 15)` and `Q(β) ≠ 0`, then
`(β − (122 + δ))Q(β) − βQ′(β) = 0`. -/
theorem root_of_eq {Q : ℝ[X]} {δ β : ℝ} (hQ : Q.eval β ≠ 0)
    (h : β = 137 + δ + (β * (Q.derivative.eval β / Q.eval β) - 15)) :
    ((X - C (122 + δ)) * Q - X * Q.derivative).eval β = 0 := by
  simp only [eval_sub, eval_mul, eval_X, eval_C]
  have e : β * (Q.derivative.eval β / Q.eval β) * Q.eval β = β * Q.derivative.eval β := by field_simp
  have h2 : (β - (122 + δ)) * Q.eval β = β * (Q.derivative.eval β / Q.eval β) * Q.eval β := by
    rw [show β - (122 + δ) = β * (Q.derivative.eval β / Q.eval β) by linarith]
  linarith

/-- **Every solution of the Banach equation is a root of `F_δ`.** -/
theorem root_of_fixed {δ β : ℝ} (hβ : 3 < β) (h : β = 137 + δ + RH.DressedLight.steps β) : ((X - C (122 + δ)) * P - X * P.derivative).eval β = 0 := by
  have e1 := RH.OneUnit.steps_eq_shares hβ
  have e2 := sum_inv_eq hβ
  have h' : β = 137 + δ + (β * (P.derivative.eval β / P.eval β) - 15) := by rw [← e2]; linarith
  exact root_of_eq (eval_P_ne_zero hβ) h'

/-- **`α⁻¹` is a root of `F_δ` for the thesis digits**: the tree's fixed point `RH.AlphaDigits.alpha_theorem`. -/
theorem alpha_is_root :
    ∃ β : ℝ, ((X - C (122 + (RH.AlphaDigits.delta : ℝ))) * P - X * P.derivative).eval β = 0 ∧
      (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 := by
  obtain ⟨β, h3, heq, -, hlo, hhi, -⟩ := RH.AlphaDigits.alpha_theorem
  refine ⟨β, root_of_fixed h3 ?_, hlo, hhi⟩
  rw [← RH.DressedLight.steps_eq_trace h3, RH.AlphaDigits.backbone.1] at heq
  push_cast at heq; linarith

/-- The thesis `δ` has denominator `240⁸/2`. -/
theorem delta_denominator :
    RH.AlphaDigits.delta * 5503765708800000000 = 22747610304954587 ∧ (5503765708800000000 : ℕ) = 240 ^ 8 / 2 := by
  rw [RH.AlphaDigits.delta_eq]; constructor <;> norm_num

/-! ## `δ = 0`: the integer polynomial -/

/-- `F₀` over `ℤ`, from the tree's characteristic polynomial `cpZ`. -/
def F0Z : ℤ[X] := (X - 122) * RH.ThesisCh4.cpZ - X * derivative RH.ThesisCh4.cpZ

/-- **The chapter's printed polynomial.** -/
theorem F0Z_eq : F0Z = X ^ 16 - 141 * X ^ 15 + 527 * X ^ 14 + 2373 * X ^ 13 - 10353 * X ^ 12 - 13745 * X ^ 11
    + 76084 * X ^ 10 + 29838 * X ^ 9 - 268570 * X ^ 8 - 5068 * X ^ 7 + 484134 * X ^ 6 - 66499 * X ^ 5
    - 422936 * X ^ 4 + 87637 * X ^ 3 + 138336 * X ^ 2 - 39825 * X - 3294 := by
  unfold F0Z RH.ThesisCh4.cpZ
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X, derivative_ofNat, zero_mul, zero_add, add_zero, sub_zero, map_natCast]
  push_cast
  ring

theorem F0Z_monic : F0Z.Monic := by rw [F0Z_eq]; monicity!

theorem F0Z_natDegree : F0Z.natDegree = 16 := by rw [F0Z_eq]; compute_degree!

/-- `−3294 = −(137 − H)·|det B₂(167)|`, `−141 = −(122 + σ₁ + H)`. -/
theorem F0Z_coeffs : F0Z.eval 0 = -(137 - 15) * 27 ∧ (-141 : ℤ) = -(122 + RH.AlphaDigits.sigma 1 + 15) := by
  refine ⟨?_, by rw [RH.AlphaDigits.sigma_one]; norm_num⟩
  simp only [F0Z, eval_sub, eval_mul, eval_X, zero_mul, sub_zero, ← coeff_zero_eq_eval_zero]
  have : RH.ThesisCh4.cpZ.coeff 0 = 27 := by
    rw [coeff_zero_eq_eval_zero, RH.ThesisCh4.cpZ_factor]; simp [RH.ThesisCh4.qbZ]
  rw [this]; simp

theorem P_eq_map : P = RH.ThesisCh4.cpZ.map (Int.castRingHom ℝ) := by
  have e : RH.ThesisCh4.BR = RH.Connect.BrandtCharpoly.brandt167.map (Int.castRingHom ℝ) := rfl
  have h2 := Matrix.charpoly_map RH.Connect.BrandtCharpoly.brandt167 (Int.castRingHom ℝ)
  rw [← e, RH.ThesisCh4.charpoly_eq] at h2
  exact h2

theorem F0Z_map : F0Z.map (Int.castRingHom ℝ) = (X - C (122 + 0)) * P - X * P.derivative := by
  have hP := P_eq_map
  rw [hP, F0Z, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.derivative_map, add_zero, Polynomial.map_ofNat, ← map_ofNat C 122]

/-- **The geometry-only value is an algebraic integer.** The fixed point of `β ↦ 137 + Tr[B(βI − B)⁻¹]` in `[135, 138]`
(the tree's `RH.GapSurvival.alpha167`) is a root of the monic integer polynomial `F₀`. -/
theorem geometry_isIntegral :
    ∃ β ∈ Set.Icc (135 : ℝ) 138, RH.GapSurvival.alpha167 β = β ∧ (F0Z.map (Int.castRingHom ℝ)).eval β = 0 ∧
      IsIntegral ℤ β := by
  obtain ⟨β, hβ, hfix, -, -⟩ := RH.GapSurvival.banach_Icc (f := RH.GapSurvival.alpha167) (a := 135) (b := 138)
    (K := 5 / 1936) (by norm_num) RH.GapSurvival.alpha167_maps (by norm_num)
    fun x hx y hy => RH.GapSurvival.alpha167_lipschitz hx.1 hy.1
  have h3 : 3 < β := by linarith [hβ.1]
  have hroot : ((X - C (122 + 0)) * P - X * P.derivative).eval β = 0 := by
    apply root_of_fixed h3
    have : RH.GapSurvival.alpha167 β = 137 + RH.DressedLight.steps β := by
      unfold RH.GapSurvival.alpha167 RH.GapSurvival.alphaMap RH.DressedLight.steps; ring
    linarith
  refine ⟨β, hβ, hfix, by rw [F0Z_map]; exact hroot, ⟨F0Z, F0Z_monic, ?_⟩⟩
  rw [eval₂_eq_eval_map, algebraMap_int_eq, F0Z_map]; exact hroot

end RH.ThesisCh6.Algebraic
