import Vendor.Whole.Jan02.NightMatter.GoldenFrobenius

/-!
# Frobenius at 2 on the golden surface is one turn in two places, and does not split

**Tom's text** (thesis, chapter 6, list items 46 and 47): the two golden values `1/φ` and `−φ` lie inside the band, and `Δ± = λ² − 8` has the sum `−13` and the product `41` (`RH.ThesisCh6.Open.delta_pm`, two numbers). Here they get their object, the Frobenius of the golden curve at 2,
`P = X⁴ + X³ + 3X² + 2X + 4`, which is the walk on the golden plane that does not turn back (`RH.NightMatter.GoldenFrobenius`).

* **`walk_root`**: a complex `π ≠ 0` is a root of `P` exactly when `det(1 − π⁻¹ T) = 0` for that walk `T`.
* **`P_irreducible`**: `P` has no factor over `ℚ`. **`four`**: so each root generates a field of degree four.
* **`both_turn`**: every root is no real number, has the square of its size equal to 2, and belongs to one of the two golden values: `π + π̄` is `−φ` or `φ − 1`. So Frobenius is a turn in both of the real places of `ℚ(√5)`.
* **`sqrt_five_inside`**: the field of a root contains `√5`: `2(π + 2/π) + 1` has the square 5.
* **`forty_one`**: 41 is the norm of the golden number `z² − 8`, `z = −φ`, whose two values are both negative (`both_negative`).

**What it teaches.** Over the field of two elements the golden surface is one thing: two elliptic curves side by side would have for their Frobenius a product of two quadratics over `ℤ`, and this is none. The two golden values are one Frobenius seen in two places.

**What it is not.** A theorem about the abelian surface, which is not in the tree: it is about its Frobenius polynomial. That 41 is a sum of curvatures is the thesis's reading.

**Triviality check.** A quartic with no root and no quadratic factor. The place of `√5` in it is `z = π + 2/π`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.GoldenTurn

open Polynomial Real RH.NightMatter.GoldenFrobenius RH.OpenEnd RH.Connect.BrandtGolden
open RH.ThesisCh7.GoldenPID (Zφ norm_apply)

/-- **The Frobenius polynomial of the golden curve at 2.** -/
def P : ℤ[X] := X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2 * X + 4

theorem P_monic : P.Monic := by unfold P; monicity!

theorem P_natDegree : P.natDegree = 4 := by unfold P; compute_degree!

theorem P_eval (x : ℤ) : P.eval x = x ^ 4 + x ^ 3 + 3 * x ^ 2 + 2 * x + 4 := by simp [P]

/-! ## It does not split -/

theorem eval_one {g : ℤ[X]} (hg : g.Monic) (h : g.natDegree = 1) (x : ℤ) : g.eval x = x + g.coeff 0 := by
  rw [eval_eq_sum_range, h, Finset.sum_range_succ, Finset.sum_range_one, show g.coeff 1 = 1 by rw [← h]; exact hg.coeff_natDegree]; ring

theorem eval_two {g : ℤ[X]} (hg : g.Monic) (h : g.natDegree = 2) (x : ℤ) : g.eval x = x ^ 2 + g.coeff 1 * x + g.coeff 0 := by
  rw [eval_eq_sum_range, h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, show g.coeff 2 = 1 by rw [← h]; exact hg.coeff_natDegree]; ring

/-- **It has no factor.** -/
theorem P_irreducible : Irreducible P := by
  have p1 : P ≠ 1 := fun h => by
    have := P_natDegree
    rw [h, natDegree_one] at this
    norm_num at this
  rw [P_monic.irreducible_iff_natDegree']
  refine ⟨p1, fun f g hf hg h hd => ?_⟩
  rw [P_natDegree] at hd
  have e : ∀ x : ℤ, f.eval x * g.eval x = x ^ 4 + x ^ 3 + 3 * x ^ 2 + 2 * x + 4 := fun x => by rw [← eval_mul, h, P_eval]
  have df : f.natDegree + g.natDegree = 4 := by rw [← hf.natDegree_mul hg, h, P_natDegree]
  obtain ⟨d0, d2⟩ := Finset.mem_Ioc.1 hd
  have dg : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases dg with dg | dg
  · have r := e (-g.coeff 0)
    rw [eval_one hg dg, neg_add_cancel, mul_zero] at r
    nlinarith [sq_nonneg (g.coeff 0 ^ 2), sq_nonneg (2 * (g.coeff 0) ^ 2 - g.coeff 0), sq_nonneg (g.coeff 0), sq_nonneg (g.coeff 0 - 1)]
  · have df2 : f.natDegree = 2 := by omega
    have e0 := e 0
    have e1 := e 1
    have e2 := e (-1)
    have e3 := e 2
    rw [eval_two hf df2, eval_two hg dg] at e0 e1 e2 e3
    generalize f.coeff 1 = c at e0 e1 e2 e3
    generalize f.coeff 0 = d at e0 e1 e2 e3
    generalize g.coeff 1 = a at e0 e1 e2 e3
    generalize g.coeff 0 = b at e0 e1 e2 e3
    have hb : b ∣ 4 := ⟨d, by linarith⟩
    have b1 : b ≤ 4 := Int.le_of_dvd (by norm_num) hb
    have b2 : -4 ≤ b := by have := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hb); linarith
    -- the coefficients of the product
    have k1 : a + c = 1 := by linarith
    have k2 : a * d + b * c = 2 := by linarith
    have k3 : b + d + a * c = 3 := by linarith
    have c' : c = 1 - a := by linarith
    subst c'
    have m : d * b = 4 := by linarith
    have q : a * (1 - a) ≠ -1 := fun h => by
      have t : a ≤ -1 ∨ a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
      rcases t with t | rfl | rfl | t
      · nlinarith
      · norm_num at h
      · norm_num at h
      · nlinarith
    clear e e0 e1 e2 e3 hb
    interval_cases b
    · obtain rfl : d = -1 := by omega
      obtain rfl : a = 2 := by omega
      norm_num at k3
    · omega
    · obtain rfl : d = -2 := by omega
      omega
    · obtain rfl : d = -4 := by omega
      obtain rfl : a = -1 := by omega
      norm_num at k3
    · omega
    · obtain rfl : d = 4 := by omega
      omega
    · obtain rfl : d = 2 := by omega
      exact q (by linarith)
    · omega
    · obtain rfl : d = 1 := by omega
      omega

/-- Over the rational numbers. -/
theorem P_irreducible_rat : Irreducible (P.map (Int.castRingHom ℚ)) :=
  (P_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 P_irreducible

/-! ## Its roots -/

theorem P_aeval (z : ℂ) : aeval z P = z ^ 4 + z ^ 3 + 3 * z ^ 2 + 2 * z + 4 := by
  rw [P]; simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]

/-- **The roots are those of the walk that does not turn back.** -/
theorem walk_root {z : ℂ} (hz : z ≠ 0) : (1 - z⁻¹ • transfer (2 : ℂ) (goldBlock.map (Int.castRingHom ℂ))).det = 0 ↔ aeval z P = 0 := by
  have e : (1 - z⁻¹ • transfer (2 : ℂ) (goldBlock.map (Int.castRingHom ℂ))).det = (z⁻¹) ^ 4 * aeval z P := by
    rw [det_one_sub_transfer, Matrix.det_fin_two, P_aeval]
    simp [goldBlock]
    field_simp
    ring
  rw [e, mul_eq_zero, or_iff_right (pow_ne_zero 4 (inv_ne_zero hz))]

/-- **Each root generates a field of degree four.** -/
theorem four {z : ℂ} (h : aeval z P = 0) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = 4 := by
  have m : (P.map (Int.castRingHom ℚ)).Monic := P_monic.map _
  have r : aeval z (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]; exact h
  have i : IsIntegral ℚ z := ⟨_, m, by rwa [aeval_def] at r⟩
  rw [IntermediateField.adjoin.finrank i, ← minpoly.eq_of_irreducible_of_monic P_irreducible_rat r m, P_monic.natDegree_map, P_natDegree]

/-- The two golden values, as factors. -/
theorem P_factor (z : ℂ) : aeval z P = (z ^ 2 - ((-goldenRatio : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ)) * (z ^ 2 - ((goldenRatio - 1 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ)) := by
  have g : ((goldenRatio : ℝ) : ℂ) ^ 2 = (goldenRatio : ℝ) + 1 := by exact_mod_cast RH.OneRule.phi_sq
  rw [P_aeval]
  simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  generalize ((goldenRatio : ℝ) : ℂ) = w at g ⊢
  linear_combination (z ^ 2) * g

/-- **Frobenius is a turn in both places**: no root is real, each has the size `√2`, and its shadow is one of the two golden values. -/
theorem both_turn {z : ℂ} (h : aeval z P = 0) : z.im ≠ 0 ∧ Complex.normSq z = 2 ∧ (z + (starRingEnd ℂ) z = ((-goldenRatio : ℝ) : ℂ) ∨ z + (starRingEnd ℂ) z = ((goldenRatio - 1 : ℝ) : ℂ)) := by
  have g := RH.OneRule.phi_sq
  have g1 := one_lt_goldenRatio
  have g2 := goldenRatio_lt_two
  rw [P_factor] at h
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨a, -, b, c⟩ := RH.OneRule.turn (P := -goldenRatio) (Q := 2) (by nlinarith) h
    exact ⟨a, b, Or.inl c⟩
  · obtain ⟨a, -, b, c⟩ := RH.OneRule.turn (P := goldenRatio - 1) (Q := 2) (by nlinarith) h
    exact ⟨a, b, Or.inr c⟩

/-- **`√5` is in the field of every root.** -/
theorem sqrt_five_inside {z : ℂ} (h : aeval z P = 0) : 2 * (z + 2 / z) + 1 ∈ IntermediateField.adjoin ℚ {z} ∧ (2 * (z + 2 / z) + 1) ^ 2 = 5 := by
  have z0 : z ≠ 0 := fun h0 => by rw [h0, P_aeval] at h; norm_num at h
  have m : z ∈ IntermediateField.adjoin ℚ {z} := IntermediateField.mem_adjoin_simple_self ℚ z
  refine ⟨add_mem (mul_mem (ofNat_mem _ 2) (add_mem m (div_mem (ofNat_mem _ 2) m))) (one_mem _), ?_⟩
  rw [P_aeval] at h
  field_simp
  linear_combination 4 * h

/-! ## Forty-one -/

/-- Both values of `z² − 8` are negative. -/
theorem both_negative : (-goldenRatio) ^ 2 - 8 < 0 ∧ (goldenRatio - 1) ^ 2 - 8 < 0 := by
  have g1 := one_lt_goldenRatio
  have g2 := goldenRatio_lt_two
  constructor <;> nlinarith

/-- **41 is the norm of `z² − 8`** for the golden number `z = −φ` of the step at 2. -/
theorem forty_one : ((-QuadraticAlgebra.omega : Zφ) * -QuadraticAlgebra.omega - (8 : ℤ) • (1 : Zφ)).norm = 41 := by
  have e : ((-QuadraticAlgebra.omega : Zφ) * -QuadraticAlgebra.omega - (8 : ℤ) • (1 : Zφ)) = ⟨-7, 1⟩ := by
    ext <;> rfl
  rw [e, norm_apply]; norm_num

end RH.NightMatter.GoldenTurn

end

#print axioms RH.NightMatter.GoldenTurn.P_irreducible
#print axioms RH.NightMatter.GoldenTurn.walk_root
#print axioms RH.NightMatter.GoldenTurn.four
#print axioms RH.NightMatter.GoldenTurn.both_turn
#print axioms RH.NightMatter.GoldenTurn.sqrt_five_inside
#print axioms RH.NightMatter.GoldenTurn.both_negative
#print axioms RH.NightMatter.GoldenTurn.forty_one
