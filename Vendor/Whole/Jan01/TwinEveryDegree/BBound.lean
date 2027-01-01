import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.HBound

/-!
# `|b_i(h)| ≤ θ^{−ω(h)} e^{4/θ²} q^{−i/2}`

The product of the local majorants over the primes of degree `≤ N` at `√q`: at most `1/θ` for each `P ∣ h`, and
`Π_{P ∤ h} (1 + (4/θ) q^{−3 deg P/2}) ≤ exp((4/θ) Σ_d π(d) q^{−3d/2}) ≤ exp(4/θ²)` (`d π(d) ≤ q^d`). With the coefficient identity
(`coeff_aPoly_mul_ePoly`) and Cauchy's bound in coefficient form (`coeff_le_eval`):

**`abs_bSum_le`**: `|Σ_{j ≤ i} a_j(h)| ≤ θ^{−ω(h)} e^{4/θ²} q^{−i/2}` for every `h ≠ 0` and `i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem eval_nonneg_of_maj {f g : ℝ[X]} (h : Maj f g) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ g.eval r := by
  rw [eval_eq_sum_range]
  exact sum_nonneg fun k _ => mul_nonneg (h.1 k) (pow_nonneg hr k)

theorem monicIrrDeg_zero : monicIrrDeg F 0 = ∅ := by
  ext P
  simp only [mem_monicIrrDeg, Finset.notMem_empty, iff_false, not_and]
  intro hm hi hd
  have := natDegree_pos_of_monic_irreducible hm hi
  omega

/-- `Σ_{deg P ≤ N} q^{−3 deg P/2} ≤ 1/θ`. -/
theorem sum_primes_le (N : ℕ) :
    ∑ P ∈ primesUpTo F N, (sqrtQ F)⁻¹ ^ (3 * P.natDegree) ≤ (thetaQ F)⁻¹ := by
  classical
  have hs := one_lt_sqrtQ (F := F)
  have hs0 := sqrtQ_pos (F := F)
  have hdisj : Set.PairwiseDisjoint (↑(range (N + 1)) : Set ℕ) (monicIrrDeg F) := by
    intro d _ d' _ hne
    refine Finset.disjoint_left.2 fun P h1 h2 => hne ?_
    rw [mem_monicIrrDeg] at h1 h2
    rw [← h1.2.2, h2.2.2]
  rw [primesUpTo, sum_biUnion hdisj]
  have hterm : ∀ d ∈ range (N + 1), ∑ P ∈ monicIrrDeg F d, (sqrtQ F)⁻¹ ^ (3 * P.natDegree) ≤ (sqrtQ F)⁻¹ ^ d := by
    intro d _
    rw [sum_congr rfl fun P hP => by rw [(mem_monicIrrDeg.1 hP).2.2], sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [monicIrrDeg_zero]; simp
    · have hc : ((monicIrrDeg F d).card : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
        exact_mod_cast card_monicIrrDeg_le hd
      calc ((monicIrrDeg F d).card : ℝ) * (sqrtQ F)⁻¹ ^ (3 * d) ≤ (Fintype.card F : ℝ) ^ d * (sqrtQ F)⁻¹ ^ (3 * d) := by
            gcongr
        _ = (sqrtQ F)⁻¹ ^ d := by
            rw [← sqrtQ_sq (F := F), ← pow_mul, inv_pow, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity)]
            rw [show 3 * d = d + 2 * d by ring, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0.ne'),
              one_mul]
  refine (sum_le_sum hterm).trans ?_
  exact geom_le (inv_pos.2 hs0).le (inv_lt_one_of_one_lt₀ hs) (N + 1)

open Classical in
/-- The primes of degree `≤ N` dividing `h ≠ 0` are among its prime divisors. -/
theorem filter_dvd_subset {N : ℕ} {h : F[X]} (hh : h ≠ 0) :
    (primesUpTo F N).filter (fun P => P ∣ h) ⊆ primeDivisors h := by
  intro P hP
  rw [mem_filter, mem_primesUpTo] at hP
  obtain ⟨⟨hm, hi, -⟩, hdvd⟩ := hP
  obtain ⟨Q, hQ, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hh hi hdvd
  have hQm : Q.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor Q hQ]
    exact Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ).ne_zero
  rw [Polynomial.eq_of_monic_of_associated hm hQm hassoc, mem_primeDivisors]
  exact hQ

/-- **The product of the local majorants at `√q`**: at most `θ^{−ω(h)} e^{4/θ²}`. -/
theorem prod_eval_locMaj_le {N : ℕ} (hN : 2 ≤ N) {h : F[X]} (hh : h ≠ 0) :
    ∏ P ∈ primesUpTo F N, (locMaj N h P).eval (sqrtQ F) ≤
      (thetaQ F)⁻¹ ^ (primeDivisors h).card * Real.exp (4 / thetaQ F ^ 2) := by
  classical
  have hθ := thetaQ_pos (F := F)
  have hθ1 : 1 ≤ (thetaQ F)⁻¹ := by
    rw [le_inv_comm₀ one_pos hθ, inv_one]
    have := inv_pos.2 (sqrtQ_pos (F := F)); unfold thetaQ; linarith
  have hnn : ∀ P, 0 ≤ (locMaj N h P).eval (sqrtQ F) := fun P => eval_nonneg_of_maj (maj_locPoly N h P) sqrtQ_pos.le
  have hdeg : ∀ P ∈ primesUpTo F N, 1 ≤ P.natDegree := fun P hP =>
    natDegree_pos_of_monic_irreducible (mem_primesUpTo.1 hP).1 (mem_primesUpTo.1 hP).2.1
  rw [← prod_filter_mul_prod_filter_not (primesUpTo F N) (fun P => P ∣ h)]
  have h1 : ∏ P ∈ (primesUpTo F N).filter (fun P => P ∣ h), (locMaj N h P).eval (sqrtQ F) ≤
      (thetaQ F)⁻¹ ^ (primeDivisors h).card := by
    calc ∏ P ∈ (primesUpTo F N).filter (fun P => P ∣ h), (locMaj N h P).eval (sqrtQ F)
        ≤ ∏ P ∈ (primesUpTo F N).filter (fun P => P ∣ h), (thetaQ F)⁻¹ := by
          refine prod_le_prod (fun P _ => hnn P) fun P hP => ?_
          rw [mem_filter] at hP
          rw [locMaj, if_pos hP.2]
          exact eval_ePart_le N (hdeg P hP.1)
      _ = (thetaQ F)⁻¹ ^ ((primesUpTo F N).filter (fun P => P ∣ h)).card := prod_const _
      _ ≤ (thetaQ F)⁻¹ ^ (primeDivisors h).card := pow_le_pow_right₀ hθ1 (card_le_card (filter_dvd_subset hh))
  have h2 : ∏ P ∈ (primesUpTo F N).filter (fun P => ¬ P ∣ h), (locMaj N h P).eval (sqrtQ F) ≤
      Real.exp (4 / thetaQ F ^ 2) := by
    calc ∏ P ∈ (primesUpTo F N).filter (fun P => ¬ P ∣ h), (locMaj N h P).eval (sqrtQ F)
        ≤ ∏ P ∈ (primesUpTo F N).filter (fun P => ¬ P ∣ h),
            Real.exp (4 / thetaQ F * (sqrtQ F)⁻¹ ^ (3 * P.natDegree)) := by
          refine prod_le_prod (fun P _ => hnn P) fun P hP => ?_
          rw [mem_filter] at hP
          refine (eval_locMaj_le_of_not_dvd hN (hdeg P hP.1) hP.2).trans ?_
          have := Real.add_one_le_exp (4 / thetaQ F * (sqrtQ F)⁻¹ ^ (3 * P.natDegree))
          linarith
      _ = Real.exp (∑ P ∈ (primesUpTo F N).filter (fun P => ¬ P ∣ h),
            4 / thetaQ F * (sqrtQ F)⁻¹ ^ (3 * P.natDegree)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (4 / thetaQ F ^ 2) := by
          rw [Real.exp_le_exp, ← mul_sum]
          calc 4 / thetaQ F * ∑ P ∈ (primesUpTo F N).filter (fun P => ¬ P ∣ h), (sqrtQ F)⁻¹ ^ (3 * P.natDegree)
              ≤ 4 / thetaQ F * ∑ P ∈ primesUpTo F N, (sqrtQ F)⁻¹ ^ (3 * P.natDegree) := by
                exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  (fun P _ _ => by positivity)) (by positivity)
            _ ≤ 4 / thetaQ F * (thetaQ F)⁻¹ := by gcongr; exact sum_primes_le N
            _ = 4 / thetaQ F ^ 2 := by field_simp
  calc _ ≤ (thetaQ F)⁻¹ ^ (primeDivisors h).card * Real.exp (4 / thetaQ F ^ 2) :=
        mul_le_mul h1 h2 (prod_nonneg fun P _ => hnn P) (by positivity)

/-- **The coefficients of `H_h`**: `|b_i(h)| = |Σ_{j ≤ i} a_j(h)| ≤ θ^{−ω(h)} e^{4/θ²} q^{−i/2}`. -/
theorem abs_bSum_le {h : F[X]} (hh : h ≠ 0) (i : ℕ) :
    |∑ j ∈ range (i + 1), aSum F j h| ≤
      (thetaQ F)⁻¹ ^ (primeDivisors h).card * Real.exp (4 / thetaQ F ^ 2) * (sqrtQ F)⁻¹ ^ i := by
  have hs0 := sqrtQ_pos (F := F)
  have hb := coeff_aPoly_mul_ePoly (i := i) (N := i + 2) (by omega) h
  rw [aPoly_mul_ePoly_eq] at hb
  have hM := maj_prod (primesUpTo F (i + 2)) (locPoly (i + 2) h) (locMaj (i + 2) h)
    (fun P _ => maj_locPoly (i + 2) h P)
  have hc := coeff_le_eval hM hs0 i
  rw [hb, eval_prod] at hc
  have hp := prod_eval_locMaj_le (N := i + 2) (by omega) hh
  have hsi : 0 < sqrtQ F ^ i := pow_pos hs0 i
  have hinv : (sqrtQ F)⁻¹ ^ i = (sqrtQ F ^ i)⁻¹ := inv_pow _ _
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hsi]
  exact hc.trans hp

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.abs_bSum_le
