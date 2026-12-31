import Vendor.Whole.Dec31.CurvatureGap.ExpMem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Any two links are joined by two arcs of bounded length

* `exists_skew_log`: a unitary matrix `k` is `exp L` with `L` skew-Hermitian and `Tr (L Lᴴ) ≤ π² N`. `L` is `log k` in the continuous
  functional calculus: `k` is normal with finite spectrum on the unit circle, where `log z` is imaginary and `|log z| ≤ π`. The argument is
  that of `Formalism.REAL.compact_exists_log_bounded` (`Ports/AlpogeRow0b`), with the bound `π²` in place of `3 ‖z − 1‖²`. It is done with
  the operator norm, which makes the matrices a C*-algebra; the statement names no norm, so it can be used with the Hilbert–Schmidt one.
* `exists_log_arcs`: for `k` in `SU(N)`, `k = exp X · exp Y` with `X`, `Y` in `su N` and `‖X‖ + ‖Y‖` at most a number of `N`. The trace `t`
  of `L` need not vanish, but `e^t = det k = 1`. `X = L − (t/N)·1`, and `Y = t·((1/N)·1 − E₀₀)` is diagonal with `exp Y = e^{t/N}·1`.
  The same splitting is used for `SU(3)` in `.lake/ym_gap/YMGap/SU3Connected.lean`.
* `exists_path`: `v = u · exp X · exp Y`, from the last one at `u⁻¹ v`.

Not here: the shortest path, or the best constant. The bound is explicit in the proof, `π√N (1 + √N + N·c)`, `c = ‖(1/N)·1 − E₀₀‖`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open Matrix StatementsV3

/-! ## The logarithm of a unitary matrix -/

section Log

open scoped Matrix.Norms.L2Operator

/-- **A unitary matrix has a skew-Hermitian logarithm** `L` with `Tr (L Lᴴ) ≤ π² N`. -/
theorem exists_skew_log {N : ℕ} {k : Mat N} (hk : k ∈ unitaryGroup (Fin N) ℂ) :
    ∃ L : Mat N, Lᴴ = -L ∧ NormedSpace.exp L = k ∧ ip L L ≤ Real.pi ^ 2 * N := by
  have hN : IsStarNormal k := isStarNormal_of_mem_unitary hk
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ k) := fun f => (Matrix.finite_spectrum k).continuousOn f
  have hcirc : ∀ z ∈ spectrum ℂ k, ‖z‖ = 1 := fun z hz => spectrum.norm_eq_one_of_unitary hk hz
  set L := cfc Complex.log k with hL
  have hstar : star L = -L := by
    rw [hL, ← cfc_star, ← cfc_neg Complex.log k]
    refine cfc_congr fun z hz => ?_
    have h1 := hcirc z hz
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, h1]
  refine ⟨L, hstar, ?_, ?_⟩
  · rw [← CFC.complex_exp_eq_normedSpace_exp, hL,
      ← cfc_comp Complex.exp Complex.log k (hg := Complex.continuous_exp.continuousOn) (hf := hcont _)]
    rw [cfc_congr (g := id) (fun z hz => by
      have h1 := hcirc z hz
      have h0 : z ≠ 0 := by
        rintro rfl
        simp at h1
      simp [Complex.exp_log h0])]
    exact cfc_id ℂ k
  · set G := cfc (fun z => ((Real.sqrt (Real.pi ^ 2 - ‖Complex.log z‖ ^ 2) : ℝ) : ℂ)) k with hG
    have h1 : L * star L = cfc (fun z => Complex.log z * star (Complex.log z)) k := by
      rw [cfc_mul Complex.log (fun z => star (Complex.log z)) k (hcont _) (hcont _), cfc_star Complex.log k]
    have h2 : G * star G = cfc (fun z => ((Real.pi ^ 2 : ℝ) : ℂ) - Complex.log z * star (Complex.log z)) k := by
      rw [hG, ← cfc_star, ← cfc_mul _ _ k (hcont _) (hcont _)]
      refine cfc_congr fun z hz => ?_
      have hlog : ‖Complex.log z‖ ^ 2 ≤ Real.pi ^ 2 := by
        have e : ‖Complex.log z‖ ^ 2 = Complex.arg z ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.log_re, Complex.log_im, hcirc z hz, Real.log_one]
          ring
        rw [e, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi z) 2
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [Complex.mul_conj', ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      push_cast
      ring
    have h3 : G * star G + L * star L = ((Real.pi ^ 2 : ℝ) : ℂ) • (1 : Mat N) := by
      rw [h2, h1, ← cfc_add k _ _ (hcont _) (hcont _)]
      simp only [sub_add_cancel]
      rw [cfc_const _ k, Algebra.algebraMap_eq_smul_one]
    have h4 : ip G G + ip L L = Real.pi ^ 2 * N := by
      have h5 := congrArg (fun A : Mat N => A.trace.re) h3
      simp only [trace_add, trace_smul, trace_one, Fintype.card_fin, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.natCast_re, star_eq_conjTranspose] at h5
      exact h5
    have h6 : 0 ≤ ip G G := by rw [ip_self]; positivity
    linarith

end Log

open scoped Matrix.Norms.Frobenius

/-! ## Two arcs -/

/-- An entry is at most the Hilbert–Schmidt norm. -/
theorem norm_entry_le {N : ℕ} (A : Mat N) (i j : Fin N) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)

theorem norm_trace_le {N : ℕ} (A : Mat N) : ‖A.trace‖ ≤ N * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_entry_le A i i).trans (le_of_eq ?_))
  simp

/-- **An element of the group is `exp X · exp Y`** with `X`, `Y` in `su N` of bounded length. -/
theorem exists_log_arcs (N : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ k : SUN N, ∃ X ∈ su N, ∃ Y ∈ su N,
    (k : Mat N) = NormedSpace.exp X * NormedSpace.exp Y ∧ ‖X‖ + ‖Y‖ ≤ R := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, le_rfl, fun k => ⟨0, zero_mem _, 0, zero_mem _, Subsingleton.elim _ _, by simp⟩⟩
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set i₀ : Fin N := ⟨0, hN⟩
  set d : Fin N → ℂ := fun i => (N : ℂ)⁻¹ - if i = i₀ then 1 else 0 with hd
  set P : ℝ := Real.pi * Real.sqrt N with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨P + P * Real.sqrt N + N * P * ‖(diagonal d : Mat N)‖, by positivity, fun k => ?_⟩
  obtain ⟨L, hLs, hLe, hLn⟩ := exists_skew_log k.2.1
  have hLP : ‖L‖ ≤ P := by
    refine (sq_le_sq₀ (norm_nonneg _) hP0).1 ?_
    rw [← ip_self, hP, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hLn
  set t : ℂ := L.trace with ht
  have hts : star t = -t := by rw [ht, ← trace_conjTranspose, hLs, trace_neg]
  have hte : Complex.exp t = 1 := by rw [ht, ← det_exp_skew hLs, hLe]; exact (mem_specialUnitaryGroup_iff.1 k.2).2
  have htn : ‖t‖ ≤ N * P := (norm_trace_le L).trans (mul_le_mul_of_nonneg_left hLP (Nat.cast_nonneg _))
  set c : ℂ := (N : ℂ)⁻¹ * t with hc
  have hcs : star c = -c := by
    rw [hc, star_mul', hts, star_inv₀, star_natCast, mul_neg]
  have hdiag : ∀ v : Fin N → ℂ, NormedSpace.exp (diagonal v : Mat N) = diagonal fun i => Complex.exp (v i) := by
    intro v
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hskew : ∀ v : Fin N → ℂ, (∀ i, star (v i) = -v i) → (diagonal v : Mat N)ᴴ = -diagonal v := by
    intro v hv
    rw [diagonal_conjTranspose, show star v = -v from funext hv]
    exact (diagonal_neg v).symm
  refine ⟨L + diagonal (fun _ => -c), mem_su.2 ⟨?_, ?_⟩, diagonal (fun i => t * d i), mem_su.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [conjTranspose_add, hLs, hskew _ fun _ => by rw [star_neg, hcs], neg_add]
  · rw [trace_add, trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ht, hc]
    field_simp
    ring
  · refine hskew _ fun i => ?_
    have : star (d i) = d i := by
      simp only [hd]
      split_ifs <;> simp
    rw [star_mul', hts, this, neg_mul]
  · rw [trace_diagonal, ← Finset.mul_sum]
    have : ∑ i, d i = 0 := by
      simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
      ring
    rw [this, mul_zero]
  · have hcomm : Commute L (diagonal fun _ => -c) := by
      have : (diagonal fun _ => -c : Mat N) = (-c) • 1 := by rw [smul_one_eq_diagonal]
      rw [this]
      exact (Commute.one_right L).smul_right _
    rw [Matrix.exp_add_of_commute _ _ hcomm, hLe, hdiag, hdiag, mul_assoc, diagonal_mul_diagonal]
    have : (fun i => Complex.exp (-c) * Complex.exp (t * d i)) = fun _ => 1 := by
      funext i
      rw [← Complex.exp_add]
      by_cases hi : i = i₀
      · rw [show -c + t * d i = -t by simp only [hd, hc, hi, if_true]; ring, Complex.exp_neg, hte, inv_one]
      · rw [show -c + t * d i = 0 by simp only [hd, hc, hi, if_false]; ring, Complex.exp_zero]
    rw [this, diagonal_one, mul_one]
  · have h1 : ‖(diagonal (fun _ => -c) : Mat N)‖ ≤ P * Real.sqrt N := by
      have e : (diagonal fun _ => -c : Mat N) = (-c) • 1 := by rw [smul_one_eq_diagonal]
      rw [e, norm_smul, norm_neg, norm_one_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [hc, norm_mul, norm_inv, Complex.norm_natCast]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [inv_mul_le_iff₀ hNr]
      exact htn
    have h2 : ‖(diagonal (fun i => t * d i) : Mat N)‖ ≤ N * P * ‖(diagonal d : Mat N)‖ := by
      have e : (diagonal (fun i => t * d i) : Mat N) = t • diagonal d := by
        rw [← diagonal_smul]; rfl
      rw [e, norm_smul]
      exact mul_le_mul_of_nonneg_right htn (norm_nonneg _)
    have h3 := norm_add_le L (diagonal (fun _ => -c) : Mat N)
    linarith

/-- Any two links are joined by two one-parameter arcs of bounded total length. -/
theorem exists_path (N : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ u v : SUN N, ∃ X ∈ su N, ∃ Y ∈ su N,
    (v : Mat N) = u * NormedSpace.exp X * NormedSpace.exp Y ∧ ‖X‖ + ‖Y‖ ≤ R := by
  obtain ⟨R, hR, h⟩ := exists_log_arcs N
  refine ⟨R, hR, fun u v => ?_⟩
  obtain ⟨X, hX, Y, hY, he, hn⟩ := h (u⁻¹ * v)
  refine ⟨X, hX, Y, hY, ?_, hn⟩
  rw [mul_assoc, ← he, ← Submonoid.coe_mul, mul_inv_cancel_left]

#print axioms exists_skew_log
#print axioms exists_path

end RH.CurvatureGap

end
