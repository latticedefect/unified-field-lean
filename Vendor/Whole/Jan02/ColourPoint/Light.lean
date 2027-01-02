import Vendor.Whole.Jan02.ColourPoint.Compact
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Perturbation

/-!
# Light at one point of space has no gap

With one colour the commutator is zero and the energy is the motion alone, `s² ∫ |∇f|²`.

* `pull r c`: stretching and moving a test function, and what it does to the norm and the gradient.
* **`light_low`**: for every `ε > 0` there are infinitely many orthonormal states of energy at most `ε`.
* **`light_no_levels`**: so the states of light are not built from a list of levels that goes to infinity: no discrete spectrum, no gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints Module
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Stretch and move. -/
def pull (r : ℝ) (hr : r ≠ 0) (c : ι → ℝ) : Test ι →ₗ[ℂ] Test ι where
  toFun f := ⟨fun x => f.1 (r • x + c), (smooth f).comp (by fun_prop),
    (cpt f).comp_homeomorph ((Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addRight c))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (r : ℝ) (hr : r ≠ 0) (c : ι → ℝ) (f : Test ι) (x : ι → ℝ) : (pull r hr c f).1 x = f.1 (r • x + c) := rfl

theorem pd_pull (k : ι) (r : ℝ) (hr : r ≠ 0) (c : ι → ℝ) (f : Test ι) : pd k (pull r hr c f) = (r : ℂ) • pull r hr c (pd k f) := by
  refine Subtype.ext (funext fun x => ?_)
  have h1 : HasFDerivAt (fun x : ι → ℝ => r • x + c) (r • ContinuousLinearMap.id ℝ (ι → ℝ)) x := ((hasFDerivAt_id x).const_smul r).add_const c
  have h2 := ((diff f (r • x + c)).hasFDerivAt.comp x h1).fderiv
  show fderiv ℝ (fun x => f.1 (r • x + c)) x (Pi.single k 1) = (r : ℂ) * fderiv ℝ f.1 (r • x + c) (Pi.single k 1)
  rw [show (fun x => f.1 (r • x + c)) = f.1 ∘ fun x : ι → ℝ => r • x + c from rfl, h2]
  simp

theorem integral_pull (r : ℝ) (c : ι → ℝ) (g : (ι → ℝ) → ℝ) : ∫ x, g (r • x + c) = |(r ^ Fintype.card ι)⁻¹| * ∫ x, g x := by
  rw [Measure.integral_comp_smul volume (fun y => g (y + c)) r, integral_add_right_eq_self, finrank_fintype_fun_eq_card, smul_eq_mul]

theorem norm_pull (r : ℝ) (hr : r ≠ 0) (c : ι → ℝ) (f : Test ι) : ‖toSt (pull r hr c f)‖ ^ 2 = |(r ^ Fintype.card ι)⁻¹| * ‖toSt f‖ ^ 2 := by
  rw [norm_toSt, norm_toSt]
  exact integral_pull r c fun x => ‖f.1 x‖ ^ 2

theorem grad_eq (f : Test ι) : grad f = ∑ k, ‖toSt (pd k f)‖ ^ 2 := by simp only [grad, norm_toSt]

theorem grad_smul (a : ℂ) (f : Test ι) : grad (a • f) = ‖a‖ ^ 2 * grad f := by
  simp only [grad_eq, map_smul, norm_smul, mul_pow, Finset.mul_sum]

theorem grad_pull (r : ℝ) (hr : r ≠ 0) (c : ι → ℝ) (f : Test ι) : grad (pull r hr c f) = r ^ 2 * (|(r ^ Fintype.card ι)⁻¹| * grad f) := by
  simp only [grad_eq, pd_pull, map_smul, norm_smul, mul_pow, norm_pull, Finset.mul_sum, norm_real, Real.norm_eq_abs, sq_abs]

/-- A bump of size one. -/
theorem exists_bump (ι : Type*) [Fintype ι] [DecidableEq ι] : ∃ b : Test ι, toSt b ≠ 0 ∧ ∀ x, b.1 x ≠ 0 → ∀ i, |x i| < 1 := by
  let B : ContDiffBump (0 : ι → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b : Test ι := ⟨fun x => (B x : ℂ), ofRealCLM.contDiff.comp B.contDiff, B.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) ofReal_zero⟩
  refine ⟨b, fun h => ?_, fun x hx i => ?_⟩
  · have h1 : b.1 =ᵐ[volume] fun _ => 0 := by
      filter_upwards [toSt_ae b, Lp.coeFn_zero ℂ 2 (volume : Measure (ι → ℝ))] with x h2 h3
      rw [← h2, h, h3]; rfl
    have h2 := congrFun ((cont b).ae_eq_iff_eq volume continuous_const |>.1 h1) 0
    have h3 : B 0 = 1 := B.one_of_mem_closedBall (by simp [B])
    have h4 : (B 0 : ℂ) = 0 := h2
    rw [h3] at h4
    exact one_ne_zero (ofReal_injective (by simpa using h4))
  · have h1 : x ∈ Function.support B := fun h => hx (by show (B x : ℂ) = 0; rw [h, ofReal_zero])
    rw [B.support_eq, mem_ball_zero_iff] at h1
    exact lt_of_le_of_lt (norm_le_pi_norm x i) h1

/-- Light: the motion alone. -/
def light (ι : Type*) [Fintype ι] (s : ℝ) : Pot ι (Fin 0) := ⟨s, fun c => c.elim0, fun c => c.elim0⟩

theorem light_energy (s : ℝ) (f : Test ι) : energy (light ι s) (ofTest (light ι s) f) = s ^ 2 * grad f := by
  rw [energy_ofTest]; simp [light, grad]

theorem energy_smul (W : Pot ι κ) (a : ℂ) (u : Dom W) : energy W (a • u) = ‖a‖ ^ 2 * energy W u := by
  simp only [energy, map_smul, norm_smul, mul_pow, Finset.mul_sum]

/-- **Light has states of energy as small as one likes**, infinitely many at right angles to each other. -/
theorem light_low [Nonempty ι] (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ → Dom (light ι s), Orthonormal ℂ (fun m => (form (light ι s)).emb (u m)) ∧ ∀ m, energy (light ι s) (u m) ≤ ε := by
  obtain ⟨b, hb, hs⟩ := exists_bump ι
  have hb' : 0 < ‖toSt b‖ := norm_pos_iff.2 hb
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- the stretch
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 * (s ^ 2 * grad b) ≤ ε * ‖toSt b‖ ^ 2 := by
    have ht : Tendsto (fun r : ℝ => r ^ 2 * (s ^ 2 * grad b)) (𝓝[>] 0) (𝓝 (0 ^ 2 * (s ^ 2 * grad b))) :=
      ((by fun_prop : Continuous fun r : ℝ => r ^ 2 * (s ^ 2 * grad b)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : (0 : ℝ) ^ 2 * (s ^ 2 * grad b) < ε * ‖toSt b‖ ^ 2 := by
      rw [zero_pow two_ne_zero, zero_mul]; positivity
    obtain ⟨r, a, c⟩ := ((ht.eventually (gt_mem_nhds h0)).and self_mem_nhdsWithin).exists
    exact ⟨r, c, a.le⟩
  let v : ℕ → Test ι := fun m => pull r hr.ne' (Pi.single i (-(3 * m : ℝ))) b
  set K : ℝ := |(r ^ Fintype.card ι)⁻¹| with hK
  have hK0 : 0 < K := abs_pos.2 (inv_ne_zero (pow_ne_zero _ hr.ne'))
  have hv : ∀ m, ‖toSt (v m)‖ ^ 2 = K * ‖toSt b‖ ^ 2 := fun m => norm_pull _ _ _ _
  have hv0 : ∀ m, 0 < ‖toSt (v m)‖ := fun m => by
    have h1 : 0 < ‖toSt (v m)‖ ^ 2 := by rw [hv]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at h1; simp at h1
  refine ⟨fun m => ((‖toSt (v m)‖⁻¹ : ℝ) : ℂ) • ofTest _ (v m), ⟨fun m => ?_, fun m n hmn => ?_⟩, fun m => ?_⟩
  · show ‖(form (light ι s)).emb (((‖toSt (v m)‖⁻¹ : ℝ) : ℂ) • ofTest _ (v m))‖ = 1
    rw [map_smul, norm_smul, norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hv0 m).ne'
  · show ⟪(form (light ι s)).emb (((‖toSt (v m)‖⁻¹ : ℝ) : ℂ) • ofTest _ (v m)), (form (light ι s)).emb (((‖toSt (v n)‖⁻¹ : ℝ) : ℂ) • ofTest _ (v n))⟫_ℂ = 0
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    have h0 : ⟪toSt (v m), toSt (v n)⟫_ℂ = 0 := by
      rw [inner_toSt]
      refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
      show conj ((v m).1 x) * (v n).1 x = 0
      by_contra h
      have h1 : (v m).1 x ≠ 0 := fun h' => h (by rw [h', map_zero, zero_mul])
      have h2 : (v n).1 x ≠ 0 := fun h' => h (by rw [h', mul_zero])
      have a := abs_lt.1 (hs _ h1 i)
      have c := abs_lt.1 (hs _ h2 i)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at a c
      rcases lt_or_gt_of_ne hmn with h3 | h3
      · have h4 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h3
        linarith [a.1, a.2, c.1, c.2]
      · have h4 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h3
        linarith [a.1, a.2, c.1, c.2]
    have h1 : ⟪(form (light ι s)).emb (ofTest _ (v m)), (form (light ι s)).emb (ofTest _ (v n))⟫_ℂ = 0 := h0
    rw [h1, mul_zero, mul_zero]
  · rw [energy_smul, light_energy, grad_pull, norm_real, norm_inv, norm_norm, inv_pow, hv, ← hK, inv_mul_le_iff₀ (by positivity)]
    calc s ^ 2 * (r ^ 2 * (K * grad b)) = K * (r ^ 2 * (s ^ 2 * grad b)) := by ring
      _ ≤ K * (ε * ‖toSt b‖ ^ 2) := mul_le_mul_of_nonneg_left hr2 hK0.le
      _ = _ := by ring

/-- There is room for infinitely many states. -/
theorem infinite_states [Nonempty ι] : ¬ FiniteDimensional ℂ (St ι) := by
  intro h
  obtain ⟨u, hu, -⟩ := light_low (ι := ι) 1 one_pos
  exact not_finite_iff_infinite.2 inferInstance (hu.linearIndependent.finite_of_isNoetherian : Finite ℕ)

/-- No compact operator keeps an orthonormal list of bounded energy. -/
theorem no_list {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : Q →L[ℂ] H) (hA : IsCompactOperator A) (u : ℕ → Q) (C : ℝ) (hC : ∀ m, ‖u m‖ ≤ C) (ho : Orthonormal ℂ fun m => A (u m)) : False := by
  have hK := hA.isCompact_closure_image_closedBall C
  have hm : ∀ m, A (u m) ∈ closure (A '' Metric.closedBall 0 C) := fun m =>
    subset_closure ⟨u m, by simpa using hC m, rfl⟩
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq hm
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq 1 one_pos
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h2 : ‖A (u (φ N)) - A (u (φ (N + 1)))‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, ho.1, ho.1, ho.2 hne]; norm_num
  rw [dist_eq_norm] at h1
  simp only [Function.comp_apply] at h1
  nlinarith [norm_nonneg (A (u (φ N)) - A (u (φ (N + 1))))]

/-- **Light has no list of levels**: its states are not a basis of levels going to infinity, at any coupling. -/
theorem light_no_levels [Nonempty ι] (s : ℝ) : IsEmpty (Spectral (form (light ι s)) 1) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨u, hu, he⟩ := light_low (ι := ι) s one_pos
  refine no_list _ S.isCompact_emb u 2 (fun m => ?_) hu
  have h := norm_eq_energy (light ι s) (u m)
  rw [hu.1 m] at h
  nlinarith [he m, norm_nonneg (u m)]

end RH.ColourPoint

end
