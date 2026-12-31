import Vendor.Whole.Dec31.WeilGap.Statements
import Mathlib

/-!
# Jensen: a cosine transform of a box that vanishes at more than linearly many points vanishes

`PROOF.md` §3. `F(z) = ∫ θ(w) cos(zw) dw` is entire with `|F(z)| ≤ ‖θ‖₁ e^{L|z|}`; Jensen's inequality
(`AnalyticOnNhd.sum_divisor_le`) bounds its zeros in a disc of radius `r` linearly in `r`; the ordinates are more.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis

namespace RH.WeilGap

/-- The complex cosine transform `F(z) = ∫ θ(w) cos(zw) dw`. -/
def cosEntire (θ : ℝ → ℝ) (z : ℂ) : ℂ := ∫ w, (θ w : ℂ) * Complex.cos (z * w)

lemma norm_ccos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa using Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa using Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have h : ‖(2 : ℂ) * Complex.cos z‖ ≤ 2 * Real.exp ‖z‖ := by
    rw [Complex.two_cos]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [norm_mul] at h
  norm_num at h
  linarith

lemma norm_csin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa using Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa using Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have h : ‖(2 : ℂ) * Complex.sin z‖ ≤ 2 * Real.exp ‖z‖ := by
    rw [Complex.two_sin, norm_mul, Complex.norm_I, mul_one]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [norm_mul] at h
  norm_num at h
  linarith

/-- Off the support `|w| ≤ L ≤ max L 0`. -/
lemma abs_le_of_ne {L : ℝ} {θ : ℝ → ℝ} (hs : ∀ w, L < |w| → θ w = 0) {w : ℝ} (hw : θ w ≠ 0) :
    |w| ≤ max L 0 :=
  (not_lt.mp fun h => hw (hs w h)).trans (le_max_left _ _)

lemma norm_integrand_le {L : ℝ} {θ : ℝ → ℝ} (hs : ∀ w, L < |w| → θ w = 0) (z : ℂ) (w : ℝ) :
    ‖(θ w : ℂ) * Complex.cos (z * w)‖ ≤ ‖θ w‖ * Real.exp (‖z‖ * max L 0) := by
  by_cases hw : θ w = 0
  · simp [hw]
  rw [norm_mul, Complex.norm_real]
  gcongr
  refine (norm_ccos_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact abs_le_of_ne hs hw

lemma norm_dintegrand_le {L : ℝ} {θ : ℝ → ℝ} (hs : ∀ w, L < |w| → θ w = 0) (z : ℂ) (w : ℝ) :
    ‖(θ w : ℂ) * (-Complex.sin (z * w) * w)‖ ≤
      ‖θ w‖ * (Real.exp (‖z‖ * max L 0) * max L 0) := by
  by_cases hw : θ w = 0
  · simp [hw]
  have ha := abs_le_of_ne hs hw
  rw [norm_mul, Complex.norm_real, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (norm_csin_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  simpa using ha

lemma integrable_integrand {L : ℝ} {θ : ℝ → ℝ} (h1 : Integrable θ) (hs : ∀ w, L < |w| → θ w = 0)
    (z : ℂ) : Integrable (fun w : ℝ => (θ w : ℂ) * Complex.cos (z * w)) := by
  refine Integrable.mono' (h1.norm.mul_const (Real.exp (‖z‖ * max L 0))) ?_
    (Eventually.of_forall (norm_integrand_le hs z))
  exact h1.ofReal.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable

lemma cosEntire_differentiable {L : ℝ} {θ : ℝ → ℝ} (h1 : Integrable θ)
    (hs : ∀ w, L < |w| → θ w = 0) : Differentiable ℂ (cosEntire θ) := by
  intro z₀
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (w : ℝ) => (θ w : ℂ) * Complex.cos (z * w))
    (F' := fun z (w : ℝ) => (θ w : ℂ) * (-Complex.sin (z * w) * w)) (x₀ := z₀)
    (bound := fun w => ‖θ w‖ * (Real.exp ((‖z₀‖ + 1) * max L 0) * max L 0))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (integrable_integrand h1 hs z).aestronglyMeasurable)
    (integrable_integrand h1 hs z₀)
    (h1.ofReal.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun w z hz => by
      refine (norm_dintegrand_le hs z w).trans ?_
      gcongr
      have : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_le_norm_add_norm_sub' z z₀
        rw [Metric.mem_ball, dist_eq_norm] at hz
        linarith
      gcongr)
    (h1.norm.mul_const _)
    (Eventually.of_forall fun w z _ => by
      have := ((Complex.hasDerivAt_cos (z * w)).comp z ((hasDerivAt_id z).mul_const (w : ℂ))).const_mul
        (θ w : ℂ)
      simpa using this)
  exact key.2.differentiableAt

lemma cosEntire_ofReal (θ : ℝ → ℝ) (τ : ℝ) : cosEntire θ τ = (cosTransform θ τ : ℂ) := by
  unfold cosEntire RH.Thesis.cosTransform
  rw [← integral_complex_ofReal]
  congr 1
  ext w
  push_cast
  rfl

lemma norm_cosEntire_le {L : ℝ} {θ : ℝ → ℝ} (h1 : Integrable θ) (hs : ∀ w, L < |w| → θ w = 0)
    (z : ℂ) : ‖cosEntire θ z‖ ≤ (∫ w, ‖θ w‖) * Real.exp (‖z‖ * max L 0) := by
  unfold cosEntire
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (h1.norm.mul_const _)
    (Eventually.of_forall (norm_integrand_le hs z))

/-- **The zeros counted by the divisor.** A set of real points of a compact set `U`, at each of which the analytic `F`
vanishes to finite order, has at most `∑ᶠ divisor F U` elements. -/
lemma ncard_le_finsum_divisor {F : ℂ → ℂ} {U : Set ℂ} (hU : IsCompact U) (hF : AnalyticOnNhd ℂ F U)
    (S : Set ℝ) (hSU : ∀ γ ∈ S, (γ : ℂ) ∈ U) (h0 : ∀ γ ∈ S, F γ = 0)
    (htop : ∀ γ ∈ S, analyticOrderAt F γ ≠ ⊤) :
    (S.ncard : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor F U u : ℤ) : ℝ) := by
  set D := MeromorphicOn.divisor F U
  have hfin : D.support.Finite := D.finiteSupport hU
  have hone : ∀ γ ∈ S, 1 ≤ D γ := by
    intro γ hγ
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (htop γ hγ)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact ((hF γ (hSU γ hγ)).analyticOrderAt_ne_zero.mpr (h0 γ hγ)) (by simp [← hn])
    rw [show D γ = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply hF (hSU γ hγ), ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    omega
  have hSsub : S ⊆ (fun x : ℝ => (x : ℂ)) ⁻¹' D.support := fun γ hγ => by
    have := hone γ hγ
    simp only [mem_preimage, Function.mem_support]
    omega
  have hSfin : S.Finite := hfin.preimage Complex.ofReal_injective.injOn |>.subset hSsub
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF u
  rw [finsum_eq_sum _ hfin, Set.ncard_eq_toFinset_card S hSfin]
  have key : ((hSfin.toFinset.card : ℕ) : ℤ) ≤ ∑ u ∈ hfin.toFinset, D u := by
    calc ((hSfin.toFinset.card : ℕ) : ℤ) = ∑ γ ∈ hSfin.toFinset, (1 : ℤ) := by simp
      _ ≤ ∑ γ ∈ hSfin.toFinset, D γ := Finset.sum_le_sum fun γ hγ => hone γ (by simpa using hγ)
      _ = ∑ u ∈ hSfin.toFinset.map ⟨_, Complex.ofReal_injective⟩, D u := by simp
      _ ≤ ∑ u ∈ hfin.toFinset, D u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => hnn u
        intro u hu
        simp only [Finset.mem_map, Finite.mem_toFinset, Function.Embedding.coeFn_mk] at hu ⊢
        obtain ⟨γ, hγ, rfl⟩ := hu
        exact hSsub hγ
  exact_mod_cast key

/-- **Too many zeros for a box.** If `θ` is integrable and vanishes outside `[−L, L]`, and its cosine transform vanishes
at every ordinate, then, with the distinct ordinates more than linear in number, it vanishes at every real `τ`. -/
theorem cosTransform_eq_zero_of_ordinates (hS : OrdinatesSuperlinear) {L : ℝ} {θ : ℝ → ℝ}
    (h1 : Integrable θ) (hs : ∀ w, L < |w| → θ w = 0) (hz : ∀ γ ∈ Ordinates, cosTransform θ γ = 0) :
    ∀ τ : ℝ, cosTransform θ τ = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨τ₀, hτ₀⟩ := hne
  set F := cosEntire θ with hFdef
  have han : AnalyticOnNhd ℂ F univ := fun z _ => (cosEntire_differentiable h1 hs).analyticAt z
  set c : ℂ := (τ₀ : ℂ) with hcdef
  have hFc : F c ≠ 0 := by
    rw [hFdef, hcdef, cosEntire_ofReal]
    exact_mod_cast hτ₀
  have hFcpos : 0 < ‖F c‖ := norm_pos_iff.mpr hFc
  set a := max L 0 with hadef
  have ha : 0 ≤ a := le_max_right _ _
  set C := ∫ w, ‖θ w‖ with hCdef
  set C1 := max 1 C with hC1def
  have hC1 : 1 ≤ C1 := le_max_left _ _
  have hC1pos : 0 < C1 := by linarith
  set l := Real.log 2 with hldef
  have hl : 0 < l := Real.log_pos (by norm_num)
  -- Jensen at radii `r` and `2r` about `τ₀`
  have jensen : ∀ r : ℝ, 0 < r →
      ((∑ᶠ u, MeromorphicOn.divisor F (Metric.closedBall c |r|) u : ℤ) : ℝ) ≤
        (Real.log C1 + a * (|τ₀| + 2 * r) - Real.log ‖F c‖) / l := by
    intro r hr
    have hM : 1 ≤ C1 * Real.exp (a * (|τ₀| + 2 * r)) :=
      one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (by positivity))
    have hJ := (han.mono (subset_univ _)).sum_divisor_le (c := c) (r := r) (R := 2 * r)
      (by rw [abs_of_pos hr]; exact hr)
      (by rw [abs_of_pos hr, abs_of_pos (by linarith)]; linarith) hM hFc (by
        intro z hz
        rw [mem_sphere_iff_norm, abs_of_pos (by linarith)] at hz
        have hzn : ‖z‖ ≤ |τ₀| + 2 * r := by
          have := norm_le_norm_add_norm_sub' z c
          rw [hcdef, Complex.norm_real, Real.norm_eq_abs] at this
          linarith
        refine (norm_cosEntire_le h1 hs z).trans ?_
        have hC : C ≤ C1 := le_max_right _ _
        have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
        calc C * Real.exp (‖z‖ * max L 0) ≤ C1 * Real.exp (a * (|τ₀| + 2 * r)) := by
              refine mul_le_mul hC (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hzn ha)
    rw [show 2 * r / r = 2 by field_simp] at hJ
    refine hJ.trans (le_of_eq ?_)
    rw [Real.log_div (by positivity) hFcpos.ne', Real.log_mul hC1pos.ne' (by positivity),
      Real.log_exp]
  -- finite order everywhere
  have htop : ∀ z : ℂ, analyticOrderAt F z ≠ ⊤ := by
    intro z
    refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
      (mem_univ z) ?_
    rw [(han c (mem_univ c)).analyticOrderAt_eq_zero.mpr hFc]
    exact ENat.zero_ne_top
  -- the count of ordinates in `(0, T]`
  have count : ∀ T : ℝ, 1 ≤ T → ((Ordinates ∩ Ioc 0 T).ncard : ℝ) ≤
      (Real.log C1 + a * (|τ₀| + 2 * (T + |τ₀|)) - Real.log ‖F c‖) / l := by
    intro T hT
    have hr : 0 < T + |τ₀| := by positivity
    refine le_trans ?_ (jensen (T + |τ₀|) hr)
    refine ncard_le_finsum_divisor (isCompact_closedBall _ _) (han.mono (subset_univ _)) _ ?_ ?_
      (fun γ _ => htop γ)
    · rintro γ ⟨-, hγ0, hγT⟩
      rw [Metric.mem_closedBall, dist_eq_norm, hcdef, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      have := abs_sub (γ) τ₀
      rw [abs_of_pos hγ0] at this
      linarith
    · rintro γ ⟨hγ, -⟩
      rw [hFdef, cosEntire_ofReal, hz γ hγ, Complex.ofReal_zero]
  set B := (Real.log C1 + 3 * a * |τ₀| - Real.log ‖F c‖) / l with hBdef
  obtain ⟨T₀, hT₀⟩ := hS (2 * a / l + 1)
  set T := max (max T₀ 1) (B + 1) with hTdef
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTB : B + 1 ≤ T := le_max_right _ _
  have h1' := hT₀ T (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2' := count T hT1
  have heq : (Real.log C1 + a * (|τ₀| + 2 * (T + |τ₀|)) - Real.log ‖F c‖) / l =
      B + 2 * a / l * T := by
    rw [hBdef]
    field_simp
    ring
  rw [heq] at h2'
  nlinarith

end RH.WeilGap
