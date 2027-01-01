import Vendor.Whole.Dec31.UnfoldedOnly.Falls

/-!
# The laws of the mean and of the energy, without smoothing

Fourth file. Along a solution in the form domain the smoothed states `(1 + H/μ)⁻¹ u` have derivatives, and tend to the state in the form domain as `μ → ∞`. So the laws of the smoothed states hold for the states, as integrals over the time.

* **`smU_tendsto`**: the smoothed state tends to the state in the norm of the form domain.
* `lim_int`: a continuous function of quadratic growth along the solution is integrable over the time, and its integral is the limit of those along the smoothed states.
* **`ps_law`**: the mean of an observable changes by the current of its gradient.
* **`first_law`**: the energy falls by twice the energy of the bonds. `FirstLaw`, **`exists_firstLaw_flow`**: the evolution that the tree constructs has this for all states of finite energy and all times.

Used by name: `SolOn.hasDerivAt_sm`, `sm_eq`, `sm_form` (`Smooth.lean`); `SolOn.hasDerivAt_mean` (`Falls.lean`); `hasDerivAt_ps` (`Along.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀)

open scoped Topology InnerProductSpace ComplexConjugate Interval

section abs

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Y : FSys Q H}

/-- **The smoothed state tends to the state in the form domain.** -/
theorem sm_tendsto (t : ℝ) (q : Q) : Tendsto (fun Λ : ℝ => Y.sm Λ t (Y.j.emb q)) atTop (𝓝 q) := by
  have hμ := Y.pμ t
  obtain ⟨F, hF⟩ : ∃ F, F = (⟪q, Y.M t q⟫_ℂ).re := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ (mul_nonneg hμ.le (sq_nonneg _)).trans (Y.coer' t q)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖q‖ + √(F / Y.μ t) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have key : ∀ y : H, ∀ Λ : ℝ, 0 < Λ → Y.μ t * ‖q - Y.sm Λ t (Y.j.emb q)‖ ^ 2 ≤ ‖Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y‖ * D + ‖y‖ * √(F / Λ) := fun y Λ hΛ0 => by
    obtain ⟨v, hv⟩ : ∃ v, v = Y.sm Λ t (Y.j.emb q) := ⟨_, rfl⟩
    have a1 := Y.sm_form hΛ0.le t q
    rw [← hv, ← hF] at a1
    have a2 := Y.coer' t v
    have a3 : 0 ≤ Λ * ‖Y.j.emb q - Y.j.emb v‖ ^ 2 := by positivity
    have a4 : 0 ≤ Y.μ t * ‖v‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
    have n1 : ‖v‖ ≤ √(F / Y.μ t) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hμ]; linarith)
    have n2 : ‖Y.j.emb q - Y.j.emb v‖ ≤ √(F / Λ) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hΛ0]; linarith)
    have n3 : ‖q - v‖ ≤ D := (norm_sub_le _ _).trans (by rw [hD]; linarith)
    have b2 : (⟪q - v, Y.M t v⟫_ℂ).re = Λ * ‖Y.j.emb q - Y.j.emb v‖ ^ 2 := by
      have h5 := congrArg Complex.re (Y.sm_eq hΛ0.le t (Y.j.emb q) (q - v))
      rw [← hv, Complex.re_ofReal_mul, map_sub] at h5
      rw [h5]; congr 1
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have b3 : F - (⟪q, Y.M t v⟫_ℂ).re = (⟪Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y, q - v⟫_ℂ).re + (⟪y, Y.j.emb q - Y.j.emb v⟫_ℂ).re := by
      rw [hF, ← Complex.add_re, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, map_sub, sub_add_cancel, inner_sub_right, Y.M_symm, Y.M_symm, Complex.sub_re]
    have b4 : (⟪Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y, q - v⟫_ℂ).re ≤ ‖Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y‖ * D :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left n3 (norm_nonneg _)))
    have b5 : (⟪y, Y.j.emb q - Y.j.emb v⟫_ℂ).re ≤ ‖y‖ * √(F / Λ) :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left n2 (norm_nonneg _)))
    have b6 := Y.coer' t (q - v)
    have b7 : (⟪q - v, Y.M t (q - v)⟫_ℂ).re = F - (⟪q, Y.M t v⟫_ℂ).re - (⟪q - v, Y.M t v⟫_ℂ).re := by
      have c1 : (⟪v, Y.M t q⟫_ℂ).re = (⟪q, Y.M t v⟫_ℂ).re := by rw [← Y.M_symm, ← inner_conj_symm, Complex.conj_re]
      rw [map_sub, inner_sub_right, Complex.sub_re, inner_sub_left, Complex.sub_re, c1, ← hF]
    rw [← hv]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun Λ : ℝ => ‖q - Y.sm Λ t (Y.j.emb q)‖ ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (dense_adjoint Y.j) (Y.M t q) (ε * Y.μ t / (4 * (D + 1))) (by positivity)
    rw [dist_eq_norm] at hy
    have t1 : Tendsto (fun Λ : ℝ => ‖y‖ * √(F / Λ)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)) : Tendsto (fun Λ : ℝ => F / id Λ) atTop (𝓝 0))).const_mul ‖y‖
      rw [Real.sqrt_zero, mul_zero] at this
      exact this
    filter_upwards [eventually_gt_atTop 0, t1.eventually (gt_mem_nhds (show 0 < ε * Y.μ t / 2 by positivity))] with Λ hΛ h2
    have h3 := key y Λ hΛ
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    have h4 : ‖Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y‖ * D ≤ ε * Y.μ t / 4 := by
      refine (mul_le_mul_of_nonneg_right hy.le hD0).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hε hμ]
    have h5 : Y.μ t * ‖q - Y.sm Λ t (Y.j.emb q)‖ ^ 2 < Y.μ t * ε := by nlinarith [mul_pos hε hμ]
    exact lt_of_mul_lt_mul_left h5 hμ.le
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun Λ => ?_
  rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

end abs

section lattice

variable {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ}

theorem smU_tendsto (t : ℝ) (q : QU n 1) : Tendsto (fun μ : ℝ => smU hL hħ μ t (embU n 1 q)) atTop (𝓝 q) :=
  (sm_tendsto (Y := sysU hL hħ n) t q).comp (tendsto_id.atTop_div_const (kap_pos hL hħ n))

theorem smU_cont {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {μ : ℝ} (hμ : 0 < μ) : ContinuousOn (fun r => smU hL hħ μ r (embU n 1 (q r))) (Ioo a b) := fun t ht => by
  have h := (hq.hasDerivAt_sm (Λ := μ / kap L ħ n) (by have := kap_pos hL hħ n; positivity) ht).1
  refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have h1 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
    have := (continuous_sub_right t).tendsto t
    rwa [sub_self] at this
  exact (h.trans_tendsto h1).norm.trans (by rw [norm_zero])

/-- The smoothed states are bounded in the form domain, whatever the smoothing. -/
theorem smU_bdd {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {s t : ℝ} (hs : a < s) (ht : t < b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc s t, ‖q r‖ ≤ C ∧ ∀ μ : ℝ, 0 < μ → ‖smU hL hħ μ r (embU n 1 (q r))‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hq.bdd
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (epl ħ t) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 (epl ħ s) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min one_pos (epl_pos hħ t)
  have hM1 : 1 ≤ M := hM ▸ le_max_left _ _
  have mono : ∀ r r' : ℝ, r ≤ r' → epl ħ r' ≤ epl ħ r := fun r r' h => div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
  refine ⟨√(M / m * C₀ ^ 2) + |C₀|, by positivity, fun r hr => ⟨?_, fun μ hμ => ?_⟩⟩
  · exact (hC₀ r ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩).trans ((le_abs_self _).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_add_of_nonneg_right (abs_nonneg _))
    have hk := kap_pos hL hħ n
    have h1 := (sysU hL hħ n).sm_form (Λ := μ / kap L ħ n) (by positivity) r (q r)
    obtain ⟨v, hv⟩ : ∃ v, v = smU hL hħ μ r (embU n 1 (q r)) := ⟨_, rfl⟩
    have e1 : (sysU hL hħ n).sm (μ / kap L ħ n) r ((sysU hL hħ n).j.emb (q r)) = v := by rw [hv]; rfl
    rw [e1, sysU_self, sysU_self] at h1
    have h2 : 0 ≤ μ / kap L ħ n * ‖(sysU hL hħ n).j.emb (q r) - (sysU hL hħ n).j.emb v‖ ^ 2 := by positivity
    have e2 : m ≤ epl ħ r := (hm ▸ min_le_right _ _ : m ≤ epl ħ t).trans (mono _ _ hr.2)
    have e3 : epl ħ r ≤ M := (mono _ _ hr.1).trans (hM ▸ le_max_right _ _)
    have m1 : m ≤ 1 := hm ▸ min_le_left _ _
    have p : ∀ v : QU n 1, 0 ≤ ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 ∧ 0 ≤ ∑ i, ‖gapC n i v‖ ^ 2 := fun v => ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity, Finset.sum_nonneg fun _ _ => by positivity⟩
    have h3 : m * ‖v‖ ^ 2 ≤ ‖embU n 1 v‖ ^ 2 + en (epl ħ r) v := by
      rw [norm_parts, en]
      have := p v
      have := sq_nonneg ‖embU n 1 v‖
      nlinarith [mul_le_mul_of_nonneg_right m1 (p v).1, mul_le_mul_of_nonneg_right e2 (p v).2, mul_le_mul_of_nonneg_right m1 (sq_nonneg ‖embU n 1 v‖)]
    have h4 : ‖embU n 1 (q r)‖ ^ 2 + en (epl ħ r) (q r) ≤ M * ‖q r‖ ^ 2 := by
      rw [norm_parts, en]
      nlinarith [mul_le_mul_of_nonneg_right hM1 (p (q r)).1, mul_le_mul_of_nonneg_right e3 (p (q r)).2, mul_le_mul_of_nonneg_right hM1 (sq_nonneg ‖embU n 1 (q r)‖)]
    have h5 : ‖q r‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC₀ r ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩) 2
    rw [← hv, div_mul_eq_mul_div, le_div_iff₀ hm0]
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ M by linarith)
    linarith

/-- **A function of quadratic growth along the solution**: integrable, and the limit of its integrals along the smoothed states. -/
theorem lim_int {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {s t : ℝ} (hs : a < s) (hst : s ≤ t) (ht : t < b) {Ψ : ℝ × QU n 1 → ℝ} (hΨ : Continuous Ψ) {C : ℝ} (hb : ∀ r ∈ Icc s t, ∀ v, |Ψ (r, v)| ≤ C * ‖v‖ ^ 2) :
    IntervalIntegrable (fun r => Ψ (r, q r)) volume s t ∧ Tendsto (fun k : ℕ => ∫ r in s..t, Ψ (r, smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))) atTop (𝓝 (∫ r in s..t, Ψ (r, q r))) := by
  obtain ⟨D, hD0, hD⟩ := smU_bdd hL hħ hq hs ht
  have hC : 0 ≤ |C| := abs_nonneg _
  have bd : ∀ r ∈ Icc s t, ∀ v : QU n 1, ‖v‖ ≤ D → ‖Ψ (r, v)‖ ≤ |C| * D ^ 2 := fun r hr v hv =>
    (hb r hr v).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hC))
  have tk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have pt : ∀ r, Tendsto (fun k : ℕ => Ψ (r, smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))) atTop (𝓝 (Ψ (r, q r))) := fun r =>
    (hΨ.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ((smU_tendsto hL hħ r (q r)).comp tk))
  have ms : ∀ k : ℕ, AEStronglyMeasurable (fun r => Ψ (r, smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))) (volume.restrict (Ι s t)) := fun k => by
    rw [uIoc_of_le hst]
    have h1 : ContinuousOn (fun r => Ψ (r, smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))) (Icc s t) :=
      hΨ.comp_continuousOn (continuousOn_id.prodMk ((smU_cont hL hħ hq (by positivity)).mono fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩))
    exact (h1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have sub : ∀ r ∈ Ι s t, r ∈ Icc s t := fun r hr => by rw [uIoc_of_le hst] at hr; exact Ioc_subset_Icc_self hr
  refine ⟨?_, intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |C| * D ^ 2) (.of_forall ms) (.of_forall fun k => ae_of_all _ fun r hr => bd r (sub r hr) _ ((hD r (sub r hr)).2 _ (by positivity))) intervalIntegrable_const (ae_of_all _ fun r _ => pt r)⟩
  rw [intervalIntegrable_iff]
  have mq : AEStronglyMeasurable (fun r => Ψ (r, q r)) (volume.restrict (Ι s t)) := aestronglyMeasurable_of_tendsto_ae atTop ms (ae_of_all _ pt)
  refine ⟨mq, HasFiniteIntegral.restrict_of_bounded (C := |C| * D ^ 2) (by rw [uIoc_of_le hst]; simp) ?_⟩
  exact (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr => bd r (sub r hr) _ (hD r (sub r hr)).1)

/-- The current of the gradient of an observable. -/
def gcur {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) (u : QU n 1) : ℝ := ∑ i, ∑ b, (⟪bmul (h.gr i b) B (h.grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im

theorem continuous_gcur {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) : Continuous (gcur h) := by
  unfold gcur
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => Complex.continuous_im.comp (((bmul (h.gr i b) B (h.grad i b)).continuous.comp (embU n 1).continuous).inner (gradU i b).continuous)

theorem emb_le (u : QU n 1) : ‖embU n 1 u‖ ≤ ‖u‖ := UnfoldedLattice.embU_contr u

theorem gradU_le (i : Fin (n + 1)) (b : Bool) (u : QU n 1) : ‖gradU i b u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq (le_trans ?_ (grad_le_norm i u)) (norm_nonneg _)
  exact Finset.single_le_sum (f := fun b => ‖gradU i b u‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)

theorem abs_gcur_le {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) (u : QU n 1) : |gcur h u| ≤ (((n : ℝ) + 1) * 2 * B) * ‖u‖ ^ 2 := by
  have h1 : ∀ i : Fin (n + 1), ∀ b : Bool, |(⟪bmul (h.gr i b) B (h.grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im| ≤ B * ‖u‖ ^ 2 := fun i b => by
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ B * ‖u‖ * ‖u‖ := mul_le_mul ((norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left (emb_le u) h.nonneg)) (gradU_le i b u) (norm_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _))
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h1 i b)).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem continuous_ps {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) : Continuous (ps h) := by
  unfold ps
  exact Complex.continuous_re.comp ((embU n 1).continuous.inner ((bmul h.fn B h.fn_le).continuous.comp (embU n 1).continuous))

theorem abs_ps_le {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) (u : QU n 1) : |ps h u| ≤ B * ‖u‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc _ ≤ ‖u‖ * (B * ‖u‖) := mul_le_mul (emb_le u) ((norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left (emb_le u) h.nonneg)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- **The mean of an observable changes by the current of its gradient**, with a weight that depends on the time. -/
theorem ps_law {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {s t : ℝ} (hs : a < s) (hst : s ≤ t) (ht : t < b) {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) {γ γ' : ℝ → ℝ} (cγ : Continuous γ) (cγ' : Continuous γ')
    (hγ : ∀ r ∈ Icc s t, HasDerivAt γ (γ' r) r) :
    γ t * ps h (q t) - γ s * ps h (q s) = ∫ r in s..t, (γ' r * ps h (q r) + γ r * (2 * kap L ħ n / ħ * gcur h (q r))) := by
  have hk := kap_pos hL hħ n
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × QU n 1 → ℝ, Ψ = fun p => γ' p.1 * ps h p.2 + γ p.1 * (2 * kap L ħ n / ħ * gcur h p.2) := ⟨_, rfl⟩
  have cΨ : Continuous Ψ := by
    rw [hΨ]
    exact ((cγ'.comp continuous_fst).mul ((continuous_ps h).comp continuous_snd)).add ((cγ.comp continuous_fst).mul (continuous_const.mul ((continuous_gcur h).comp continuous_snd)))
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn cγ.continuousOn
  obtain ⟨G', hG'⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn cγ'.continuousOn
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG s hsI)
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hG' s hsI)
  have hB := h.nonneg
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = G' * B + G * (2 * kap L ħ n / ħ * (((n : ℝ) + 1) * 2 * B)) := ⟨_, rfl⟩
  have bΨ : ∀ r ∈ Icc s t, ∀ v, |Ψ (r, v)| ≤ C * ‖v‖ ^ 2 := fun r hr v => by
    rw [hΨ, hC]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * kap L ħ n / ħ by positivity)]
    have h1 := mul_le_mul (hG' r hr) (abs_ps_le h v) (abs_nonneg _) hG'0
    have h2 := mul_le_mul (hG r hr) (mul_le_mul_of_nonneg_left (abs_gcur_le h v) (show 0 ≤ 2 * kap L ħ n / ħ by positivity)) (by positivity) hG0
    rw [Real.norm_eq_abs] at h1 h2
    linarith
  have lim := (lim_int hL hħ hq hs hst ht cΨ bΨ).2
  have tk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ends : ∀ r, Tendsto (fun k : ℕ => γ r * ps h (smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))) atTop (𝓝 (γ r * ps h (q r))) := fun r =>
    (((continuous_ps h).tendsto _).comp ((smU_tendsto hL hħ r (q r)).comp tk)).const_mul _
  obtain ⟨D, hD0, hD⟩ := smU_bdd hL hħ hq hs ht
  -- the term from the change of the coupling tends to zero
  obtain ⟨Kd, hKd0, hKd⟩ : ∃ Kd : ℝ, 0 ≤ Kd ∧ ∀ r ∈ Icc s t, ∀ k : ℕ, |γ r * (2 * (⟪embU n 1 (dsU hL hħ ((k : ℝ) + 1) r (smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))), bmul h.fn B h.fn_le (embU n 1 (smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r))))⟫_ℂ).re)| ≤ Kd / √((k : ℝ) + 1) := by
    obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = epl ħ s := ⟨_, rfl⟩
    have he0 : 0 < e₀ := he₀ ▸ epl_pos hħ s
    refine ⟨G * (2 * (√(kap L ħ n * e₀ * D ^ 2) * (B * D))), by positivity, fun r hr k => ?_⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (k : ℝ) + 1 := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by rw [hμ]; positivity
    rw [← hμ]
    obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ r (embU n 1 (q r)) := ⟨_, rfl⟩
    have nu : ‖u‖ ≤ D := hu ▸ (hD r hr).2 μ hμ0
    rw [← hu]
    have d1 := (sysU hL hħ n).norm_dsm (Λ := μ / kap L ħ n) (by positivity) r u (fun v => by rw [sysU_B]; exact Finset.sum_nonneg fun _ _ => by positivity) (fun v => by
      rw [sysU_B, sysU_dε, sysU_self, en]
      have : 0 ≤ ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      nlinarith [sq_nonneg ‖embU n 1 v‖])
    rw [sysU_B, sysU_dε] at d1
    have d2 : ∑ i, ‖gapC n i u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_parts]
      have : 0 ≤ ∑ i, ∑ b, ‖gradU i b u‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      nlinarith [sq_nonneg ‖embU n 1 u‖]
    have d3 : epl ħ r ≤ e₀ := by rw [he₀]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hr.1])) (by positivity)
    have d4 : ‖embU n 1 (dsU hL hħ μ r u)‖ ^ 2 ≤ kap L ħ n * e₀ * D ^ 2 / μ := by
      have d5 : μ / kap L ħ n * ‖embU n 1 (dsU hL hħ μ r u)‖ ^ 2 ≤ e₀ * D ^ 2 := by
        refine d1.trans ?_
        have := mul_le_mul d3 (d2.trans (pow_le_pow_left₀ (norm_nonneg _) nu 2)) (Finset.sum_nonneg fun _ _ => by positivity) he0.le
        linarith
      rw [le_div_iff₀ hμ0]
      rw [div_mul_eq_mul_div, div_le_iff₀ hk] at d5
      linarith
    have d6 : ‖embU n 1 (dsU hL hħ μ r u)‖ ≤ √(kap L ħ n * e₀ * D ^ 2) / √μ := by
      rw [← Real.sqrt_div (by positivity)]; exact Real.le_sqrt_of_sq_le d4
    have d7 : ‖bmul h.fn B h.fn_le (embU n 1 u)‖ ≤ B * D := (norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left ((emb_le u).trans nu) hB)
    rw [abs_mul, abs_mul, abs_two]
    have d8 := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (embU n 1 (dsU hL hħ μ r u)) (bmul h.fn B h.fn_le (embU n 1 u))).trans (mul_le_mul d6 d7 (norm_nonneg _) (by positivity)))
    refine (mul_le_mul (hG r hr) (mul_le_mul_of_nonneg_left d8 two_pos.le) (by positivity) hG0).trans (le_of_eq ?_)
    field_simp
  -- at each smoothing
  have each : ∀ k : ℕ, |γ t * ps h (smU hL hħ ((k : ℝ) + 1) t (embU n 1 (q t))) - γ s * ps h (smU hL hħ ((k : ℝ) + 1) s (embU n 1 (q s))) - ∫ r in s..t, Ψ (r, smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r)))| ≤ Kd / √((k : ℝ) + 1) * (t - s) := fun k => by
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (k : ℝ) + 1 := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by rw [hμ]; positivity
    have hKd := fun r hr => hKd r hr k
    rw [← hμ] at hKd ⊢
    have cont : ContinuousOn (fun r => Ψ (r, smU hL hħ μ r (embU n 1 (q r)))) (Ioo a b) := cΨ.comp_continuousOn (continuousOn_id.prodMk (smU_cont hL hħ hq hμ0))
    have hI : ∀ r ∈ Icc s t, r ∈ Ioo a b := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
    have der : ∀ r ∈ Icc s t, HasDerivWithinAt (fun r => γ r * ps h (smU hL hħ μ r (embU n 1 (q r))) - ∫ x in s..r, Ψ (x, smU hL hħ μ x (embU n 1 (q x))))
        (-(γ r * (2 * (⟪embU n 1 (dsU hL hħ μ r (smU hL hħ μ r (embU n 1 (q r)))), bmul h.fn B h.fn_le (embU n 1 (smU hL hħ μ r (embU n 1 (q r))))⟫_ℂ).re))) (Icc s t) r := fun r hr => by
      have h1 := (hγ r hr).mul (hasDerivAt_ps hL hħ h hq hμ0 (hI r hr))
      have h2 : HasDerivAt (fun r => ∫ x in s..r, Ψ (x, smU hL hħ μ x (embU n 1 (q x)))) (Ψ (r, smU hL hħ μ r (embU n 1 (q r)))) r := by
        have i1 : IntervalIntegrable (fun r => Ψ (r, smU hL hħ μ r (embU n 1 (q r)))) volume s r := (cont.mono fun x hx => by
          rw [uIcc_of_le hr.1] at hx; exact hI x ⟨hx.1, hx.2.trans hr.2⟩).intervalIntegrable
        exact intervalIntegral.integral_hasDerivAt_right i1 (cont.stronglyMeasurableAtFilter isOpen_Ioo r (hI r hr)) (cont.continuousAt (isOpen_Ioo.mem_nhds (hI r hr)))
      refine (h1.sub h2).hasDerivWithinAt.congr_deriv ?_
      rw [hΨ]; simp only [gcur, Complex.im_sum]; ring
    have mv := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le der (fun r hr => by rw [norm_neg, Real.norm_eq_abs]; exact hKd r hr) hsI ⟨hst, le_rfl⟩
    rw [intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hst)] at mv
    refine le_trans (le_of_eq ?_) mv
    congr 1; ring
  have l1 := ((ends t).sub (ends s)).sub lim
  have l2 : Tendsto (fun k : ℕ => Kd / √((k : ℝ) + 1) * (t - s)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tk) : Tendsto (fun k : ℕ => Kd / (Real.sqrt ∘ fun k : ℕ => (k : ℝ) + 1) k) atTop (𝓝 0)).mul_const (t - s)
    rw [zero_mul] at this; exact this
  have l3 := squeeze_zero_norm (fun k => (Real.norm_eq_abs _).trans_le (each k)) l2
  have l4 := tendsto_nhds_unique l1 l3
  rw [hΨ] at l4
  linarith

/-- The form of a state is the limit of its products with the smoothed states. -/
theorem form_tendsto (r : ℝ) (q : QU n 1) : Tendsto (fun k : ℕ => (⟪q, (sysU hL hħ n).M r (smU hL hħ ((k : ℝ) + 1) r (embU n 1 q))⟫_ℂ).re) atTop (𝓝 (‖embU n 1 q‖ ^ 2 + en (epl ħ r) q)) := by
  have tk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ : ∃ M, M = (sysU hL hħ n).M r := ⟨_, rfl⟩
  have e := sysU_self hL hħ r q
  rw [← hM] at e ⊢
  have c : Continuous fun v : QU n 1 => (⟪q, M v⟫_ℂ).re := Complex.continuous_re.comp (continuous_const.inner M.continuous)
  rw [← e]
  exact (c.tendsto q).comp ((smU_tendsto hL hħ r q).comp tk)

set_option maxHeartbeats 1000000 in
/-- **The energy falls by twice the energy of the bonds.** -/
theorem first_law {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {s t : ℝ} (hs : a < s) (hst : s ≤ t) (ht : t < b) (hn : ‖embU n 1 (q t)‖ = ‖embU n 1 (q s)‖) :
    IntervalIntegrable (fun r => 2 * epl ħ r * ∑ i, ‖gapC n i (q r)‖ ^ 2) volume s t ∧ en (epl ħ t) (q t) + ∫ r in s..t, 2 * epl ħ r * ∑ i, ‖gapC n i (q r)‖ ^ 2 = en (epl ħ s) (q s) := by
  have hk := kap_pos hL hħ n
  have cε : Continuous (epl ħ) := by unfold epl; fun_prop
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × QU n 1 → ℝ, Ψ = fun p => 2 * epl ħ p.1 * ∑ i, ‖gapC n i p.2‖ ^ 2 := ⟨_, rfl⟩
  have cΨ : Continuous Ψ := by
    rw [hΨ]
    exact (continuous_const.mul (cε.comp continuous_fst)).mul (continuous_finsetSum _ fun i _ => (((gapC n i).continuous.comp continuous_snd).norm).pow 2)
  have bΨ : ∀ r ∈ Icc s t, ∀ v, |Ψ (r, v)| ≤ 2 * epl ħ s * ‖v‖ ^ 2 := fun r hr v => by
    have p : 0 ≤ ∑ i, ‖gapC n i v‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have e := epl_pos hħ r
    have d3 : epl ħ r ≤ epl ħ s := div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hr.1])) (by positivity)
    have d2 : ∑ i, ‖gapC n i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_parts]
      have : 0 ≤ ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      nlinarith [sq_nonneg ‖embU n 1 v‖]
    have e1 : Ψ (r, v) = 2 * epl ħ r * ∑ i, ‖gapC n i v‖ ^ 2 := by rw [hΨ]
    rw [e1, abs_of_nonneg (mul_nonneg (by linarith) p)]
    exact mul_le_mul (by linarith) d2 p (by linarith [epl_pos hħ s])
  obtain ⟨i0, lim⟩ := lim_int hL hħ hq hs hst ht cΨ bΨ
  rw [hΨ] at i0
  refine ⟨i0, ?_⟩
  have tk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hI : ∀ r ∈ Icc s t, r ∈ Ioo a b := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  -- the form of a state is the limit of `⟪q, M v⟫`
  have ends := fun r => form_tendsto hL hħ r (q r)
  have each : ∀ k : ℕ, (⟪q s, (sysU hL hħ n).M s (smU hL hħ ((k : ℝ) + 1) s (embU n 1 (q s)))⟫_ℂ).re - (⟪q t, (sysU hL hħ n).M t (smU hL hħ ((k : ℝ) + 1) t (embU n 1 (q t)))⟫_ℂ).re =
      ∫ r in s..t, Ψ (r, smU hL hħ ((k : ℝ) + 1) r (embU n 1 (q r))) := fun k => by
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (k : ℝ) + 1 := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by rw [hμ]; positivity
    rw [← hμ]
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = μ / kap L ħ n := ⟨_, rfl⟩
    have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
    have cont : ContinuousOn (fun r => Ψ (r, smU hL hħ μ r (embU n 1 (q r)))) (Icc s t) := (cΨ.comp_continuousOn (continuousOn_id.prodMk (smU_cont hL hħ hq hμ0))).mono hI
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (f := fun r => Λ * (⟪(sysU hL hħ n).j.emb ((sysU hL hħ n).sm Λ r ((sysU hL hħ n).j.emb (q r))), (sysU hL hħ n).j.emb (q r)⟫_ℂ).re) (f' := fun r => Ψ (r, smU hL hħ μ r (embU n 1 (q r))))
      (fun r hr => by
        rw [uIcc_of_le hst] at hr
        refine (hq.hasDerivAt_mean hΛ0 (hI r hr)).congr_deriv ?_
        rw [sysU_B, hΨ, hΛ]
        show -(-2 * epl ħ r * _) = _
        simp only [smU, neg_mul, neg_neg]; rfl) (by rw [← uIcc_of_le hst] at cont; exact cont.intervalIntegrable)
    have b2 : ∀ r, (⟪q r, (sysU hL hħ n).M r (smU hL hħ μ r (embU n 1 (q r)))⟫_ℂ).re = Λ * (‖embU n 1 (q r)‖ ^ 2 - (⟪(sysU hL hħ n).j.emb ((sysU hL hħ n).sm Λ r ((sysU hL hħ n).j.emb (q r))), (sysU hL hħ n).j.emb (q r)⟫_ℂ).re) := fun r => by
      have h5 := congrArg Complex.re ((sysU hL hħ n).sm_eq hΛ0 r ((sysU hL hħ n).j.emb (q r)) (q r))
      rw [Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re] at h5
      have h6 : smU hL hħ μ r (embU n 1 (q r)) = (sysU hL hħ n).sm Λ r ((sysU hL hħ n).j.emb (q r)) := by rw [hΛ]; rfl
      rw [h6, h5, ← inner_conj_symm ((sysU hL hħ n).j.emb (q r)) ((sysU hL hħ n).j.emb ((sysU hL hħ n).sm Λ r ((sysU hL hħ n).j.emb (q r)))), Complex.conj_re]
      congr 2
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [ft, b2, b2, hn]; ring
  have l := tendsto_nhds_unique ((ends s).sub (ends t)) (lim.congr fun k => (each k).symm)
  rw [hn, hΨ] at l
  linarith

/-- **The first law along the evolution**: every state of finite energy has at all times a vector of the form domain, whose energy changes by twice the energy of the bonds. -/
def FirstLaw (ħ : ℝ) (n : ℕ) (V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) : Prop :=
  ∀ s₀, ∀ q₀ : QU n 1, ∃ q : ℝ → QU n 1, (∀ t, embU n 1 (q t) = V t s₀ (embU n 1 q₀)) ∧
    ∀ s t, s ≤ t → IntervalIntegrable (fun r => 2 * epl ħ r * ∑ i, ‖gapC n i (q r)‖ ^ 2) volume s t ∧ en (epl ħ t) (q t) + ∫ r in s..t, 2 * epl ħ r * ∑ i, ‖gapC n i (q r)‖ ^ 2 = en (epl ħ s) (q s)

theorem FirstLaw.falls {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (h : FirstLaw ħ n V) (hr : ∀ s, V s s = 1) : Falls ħ n V := fun s t hst q₀ => by
  obtain ⟨q, h1, h2⟩ := h s q₀
  refine ⟨q t, h1 t, ?_⟩
  have e0 : q s = q₀ := UnfoldedLattice.embU_injective n 1 (by rw [h1, hr]; rfl)
  have h3 := (h2 s t hst).2
  have h4 : 0 ≤ ∫ r in s..t, 2 * epl ħ r * ∑ i, ‖gapC n i (q r)‖ ^ 2 := intervalIntegral.integral_nonneg hst fun r _ => mul_nonneg (by have : 0 ≤ epl ħ r := by unfold epl; positivity
                                                                                                                                       linarith) (Finset.sum_nonneg fun _ _ => by positivity)
  rw [e0] at h3; linarith

include hL hħ in
/-- **The evolution that the tree constructs has the first law.** -/
theorem exists_firstLaw_flow (n : ℕ) : ∃ V, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V ∧ FirstLaw ħ n V := by
  refine ⟨Join.V (sysU hL hħ n).unique (sysU hL hħ n).exists_sol, HeckeUnfolded.isUnfoldedFlow_V _ _ _ _, fun s₀ q₀ => ?_⟩
  have h1 := Join.sol_isSol (sysU hL hħ n).exists_sol s₀ q₀
  have h2 := Join.norm_sol (sysU hL hħ n).unique (sysU hL hħ n).exists_sol s₀ q₀
  have g : ∀ (c : ℂ) (ε : ℝ) (u : QU n 1), ‖c‖ = 1 → en ε (c • u) = en ε u ∧ ∑ i, ‖gapC n i (c • u)‖ ^ 2 = ∑ i, ‖gapC n i u‖ ^ 2 := fun c ε u h => by
    constructor <;> simp only [en, map_smul, norm_smul, h, one_mul]
  refine ⟨fun t => Join.phase (sysU hL hħ n) t s₀ • Join.sol (sysU hL hħ n).exists_sol s₀ q₀ t, fun t => ?_, fun s t hst => ?_⟩
  · rw [map_smul, Join.V_apply]
    congr 1
    exact (Join.U_emb (sysU hL hħ n).unique (sysU hL hħ n).exists_sol t s₀ q₀).symm
  · have h3 := first_law hL hħ (h1.solOn (s - 1) (t + 1)) (by linarith) hst (by linarith) ((h2 t).trans (h2 s).symm)
    have e : ∀ r, 2 * epl ħ r * ∑ i, ‖gapC n i (Join.phase (sysU hL hħ n) r s₀ • Join.sol (sysU hL hħ n).exists_sol s₀ q₀ r)‖ ^ 2 = 2 * epl ħ r * ∑ i, ‖gapC n i (Join.sol (sysU hL hħ n).exists_sol s₀ q₀ r)‖ ^ 2 := fun r => by
      rw [(g _ 1 _ (Join.norm_phase _ _)).2]
    simp only [e, (g _ _ _ (Join.norm_phase _ _)).1]
    exact h3

end lattice

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.ps_law
#print axioms RH.GravityLaw.UnfoldedOnly.exists_firstLaw_flow
