import Vendor.Whole.Jan01.UnfoldedMomentum.Lower

/-!
# States without ripples carry the momentum of the universe, across walls

Eighth file. The universe meets the walls in a null set of space and time (`hnull`). Then the cut-off of `lower` goes:

* `exists_cuts`: cut-offs that exhaust the open table.
* **`lower_full`**: `liminf ∫ (λ² · kinetic + μ² · bonds + λμ · momentum) dt ≥ ½ ∫∮ |λ u_t + μ u_θ|²`.
* `abs_mom_le`: the momentum is at most `e^t` times the energy.
* **`mom_limit`**: where the energy of the states tends to that of the universe, their momentum, over every stretch of time, tends to that of the universe.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ obsO CutF pair exists_cutF dt dθ waveE)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff

/-- **Cut-offs that exhaust the open table.** -/
theorem exists_cuts : ∃ (η χ : ℕ → ℂ → ℝ) (U U' : ℕ → Set ℂ), (∀ m, CutF (η m) (U' m) ∧ CutF (χ m) (U m) ∧ ∀ z, η m z ≠ 0 → z ∈ U m) ∧ ∀ z ∈ EinsteinLimit.tileC, ∀ᶠ m in atTop, η m z = 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Set ℂ, K = fun m : ℕ => Metric.closedBall 0 (m : ℝ) ∩ {z | 1 / ((m : ℝ) + 1) ≤ Metric.infDist z EinsteinLimit.tileCᶜ} := ⟨_, rfl⟩
  have ne : (EinsteinLimit.tileCᶜ : Set ℂ).Nonempty := ⟨0, fun h => lt_irrefl _ h.1⟩
  have cK : ∀ m, IsCompact (K m) := fun m => by rw [hK]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have iK : ∀ m, K m ⊆ EinsteinLimit.tileC := fun m z hz => by
    rw [hK] at hz
    by_contra h
    have h1 : 1 / ((m : ℝ) + 1) ≤ Metric.infDist z EinsteinLimit.tileCᶜ := hz.2
    rw [Metric.infDist_zero_of_mem h] at h1
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have h1 := fun m => exists_cutF (cK m) (iK m)
  choose η U' hη hU' using h1
  have h2 := fun m => exists_cutF (hη m).compact.isCompact (hη m).inside
  choose χ U hχ hU using h2
  refine ⟨η, χ, U, U', fun m => ⟨hη m, hχ m, fun z hz => hU m (subset_tsupport _ hz)⟩, fun z hz => ?_⟩
  have pos : 0 < Metric.infDist z EinsteinLimit.tileCᶜ := (EinsteinLimit.isOpen_tileC.isClosed_compl.notMem_iff_infDist_pos ne).1 fun h => h hz
  have e1 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < Metric.infDist z EinsteinLimit.tileCᶜ := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds pos)
  have e2 : ∀ᶠ m : ℕ in atTop, ‖z‖ ≤ m := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [e1, e2] with m a b
  exact (hη m).one z (hU' m (by rw [hK]; exact ⟨by rwa [Metric.mem_closedBall, dist_zero_right], a.le⟩))

/-- The three integrals of a universe over the circle: velocity, slope, momentum. -/
def velI (L : ℝ) (u : ℝ × ℝ → ℍ) (t : ℝ) : ℝ := ∫ θ in (0 : ℝ)..L, pair (u (t, θ)) (dt (fun r => (u r : ℂ)) (t, θ)) (dt (fun r => (u r : ℂ)) (t, θ))

def slpI (L : ℝ) (u : ℝ × ℝ → ℍ) (t : ℝ) : ℝ := ∫ θ in (0 : ℝ)..L, pair (u (t, θ)) (dθ (fun r => (u r : ℂ)) (t, θ)) (dθ (fun r => (u r : ℂ)) (t, θ))

def flxI (L : ℝ) (u : ℝ × ℝ → ℍ) (t : ℝ) : ℝ := ∫ θ in (0 : ℝ)..L, pair (u (t, θ)) (dθ (fun r => (u r : ℂ)) (t, θ)) (dt (fun r => (u r : ℂ)) (t, θ))

section cl

variable {τ₀ τ₁ L : ℝ} {u : ℝ × ℝ → ℍ} (su : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r)
include su

theorem cont_d {V : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V) : ContinuousOn (fun r => fderiv ℝ (fun r => (u r : ℂ)) r (V r)) (Ioo τ₀ τ₁ ×ˢ univ) := fun r hr =>
  (((su r hr.1).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply hV.continuousAt).continuousWithinAt

theorem cont_pair {V V' : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V) (hV' : Continuous V') : ContinuousOn (fun r => pair (u r) (fderiv ℝ (fun r => (u r : ℂ)) r (V r)) (fderiv ℝ (fun r => (u r : ℂ)) r (V' r))) (Ioo τ₀ τ₁ ×ˢ univ) := by
  have cu : ContinuousOn (fun r => (u r : ℂ)) (Ioo τ₀ τ₁ ×ˢ univ) := fun r hr => (su r hr.1).continuousAt.continuousWithinAt
  simp only [pair_eq]
  have re : ∀ {f : ℝ × ℝ → ℂ}, ContinuousOn f (Ioo τ₀ τ₁ ×ˢ univ) → ContinuousOn (fun r => (f r).re) (Ioo τ₀ τ₁ ×ˢ univ) := fun h => Complex.continuous_re.comp_continuousOn h
  have im : ∀ {f : ℝ × ℝ → ℂ}, ContinuousOn f (Ioo τ₀ τ₁ ×ˢ univ) → ContinuousOn (fun r => (f r).im) (Ioo τ₀ τ₁ ×ˢ univ) := fun h => Complex.continuous_im.comp_continuousOn h
  exact (((re (cont_d su hV)).mul (re (cont_d su hV'))).add ((im (cont_d su hV)).mul (im (cont_d su hV')))).div ((im cu).pow 2) fun r _ => pow_ne_zero 2 (u r).im_pos.ne'

theorem line_int {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : IntervalIntegrable (fun θ => F (t, θ)) volume 0 L :=
  (hF.comp_continuous (f := fun θ : ℝ => (t, θ)) (by fun_prop) fun _ => ⟨ht, mem_univ _⟩).intervalIntegrable _ _

/-- The integral over the circle is continuous in the time. -/
theorem circ_cont {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ)) : ContinuousOn (fun t => ∫ θ in (0 : ℝ)..L, F (t, θ)) (Ioo τ₀ τ₁) := fun t ht => by
  obtain ⟨s', h0, h1⟩ := exists_between ht.1
  obtain ⟨t', h2, h3⟩ := exists_between ht.2
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, cl = fun x => max s' (min t' x) := ⟨_, rfl⟩
  have ccl : Continuous cl := by rw [hcl]; fun_prop
  have mcl : ∀ x, cl x ∈ Ioo τ₀ τ₁ := fun x => by rw [hcl]; exact ⟨h0.trans_le (le_max_left _ _), (max_le (by linarith) (min_le_left _ _)).trans_lt h3⟩
  have c1 : Continuous fun t => ∫ θ in (0 : ℝ)..L, F (cl t, θ) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t θ => F (cl t, θ))
    (hF.comp_continuous (f := fun p : ℝ × ℝ => (cl p.1, p.2)) (by fun_prop) fun p => ⟨mcl _, mem_univ _⟩) 0 L
  refine (c1.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds h1 h2] with x hx
  have : cl x = x := by rw [hcl]; simp only [min_eq_right hx.2.le, max_eq_right hx.1.le]
  rw [this]

theorem cont_velI : ContinuousOn (velI L u) (Ioo τ₀ τ₁) := circ_cont su (cont_pair su continuous_const continuous_const)
theorem cont_slpI : ContinuousOn (slpI L u) (Ioo τ₀ τ₁) := circ_cont su (cont_pair su continuous_const continuous_const)
theorem cont_flxI : ContinuousOn (flxI L u) (Ioo τ₀ τ₁) := circ_cont su (cont_pair su continuous_const continuous_const)

theorem waveE_parts {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : waveE L (fun r => (u r : ℂ)) t = 1 / 2 * (velI L u t + Real.exp (-2 * t) * slpI L u t) := by
  have i1 := line_int (L := L) su (cont_pair su (continuous_const (y := ((1 : ℝ), (0 : ℝ)))) (continuous_const (y := ((1 : ℝ), (0 : ℝ))))) ht
  have i2 := line_int (L := L) su (cont_pair su (continuous_const (y := ((0 : ℝ), (1 : ℝ)))) (continuous_const (y := ((0 : ℝ), (1 : ℝ))))) ht
  rw [waveE, velI, slpI]
  simp only [dt, dθ]
  rw [intervalIntegral.integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul]

theorem cont_waveE : ContinuousOn (waveE L fun r => (u r : ℂ)) (Ioo τ₀ τ₁) := by
  have : ContinuousOn (fun t => 1 / 2 * (velI L u t + Real.exp (-2 * t) * slpI L u t)) (Ioo τ₀ τ₁) :=
    continuousOn_const.mul ((cont_velI su).add ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).continuousOn.mul (cont_slpI su)))
  exact this.congr fun t ht => waveE_parts su ht

/-- The length of a combination of velocity and slope, over the circle. -/
theorem comb_int (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : ∫ θ in (0 : ℝ)..L, pair (u (t, θ)) (fderiv ℝ (fun r => (u r : ℂ)) (t, θ) (a, b)) (fderiv ℝ (fun r => (u r : ℂ)) (t, θ) (a, b)) = a ^ 2 * velI L u t + b ^ 2 * slpI L u t + 2 * a * b * flxI L u t := by
  have i1 := line_int (L := L) su (cont_pair su (continuous_const (y := ((1 : ℝ), (0 : ℝ)))) (continuous_const (y := ((1 : ℝ), (0 : ℝ))))) ht
  have i2 := line_int (L := L) su (cont_pair su (continuous_const (y := ((0 : ℝ), (1 : ℝ)))) (continuous_const (y := ((0 : ℝ), (1 : ℝ))))) ht
  have i3 := line_int (L := L) su (cont_pair su (continuous_const (y := ((0 : ℝ), (1 : ℝ)))) (continuous_const (y := ((1 : ℝ), (0 : ℝ))))) ht
  rw [velI, slpI, flxI, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  simp only [dt, dθ]
  rw [← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), ← intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℝ (fun r => (u r : ℂ)) (t, θ) := ⟨_, rfl⟩
  simp only [← hT]
  have e : T (a, b) = a • T (1, 0) + b • T (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [e]
  simp only [pair_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

end cl

variable {L τ₀ τ₁ : ℝ} {hL : 0 < L} {u : ℝ × ℝ → ℍ} {n : ℝ → ℕ} {q : ∀ ħ, ℝ → QU (n ħ) 1} {E : ℝ}

/-- **The lower bound without a cut-off**, for a universe that meets the walls in a null set of space and time. -/
theorem lower_full (H : Fl L τ₀ τ₁ hL u n q E) (hnull : ∀ᵐ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ∃ g : W, g • u r ∈ tile) {lam lam' μ : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam) (hlam' : ∀ r, HasDerivAt lam (lam' r) r) (clam' : Continuous lam') (hμ : ContDiff ℝ 1 μ)
    {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      (∫ r in s..t, 1 / 2 * (lam r ^ 2 * velI L u r + μ r ^ 2 * slpI L u r + 2 * lam r * μ r * flxI L u r)) - ε ≤ ∫ r in s..t, (lam r ^ 2 * kinU L ħ (q ħ r) + μ r ^ 2 * bndU L (q ħ r) + lam r * μ r * momL L ħ (q ħ r)) := by
  obtain ⟨η, χ, U, U', hcut, hone⟩ := exists_cuts
  have hI : ∀ r ∈ Icc s t, r ∈ Ioo τ₀ τ₁ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ × ℝ → ℝ, e = fun r => pair (u r) (fderiv ℝ (fun r => (u r : ℂ)) r (lam r.1, μ r.1)) (fderiv ℝ (fun r => (u r : ℂ)) r (lam r.1, μ r.1)) := ⟨_, rfl⟩
  have ce : ContinuousOn e (Ioo τ₀ τ₁ ×ˢ univ) := by
    have cV : Continuous fun r : ℝ × ℝ => (lam r.1, μ r.1) := (hlam.continuous.comp continuous_fst).prodMk (hμ.continuous.comp continuous_fst)
    rw [he]; exact cont_pair H.smooth cV cV
  have cu : ContinuousOn u (Ioo τ₀ τ₁ ×ˢ univ) := fun r hr => (cont_u H.smooth hr.1).continuousWithinAt
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℝ), S = Ioc s t ×ˢ Ioc 0 L := ⟨_, rfl⟩
  have mS : MeasurableSet S := by rw [hS]; exact measurableSet_Ioc.prod measurableSet_Ioc
  have sS : S ⊆ Icc s t ×ˢ Icc 0 L := by rw [hS]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have sS' : Icc s t ×ˢ Icc 0 L ⊆ Ioo τ₀ τ₁ ×ˢ univ := prod_mono hI (subset_univ _)
  have cpt : IsCompact (Icc s t ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Ce, hCe⟩ := cpt.exists_bound_of_continuousOn (ce.mono sS')
  have fin : volume S < ⊤ := (measure_mono sS).trans_lt cpt.measure_lt_top
  have iter : ∀ F : ℝ × ℝ → ℝ, ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ) → ∫ r in s..t, ∫ θ in (0 : ℝ)..L, F (r, θ) = ∫ p in S, F p := fun F hF => by
    have i1 : IntegrableOn F S (volume.prod volume) := ((hF.mono sS').integrableOn_compact cpt).mono_set sS
    rw [hS] at i1 ⊢
    rw [intervalIntegral.integral_of_le hst]
    simp only [intervalIntegral.integral_of_le hL.le]
    exact (setIntegral_prod F i1).symm
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × ℝ → ℝ, F = fun m r => (tq (η m) (u r) - 1 / 2 * tq (η m) (u r) ^ 2) * e r := ⟨_, rfl⟩
  have cF : ∀ m, ContinuousOn (F m) (Ioo τ₀ τ₁ ×ˢ univ) := fun m => by
    have c1 := (continuous_tq (siteF_cutF (hcut m).1)).comp_continuousOn cu
    rw [hF]; exact (c1.sub (continuousOn_const.mul (c1.pow 2))).mul ce
  have t01 : ∀ m (z : ℍ), 0 ≤ tq (η m) z ∧ tq (η m) z ≤ 1 := fun m z => by
    by_cases h : ∃ g : W, g • z ∈ tile
    · obtain ⟨g, hg⟩ := h
      rw [tq_of hg]; exact ⟨(hcut m).1.nonneg _, (hcut m).1.le_one _⟩
    · rw [tq_not h]; exact ⟨le_rfl, zero_le_one⟩
  have lim : Tendsto (fun m => ∫ p in S, F m p) atTop (𝓝 (∫ p in S, 1 / 2 * e p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Ce) (fun m => ((cF m).mono (sS.trans sS')).aestronglyMeasurable mS) (by rw [integrable_const_iff]; right; exact ⟨by rwa [Measure.restrict_apply_univ]⟩)
      (fun m => (ae_restrict_iff' mS).2 (ae_of_all _ fun p hp => ?_)) ((ae_restrict_iff' mS).2 (hnull.mono fun p hp hpS => ?_))
    · obtain ⟨a, b⟩ := t01 m (u p)
      rw [hF]; simp only
      rw [norm_mul]
      have h1 : ‖tq (η m) (u p) - 1 / 2 * tq (η m) (u p) ^ 2‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hCe p (sS hp))
    · obtain ⟨g, hg⟩ := hp (sS' (sS hpS)).1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hone _ (EinsteinLimit.coe_mem_tileC.2 hg)] with m hm
      rw [hF]; simp only
      rw [tq_of hg, hm]; norm_num
  obtain ⟨m, hm⟩ := (lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
  rw [← iter (F m) (cF m), ← iter (fun p => 1 / 2 * e p) (continuousOn_const.mul ce)] at hm
  have e1 : ∫ r in s..t, ∫ θ in (0 : ℝ)..L, 1 / 2 * e (r, θ) = ∫ r in s..t, 1 / 2 * (lam r ^ 2 * velI L u r + μ r ^ 2 * slpI L u r + 2 * lam r * μ r * flxI L u r) := intervalIntegral.integral_congr fun r hr => by
    rw [uIcc_of_le hst] at hr
    rw [intervalIntegral.integral_const_mul, he]
    congr 1
    exact comb_int H.smooth (lam r) (μ r) (hI r hr)
  rw [e1] at hm
  have key := lower H hlam hlam' clam' hμ (hcut m).1 (hcut m).2.1 (hcut m).2.2 hs hst ht (half_pos hε)
  filter_upwards [key] with ħ h
  have e2 : ∫ r in s..t, ∫ θ in (0 : ℝ)..L, F m (r, θ) = ∫ r in s..t, ∫ θ in (0 : ℝ)..L, (tq (η m) (u (r, θ)) - 1 / 2 * tq (η m) (u (r, θ)) ^ 2) * pair (u (r, θ)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (lam r, μ r)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (lam r, μ r)) := by rw [hF, he]
  rw [← e2] at h
  linarith

/-- The momentum is at most `e^t` times the energy. -/
theorem abs_mom_le (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) {n : ℕ} (t : ℝ) (v : QU n 1) : |momL L ħ v| ≤ Real.exp t * (kap L ħ n * en (epl ħ t) v) := by
  have h : ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ Real.exp t * (kap L ħ n * en (epl ħ t) v) + σ * momL L ħ v := fun σ hσ => by
    have h1 := square (ħ := ħ) hL (Real.exp (t / 2)) (σ * Real.exp (-(t / 2))) v fun _ _ => 0
    have e1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(t / 2)) ^ 2 = Real.exp t * Real.exp (-2 * t) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e3 : Real.exp (t / 2) * (σ * Real.exp (-(t / 2))) = σ := by rw [mul_left_comm, ← Real.exp_add]; simp
    simp only [inner_zero_left, inner_zero_right, Complex.zero_im, Complex.zero_re, Finset.sum_const_zero, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero] at h1
    rw [e3, mul_pow, hσ, one_mul, e1, e2] at h1
    rw [en_split hħ]
    refine h1.trans (le_of_eq ?_)
    rw [kinU, bndU, momL]; ring
  have a := h 1 (by norm_num)
  have b := h (-1) (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- The energy and the momentum together as the square's left side. -/
theorem square_left {ħ : ℝ} (hħ : 0 < ħ) {n : ℕ} (σ r : ℝ) (hσ : σ ^ 2 = 1) (v : QU n 1) :
    Real.exp (r / 2) ^ 2 * kinU L ħ v + (σ * Real.exp (-(r / 2))) ^ 2 * bndU L v + Real.exp (r / 2) * (σ * Real.exp (-(r / 2))) * momL L ħ v = Real.exp r * (kap L ħ n * en (epl ħ r) v) + σ * momL L ħ v := by
  have e1 : Real.exp (r / 2) ^ 2 = Real.exp r := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(r / 2)) ^ 2 = Real.exp r * Real.exp (-2 * r) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e3 : Real.exp (r / 2) * (σ * Real.exp (-(r / 2))) = σ := by rw [mul_left_comm, ← Real.exp_add]; simp
  rw [e3, mul_pow, hσ, one_mul, e1, e2, en_split hħ]; ring

/-- **The lower bound for energy and momentum**, `σ = ±1`. -/
theorem lower_mom (H : Fl L τ₀ τ₁ hL u n q E) (hnull : ∀ᵐ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ∃ g : W, g • u r ∈ tile) {σ : ℝ} (hσ : σ ^ 2 = 1) {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
    (∫ r in s..t, (Real.exp r * waveE L (fun r => (u r : ℂ)) r + σ * flxI L u r)) - ε ≤ ∫ r in s..t, (Real.exp r * (kap L ħ (n ħ) * en (epl ħ r) (q ħ r)) + σ * momL L ħ (q ħ r)) := by
  have hI : ∀ r ∈ Icc s t, r ∈ Ioo τ₀ τ₁ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  have key := lower_full H hnull (lam := fun r => Real.exp (r / 2)) (lam' := fun r => Real.exp (r / 2) * (1 / 2)) (μ := fun r => σ * Real.exp (-(r / 2))) (by fun_prop) (fun r => ((hasDerivAt_id r).div_const 2).exp) (by fun_prop) (by fun_prop) hs hst ht hε
  filter_upwards [key, self_mem_nhdsWithin] with ħ h hħ
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hst] at hr
    have e1 : Real.exp (r / 2) ^ 2 = Real.exp r := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(r / 2)) ^ 2 = Real.exp r * Real.exp (-2 * r) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e3 : 2 * Real.exp (r / 2) * (σ * Real.exp (-(r / 2))) = 2 * σ := by rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]; simp
    rw [waveE_parts H.smooth (hI r hr), e3, mul_pow, hσ, one_mul, e1, e2]; ring
  · exact intervalIntegral.integral_congr fun r _ => square_left hħ σ r hσ _

theorem Fl.intEP (H : Fl L τ₀ τ₁ hL u n q E) {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), (∀ w : ℝ → ℝ, Continuous w → IntervalIntegrable (fun r => w r * (kap L ħ (n ħ) * en (epl ħ r) (q ħ r))) volume s t) ∧
    IntervalIntegrable (fun r => momL L ħ (q ħ r)) volume s t := by
  filter_upwards [H.intT hs hst ht, self_mem_nhdsWithin] with ħ h hħ
  refine ⟨fun w cw => (h w (fun r => w r * Real.exp (-2 * r)) (fun _ => 0) cw (by fun_prop) continuous_const).congr (fun r _ => ?_), (h (fun _ => 0) (fun _ => 0) (fun _ => 1) continuous_const continuous_const continuous_const).congr (fun r _ => ?_)⟩
  · rw [en_split hħ]; ring
  · ring

/-- **States without ripples carry the momentum of the universe**, over every stretch of time, whatever walls it crosses. -/
theorem mom_limit (H : Fl L τ₀ τ₁ hL u n q E) (hnull : ∀ᵐ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ∃ g : W, g • u r ∈ tile)
    (hE : ∀ t ∈ Ioo τ₀ τ₁, Tendsto (fun ħ => kap L ħ (n ħ) * en (epl ħ t) (q ħ t)) (𝓝[>] 0) (𝓝 (waveE L (fun r => (u r : ℂ)) t))) {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) :
    Tendsto (fun ħ => ∫ r in s..t, momL L ħ (q ħ r)) (𝓝[>] 0) (𝓝 (∫ r in s..t, flxI L u r)) := by
  have hI : ∀ r ∈ Icc s t, r ∈ Ioo τ₀ τ₁ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  have iW : IntervalIntegrable (fun r => Real.exp r * waveE L (fun r => (u r : ℂ)) r) volume s t := ((Real.continuous_exp.continuousOn.mul (cont_waveE H.smooth)).mono fun r hr => hI r (by rwa [uIcc_of_le hst] at hr)).intervalIntegrable
  have iF : IntervalIntegrable (flxI L u) volume s t := ((cont_flxI H.smooth).mono fun r hr => hI r (by rwa [uIcc_of_le hst] at hr)).intervalIntegrable
  have limE : Tendsto (fun ħ => ∫ r in s..t, Real.exp r * (kap L ħ (n ħ) * en (epl ħ r) (q ħ r))) (𝓝[>] 0) (𝓝 (∫ r in s..t, Real.exp r * waveE L (fun r => (u r : ℂ)) r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp t * |E|) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · filter_upwards [H.intEP hs hst ht] with ħ h
      exact (intervalIntegrable_iff.1 (h.1 _ Real.continuous_exp)).aestronglyMeasurable
    · filter_upwards [H.energy, H.sol] with ħ h ⟨hħ, _⟩
      refine ae_of_all _ fun r hr => ?_
      rw [uIoc_of_le hst] at hr
      have h0 : 0 ≤ kap L ħ (n ħ) * en (epl ħ r) (q ħ r) := mul_nonneg (kap_pos hL hħ _).le (en_nonneg (epl_pos hħ r).le _)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
      exact mul_le_mul (Real.exp_le_exp.2 hr.2) ((h r (hI r (Ioc_subset_Icc_self hr))).trans (le_abs_self E)) h0 (Real.exp_pos _).le
    · rw [uIoc_of_le hst] at hr
      exact (hE r (hI r (Ioc_subset_Icc_self hr))).const_mul _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hp := lower_mom H hnull (σ := 1) (by norm_num) hs hst ht (show 0 < ε / 4 by positivity)
  have hm := lower_mom H hnull (σ := -1) (by norm_num) hs hst ht (show 0 < ε / 4 by positivity)
  filter_upwards [hp, hm, Metric.tendsto_nhds.1 limE (ε / 4) (by positivity), H.intEP hs hst ht] with ħ a b c ⟨i1, i2⟩
  have i1 := i1 _ Real.continuous_exp
  rw [intervalIntegral.integral_add iW (iF.const_mul _), intervalIntegral.integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at a b
  rw [Real.dist_eq, abs_lt] at c ⊢
  constructor <;> linarith [c.1, c.2]

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.lower_full
#print axioms RH.GravityLaw.UnfoldedOnly.mom_limit
