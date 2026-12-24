import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Spectral

/-!
# The Planck law from the two derived relations

A packet of frequency `om` and width `δ`: `φ(δu) e^{−i om u}`. As `δ → 0` its normalised weights of positive and negative
Kruskal frequencies have limits `A` and `B` with `A − B = 1` (the Klein–Gordon form is conserved) and `A = e^{2π om/κ} B` (the Gamma
integral); so `B = 1/(e^{2π om/κ} − 1)` by `RH.HawkingRungs.planck_of_bogoliubov` (`hawking_limit`).

`planck_average`: with no limit, for every packet, the weight of its negative Kruskal frequencies is the integral of its
Klein–Gordon density against Planck's factor.

On the proof path: Hawking's number, with neither of the two relations taken as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The wave packet of frequency `om`, profile `φ` and width `δ`: `φ(δu) e^{−i om u}`. -/
def packet (φ : ℝ → ℂ) (om δ u : ℝ) : ℂ := φ (δ * u) * outMode om u

theorem packet_smooth {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (om : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (packet φ om δ) ∧ HasCompactSupport (packet φ om δ) := by
  constructor
  · have h1 : ContDiff ℝ ∞ (fun u : ℝ => φ (δ * u)) := hφ.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ (outMode om) := by
      unfold outMode
      exact (contDiff_const.mul ofRealCLM.contDiff).neg.cexp
    exact h1.mul h2
  · have h1 : HasCompactSupport (fun u : ℝ => φ (δ * u)) := by
      simpa [smul_eq_mul] using hc.comp_smul hδ.ne'
    exact h1.mul_right

/-- The amplitudes of the packet: `δ⁻¹ ft φ ((w − om)/δ)`, concentrated at `om`. -/
theorem ft_packet (φ : ℝ → ℂ) (om : ℝ) {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    ft (packet φ om δ) w = ((δ⁻¹ : ℝ) : ℂ) * ft φ ((w - om) / δ) := by
  have h := Measure.integral_comp_mul_left (fun v : ℝ => φ v * cexp (I * ((w - om) / δ : ℝ) * v)) δ
  rw [abs_of_pos (inv_pos.2 hδ), real_smul] at h
  rw [ft, ft, ← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [packet, outMode, mul_assoc, ← Complex.exp_add]
  congr 2
  have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  push_cast; field_simp; ring

/-- **A narrow packet reads off a density at its frequency.** -/
theorem packet_limit {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (om : ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    {A : ℝ} (hA : ∀ w, |h w| ≤ A * (1 + |w|)) :
    Tendsto (fun δ => δ * ∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * h w) (𝓝[>] 0) (𝓝 (∫ s, ‖ft φ s‖ ^ 2 * h om)) := by
  have hA0 : 0 ≤ A := by have := (abs_nonneg _).trans (hA 0); simpa using this
  have hcont := (ft_decay hφ hc).1
  have e : ∀ δ : ℝ, 0 < δ → δ * ∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * h w = ∫ s, ‖ft φ s‖ ^ 2 * h (om + δ * s) := by
    intro δ hδ
    have h1 := Measure.integral_comp_mul_left (fun v : ℝ => ‖ft φ (v / δ)‖ ^ 2 * h (om + v)) δ
    have h2 := integral_add_left_eq_self (μ := volume) (fun w : ℝ => ‖ft φ ((w - om) / δ)‖ ^ 2 * h w) om
    simp only [add_sub_cancel_left] at h2
    rw [abs_of_pos (inv_pos.2 hδ), smul_eq_mul, h2] at h1
    simp only [mul_div_cancel_left₀ _ hδ.ne'] at h1
    rw [h1, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ft_packet φ om hδ, norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 hδ).le]
    field_simp
  have hb : Integrable (fun s => ‖ft φ s‖ ^ 2 * (A * (1 + |om|) * (1 + |s|))) :=
    integrable_weight hφ hc (by fun_prop) (A := A * (1 + |om|)) fun s => by
      rw [abs_of_nonneg (by positivity)]
  have main : Tendsto (fun δ : ℝ => ∫ s, ‖ft φ s‖ ^ 2 * h (om + δ * s)) (𝓝[>] 0) (𝓝 (∫ s, ‖ft φ s‖ ^ 2 * h om)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
    · exact Eventually.of_forall fun δ => Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
      refine Eventually.of_forall fun s => ?_
      rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hA _).trans ?_) (by positivity)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      have h1 : |om + δ * s| ≤ |om| + |s| := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hδ.1]; nlinarith [abs_nonneg s, hδ.2])
      nlinarith [abs_nonneg s, abs_nonneg om, mul_nonneg (abs_nonneg om) (abs_nonneg s)]
    · refine Eventually.of_forall fun s => ?_
      have : Continuous (fun δ : ℝ => ‖ft φ s‖ ^ 2 * h (om + δ * s)) := by fun_prop
      have := this.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  refine main.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (e δ hδ).symm

theorem ft_mass_pos {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    0 < ∫ s, ‖ft φ s‖ ^ 2 := by
  have hP := SchwartzMap.integral_norm_sq_fourier (hc.toSchwartzMap hφ)
  have hpos : 0 < ∫ x, ‖φ x‖ ^ 2 := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by by_contra hn; push Not at hn; exact h0 (funext hn)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hφ.continuous.norm.pow 2) ?_
      (fun x => by positivity) (x := x) (by positivity)
    exact hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have e : ∫ w, ‖(FourierTransform.fourier (hc.toSchwartzMap hφ) : SchwartzMap ℝ ℂ) w‖ ^ 2 =
      1 / (2 * Real.pi) * ∫ s, ‖ft φ s‖ ^ 2 := by
    have := Measure.integral_comp_mul_left (fun s : ℝ => ‖ft φ s‖ ^ 2) (-(2 * Real.pi))
    have hp : |(-(2 * Real.pi))⁻¹| = 1 / (2 * Real.pi) := by
      rw [inv_neg, abs_neg, abs_of_pos (by positivity), one_div]
    rw [hp, smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have a1 : (FourierTransform.fourier (hc.toSchwartzMap hφ) : SchwartzMap ℝ ℂ) w = FourierTransform.fourier φ w := by
      rw [SchwartzMap.fourier_coe]; rfl
    simp only [a1, fourier_eq_ft, neg_mul]
  have : 0 < 1 / (2 * Real.pi) * ∫ s, ‖ft φ s‖ ^ 2 := by rw [← e, hP]; exact hpos
  exact pos_of_mul_pos_right this (by positivity)

theorem density_continuous (κ σ : ℝ) : Continuous (density κ σ) := by
  unfold density
  exact continuous_const.mul ((gammaSq_continuous.comp (by fun_prop)).mul (by fun_prop))

theorem density_nonneg {κ : ℝ} (hκ : 0 < κ) (σ w : ℝ) : 0 ≤ density κ σ w := by
  unfold density; have := gammaSq_nonneg (w / κ); positivity

theorem density_bound {κ : ℝ} (hκ : 0 < κ) {σ : ℝ} (hσ : |σ| = 1) (w : ℝ) :
    |density κ σ w| ≤ κ / (2 * Real.pi ^ 2) * (1 + 2 * Real.pi / κ) * (1 + |w|) := by
  rw [abs_of_nonneg (density_nonneg hκ σ w), density, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : σ * (Real.pi * (w / κ)) ≤ Real.pi * |w / κ| := by
    have := le_abs_self (σ * (Real.pi * (w / κ)))
    rwa [abs_mul, hσ, one_mul, abs_mul, abs_of_pos Real.pi_pos] at this
  have h2 : gammaSq (w / κ) * Real.exp (σ * (Real.pi * (w / κ))) ≤ 1 + 2 * (Real.pi * |w / κ|) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (gammaSq_nonneg _)).trans (gammaSq_bound _)
  refine h2.trans ?_
  rw [abs_div, abs_of_pos hκ]
  have e : (1 + 2 * Real.pi / κ) * (1 + |w|) = 1 + 2 * (Real.pi * (|w| / κ)) + (|w| + 2 * Real.pi / κ) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ |w| + 2 * Real.pi / κ := by positivity
  linarith

/-- The mean number of particles in the packet `f`, normalised by its Klein–Gordon form: the weight `|β|²` of its negative
Kruskal frequencies over that form. `mean_number` and `occupation_eq` (in `Fock`) say that this is `⟨b†b⟩` in the Kruskal vacuum. -/
def meanNumber (κ : ℝ) (f : ℝ → ℂ) : ℝ := negPart (toU κ f) / (kgForm f f).re

/-- **Hawking's radiation, derived.** For `κ > 0`, a frequency `om > 0` and any profile `φ`, as the packet `φ(δu) e^{−i om u}`
sharpens (`δ → 0`), its normalised weights of positive and negative Kruskal frequencies converge to `A = |α|²` and `B = |β|²`,
where `A − B = 1` because the Klein–Gordon form is conserved, `A = e^{2π om/κ} B` because of the Gamma integral, and so
`B = 1/(e^{2π om/κ} − 1)` by `RH.HawkingRungs.planck_of_bogoliubov`. -/
theorem hawking_limit {κ : ℝ} (hκ : 0 < κ) {om : ℝ} (hom : 0 < om) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    ∃ A B : ℝ,
      Tendsto (fun δ => posPart (toU κ (packet φ om δ)) / (kgForm (packet φ om δ) (packet φ om δ)).re) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun δ => meanNumber κ (packet φ om δ)) (𝓝[>] 0) (𝓝 B) ∧
      A - B = 1 ∧ A = Real.exp (2 * Real.pi * (om / κ)) * B ∧ B = 1 / (Real.exp (2 * Real.pi * (om / κ)) - 1) := by
  have hm := ft_mass_pos hφ hc h0
  set m := ∫ s, ‖ft φ s‖ ^ 2 with hmdef
  have LP := packet_limit hφ hc om (density_continuous κ 1) (density_bound hκ (by simp))
  have LN := packet_limit hφ hc om (density_continuous κ (-1)) (density_bound hκ (by simp))
  have LK := packet_limit hφ hc om continuous_id fun w => abs_le_linear w
  simp only [integral_mul_const, id] at LP LN LK
  rw [← hmdef] at LP LN LK
  have hkg : ∀ δ : ℝ, 0 < δ → (kgForm (packet φ om δ) (packet φ om δ)).re =
      1 / Real.pi * ∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * w := fun δ hδ => by
    obtain ⟨h1, h2⟩ := packet_smooth hφ hc om hδ
    rw [kg_spectral h1 h2, ofReal_re]
  have LK' := LK.const_mul (1 / Real.pi)
  have hne : 1 / Real.pi * (m * om) ≠ 0 := by positivity
  have hA := LP.div LK' hne
  have hB := LN.div LK' hne
  have eA : (fun δ => δ * (∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * density κ 1 w) /
      (1 / Real.pi * (δ * ∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * w))) =ᶠ[𝓝[>] 0]
      fun δ => posPart (toU κ (packet φ om δ)) / (kgForm (packet φ om δ) (packet φ om δ)).re := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨h1, h2⟩ := packet_smooth hφ hc om hδ'
    rw [hkg δ hδ', posPart_toU hκ h1 h2, mul_left_comm (1 / Real.pi), mul_div_mul_left _ _ hδ'.ne']
  have eB : (fun δ => δ * (∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * density κ (-1) w) /
      (1 / Real.pi * (δ * ∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * w))) =ᶠ[𝓝[>] 0]
      fun δ => meanNumber κ (packet φ om δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨h1, h2⟩ := packet_smooth hφ hc om hδ'
    rw [meanNumber, hkg δ hδ', negPart_toU hκ h1 h2, mul_left_comm (1 / Real.pi), mul_div_mul_left _ _ hδ'.ne']
  have TA := hA.congr' eA
  have TB := hB.congr' eB
  -- the normalisation, from the conservation of the form
  have h1 : m * density κ 1 om / (1 / Real.pi * (m * om)) - m * density κ (-1) om / (1 / Real.pi * (m * om)) = 1 := by
    refine tendsto_nhds_unique (TA.sub TB) (tendsto_const_nhds.congr' ?_)
    have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < 1 / Real.pi * (δ * ∫ w, ‖ft (packet φ om δ) w‖ ^ 2 * w) :=
      LK'.eventually (lt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hpos] with δ hδ hp
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨s1, s2⟩ := packet_smooth hφ hc om hδ'
    have hk : 0 < (kgForm (packet φ om δ) (packet φ om δ)).re := by
      rw [hkg δ hδ']; rw [mul_left_comm] at hp; exact pos_of_mul_pos_right hp hδ'.le
    rw [meanNumber, ← sub_div, bogoliubov_normalisation hκ s1 s2, kg_split s1 s2, ofReal_re, div_self]
    rw [kg_split s1 s2, ofReal_re] at hk; exact hk.ne'
  have h2 : m * density κ 1 om / (1 / Real.pi * (m * om)) =
      Real.exp (2 * Real.pi * (om / κ)) * (m * density κ (-1) om / (1 / Real.pi * (m * om))) := by
    rw [density_ratio]; ring
  exact ⟨_, _, TA, TB, h1, h2, RH.HawkingRungs.planck_of_bogoliubov (div_pos hom hκ) h1 h2⟩

/-- **The Planck law for the mean number**: the mean number of particles in the packet of frequency `om` tends to
`1/(e^{om/T} − 1)` at the temperature `T = κ/2π`, whatever the profile. -/
theorem meanNumber_tendsto {κ : ℝ} (hκ : 0 < κ) {om : ℝ} (hom : 0 < om) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => meanNumber κ (packet φ om δ)) (𝓝[>] 0) (𝓝 (1 / (Real.exp (om / (κ / (2 * Real.pi))) - 1))) := by
  obtain ⟨A, B, -, hB, -, -, h⟩ := hawking_limit hκ hom hφ hc h0
  rw [h] at hB
  convert hB using 5
  field_simp

/-- The density of the negative Kruskal frequencies is the Klein–Gordon density `w/π` times Planck's factor. -/
theorem density_neg_planck {κ : ℝ} (hκ : 0 < κ) {w : ℝ} (hw : w ≠ 0) :
    density κ (-1) w = w / Real.pi * (1 / (Real.exp (2 * Real.pi * (w / κ)) - 1)) := by
  have pos : ∀ y : ℝ, y ≠ 0 → gammaSq y = Real.pi * y / Real.sinh (Real.pi * y) := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · rw [← gammaSq_neg, gammaSq_eq (by linarith : 0 < -y), mul_neg, Real.sinh_neg, neg_div_neg_eq]
    · exact gammaSq_eq h
  have hy : w / κ ≠ 0 := div_ne_zero hw hκ.ne'
  have hwy : w = κ * (w / κ) := by field_simp
  rw [density, pos _ hy]
  set y := w / κ with hydef
  rw [hwy]
  have hx : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_ne_zero hy
  have hs : Real.sinh (Real.pi * y) ≠ 0 := fun h => hx (Real.sinh_eq_zero.1 h)
  have hE := Real.exp_ne_zero (Real.pi * y)
  have e1 : Real.exp (2 * Real.pi * y) - 1 = 2 * Real.sinh (Real.pi * y) * Real.exp (Real.pi * y) := by
    rw [Real.sinh_eq, show 2 * Real.pi * y = Real.pi * y + Real.pi * y by ring, Real.exp_add]
    have : Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y) = 1 := by rw [← Real.exp_add]; simp
    linear_combination this
  rw [e1, neg_one_mul, Real.exp_neg]
  field_simp

/-- **The Planck law for every packet, with no limit**: the weight of the negative Kruskal frequencies of `f` is the integral of
its Klein–Gordon density `|ft f w|² w/π` against `1/(e^{2πw/κ} − 1)`. -/
theorem planck_average {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    negPart (toU κ f) = ∫ w, ‖ft f w‖ ^ 2 * (w / Real.pi) * (1 / (Real.exp (2 * Real.pi * (w / κ)) - 1)) := by
  rw [negPart_toU hκ hf hcf]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with w hw
  rw [density_neg_planck hκ hw]; ring

/-! ## The scale of the horizon coordinate -/

/-- The weights do not change when the null coordinate is multiplied by a positive constant. -/
theorem parts_scale (g : ℝ → ℂ) {c : ℝ} (hc : 0 < c) :
    posPart (fun U => g (c * U)) = posPart g ∧ negPart (fun U => g (c * U)) = negPart g := by
  have hft : ∀ k, ft (fun U => g (c * U)) k = ((c⁻¹ : ℝ) : ℂ) * ft g (k / c) := by
    intro k
    have h := Measure.integral_comp_mul_left (fun v : ℝ => g v * cexp (I * (k / c : ℝ) * v)) c
    rw [abs_of_pos (inv_pos.2 hc), real_smul] at h
    rw [ft, ft, ← h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only
    congr 2
    push_cast; field_simp
  have key : ∀ σ : ℝ, ∫ k in Ioi (0 : ℝ), k * ‖ft (fun U => g (c * U)) (σ * k)‖ ^ 2 =
      ∫ k in Ioi (0 : ℝ), k * ‖ft g (σ * k)‖ ^ 2 := by
    intro σ
    have h := integral_comp_mul_left_Ioi (fun k => k * ‖ft g (σ * k)‖ ^ 2) 0 (inv_pos.2 hc)
    rw [mul_zero, inv_inv, smul_eq_mul] at h
    have h' : ∫ k in Ioi (0 : ℝ), k * ‖ft g (σ * k)‖ ^ 2 =
        c⁻¹ * ∫ k in Ioi (0 : ℝ), c⁻¹ * k * ‖ft g (σ * (c⁻¹ * k))‖ ^ 2 := by
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [h', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ => ?_
    simp only [hft, norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 hc).le]
    rw [show σ * k / c = σ * (c⁻¹ * k) by field_simp]
    ring
  constructor
  · have := key 1; simp only [one_mul] at this; rw [posPart, this, posPart]
  · have := key (-1); simp only [neg_mul, one_mul] at this; rw [negPart, this, negPart]

end RH.GravityLaw.Bogoliubov
