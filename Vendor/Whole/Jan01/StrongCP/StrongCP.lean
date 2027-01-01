import Vendor.Whole.Nov17.YmGapNewer.ReflectionSplit
import Vendor.Whole.Nov17.YmGapNewer.TimeReflection

/-!
# Strong CP from time reflection: reflection sends `θ` to `−θ`, and only `θ ∈ πℤ` is kept

new-physics `fresh_start` 51:1002 ("`θ_QCD = 0` exactly, by the `O_h` inversion symmetry"); the second reading, item 7, and
item 12 of the derivation-chain work list. The claim as stated is not what reflection gives: it gives `θ ∈ {0, π}`.

**On the tree's Wilson lattice** (ym_gap's, vendored in `Nov17/YmGapNewer`): the time reflection `reflectConfig` reads each
link at its reflected link and inverts the time links (`reflectConfig_apply`, `reflectLink_involutive`), and keeps Wilson's
energy (`wilsonEnergy_reflectConfig`).

* **`measurePreserving_reflectConfig`**: it preserves the product of Haar measures over the links (a permutation of the links,
  `measurePreserving_piCongrLeft`, then inversion on the time links, `Measure.measurePreserving_inv`).
* **`wilson_odd_zero`**: every charge `Q` that the reflection reverses, `Q ∘ R = −Q` (a topological charge is one), has Wilson
  mean zero at every coupling.
* **`wilson_theta_reflects`**: the reflection carries the `θ`-weighted law `F ↦ ∫ F e^{iθQ} e^{−βE}` to the `(−θ)`-weighted law.
* **`wilson_partition_real`**: `Z(θ) = ∫ e^{iθQ} e^{−βE}` is real and even in `θ`.
* **`theta_fixed_iff`**: for an integer charge, `e^{iθQ} = e^{−iθQ}` iff `sin(θQ) = 0`; where `Q = 1` occurs, that is
  `θ ∈ πℤ` (`theta_cp_points`). So the reflection-symmetric `θ` are `0` and `π`, not `0` alone.

**What it teaches.** Time reflection is CP here: it reverses the charge and keeps the action, so it maps the `θ`-vacuum to the
`(−θ)`-vacuum, and the fixed points are the two where `θ ≡ −θ`. Choosing `θ = 0` over `θ = π` needs more than the symmetry.

**Not here.** A topological charge on the lattice (any reflection-odd `Q` is allowed); the continuum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongCP

open MeasureTheory Complex

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → Ω}

/-- Change of variables along a measure-preserving embedding. -/
theorem integral_comp_reflect (hR : MeasurePreserving R μ μ) (hRe : MeasurableEmbedding R) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Ω → E) : ∫ ω, G (R ω) ∂μ = ∫ ω, G ω ∂μ :=
  hR.integral_comp hRe G

/-- **An odd charge against an even weight averages to zero.** -/
theorem integral_odd (hR : MeasurePreserving R μ μ) (hRe : MeasurableEmbedding R) {Q w : Ω → ℝ}
    (hQ : ∀ ω, Q (R ω) = -Q ω) (hw : ∀ ω, w (R ω) = w ω) : ∫ ω, Q ω * w ω ∂μ = 0 := by
  have h := integral_comp_reflect hR hRe (fun ω => Q ω * w ω)
  simp only [hQ, hw, neg_mul, integral_neg] at h
  linarith

/-- **The reflection sends `θ` to `−θ`.** -/
theorem theta_reflects (hR : MeasurePreserving R μ μ) (hRe : MeasurableEmbedding R) {Q w : Ω → ℝ}
    (hQ : ∀ ω, Q (R ω) = -Q ω) (hw : ∀ ω, w (R ω) = w ω) (F : Ω → ℂ) (θ : ℝ) :
    ∫ ω, F (R ω) * exp (((θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ =
      ∫ ω, F ω * exp (((-θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ := by
  rw [← integral_comp_reflect hR hRe (fun ω => F ω * exp (((-θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [hQ, hw, mul_neg, neg_mul, neg_neg]

/-- **`Z(θ)` is even and real.** -/
theorem partition_real (hR : MeasurePreserving R μ μ) (hRe : MeasurableEmbedding R) {Q w : Ω → ℝ}
    (hQ : ∀ ω, Q (R ω) = -Q ω) (hw : ∀ ω, w (R ω) = w ω) (θ : ℝ) :
    ∫ ω, exp (((-θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ = ∫ ω, exp (((θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ ∧
      (∫ ω, exp (((θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ).im = 0 := by
  have heven := theta_reflects hR hRe hQ hw (fun _ => 1) θ
  simp only [one_mul] at heven
  refine ⟨heven.symm, ?_⟩
  have hconj : (starRingEnd ℂ) (∫ ω, exp (((θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ) =
      ∫ ω, exp (((-θ * Q ω : ℝ) : ℂ) * I) * (w ω : ℂ) ∂μ := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  have h := hconj.trans heven.symm
  exact Complex.conj_eq_iff_im.mp h

end Abstract

/-- **The fixed points of `θ ↦ −θ` for an integer charge**: `e^{iθn} = e^{−iθn}` iff `sin(θn) = 0`. -/
theorem theta_fixed_iff (θ : ℝ) (n : ℤ) :
    exp (((θ * n : ℝ) : ℂ) * I) = exp (((-θ * n : ℝ) : ℂ) * I) ↔ Real.sin (θ * n) = 0 := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, show -θ * (n : ℝ) = -(θ * n) by ring, Real.cos_neg, Real.sin_neg]
  constructor
  · intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, zero_mul, sub_zero] at this
    linarith
  · intro h
    rw [h]
    simp

/-- **Where the charge `1` occurs, the reflection-symmetric `θ` are `πℤ`**: `0` and `π` modulo `2π`. -/
theorem theta_cp_points (θ : ℝ) :
    exp (((θ * (1 : ℤ) : ℝ) : ℂ) * I) = exp (((-θ * (1 : ℤ) : ℝ) : ℂ) * I) ↔ ∃ k : ℤ, θ = k * Real.pi := by
  rw [theta_fixed_iff, Int.cast_one, mul_one, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩

section Wilson

open YangMills

variable {g : GaugeGroup} {l : ℕ+}

/-- **Time reflection preserves the product of Haar measures over the links.** -/
theorem measurePreserving_reflectConfig (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] :
    MeasurePreserving (reflectConfig (g := g) (l := l)) (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) := by
  have h1 : MeasurePreserving (fun U : Configuration g l => fun e => U (reflectLink e))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : Site l × Axis => haar) :=
    MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar)
      (reflectLink_involutive (l := l)).toPerm)
  have h2 := measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ : Site l × Axis => haar)
    (f := fun e : Site l × Axis => if e.2 = timeAxis then (fun u : g.image => u⁻¹) else id) (fun e => by
      split_ifs
      · exact Measure.measurePreserving_inv haar
      · exact MeasurePreserving.id haar)
  have h := h2.comp h1
  have hfun : reflectConfig (g := g) (l := l) =
      (fun a e => (if e.2 = timeAxis then (fun u : g.image => u⁻¹) else id) (a e)) ∘ (fun U e => U (reflectLink e)) := by
    funext U e
    simp only [Function.comp_apply]
    rw [reflectConfig_apply]
    split_ifs <;> rfl
  rw [hfun]
  exact h

theorem reflectConfig_involutive : Function.Involutive (reflectConfig (g := g) (l := l)) := by
  intro U
  funext e
  rw [reflectConfig_apply, reflectConfig_apply]
  by_cases h : e.2 = timeAxis
  · have h' : (reflectLink e).2 = timeAxis := by rw [reflectLink_snd]; exact h
    rw [if_pos h, if_pos h', reflectLink_involutive, inv_inv]
  · have h' : ¬ (reflectLink e).2 = timeAxis := by rw [reflectLink_snd]; exact h
    rw [if_neg h, if_neg h', reflectLink_involutive]

theorem reflectConfig_embedding (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] :
    MeasurableEmbedding (reflectConfig (g := g) (l := l)) :=
  (MeasurableEquiv.ofInvolutive _ reflectConfig_involutive
    (measurePreserving_reflectConfig (g := g) (l := l) haar).measurable).measurableEmbedding

/-- **A reflection-odd charge has Wilson mean zero**, at every coupling. -/
theorem wilson_odd_zero (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    {Q : Configuration g l → ℝ} (hQ : ∀ U, Q (reflectConfig U) = -Q U) :
    ∫ U, Q U * Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 :=
  integral_odd (measurePreserving_reflectConfig haar) (reflectConfig_embedding haar) hQ
    (fun U => by rw [wilsonEnergy_reflectConfig])

/-- **Time reflection carries the `θ`-weighted Wilson law to the `(−θ)`-weighted one.** -/
theorem wilson_theta_reflects (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β θ : ℝ)
    {Q : Configuration g l → ℝ} (hQ : ∀ U, Q (reflectConfig U) = -Q U) (F : Configuration g l → ℂ) :
    ∫ U, F (reflectConfig U) * exp (((θ * Q U : ℝ) : ℂ) * I) * ((Real.exp (-β * wilsonEnergy U) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Site l × Axis => haar) =
      ∫ U, F U * exp (((-θ * Q U : ℝ) : ℂ) * I) * ((Real.exp (-β * wilsonEnergy U) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Site l × Axis => haar) :=
  theta_reflects (measurePreserving_reflectConfig haar) (reflectConfig_embedding haar) hQ
    (fun U => by rw [wilsonEnergy_reflectConfig]) F θ

/-- **`Z(θ)` is real and even.** -/
theorem wilson_partition_real (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β θ : ℝ)
    {Q : Configuration g l → ℝ} (hQ : ∀ U, Q (reflectConfig U) = -Q U) :
    (∫ U, exp (((θ * Q U : ℝ) : ℂ) * I) * ((Real.exp (-β * wilsonEnergy U) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Site l × Axis => haar)).im = 0 :=
  (partition_real (measurePreserving_reflectConfig haar) (reflectConfig_embedding haar) hQ
    (fun U => by rw [wilsonEnergy_reflectConfig]) θ).2

end Wilson

end RH.StrongCP
