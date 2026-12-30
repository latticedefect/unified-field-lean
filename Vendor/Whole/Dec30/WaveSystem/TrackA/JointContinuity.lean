import Vendor.Whole.Dec30.WaveSystem.TrackA.ConstantTerm

/-!
# Track A, 7 (target 1b): `E*(z, s)` is continuous in the point and the spectral parameter together

**Tree hits used by name.** `RH.Paths.Scattering.eisStar` (`EisensteinTheta.lean`); `eisStar_split`, `eisStar_split'`,
`ctPair`, `rPair`, `rPair_Λ`, `mellinConvergent_rTheta` (`TrackA/ThetaPairs.lean`); `norm_rTheta_le_of_le`
(`TrackA/RemainderDomination.lean`); `continuousOn_rTheta₂`, `continuous_pt` (`TrackA/RemainderContinuity.lean`);
`ctPair_Λ_eq`, `ctWaves` (`TrackA/ConstantTerm.lean`). Mathlib: `continuousAt_of_dominated`,
`WeakFEPair.differentiableAt_Λ`, `Complex.norm_cpow_eq_rpow_re_of_pos`.

**Here.** Near `(z₀, s₀)`, with `y₀/2 < Im z < 2y₀` and `|Re s − Re s₀| < 1`, the Mellin integrand `t^{s−1} rTheta z t` is at
most `2 (t^{σ₀−2} + t^{σ₀}) ‖rTheta (y₀/2 · i) t‖` (`norm_rTheta_le_of_le`), the Mellin integrands at `σ₀ ∓ 1` of a strong pair:
* **`continuous_rPair_Λ₂`**: `(z, s) ↦ Λ_r(z, s)` is continuous on `ℍ × ℂ`;
* **`continuousOn_eisStar_pt`** (1b): for fixed `y > 0`, `(x, s) ↦ E*(x + iy, s)` is continuous on `ℝ × (ℂ \ {0, 1})`;
* **`continuousOn_eisStar₂`**: `(z, s) ↦ E*(z, s)` is continuous on `ℍ × (ℂ \ {0, ½, 1})`; `continuous_eisStar_left`: so
  `z ↦ E*(z, s)` is continuous on `ℍ` for `s ∉ {0, ½, 1}`.

**What is not here.** Joint continuity in `(z, s)` at `s = ½` (it needs `Λ_ct(y, s)` continuous in `y` at `s = ½`; at a fixed
height `s = ½` is covered), the cusp bound (`CuspDecay`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering
open UpperHalfPlane hiding I

/-- `t^{σ−1} ≤ t^{a−1} + t^{b−1}` for `a ≤ σ ≤ b`, `t > 0`. -/
theorem rpow_le_rpow_add {t a b σ : ℝ} (ht : 0 < t) (ha : a ≤ σ) (hb : σ ≤ b) :
    t ^ (σ - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
  rcases le_total t 1 with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith : a - 1 ≤ σ - 1)
    linarith [Real.rpow_nonneg ht.le (b - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : σ - 1 ≤ b - 1)
    linarith [Real.rpow_nonneg ht.le (a - 1)]

theorem continuousAt_rTheta_left (z₀ : ℍ) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun z : ℍ => rTheta z t) z₀ := by
  have h := continuousOn_rTheta₂.continuousAt
    ((isOpen_univ.prod isOpen_Ioi).mem_nhds (show (z₀, t) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨trivial, ht⟩))
  have hf : ContinuousAt (fun z : ℍ => (z, t)) z₀ := (continuous_id.prodMk continuous_const).continuousAt
  exact ContinuousAt.comp (f := fun z : ℍ => (z, t)) h hf

/-- **`(z, s) ↦ Λ_r(z, s)` is continuous on `ℍ × ℂ`.** -/
theorem continuous_rPair_Λ₂ : Continuous fun q : ℍ × ℂ => (rPair q.1).Λ q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, s₀⟩
  have hy₀ := z₀.im_pos
  have hy₁ : 0 < z₀.im / 2 := by linarith
  set a : ℝ := s₀.re - 1
  set b : ℝ := s₀.re + 1
  set R : ℝ → ℂ := rTheta (pt hy₁ 0)
  set V : Set (ℍ × ℂ) := {q | z₀.im / 2 < q.1.im ∧ q.1.im < 2 * z₀.im ∧ a < q.2.re ∧ q.2.re < b} with hV
  have hVo : IsOpen V := by
    have him : Continuous fun q : ℍ × ℂ => q.1.im := UpperHalfPlane.continuous_im.comp continuous_fst
    have hre : Continuous fun q : ℍ × ℂ => q.2.re := Complex.continuous_re.comp continuous_snd
    exact (isOpen_lt continuous_const him).inter ((isOpen_lt him continuous_const).inter
      ((isOpen_lt continuous_const hre).inter (isOpen_lt hre continuous_const)))
  have hmem : (z₀, s₀) ∈ V := ⟨by linarith, by linarith, by simp [a], by simp [b]⟩
  have hfun : (fun q : ℍ × ℂ => (rPair q.1).Λ q.2) =
      fun q => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (q.2 - 1) • rTheta q.1 t := by
    funext q
    rw [rPair_Λ]
    rfl
  rw [hfun]
  refine continuousAt_of_dominated (bound := fun t => 2 * (‖(t : ℂ) ^ ((a : ℂ) - 1) • R t‖ +
      ‖(t : ℂ) ^ ((b : ℂ) - 1) • R t‖)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun q => (mellinConvergent_rTheta q.1 q.2).aestronglyMeasurable
  · refine Filter.eventually_of_mem (hVo.mem_nhds hmem) fun q hq => ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have hR := norm_rTheta_le_of_le q.1 hy₁ h1.le ht
    have hsq : Real.sqrt (q.1.im / (z₀.im / 2)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ hy₁]
      linarith
    have hex : rexp (-(2 * π) * (q.1.im - z₀.im / 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have hR2 : ‖rTheta q.1 t‖ ≤ 2 * ‖R t‖ := by
      refine hR.trans ?_
      have h0 : 0 ≤ ‖R t‖ := norm_nonneg _
      have := mul_le_mul hsq hex (Real.exp_pos _).le (by norm_num)
      nlinarith [Real.sqrt_nonneg (q.1.im / (z₀.im / 2))]
    have hpow := rpow_le_rpow_add ht h3.le h4.le
    rw [norm_smul, norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    have hpos : 0 ≤ t ^ (q.2.re - 1) := Real.rpow_nonneg ht.le _
    calc t ^ (q.2.re - 1) * ‖rTheta q.1 t‖ ≤ (t ^ (a - 1) + t ^ (b - 1)) * (2 * ‖R t‖) :=
          mul_le_mul hpow hR2 (norm_nonneg _) (by positivity)
      _ = 2 * (t ^ (a - 1) * ‖R t‖ + t ^ (b - 1) * ‖R t‖) := by ring
  · exact (((mellinConvergent_rTheta (pt hy₁ 0) (a : ℂ)).norm.add
      (mellinConvergent_rTheta (pt hy₁ 0) (b : ℂ)).norm).const_mul 2)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_)
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hc1 : ContinuousAt (fun q : ℍ × ℂ => (t : ℂ) ^ (q.2 - 1)) (z₀, s₀) :=
      ((continuous_snd.sub continuous_const).continuousAt).const_cpow (Or.inl ht0)
    have hc2 : ContinuousAt (fun q : ℍ × ℂ => rTheta q.1 t) (z₀, s₀) :=
      ContinuousAt.comp (g := fun z : ℍ => rTheta z t) (f := Prod.fst) (x := (z₀, s₀))
        (continuousAt_rTheta_left z₀ ht) continuous_fst.continuousAt
    exact hc1.smul hc2

/-- **1b: at a fixed height, `(x, s) ↦ E*(x + iy, s)` is continuous on `ℝ × (ℂ \ {0, 1})`.** -/
theorem continuousOn_eisStar_pt {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun q : ℝ × ℂ => eisStar (pt hy q.1) q.2) (univ ×ˢ ({0, 1} : Set ℂ)ᶜ) := by
  have hct : ContinuousOn (fun q : ℝ × ℂ => (ctPair hy).Λ q.2 / 2) (univ ×ˢ ({0, 1} : Set ℂ)ᶜ) := by
    intro q hq
    have h0 : q.2 ≠ 0 := fun h => hq.2 (by simp [h])
    have h1 : q.2 ≠ 1 := fun h => hq.2 (by simp [h])
    have hd := (ctPair hy).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [ctPair] using h1))
    exact ((hd.continuousAt.div_const 2).comp continuous_snd.continuousAt).continuousWithinAt
  have hr : Continuous fun q : ℝ × ℂ => (rPair (pt hy q.1)).Λ q.2 / 2 :=
    (continuous_rPair_Λ₂.comp (((continuous_pt hy).comp continuous_fst).prodMk continuous_snd)).div_const 2
  refine (hct.add hr.continuousOn).congr fun q _ => ?_
  exact eisStar_split' hy (pt hy q.1) (pt_im hy q.1) q.2

theorem continuousOn_ctWaves₂ :
    ContinuousOn (fun q : ℍ × ℂ => ctWaves q.1.im q.2) (univ ×ˢ ({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
  intro q hq
  have h0 : q.2 ≠ 0 := fun h => hq.2 (by simp [h])
  have h12 : q.2 ≠ 1 / 2 := fun h => hq.2 (by simp [h])
  have h1 : q.2 ≠ 1 := fun h => hq.2 (by simp [h])
  have him : Continuous fun q : ℍ × ℂ => ((q.1.im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp continuous_fst)
  have hslit : ((q.1.im : ℝ) : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 q.1.im_pos
  have ha : ContinuousAt (fun w : ℍ × ℂ => completedRiemannZeta (2 * w.2)) q := by
    refine ((differentiableAt_completedZeta ?_ ?_).continuousAt).comp (by fun_prop : Continuous fun w : ℍ × ℂ => 2 * w.2).continuousAt
    · exact mul_ne_zero two_ne_zero h0
    · intro h; apply h12; linear_combination h / 2
  have hb : ContinuousAt (fun w : ℍ × ℂ => completedRiemannZeta (2 * w.2 - 1)) q := by
    refine ((differentiableAt_completedZeta ?_ ?_).continuousAt).comp
      (by fun_prop : Continuous fun w : ℍ × ℂ => 2 * w.2 - 1).continuousAt
    · intro h; apply h12; linear_combination h / 2
    · intro h; apply h1; linear_combination h / 2
  have hc : ContinuousAt (fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) ^ w.2) q :=
    him.continuousAt.cpow continuous_snd.continuousAt hslit
  have hd : ContinuousAt (fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) ^ (1 - w.2)) q :=
    him.continuousAt.cpow (continuous_const.sub continuous_snd).continuousAt hslit
  exact ((ha.mul hc).add (hb.mul hd)).continuousWithinAt

/-- **`(z, s) ↦ E*(z, s)` is continuous on `ℍ × (ℂ \ {0, ½, 1})`.** -/
theorem continuousOn_eisStar₂ :
    ContinuousOn (fun q : ℍ × ℂ => eisStar q.1 q.2) (univ ×ˢ ({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
  refine (continuousOn_ctWaves₂.add (continuous_rPair_Λ₂.div_const 2).continuousOn).congr fun q hq => ?_
  have h0 : q.2 ≠ 0 := fun h => hq.2 (by simp [h])
  have h12 : q.2 ≠ 1 / 2 := fun h => hq.2 (by simp [h])
  have h1 : q.2 ≠ 1 := fun h => hq.2 (by simp [h])
  show eisStar q.1 q.2 = ctWaves q.1.im q.2 + (rPair q.1).Λ q.2 / 2
  rw [eisStar_split, ctPair_Λ_eq q.1.im_pos h0 h12 h1]

/-- For `s ∉ {0, ½, 1}`, `z ↦ E*(z, s)` is continuous on `ℍ`. -/
theorem continuous_eisStar_left {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    Continuous fun z : ℍ => eisStar z s := by
  have hs : s ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨h0, h12, h1⟩
  rw [continuous_iff_continuousAt]
  intro z
  have h := continuousOn_eisStar₂.continuousAt
    ((isOpen_univ.prod isOpen_punctured).mem_nhds (show (z, s) ∈ univ ×ˢ (({0, 1 / 2, 1} : Set ℂ)ᶜ) from ⟨trivial, hs⟩))
  exact ContinuousAt.comp (g := fun q : ℍ × ℂ => eisStar q.1 q.2) (f := fun w : ℍ => (w, s)) h
    (continuous_id.prodMk continuous_const).continuousAt

end RH.WaveSystem.TrackA
