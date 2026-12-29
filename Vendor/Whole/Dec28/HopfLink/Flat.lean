import Vendor.Whole.Dec28.HopfLink.CornerPass

/-!
# Two curves pressed flat

Tom, 2026-12-29: "Prove the crossing count".

* `press l`: the height is made smaller by the factor `l`. **`link_press`**: this does not change the linking number, for `l > 0`, because the curves stay apart on the way (`link_homotopy`).
* Seen from above two curves may cross. **`crossing_half`**: near one clean crossing Gauss's integral of the pressed curves tends to `2π` times a sign as `l → 0`, that is to half of the `4π` of the whole sky. The curves are there two
  straight wires, one above the other, at the distance `l` times their height (`two_wires`), up to a part that vanishes (`near`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology Matrix
open scoped NNReal

/-! ## 1. Pressing -/

/-- The height is made smaller by the factor `l`. -/
def press (l : ℝ) (v : V3) : V3 := ![v 0, v 1, l * v 2]

/-- The same as a linear map. -/
def pressL (l : ℝ) : V3 →L[ℝ] V3 := LinearMap.toContinuousLinearMap
  { toFun := press l
    map_add' := fun v w => by funext i; fin_cases i <;> simp [press, mul_add]
    map_smul' := fun k v => by funext i; fin_cases i <;> simp [press]; ring }

theorem pressL_apply (l : ℝ) (v : V3) : pressL l v = press l v := rfl
theorem press_sub (l : ℝ) (v w : V3) : press l (v - w) = press l v - press l w := (pressL l).map_sub v w
theorem press_one (v : V3) : press 1 v = v := by funext i; fin_cases i <;> simp [press]
theorem press_press (k l : ℝ) (v : V3) : press k (press l v) = press (k * l) v := by funext i; fin_cases i <;> simp [press, mul_assoc]

theorem press_cont : Continuous fun p : ℝ × V3 => press p.1 p.2 := continuous_pi fun i => by
  fin_cases i
  · exact (by fun_prop : Continuous fun p : ℝ × V3 => p.2 0)
  · exact (by fun_prop : Continuous fun p : ℝ × V3 => p.2 1)
  · exact (by fun_prop : Continuous fun p : ℝ × V3 => p.1 * p.2 2)

theorem press_inj {l : ℝ} (hl : l ≠ 0) {v w : V3} (h : press l v = press l w) : v = w := by
  have := congrArg (press l⁻¹) h
  rwa [press_press, press_press, inv_mul_cancel₀ hl, press_one, press_one] at this

theorem det3_press (l : ℝ) (r a b : V3) : det3 (press l r) (press l a) (press l b) = l * det3 r a b := by simp [det3, press]; ring

/-- The oriented area of two directions seen from above. -/
def flatArea (a b : V3) : ℝ := a 0 * b 1 - a 1 * b 0

theorem det3_up (z : ℝ) (a b : V3) : det3 ![0, 0, z] (press 0 a) (press 0 b) = z * flatArea a b := by simp [det3, press, flatArea]

theorem deriv_press {l : ℝ} (hl : l ≠ 0) (γ : ℝ → V3) (t : ℝ) : deriv (fun t => press l (γ t)) t = press l (deriv γ t) := by
  by_cases h : DifferentiableAt ℝ γ t
  · exact ((pressL l).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt fun k => h ?_]
    · exact ((pressL l).map_zero).symm
    · have := (pressL l⁻¹).differentiableAt.comp t k
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      change γ s = press l⁻¹ (press l (γ s))
      rw [press_press, inv_mul_cancel₀ hl, press_one]

theorem lip_press {γ : ℝ → V3} (h : ∃ L : ℝ≥0, LipschitzWith L γ) (l : ℝ) : ∃ L : ℝ≥0, LipschitzWith L fun t => press l (γ t) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨_, (pressL l).lipschitz.comp hL⟩

theorem LPair.press {γ δ : ℝ → V3} (P : LPair γ δ) {l : ℝ} (hl : l ≠ 0) : LPair (fun t => press l (γ t)) fun u => press l (δ u) :=
  ⟨lip_press P.lip₁ l, lip_press P.lip₂ l, fun t => by rw [P.closed₁], fun t => by rw [P.closed₂], fun t u e => P.apart t u (press_inj hl e)⟩

/-- **Pressing the curves does not change their linking number.** -/
theorem link_press {γ δ : ℝ → V3} (P : LPair γ δ) {l : ℝ} (hl : 0 < l) : gaussLink (fun t => press l (γ t)) (fun u => press l (δ u)) = gaussLink γ δ := by
  obtain ⟨_, h₁⟩ := P.lip₁
  obtain ⟨_, h₂⟩ := P.lip₂
  have k := link_homotopy (Γ := fun s t => press s (γ t)) (Δ := fun s u => press s (δ u)) (press_cont.comp (continuous_fst.prodMk (h₁.continuous.comp continuous_snd))) (press_cont.comp (continuous_fst.prodMk (h₂.continuous.comp continuous_snd)))
    (fun s t => by simp only [P.closed₁]) (fun s t => by simp only [P.closed₂]) (I := Ioi 0) isPreconnected_Ioi (fun s _ => lip_press P.lip₁ s) (fun s _ => lip_press P.lip₂ s) (fun s hs => (P.press (ne_of_gt hs)).apart)
    (s₁ := 1) (s₂ := l) (mem_Ioi.2 one_pos) hl
  simpa only [press_one] using k

/-! ## 2. One crossing -/

/-- Gauss's element of the pressed curves. -/
def G (γ δ : ℝ → V3) (l : ℝ) (z : ℝ × ℝ) : ℝ := W (press l (γ z.1 - δ z.2)) (press l (deriv γ z.1)) (press l (deriv δ z.2))

theorem W_measurable {A : Type*} [MeasurableSpace A] {r v w : A → V3} (hr : Measurable r) (hv : Measurable v) (hw : Measurable w) : Measurable fun x => W (r x) (v x) (w x) :=
  (det3_cont.measurable.comp (hr.prodMk (hv.prodMk hw))).div ((len_cont.measurable.comp hr).pow_const 3)

theorem G_measurable {γ δ : ℝ → V3} (h₁ : Continuous γ) (h₂ : Continuous δ) (l : ℝ) : Measurable (G γ δ l) := by
  have p : Measurable (press l) := (pressL l).continuous.measurable
  exact W_measurable (p.comp ((h₁.measurable.comp measurable_fst).sub (h₂.measurable.comp measurable_snd))) (p.comp ((measurable_deriv γ).comp measurable_fst)) (p.comp ((measurable_deriv δ).comp measurable_snd))

/-- The square with the half side `T`. -/
abbrev box (T : ℝ) : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T

theorem box_iter {T : ℝ} (hT : 0 ≤ T) {g : ℝ × ℝ → ℝ} (hg : Continuous g) : ∫ x in (-T)..T, ∫ y in (-T)..T, g (x, y) = ∫ z in box T, g z ∂(volume.prod volume) := by
  have hT' : -T ≤ T := by linarith
  rw [setIntegral_prod _ (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)), intervalIntegral.integral_of_le hT', integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [intervalIntegral.integral_of_le hT', integral_Icc_eq_integral_Ioc]

/-- The pressed difference near a crossing, with the pressing as a third variable. -/
def flatR (γ δ : ℝ → V3) (t₀ u₀ : ℝ) (p : ℝ × ℝ × ℝ) : V3 := press p.1 (γ (t₀ + p.2.1) - δ (u₀ + p.2.2))

theorem press_smooth {n : WithTop ℕ∞} {f : ℝ × ℝ × ℝ → V3} {p : ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ n f p) : ContDiffAt ℝ n (fun p => press p.1 (f p)) p := by
  have k := contDiffAt_pi.1 hf
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact k 0
  · exact k 1
  · exact contDiffAt_fst.mul (k 2)

theorem deriv_smooth {γ : ℝ → V3} {t : ℝ} (h : ContDiffAt ℝ 2 γ t) : ContDiffAt ℝ 1 (deriv γ) t :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

section
variable {γ δ : ℝ → V3} {t₀ u₀ : ℝ} (h₁ : ContDiffAt ℝ 2 γ t₀) (h₂ : ContDiffAt ℝ 2 δ u₀)
include h₁ h₂

theorem flatR_smooth : ContDiffAt ℝ 2 (flatR γ δ t₀ u₀) 0 := by
  have a : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ => t₀ + p.2.1 := contDiff_const.add (contDiff_fst.comp contDiff_snd)
  have b : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ => u₀ + p.2.2 := contDiff_const.add (contDiff_snd.comp contDiff_snd)
  exact press_smooth ((ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (g := γ) (by simpa using h₁) a.contDiffAt).sub (ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (g := δ) (by simpa using h₂) b.contDiffAt))

/-- Its straight part: two straight wires, seen from above, and the height of the one over the other. -/
theorem flatR_linear (e₀ : γ t₀ 0 = δ u₀ 0) (e₁ : γ t₀ 1 = δ u₀ 1) (p : ℝ × ℝ × ℝ) : fderiv ℝ (flatR γ δ t₀ u₀) 0 p = linP ![0, 0, γ t₀ 2 - δ u₀ 2] (press 0 (deriv γ t₀)) (press 0 (deriv δ u₀)) p := by
  have d := (flatR_smooth h₁ h₂).differentiableAt (by norm_num)
  have d₁ := (h₁.differentiableAt (by norm_num)).hasDerivAt
  have d₂ := (h₂.differentiableAt (by norm_num)).hasDerivAt
  have k1 : fderiv ℝ (flatR γ δ t₀ u₀) 0 (1, 0, 0) = ![0, 0, γ t₀ 2 - δ u₀ 2] := by
    have a := along' d (1, 0, 0)
    have e : (fun τ : ℝ => flatR γ δ t₀ u₀ (0 + τ • (1, 0, 0))) = fun τ : ℝ => τ • (![0, 0, γ t₀ 2 - δ u₀ 2] : V3) := funext fun τ => by
      funext i; fin_cases i <;> simp [flatR, press, e₀, e₁]
    rw [e] at a
    have b := (hasDerivAt_id (0 : ℝ)).smul_const (![0, 0, γ t₀ 2 - δ u₀ 2] : V3)
    rw [one_smul] at b
    exact a.unique b
  have k2 : fderiv ℝ (flatR γ δ t₀ u₀) 0 (0, 1, 0) = press 0 (deriv γ t₀) := by
    have a := along' d (0, 1, 0)
    have b := (pressL 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((HasDerivAt.comp_const_add t₀ 0 (by rw [add_zero]; exact d₁)).sub_const (δ u₀))
    have e : (fun τ : ℝ => flatR γ δ t₀ u₀ (0 + τ • (0, 1, 0))) = (pressL 0) ∘ fun τ => γ (t₀ + τ) - δ u₀ := funext fun τ => by simp [flatR, pressL_apply]
    rw [e] at a
    exact a.unique b
  have k3 : fderiv ℝ (flatR γ δ t₀ u₀) 0 (0, 0, 1) = -press 0 (deriv δ u₀) := by
    have a := along' d (0, 0, 1)
    have b := (pressL 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((HasDerivAt.comp_const_add u₀ 0 (by rw [add_zero]; exact d₂)).const_sub (γ t₀))
    have e : (fun τ : ℝ => flatR γ δ t₀ u₀ (0 + τ • (0, 0, 1))) = (pressL 0) ∘ fun τ => γ t₀ - δ (u₀ + τ) := funext fun τ => by simp [flatR, pressL_apply]
    rw [e] at a
    rw [a.unique b, map_neg]; rfl
  have e : p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + p.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_add, map_smul, map_smul, map_smul, k1, k2, k3]
  funext i
  simp only [linP, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring

/-- **One crossing gives a half**: near a clean crossing the integral of the pressed curves tends to `±2π`. -/
theorem crossing_half (c₁ : Continuous γ) (c₂ : Continuous δ) (e₀ : γ t₀ 0 = δ u₀ 0) (e₁ : γ t₀ 1 = δ u₀ 1) (hz : γ t₀ 2 ≠ δ u₀ 2) (hD : flatArea (deriv γ t₀) (deriv δ u₀) ≠ 0) :
    ∃ η > 0, ∀ T, 0 < T → T ≤ η → (∀ x y, |x| ≤ T → |y| ≤ T → γ (t₀ + x) 0 = δ (u₀ + y) 0 → γ (t₀ + x) 1 = δ (u₀ + y) 1 → x = 0 ∧ y = 0) →
      Tendsto (fun l => ∫ z in box T, G γ δ l (t₀ + z.1, u₀ + z.2) ∂(volume.prod volume)) (𝓝[>] 0) (𝓝 (2 * Real.pi * sgn ((γ t₀ 2 - δ u₀ 2) * flatArea (deriv γ t₀) (deriv δ u₀)))) := by
  set c : V3 := ![0, 0, γ t₀ 2 - δ u₀ 2] with hc
  set a : V3 := press 0 (deriv γ t₀) with ha
  set b : V3 := press 0 (deriv δ u₀) with hb
  have dD : det3 c a b = (γ t₀ 2 - δ u₀ 2) * flatArea (deriv γ t₀) (deriv δ u₀) := det3_up _ _ _
  have hD' : det3 c a b ≠ 0 := by rw [dD]; exact mul_ne_zero (sub_ne_zero.2 hz) hD
  have sX : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => press p.1 (deriv γ (t₀ + p.2.1))) 0 := press_smooth (ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (g := deriv γ) (by simpa using deriv_smooth h₁)
    (contDiff_const.add (contDiff_fst.comp contDiff_snd) : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => t₀ + p.2.1).contDiffAt)
  have sY : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => press p.1 (deriv δ (u₀ + p.2.2))) 0 := press_smooth (ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (g := deriv δ) (by simpa using deriv_smooth h₂)
    (contDiff_const.add (contDiff_snd.comp contDiff_snd) : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => u₀ + p.2.2).contDiffAt)
  have R0 : flatR γ δ t₀ u₀ 0 = 0 := by funext i; fin_cases i <;> simp [flatR, press, e₀, e₁]
  obtain ⟨C, hC, η, hη, hn⟩ := near (flatR_smooth h₁ h₂) sX sY R0 (flatR_linear h₁ h₂ e₀ e₁) (by simp) (by simp) hD'
  refine ⟨min η Real.pi, lt_min hη Real.pi_pos, fun T hT hTη iso => ?_⟩
  have T1 : T ≤ η := hTη.trans (min_le_left _ _)
  have T2 : T ≤ Real.pi := hTη.trans (min_le_right _ _)
  let ω : ℝ → ℝ × ℝ → ℝ := fun l z => W (linP c a b (l, z)) a b
  have lin0 : ∀ {p : ℝ × ℝ × ℝ}, p ≠ 0 → linP c a b p ≠ 0 := fun {p} h0 h => by
    obtain ⟨m, hm, hl⟩ := lin_lower hD'
    have := hl p
    rw [h, norm_zero] at this
    have := norm_pos_iff.2 h0
    nlinarith
  have ωc : ∀ {l : ℝ}, l ≠ 0 → Continuous (ω l) := fun {l} hl => W_cont ((lin_cont c a b).comp (continuous_const.prodMk continuous_id)) continuous_const continuous_const fun z => lin0 fun h => hl (congrArg Prod.fst h)
  -- the straight wires
  have main : Tendsto (fun l => ∫ z in box T, ω l z ∂(volume.prod volume)) (𝓝[>] 0) (𝓝 (2 * Real.pi * sgn (det3 c a b))) := by
    refine (two_wires hD' hT).1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    rw [← box_iter hT.le (ωc (ne_of_gt hl))]; rfl
  -- the rest vanishes
  have rest : Tendsto (fun l => ∫ z in box T, (G γ δ l (t₀ + z.1, u₀ + z.2) - ω l z) ∂(volume.prod volume)) (𝓝[>] 0) (𝓝 (∫ z in box T, (0 : ℝ) ∂(volume.prod volume))) := by
    have small : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l ∧ l < T := Ioo_mem_nhdsGT hT
    have off : ∀ᵐ z : ℝ × ℝ ∂((volume.prod volume).restrict (box T)), z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      refine ae_restrict_of_ae ?_
      have h : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
    have inside : ∀ᵐ z : ℝ × ℝ ∂((volume.prod volume).restrict (box T)), |z.1| ≤ T ∧ |z.2| ≤ T := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz using ⟨abs_le.2 hz.1, abs_le.2 hz.2⟩
    have ri : Integrable (fun z : ℝ × ℝ => C * (|z.1| ^ (-(1 / 2) : ℝ) * |z.2| ^ (-(1 / 2) : ℝ))) ((volume.prod volume).restrict (box T)) :=
      (root_int.mono_set (prod_mono (Icc_subset_Icc (by linarith) T2) (Icc_subset_Icc (by linarith) T2))).const_mul C
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ri ?_
    · filter_upwards [small] with l hl
      exact (((G_measurable c₁ c₂ l).comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))).sub (ωc hl.1.ne').measurable).aestronglyMeasurable
    · filter_upwards [small] with l hl
      filter_upwards [off, inside] with z h1 h2
      have p0 : ((l, z) : ℝ × ℝ × ℝ) ≠ 0 := fun h => hl.1.ne' (congrArg Prod.fst h)
      have k := hn (l, z) p0 (by
        rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]; simp only [Real.norm_eq_abs]
        exact ⟨by rw [abs_of_pos hl.1]; linarith, h2.1.trans T1, h2.2.trans T1⟩)
      rw [Real.norm_eq_abs]
      refine k.trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (inv_norm_le (p := (l, z)) h1.1 h1.2) hC.le
    · filter_upwards [off, inside] with z h1 h2
      have pl : ∀ v : V3, Tendsto (fun l => press l v) (𝓝[>] 0) (𝓝 (press 0 v)) := fun v => ((press_cont.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      have n0 : press 0 (γ (t₀ + z.1) - δ (u₀ + z.2)) ≠ 0 := fun h => h1.1 (iso z.1 z.2 h2.1 h2.2 (by have := congrFun h 0; simpa [press, sub_eq_zero] using this) (by have := congrFun h 1; simpa [press, sub_eq_zero] using this)).1
      have g1 := W_tendsto (pl (γ (t₀ + z.1) - δ (u₀ + z.2))) (pl (deriv γ (t₀ + z.1))) (pl (deriv δ (u₀ + z.2))) n0
      have q0 : ((0, z) : ℝ × ℝ × ℝ) ≠ 0 := fun h => h1.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)
      have g2 := W_tendsto (l := 𝓝[>] (0 : ℝ)) ((((lin_cont c a b).comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := z)))).tendsto 0).mono_left nhdsWithin_le_nhds) (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b)) (lin0 q0)
      have z1 : W (press 0 (γ (t₀ + z.1) - δ (u₀ + z.2))) (press 0 (deriv γ (t₀ + z.1))) (press 0 (deriv δ (u₀ + z.2))) = 0 := by rw [W, det3_press, zero_mul, zero_div]
      have z2 : W (lin c a b 0 z.1 z.2) a b = 0 := by rw [W, show det3 (lin c a b 0 z.1 z.2) a b = 0 by simp only [det3, lin]; ring, zero_div]
      have g3 := g1.sub g2
      rw [z1] at g3
      simp only [Function.comp, id] at g3
      rw [z2, sub_zero] at g3
      exact g3
  rw [integral_zero] at rest
  have s := rest.add main
  rw [zero_add, dD] at s
  refine s.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hT] with l hl hl'
  have hl0 : l ≠ 0 := ne_of_gt hl
  have iω : IntegrableOn (ω l) (box T) (volume.prod volume) := (ωc hl0).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← integral_add _ iω]
  · simp only [sub_add_cancel]
  · -- the rest is bounded for a fixed `l`
    refine Integrable.mono' (g := fun _ => C / l) (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) : IntegrableOn (fun _ : ℝ × ℝ => C / l) (box T) (volume.prod volume)) (((G_measurable c₁ c₂ l).comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))).sub (ωc hl0).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    have p0 : ((l, z) : ℝ × ℝ × ℝ) ≠ 0 := fun h => hl0 (congrArg Prod.fst h)
    have k := hn (l, z) p0 (by
      rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]; simp only [Real.norm_eq_abs]
      exact ⟨by rw [abs_of_pos hl]; linarith [hl'.2], (abs_le.2 hz.1).trans T1, (abs_le.2 hz.2).trans T1⟩)
    rw [Real.norm_eq_abs]
    refine k.trans ?_
    have : l ≤ ‖((l, z) : ℝ × ℝ × ℝ)‖ := (le_abs_self l).trans (norm_fst_le ((l, z) : ℝ × ℝ × ℝ))
    exact div_le_div_of_nonneg_left hC.le hl this
end

end RH.HopfLink
