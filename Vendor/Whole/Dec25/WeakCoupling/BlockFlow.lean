import Vendor.Whole.Dec25.HurwitzGauge.ClassStep
import Vendor.Whole.Dec25.HurwitzGauge.WeightKernel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWCylinder

/-!
# The Migdal–Kadanoff flow of an SU(2) plaquette weight reaches the constant weight, from Wilson's weight at every coupling

`mkStep ω`: bond moving `w ↦ w⁴`, then the decimation that glues four plaquettes into one, two convolutions `w ↦ w * w`
(`convW`). It is the step of ym_gap's laboratory `scratch_mkflow` (scale `2` in four dimensions), on `PlaqWeight 2`, with no projection
to a family of weights.

`Peak K ω`: `w(g h) w(g h⁻¹) ≥ e^{-K θ(h)²} w(g)²` for all `g`, `h`, `θ` the class angle: along every one-parameter subgroup
`log w` curves down at most like `-K θ²`.

* `peak_wilson`: Wilson's weight at the coupling `β` has `Peak β`.
* `peak_pow`: bond moving multiplies `K` by four. **`peak_conv`**: a convolution sends `K` to `(K/2)(1 - gain K)`, `gain K > 0`.
  So a step multiplies `K` by `1 - gain (4K) < 1` (`peak_mkStep`): in four dimensions the two halves cancel, and what is left is the gain.
  The gain: the second difference of `log w` has Haar mean `0`, so it is not at its lower bound everywhere.
* `peak_osc`: `Peak K` gives `e^{-K π²} w(y) ≤ w(x)` for all `x`, `y`.
* **`mk_reaches`**: from Wilson's weight at any `β ≥ 0`, for every `r < 1` some number of steps gives `r w(y) ≤ w(x)` for all `x`, `y`.

ym_gap's proof of the descent (`HeatDescent.descent_reach`, `HeatFamily.heatFamily`) is for the flow projected to heat-kernel weights and
stops at the heat parameter `1/1000`. Nothing of it is used here. The number of steps that the proof here gives is far above the
laboratory's `4β - 1`.

What this is not: a statement about the 4D lattice at the coupling `β`. The step is exact in two dimensions and on the hierarchical
lattice; on `ℤ⁴` it is an approximation, and nothing here bounds its error.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator YMCentre.Toy2D YMIRBasin.ConcreteHaar
open YMCentre.Compactified (halfReTr classAngle)

/-! ## The class angle -/

theorem angle_nonneg (h : SUN 2) : 0 ≤ classAngle h := Real.arccos_nonneg _

theorem angle_le_pi (h : SUN 2) : classAngle h ≤ Real.pi := Real.arccos_le_pi _

theorem angle_conj (g h : SUN 2) : classAngle (g * h * g⁻¹) = classAngle h := by unfold classAngle; rw [halfReTr_conj]

theorem angle_inv (h : SUN 2) : classAngle h⁻¹ = classAngle h := by unfold classAngle; rw [halfReTr_inv]

theorem halfReTr_eq (U : SUN 2) : halfReTr U = ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
  unfold halfReTr; rw [re_trace]; ring

/-- **A square root with half the angle.** -/
theorem exists_root (h : SUN 2) : ∃ k : SUN 2, k * k = h ∧ classAngle k = classAngle h / 2 := by
  obtain ⟨a, b, hab, hn⟩ := exists_explicit_form h
  have hr : halfReTr h = a.re := by rw [halfReTr_eq, hab]; simp
  have hn' : a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) = 1 := by
    simpa [Complex.normSq_apply] using hn
  have hcos : Real.cos (classAngle h) = a.re := by rw [RH.MigdalJoin.cos_classAngle, hr]
  have h1 : -1 ≤ a.re := by rw [← hcos]; exact Real.neg_one_le_cos _
  rcases h1.eq_or_lt with h1 | h1
  · -- `h = -1`
    have hz : a.im = 0 ∧ b.re = 0 ∧ b.im = 0 := by
      rw [← h1] at hn'
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a.im, mul_self_nonneg b.re, mul_self_nonneg b.im]
    have ha : a = -1 := Complex.ext (by simp [← h1]) (by simp [hz.1])
    have hb : b = 0 := Complex.ext (by simp [hz.2.1]) (by simp [hz.2.2])
    refine ⟨dSU2, Subtype.ext ?_, ?_⟩
    · show (dSU2 : Matrix (Fin 2) (Fin 2) ℂ) * (dSU2 : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [hab, ha, hb, coe_dSU2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have e1 : classAngle dSU2 = Real.pi / 2 := by
        unfold classAngle; rw [halfReTr_eq, coe_dSU2]; simp
      have e2 : classAngle h = Real.pi := by unfold classAngle; rw [hr, ← h1, Real.arccos_neg_one]
      rw [e1, e2]
  · set c := Real.sqrt (2 + 2 * a.re) with hc
    have hc2 : c * c = 2 + 2 * a.re := Real.mul_self_sqrt (by linarith)
    have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hc2C : (c : ℂ) * c = 2 + a + (starRingEnd ℂ) a := by
      rw [add_assoc, Complex.add_conj, ← Complex.ofReal_mul, hc2]; push_cast; ring
    have hnC : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast hn
    have hmem : (!![(1 + a) / c, -(starRingEnd ℂ) b / c; b / c, (1 + (starRingEnd ℂ) a) / c] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> field_simp <;>
          first
          | linear_combination hnC - hc2C
          | ring
      · rw [Matrix.det_fin_two_of]
        field_simp
        linear_combination hnC - hc2C
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_, ?_⟩
    · show (!![(1 + a) / c, -(starRingEnd ℂ) b / c; b / c, (1 + (starRingEnd ℂ) a) / c] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![(1 + a) / c, -(starRingEnd ℂ) b / c; b / c, (1 + (starRingEnd ℂ) a) / c] = _
      rw [hab]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      · linear_combination -a * hc2C - hnC
      · linear_combination (starRingEnd ℂ) b * hc2C
      · linear_combination -b * hc2C
      · linear_combination -(starRingEnd ℂ) a * hc2C - hnC
    · have e : halfReTr (⟨_, hmem⟩ : SUN 2) = Real.cos (classAngle h / 2) := by
        rw [halfReTr_eq, Real.cos_half (by linarith [angle_nonneg h, Real.pi_pos]) (angle_le_pi h), hcos]
        show ((1 + a) / (c : ℂ)).re = _
        rw [Complex.div_ofReal_re]
        have e1 : (1 + a.re) / 2 = (c / 2) ^ 2 := by nlinarith
        rw [e1, Real.sqrt_sq (by positivity)]
        simp only [Complex.add_re, Complex.one_re]
        rw [div_eq_div_iff hc0.ne' two_ne_zero]
        linarith
      show Real.arccos (halfReTr (⟨_, hmem⟩ : SUN 2)) = _
      rw [e, Real.arccos_cos (by linarith [angle_nonneg h]) (by linarith [angle_le_pi h, angle_nonneg h])]

/-! ## The step -/

/-- Bond moving: the fourth power. -/
def powW (ω : PlaqWeight 2) : PlaqWeight 2 where
  w g := ω.w g ^ 4
  cont := ω.cont.pow 4
  conj g h := by rw [ω.conj]
  inv g := by rw [ω.inv]
  c := ω.c ^ 4
  c_pos := pow_pos ω.c_pos 4
  lo g := pow_le_pow_left₀ ω.c_pos.le (ω.lo g) 4
  hi g := pow_le_one₀ (ω.w_pos g).le (ω.hi g)

theorem cont_pair (ω : PlaqWeight 2) : Continuous fun p : SUN 2 × SUN 2 => ω.w p.2 * ω.w (p.2⁻¹ * p.1) :=
  (ω.cont.comp continuous_snd).mul (ω.cont.comp (by fun_prop))

theorem int_c {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable f (sunHaar 2) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Two plaquettes glued along their shared links. -/
def convW (ω : PlaqWeight 2) : PlaqWeight 2 where
  w x := ∫ g, ω.w g * ω.w (g⁻¹ * x) ∂sunHaar 2
  cont := by
    have h := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (s := Set.univ)
      (f := fun x g : SUN 2 => ω.w g * ω.w (g⁻¹ * x)) (cont_pair ω) isCompact_univ
    simpa only [Measure.restrict_univ] using h
  conj h x := by
    rw [← integral_mul_left_eq_self (fun g => ω.w g * ω.w (g⁻¹ * (h * x * h⁻¹))) h,
      ← integral_mul_right_eq_self (fun g => ω.w (h * g) * ω.w ((h * g)⁻¹ * (h * x * h⁻¹))) h⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ω.w (h * (g * h⁻¹)) * ω.w ((h * (g * h⁻¹))⁻¹ * (h * x * h⁻¹)) = _
    rw [show h * (g * h⁻¹) = h * g * h⁻¹ by group, show (h * g * h⁻¹)⁻¹ * (h * x * h⁻¹) = h * (g⁻¹ * x) * h⁻¹ by group,
      ω.conj, ω.conj]
  inv x := by
    rw [← integral_inv_eq_self (fun g => ω.w g * ω.w (g⁻¹ * x))]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ω.w g * ω.w (g⁻¹ * x⁻¹) = ω.w g⁻¹ * ω.w (g⁻¹⁻¹ * x)
    rw [ω.inv g, ← ω.inv (g⁻¹ * x⁻¹), ← ω.conj g (_)⁻¹]
    congr 2
    group
  c := ω.c ^ 2
  c_pos := pow_pos ω.c_pos 2
  lo x := by
    have h := integral_mono (μ := sunHaar 2) (integrable_const (ω.c ^ 2))
      (int_c ((cont_pair ω).comp (Continuous.prodMk_right x))) fun g => by
        show ω.c ^ 2 ≤ ω.w g * ω.w (g⁻¹ * x)
        rw [sq]; exact mul_le_mul (ω.lo _) (ω.lo _) ω.c_pos.le (ω.w_pos _).le
    simpa using h
  hi x := by
    have h := integral_mono (μ := sunHaar 2) (int_c ((cont_pair ω).comp (Continuous.prodMk_right x)))
      (integrable_const (1 : ℝ)) fun g => by
        show ω.w g * ω.w (g⁻¹ * x) ≤ 1
        exact mul_le_one₀ (ω.hi _) (ω.w_pos _).le (ω.hi _)
    simpa using h

theorem convW_w (ω : PlaqWeight 2) (x : SUN 2) : (convW ω).w x = ∫ g, ω.w g * ω.w (g⁻¹ * x) ∂sunHaar 2 := rfl

/-- **One Migdal–Kadanoff step** of scale `2` in four dimensions. -/
def mkStep (ω : PlaqWeight 2) : PlaqWeight 2 := convW (convW (powW ω))

/-! ## The peak -/

/-- `log w` curves down at most like `-K θ²` along every one-parameter subgroup. -/
def Peak (K : ℝ) (ω : PlaqWeight 2) : Prop :=
  ∀ g h : SUN 2, Real.exp (-(K * classAngle h ^ 2)) * ω.w g ^ 2 ≤ ω.w (g * h) * ω.w (g * h⁻¹)

theorem Peak.mono {K K' : ℝ} {ω : PlaqWeight 2} (h : Peak K ω) (hK : K ≤ K') : Peak K' ω := fun g k =>
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hK (sq_nonneg _))))
    (sq_nonneg _)).trans (h g k)

/-- **Wilson's weight at the coupling `β` has the peak `β`.** -/
theorem peak_wilson {β : ℝ} (hβ : 0 ≤ β) : Peak β (wilson 2 hβ) := fun g h => by
  show Real.exp _ * Real.exp (-(β * RH.TransferOperator.plaq 2 g)) ^ 2 ≤
    Real.exp (-(β * RH.TransferOperator.plaq 2 (g * h))) * Real.exp (-(β * RH.TransferOperator.plaq 2 (g * h⁻¹)))
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hp : ∀ u : SUN 2, RH.TransferOperator.plaq 2 u = 1 - halfReTr u := fun u => by
    unfold RH.TransferOperator.plaq halfReTr; norm_num
  have h1 := R35.Twist.trace_split g h
  have h2 : 1 - classAngle h ^ 2 / 2 ≤ halfReTr h := by
    rw [← RH.MigdalJoin.cos_classAngle]; exact Real.one_sub_sq_div_two_le_cos
  have h3 := (abs_le.1 (abs_halfReTr_le g)).2
  have h4 := (abs_le.1 (abs_halfReTr_le h)).2
  have h5 : 2 * halfReTr g * (1 - halfReTr h) ≤ classAngle h ^ 2 := by nlinarith
  rw [hp, hp, hp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h5 hβ]

theorem peak_pow {K : ℝ} {ω : PlaqWeight 2} (h : Peak K ω) : Peak (4 * K) (powW ω) := fun g k => by
  show Real.exp _ * (ω.w g ^ 4) ^ 2 ≤ ω.w (g * k) ^ 4 * ω.w (g * k⁻¹) ^ 4
  have h1 := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (h g k) 4
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h1
  calc _ = Real.exp (((4 : ℕ) : ℝ) * -(K * classAngle k ^ 2)) * (ω.w g ^ 2) ^ 4 := by
        congr 1
        · congr 1; push_cast; ring
        · ring
    _ ≤ _ := h1

/-- **The peak bounds the oscillation.** -/
theorem peak_osc {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (h : Peak K ω) (x y : SUN 2) :
    Real.exp (-(K * Real.pi ^ 2)) * ω.w y ≤ ω.w x := by
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : SUN 2), trivial⟩ ω.cont.continuousOn
  have hm' : ∀ g, ω.w g ≤ ω.w m := fun g => hm (Set.mem_univ g)
  have h1 := h m (m⁻¹ * x)
  rw [mul_inv_cancel_left] at h1
  have hp := ω.w_pos m
  have h2 : Real.exp (-(K * Real.pi ^ 2)) ≤ Real.exp (-(K * classAngle (m⁻¹ * x) ^ 2)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (angle_nonneg _) (angle_le_pi _) 2) hK))
  have h3 : Real.exp (-(K * Real.pi ^ 2)) * ω.w m ^ 2 ≤ ω.w x * ω.w m :=
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_left (hm' _) (ω.w_pos x).le))
  have h4 : Real.exp (-(K * Real.pi ^ 2)) * ω.w m ≤ ω.w x := by
    refine le_of_mul_le_mul_right ?_ hp
    calc _ = Real.exp (-(K * Real.pi ^ 2)) * ω.w m ^ 2 := by ring
      _ ≤ _ := h3
  exact (mul_le_mul_of_nonneg_left (hm' y) (Real.exp_pos _).le).trans h4

/-! ## The gain of a convolution -/

/-- The share of the peak that a convolution removes beyond one half. -/
def gain (K : ℝ) : ℝ := Real.exp (-(2 * (K * Real.pi ^ 2))) / (2 * (1 + K * Real.pi ^ 2 / 8))

theorem gain_pos {K : ℝ} (hK : 0 ≤ K) : 0 < gain K := by unfold gain; positivity

theorem gain_le_half {K : ℝ} (hK : 0 ≤ K) : gain K ≤ 1 / 2 := by
  unfold gain
  have h1 : Real.exp (-(2 * (K * Real.pi ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 : 0 ≤ K * Real.pi ^ 2 / 8 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem gain_anti {K K' : ℝ} (hK : 0 ≤ K) (h : K ≤ K') : gain K' ≤ gain K := by
  unfold gain
  have h1 : K * Real.pi ^ 2 ≤ K' * Real.pi ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h2 : 0 ≤ K * Real.pi ^ 2 := by positivity
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by positivity) (by linarith)

/-- Cauchy–Schwarz in the form used: if `F² ≤ A B` pointwise, then `(∫ F)² ≤ ∫ A ∫ B`. -/
theorem sq_int_le {A B F : SUN 2 → ℝ} (hA : Continuous A) (hB : Continuous B) (hF : Continuous F) (h0 : ∀ g, 0 < A g)
    (h1 : ∀ g, 0 < B g) (hF0 : ∀ g, 0 ≤ F g) (h : ∀ g, F g ^ 2 ≤ A g * B g) :
    (∫ g, F g ∂sunHaar 2) ^ 2 ≤ (∫ g, A g ∂sunHaar 2) * ∫ g, B g ∂sunHaar 2 := by
  have hpos : ∀ {f : SUN 2 → ℝ}, Continuous f → (∀ g, 0 < f g) → 0 < ∫ g, f g ∂sunHaar 2 := fun {f} hf hp => by
    obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN 2), trivial⟩ hf.continuousOn
    have := integral_mono (μ := sunHaar 2) (integrable_const (f m)) (int_c hf) fun g => hm (Set.mem_univ g)
    simp only [integral_const, probReal_univ, one_smul] at this
    exact (hp m).trans_le this
  have a0 := hpos hA h0
  have b0 := hpos hB h1
  set a := ∫ g, A g ∂sunHaar 2
  set b := ∫ g, B g ∂sunHaar 2
  -- `2 a b F ≤ b² A + a² B` after scaling: use `2 √(ab) F ≤ b A + a B`
  have hs := Real.sqrt_pos.2 (mul_pos a0 b0)
  have hsq := Real.sq_sqrt (mul_pos a0 b0).le
  set s := Real.sqrt (a * b)
  have hpt : ∀ g, 2 * s * F g ≤ b * A g + a * B g := fun g => by
    refine le_of_sq_le_sq ?_ (add_pos (mul_pos b0 (h0 g)) (mul_pos a0 (h1 g))).le
    calc (2 * s * F g) ^ 2 = 4 * s ^ 2 * F g ^ 2 := by ring
      _ ≤ 4 * (a * b) * (A g * B g) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_left (h g) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (b * A g - a * B g)]
  have iA : Integrable (fun g => b * A g) (sunHaar 2) := int_c (continuous_const.mul hA)
  have iB : Integrable (fun g => a * B g) (sunHaar 2) := int_c (continuous_const.mul hB)
  have iF : Integrable (fun g => 2 * s * F g) (sunHaar 2) := int_c (continuous_const.mul hF)
  have hi : ∫ g, 2 * s * F g ∂sunHaar 2 ≤ ∫ g, (b * A g + a * B g) ∂sunHaar 2 := integral_mono iF (iA.add iB) hpt
  rw [integral_add iA iB, integral_const_mul, integral_const_mul, integral_const_mul] at hi
  have hi' : 2 * s * ∫ g, F g ∂sunHaar 2 ≤ b * a + a * b := hi
  have hi2 : s * ∫ g, F g ∂sunHaar 2 ≤ s ^ 2 := by rw [hsq]; linarith
  have hi3 : ∫ g, F g ∂sunHaar 2 ≤ s := le_of_mul_le_mul_left (by rw [← sq]; exact hi2) hs
  rw [← hsq]
  exact pow_le_pow_left₀ (integral_nonneg hF0) hi3 2

/-- **A convolution more than halves the peak.** The gain depends on `K` alone: the floor of the weight that the proof uses is the one
that `K` gives (`peak_osc`). -/
theorem peak_conv {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) : Peak (K / 2 * (1 - gain K)) (convW ω) := by
  intro x H
  obtain ⟨h, rfl, hang⟩ := exists_root H
  set s := classAngle h with hs
  have hs0 : 0 ≤ s := angle_nonneg h
  have hH : classAngle (h * h) = 2 * s := by linarith
  have hs1 : s ≤ Real.pi / 2 := by linarith [angle_le_pi (h * h)]
  set b := x * h * x⁻¹ with hb
  have c1 : ∀ k : SUN 2, Continuous fun g : SUN 2 => ω.w (k * g) := fun k => ω.cont.comp (by fun_prop)
  have c2 : ∀ k : SUN 2, Continuous fun g : SUN 2 => ω.w (g⁻¹ * k) := fun k => ω.cont.comp (by fun_prop)
  -- the two integrals, each factor shifted by `h` or `h⁻¹`
  have e1 : (convW ω).w (x * (h * h)) = ∫ g, ω.w (b * g) * ω.w (g⁻¹ * (x * h)) ∂sunHaar 2 := by
    rw [convW_w, ← integral_mul_left_eq_self (fun g => ω.w g * ω.w (g⁻¹ * (x * (h * h)))) b]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ω.w (b * g) * ω.w ((b * g)⁻¹ * (x * (h * h))) = _
    rw [hb]; congr 2; group
  have e2 : (convW ω).w (x * (h * h)⁻¹) = ∫ g, ω.w (b⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹)) ∂sunHaar 2 := by
    rw [convW_w, ← integral_mul_left_eq_self (fun g => ω.w g * ω.w (g⁻¹ * (x * (h * h)⁻¹))) b⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ω.w (b⁻¹ * g) * ω.w ((b⁻¹ * g)⁻¹ * (x * (h * h)⁻¹)) = _
    rw [hb]; congr 2; group
  -- the second difference of `log w`, raised by its lower bound
  set η : SUN 2 → ℝ := fun g => (Real.log (ω.w (b * g)) + Real.log (ω.w (b⁻¹ * g))) / 2 - Real.log (ω.w g) + K * s ^ 2 / 2
    with hη
  have clog : ∀ k : SUN 2, Continuous fun g : SUN 2 => Real.log (ω.w (k * g)) := fun k =>
    (c1 k).log fun g => (ω.w_pos _).ne'
  have clog1 : Continuous fun g : SUN 2 => Real.log (ω.w g) := ω.cont.log fun g => (ω.w_pos _).ne'
  have cη : Continuous η := ((((clog b).add (clog b⁻¹)).div_const 2).sub clog1).add continuous_const
  have hb1 : ∀ g, ω.w (b * g) * ω.w (b⁻¹ * g) = ω.w g ^ 2 * Real.exp (2 * η g - K * s ^ 2) := fun g => by
    have p1 := ω.w_pos (b * g)
    have p2 := ω.w_pos (b⁻¹ * g)
    have p3 := ω.w_pos g
    have e : 2 * η g - K * s ^ 2 = Real.log (ω.w (b * g)) + Real.log (ω.w (b⁻¹ * g)) - (Real.log (ω.w g) + Real.log (ω.w g)) := by
      simp only [hη]; ring
    rw [e, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log p1, Real.exp_log p2, Real.exp_log p3]
    field_simp
  have hη0 : ∀ g, 0 ≤ η g := fun g => by
    have h1 := hP g (g⁻¹ * b * g)
    have e3 : classAngle (g⁻¹ * b * g) = s := by
      rw [hb, show g⁻¹ * (x * h * x⁻¹) * g = (g⁻¹ * x) * h * (g⁻¹ * x)⁻¹ by group, angle_conj]
    rw [e3, show g * (g⁻¹ * b * g) = b * g by group, show g * (g⁻¹ * b * g)⁻¹ = b⁻¹ * g by group, hb1, mul_comm] at h1
    have h2 := le_of_mul_le_mul_left h1 (pow_pos (ω.w_pos g) 2)
    rw [Real.exp_le_exp] at h2
    linarith
  have hηI : ∫ g, η g ∂sunHaar 2 = K * s ^ 2 / 2 := by
    have i1 : ∀ k : SUN 2, ∫ g, Real.log (ω.w (k * g)) ∂sunHaar 2 = ∫ g, Real.log (ω.w g) ∂sunHaar 2 := fun k =>
      integral_mul_left_eq_self (fun g => Real.log (ω.w g)) k
    have j0 : Integrable (fun g => Real.log (ω.w g)) (sunHaar 2) := int_c clog1
    have j1 : Integrable (fun g => Real.log (ω.w (b * g)) + Real.log (ω.w (b⁻¹ * g))) (sunHaar 2) :=
      int_c ((clog b).add (clog b⁻¹))
    have j2 : Integrable (fun g => (Real.log (ω.w (b * g)) + Real.log (ω.w (b⁻¹ * g))) / 2) (sunHaar 2) := j1.div_const 2
    have j3 : Integrable (fun g => (Real.log (ω.w (b * g)) + Real.log (ω.w (b⁻¹ * g))) / 2 - Real.log (ω.w g)) (sunHaar 2) :=
      j2.sub j0
    simp only [hη]
    rw [integral_add j3 (integrable_const _), integral_sub j2 j0, integral_div,
      integral_add (int_c (clog b)) (int_c (clog b⁻¹)), i1, i1]
    simp
  -- the lower bound of the product
  set W := (convW ω).w x with hW
  have hW0 : 0 < W := (convW ω).w_pos x
  set E := Real.exp (-(K * s ^ 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have cp : Continuous fun g : SUN 2 => ω.w g * ω.w (g⁻¹ * x) := ω.cont.mul (c2 x)
  set F : SUN 2 → ℝ := fun g => E * ((1 + η g) * (ω.w g * ω.w (g⁻¹ * x))) with hF
  have cF : Continuous F := continuous_const.mul ((continuous_const.add cη).mul cp)
  have hF2 : ∀ g, F g ^ 2 ≤ (ω.w (b * g) * ω.w (g⁻¹ * (x * h))) * (ω.w (b⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹))) := fun g => by
    have h1 := hP (g⁻¹ * x) h
    rw [← hs, mul_assoc, mul_assoc] at h1
    have h2 : 1 + η g ≤ Real.exp (η g) := by linarith [Real.add_one_le_exp (η g)]
    have h3 : (1 + η g) ^ 2 ≤ Real.exp (2 * η g) := by
      rw [two_mul, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (by linarith [hη0 g]) h2 2
    have h4 : Real.exp (2 * η g - K * s ^ 2) = Real.exp (2 * η g) * E := by rw [hE, ← Real.exp_add]; congr 1
    calc F g ^ 2 = (ω.w g ^ 2 * ((1 + η g) ^ 2 * E)) * (E * ω.w (g⁻¹ * x) ^ 2) := by simp only [hF]; ring
      _ ≤ (ω.w g ^ 2 * Real.exp (2 * η g - K * s ^ 2)) * (ω.w (g⁻¹ * (x * h)) * ω.w (g⁻¹ * (x * h⁻¹))) := by
          refine mul_le_mul ?_ h1 (by positivity) (by positivity)
          rw [h4]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hE0.le) (sq_nonneg _)
      _ = _ := by rw [← hb1]; ring
  have hCS : (∫ g, F g ∂sunHaar 2) ^ 2 ≤ (∫ g, ω.w (b * g) * ω.w (g⁻¹ * (x * h)) ∂sunHaar 2) *
      ∫ g, ω.w (b⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹)) ∂sunHaar 2 := sq_int_le ((c1 b).mul (c2 (x * h))) ((c1 b⁻¹).mul (c2 (x * h⁻¹))) cF
    (fun g => mul_pos (ω.w_pos _) (ω.w_pos _)) (fun g => mul_pos (ω.w_pos _) (ω.w_pos _))
    (fun g => mul_nonneg hE0.le (mul_nonneg (by linarith [hη0 g]) (mul_pos (ω.w_pos _) (ω.w_pos _)).le)) hF2
  rw [← e1, ← e2] at hCS
  -- the mean of `η` under the glued weight is at least `r² K s²/2`
  set r := Real.exp (-(K * Real.pi ^ 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hfl : ∀ g, r ^ 2 * W ≤ ω.w g * ω.w (g⁻¹ * x) := fun g => by
    have h1 : ∫ g', r ^ 2 * (ω.w g' * ω.w (g'⁻¹ * x)) ∂sunHaar 2 ≤ ∫ _g', ω.w g * ω.w (g⁻¹ * x) ∂sunHaar 2 :=
      integral_mono (int_c (continuous_const.mul cp)) (integrable_const (ω.w g * ω.w (g⁻¹ * x))) (fun g' => by
        show r ^ 2 * (ω.w g' * ω.w (g'⁻¹ * x)) ≤ ω.w g * ω.w (g⁻¹ * x)
        calc _ = (r * ω.w g') * (r * ω.w (g'⁻¹ * x)) := by ring
          _ ≤ _ := mul_le_mul (peak_osc hK hP _ _) (peak_osc hK hP _ _) (mul_pos hr0 (ω.w_pos _)).le (ω.w_pos _).le)
    rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h1
    exact h1
  set y := r ^ 2 * (K * s ^ 2 / 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have hFI : E * (W * (1 + y)) ≤ ∫ g, F g ∂sunHaar 2 := by
    have h1 : ∫ g, F g ∂sunHaar 2 = E * (W + ∫ g, η g * (ω.w g * ω.w (g⁻¹ * x)) ∂sunHaar 2) := by
      simp only [hF]
      rw [integral_const_mul]
      congr 1
      have jc : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c cp
      have jη : Integrable (fun g => η g * (ω.w g * ω.w (g⁻¹ * x))) (sunHaar 2) := int_c (cη.mul cp)
      rw [hW, convW_w, ← integral_add jc jη]
      exact integral_congr_ae (Eventually.of_forall fun g => by simp only []; ring)
    have h2 : W * y ≤ ∫ g, η g * (ω.w g * ω.w (g⁻¹ * x)) ∂sunHaar 2 := by
      have h3 : ∫ g, η g * (r ^ 2 * W) ∂sunHaar 2 ≤ ∫ g, η g * (ω.w g * ω.w (g⁻¹ * x)) ∂sunHaar 2 :=
        integral_mono (int_c (cη.mul continuous_const)) (int_c (cη.mul cp)) fun g =>
          mul_le_mul_of_nonneg_left (hfl g) (hη0 g)
      rw [integral_mul_const, hηI] at h3
      calc W * y = K * s ^ 2 / 2 * (r ^ 2 * W) := by rw [hy]; ring
        _ ≤ _ := h3
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hE0.le
  have h5 : (E * (W * (1 + y))) ^ 2 ≤ (convW ω).w (x * (h * h)) * (convW ω).w (x * (h * h)⁻¹) :=
    (pow_le_pow_left₀ (by positivity) hFI 2).trans hCS
  refine le_trans ?_ h5
  -- `1 + y ≥ e^{y/(1+Y)}`
  set Y := K * Real.pi ^ 2 / 8 with hY
  have hY0 : 0 ≤ Y := by positivity
  have hyY : y ≤ Y := by
    have h6 : s ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    have h7 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
    have h8 : K * s ^ 2 / 2 ≤ Y := by rw [hY]; nlinarith [mul_le_mul_of_nonneg_left h6 hK]
    calc y ≤ 1 * (K * s ^ 2 / 2) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ ≤ Y := by linarith
  have h9 : Real.exp (y / (1 + Y)) ≤ 1 + y := by
    have h10 : y / (1 + Y) ≤ y / (1 + y) := div_le_div_of_nonneg_left hy0 (by linarith) (by linarith)
    have h11 : 1 - y / (1 + y) = (1 + y)⁻¹ := by field_simp; ring
    have h12 := Real.add_one_le_exp (-(y / (1 + y)))
    have h13 : (1 + y)⁻¹ ≤ Real.exp (-(y / (1 + y))) := by linarith
    rw [Real.exp_neg] at h13
    exact (Real.exp_le_exp.2 h10).trans ((inv_le_inv₀ (by linarith) (Real.exp_pos _)).1 h13)
  have hexp : Real.exp (-(K / 2 * (1 - gain K) * classAngle (h * h) ^ 2)) = (E * Real.exp (y / (1 + Y))) ^ 2 := by
    rw [hE, ← Real.exp_add, ← Real.exp_nat_mul, hH]
    congr 1
    have h14 : r ^ 2 = Real.exp (-(2 * (K * Real.pi ^ 2))) := by
      rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    unfold gain
    rw [← h14, ← hY, hy]
    have h15 : 1 + Y ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hexp]
  calc (E * Real.exp (y / (1 + Y))) ^ 2 * W ^ 2 = (E * (W * Real.exp (y / (1 + Y)))) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 hW0.le) hE0.le) 2

/-! ## The flow -/

/-- **One step lowers the peak**: `K ↦ K (1 - gain (4K))`. -/
theorem peak_mkStep {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (h : Peak K ω) : Peak (K * (1 - gain (4 * K))) (mkStep ω) := by
  have hg := gain_le_half (by linarith : 0 ≤ 4 * K)
  have h1 := peak_conv (by linarith) (peak_pow h)
  have h0 : 0 ≤ 4 * K / 2 * (1 - gain (4 * K)) := mul_nonneg (by linarith) (by linarith)
  refine (peak_conv h0 h1).mono ?_
  have h2 := gain_pos h0
  calc _ ≤ 4 * K / 2 * (1 - gain (4 * K)) / 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring

/-- **Along the flow from Wilson's weight the peak falls geometrically.** -/
theorem peak_iterate {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    Peak (β * (1 - gain (4 * β)) ^ k) (mkStep^[k] (wilson 2 hβ)) := by
  have hg := gain_le_half (by linarith : 0 ≤ 4 * β)
  have hg0 := gain_pos (by linarith : 0 ≤ 4 * β)
  induction k with
  | zero => simpa using peak_wilson hβ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set q := (1 - gain (4 * β)) ^ k with hq
    have hq0 : 0 ≤ q := pow_nonneg (by linarith) k
    have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hK0 : 0 ≤ β * q := mul_nonneg hβ hq0
    have hle : β * q ≤ β := mul_le_of_le_one_right hβ hq1
    refine (peak_mkStep hK0 ih).mono ?_
    have := gain_anti (by linarith : 0 ≤ 4 * (β * q)) (by linarith : 4 * (β * q) ≤ 4 * β)
    calc β * q * (1 - gain (4 * (β * q))) ≤ β * q * (1 - gain (4 * β)) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ = _ := by rw [hq, pow_succ]; ring

/-- **The flow reaches the constant weight, from Wilson's weight at every coupling.** -/
theorem mk_reaches {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr : r < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ x y, r * (mkStep^[k] (wilson 2 hβ)).w y ≤ (mkStep^[k] (wilson 2 hβ)).w x := by
  have hg := gain_le_half (by linarith : 0 ≤ 4 * β)
  have hg0 := gain_pos (by linarith : 0 ≤ 4 * β)
  have ht : Tendsto (fun k : ℕ => Real.exp (-(β * (1 - gain (4 * β)) ^ k * Real.pi ^ 2))) atTop (𝓝 1) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - gain (4 * β)) (by linarith)
    have h2 := (Real.continuous_exp.tendsto _).comp (((h1.const_mul β).mul_const (Real.pi ^ 2)).neg)
    simpa [Function.comp_def] using h2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hr))
  refine ⟨k₀, fun k hk x y => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hk₀ k hk).le (PlaqWeight.w_pos _ y).le).trans
    (peak_osc (mul_nonneg hβ (pow_nonneg (by linarith) k)) (peak_iterate hβ k) x y)

end RH.WeakCoupling

#print axioms RH.WeakCoupling.peak_wilson
#print axioms RH.WeakCoupling.exists_root
#print axioms RH.WeakCoupling.peak_pow
#print axioms RH.WeakCoupling.peak_osc
#print axioms RH.WeakCoupling.peak_conv
#print axioms RH.WeakCoupling.peak_mkStep
#print axioms RH.WeakCoupling.peak_iterate
#print axioms RH.WeakCoupling.mk_reaches
