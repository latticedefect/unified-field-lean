import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.TestFn
import Vendor.Whole.Dec21.BilliardBound.Operator

/-!
# The potential makes the wave vanish beyond the walls

`qs c η s = pot c s + η` is the potential of the slice `s`, on the whole half-plane.

* `weak_zero`: a weak limit, as `s → ∞`, of waves whose potential energy `∫ qs |u|²` stays bounded is zero beyond the walls. The potential
  tends to `+∞` there (`pot_tendsto_atTop`), so the mass beyond a wall is at most the energy over any constant.
* `wall_bound`: a cut function is at most a constant times each exponent `βᵢ`: it is zero on the walls, with bounded derivative.
  So its potential energy tends to that of the constant `η` (`cutC_tendsto`, in `QuantumWalls.Main`): near a wall `s² e^(−4βs) β² ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane Submodule
open scoped Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound
open scoped ComplexConjugate ContDiff ENNReal

/-- The potential on the slice `s`, with the constant `η`. -/
def qs (c η s : ℝ) (z : ℍ) : ℝ := pot c s z + η

theorem continuous_qs (c η s : ℝ) : Continuous (qs c η s) := (continuous_pot c s).add continuous_const

theorem qs_nonneg {c η : ℝ} (hc : 0 < c) (hη : 0 < η) : ∀ᶠ s : ℝ in atTop, ∀ z, 0 ≤ qs c η s z := by
  filter_upwards [neg_le_pot hc hη] with s hs z
  unfold qs; linarith [hs z]

/-! ## 1. Beyond the walls -/

/-- The points at which the potential is at least `M` from the slice `N` on. -/
def highSet (c η : ℝ) (M N : ℕ) : Set ℍ := {z | ∀ s : ℝ, (N : ℝ) ≤ s → (M : ℝ) ≤ qs c η s z}

theorem isClosed_highSet (c η : ℝ) (M N : ℕ) : IsClosed (highSet c η M N) := by
  have : highSet c η M N = ⋂ s : {s : ℝ // (N : ℝ) ≤ s}, {z | (M : ℝ) ≤ qs c η s z} := by ext z; simp [highSet]
  rw [this]
  exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_qs c η s)

theorem highSet_mono (c η : ℝ) (M : ℕ) : Monotone (highSet c η M) := fun N N' h z hz s hs =>
  hz s ((Nat.cast_le.2 h).trans hs)

theorem beyond_subset {c : ℝ} (hc : 0 < c) (η : ℝ) (M : ℕ) : closedBigᶜ ⊆ ⋃ N, highSet c η M N := by
  intro z hz
  obtain ⟨i, hi⟩ : ∃ i, betaOf 1 z i < 0 := by
    by_contra h
    push Not at h
    exact hz h
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((pot_tendsto_atTop hc hi).eventually_ge_atTop ((M : ℝ) - η))
  obtain ⟨N, hN⟩ := exists_nat_ge a
  refine mem_iUnion.2 ⟨N, fun s hs => ?_⟩
  unfold qs
  linarith [ha s (hN.trans hs)]

/-- The part of `w` on a set, as an element of `L²`. -/
def cutS (A : Set ℍ) (hA : MeasurableSet A) (w : L2) : L2 := ((Lp.memLp w).indicator hA).toLp _

theorem cutS_ae (A : Set ℍ) (hA : MeasurableSet A) (w : L2) : cutS A hA w =ᵐ[volume] A.indicator w :=
  ((Lp.memLp w).indicator hA).coeFn_toLp

theorem inner_cutS (A : Set ℍ) (hA : MeasurableSet A) (w u : L2) : inner ℂ (cutS A hA w) u = inner ℂ (cutS A hA w) (cutS A hA u) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cutS_ae A hA w, cutS_ae A hA u] with z h1 h2
  rw [h1, h2]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, inner_zero_left, inner_zero_left]

theorem inner_cutS_self (A : Set ℍ) (hA : MeasurableSet A) (w : L2) : inner ℂ (cutS A hA w) w = (‖cutS A hA w‖ ^ 2 : ℂ) := by
  rw [inner_cutS, inner_self_eq_norm_sq_to_K]; norm_cast

/-- **The mass where the potential is at least `M`** is at most the potential energy over `M`. -/
theorem mass_le {q : ℍ → ℝ} {A : Set ℍ} (hA : MeasurableSet A) {M : ℝ} (hM : 0 < M) (hq : ∀ z ∈ A, M ≤ q z) {U : Q4} (hU : U ∈ dom q) :
    √M * ‖cutS A hA (U 0)‖ ≤ ‖U 3‖ := by
  have h3 : (U 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√(q z) : ℝ) : ℂ) * U 0 z := hU.2
  have h1 : ‖((√M : ℝ) : ℂ) • cutS A hA (U 0)‖ ≤ ‖U 3‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_smul ((√M : ℝ) : ℂ) (cutS A hA (U 0)), cutS_ae A hA (U 0), h3] with z a b d
    rw [a, Pi.smul_apply, b, d]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hq z hz)) (norm_nonneg _)
    · rw [indicator_of_notMem hz, smul_zero, norm_zero]; exact norm_nonneg _
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1

/-- **The wave vanishes beyond the walls.** `U s` are waves of finite energy for the potential of the slice `s`, on the whole half-plane, whose
energies are bounded; `w` is a weak limit of them as `s → ∞`. Then `w` is zero beyond the walls. -/
theorem weak_zero {c η : ℝ} (hc : 0 < c) {U : ℝ → Q4} {C : ℝ} (hU : ∀ s, U s ∈ dom (qs c η s)) (hC : ∀ s, ‖U s 3‖ ≤ C)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) {w : L2} (hw : ∀ v : L2, Tendsto (fun s => inner ℂ v (U s 0)) l (𝓝 (inner ℂ v w))) :
    (w : ℍ → ℂ) =ᵐ[volume] fun z => bigTable.indicator 1 z * w z := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the part of the limit on `highSet M N` is small
  have h1 : ∀ M N : ℕ, 0 < M → √M * ‖cutS _ (isClosed_highSet c η M N).measurableSet w‖ ≤ C := by
    intro M N hM
    set A := highSet c η M N
    have hA : MeasurableSet A := (isClosed_highSet c η M N).measurableSet
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    set x := cutS A hA w with hx
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hC0
    have h2 : Tendsto (fun s => ‖inner ℂ x (U s 0)‖) l (𝓝 (‖x‖ ^ 2)) := by
      have := (hw x).norm
      rwa [hx, inner_cutS_self, ← hx, norm_pow, Complex.norm_real, norm_norm] at this
    have h3 : ∀ᶠ s in l, √M * ‖inner ℂ x (U s 0)‖ ≤ ‖x‖ * C := by
      filter_upwards [hl (eventually_ge_atTop (N : ℝ))] with s hs
      have h4 := mass_le hA hM' (fun z hz => hz s hs) (hU s)
      have h5 : ‖inner ℂ x (U s 0)‖ ≤ ‖x‖ * ‖cutS A hA (U s 0)‖ := by
        rw [hx, inner_cutS]; exact norm_inner_le_norm _ _
      calc √M * ‖inner ℂ x (U s 0)‖ ≤ √M * (‖x‖ * ‖cutS A hA (U s 0)‖) := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
        _ = ‖x‖ * (√M * ‖cutS A hA (U s 0)‖) := by ring
        _ ≤ ‖x‖ * C := mul_le_mul_of_nonneg_left (h4.trans (hC s)) (norm_nonneg _)
    have h6 := le_of_tendsto (h2.const_mul √M) h3
    have h7 : ‖x‖ * (√M * ‖x‖) ≤ ‖x‖ * C := by linarith [show √M * ‖x‖ ^ 2 = ‖x‖ * (√M * ‖x‖) by ring]
    exact le_of_mul_le_mul_left h7 h0
  -- in terms of the integral
  have h2 : ∀ M N : ℕ, 0 < M → ∫⁻ z in highSet c η M N, ‖w z‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 / M) := by
    intro M N hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hA : MeasurableSet (highSet c η M N) := (isClosed_highSet c η M N).measurableSet
    have h3 := h1 M N hM
    have h4 : ‖cutS _ hA w‖ ^ 2 ≤ C ^ 2 / M := by
      rw [le_div_iff₀ hM']
      calc ‖cutS _ hA w‖ ^ 2 * M = (√M * ‖cutS _ hA w‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hM'.le]; ring
        _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : ∫⁻ z in highSet c η M N, ‖w z‖ₑ ^ 2 = ENNReal.ofReal (‖cutS _ hA w‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, eLpNorm_sq, ← lintegral_indicator hA]
      refine lintegral_congr_ae ?_
      filter_upwards [cutS_ae _ hA w] with z hz
      rw [hz]
      by_cases hzA : z ∈ highSet c η M N
      · rw [indicator_of_mem hzA, indicator_of_mem hzA]
      · rw [indicator_of_notMem hzA, indicator_of_notMem hzA]; simp
    rw [h5]
    exact ENNReal.ofReal_le_ofReal h4
  have h3 : ∀ M : ℕ, 0 < M → ∫⁻ z in closedBigᶜ, ‖w z‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 / M) := by
    intro M hM
    refine (lintegral_mono_set (beyond_subset hc η M)).trans ?_
    rw [setLIntegral_iUnion_of_directed _ (highSet_mono c η M).directed_le]
    exact iSup_le fun N => h2 M N hM
  have h4 : ∫⁻ z in closedBigᶜ, ‖w z‖ₑ ^ 2 = 0 := by
    have h5 : Tendsto (fun M : ℕ => ENNReal.ofReal (C ^ 2 / M)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (C ^ 2))
      rwa [ENNReal.ofReal_zero] at this
    exact le_antisymm (ge_of_tendsto h5 (by filter_upwards [eventually_gt_atTop 0] with M hM using h3 M hM)) zero_le
  have hm : AEMeasurable (fun z => ‖w z‖ₑ ^ 2) ((volume : Measure ℍ).restrict closedBigᶜ) :=
    ((Lp.aestronglyMeasurable w).enorm.pow_const 2).restrict
  have h5 := (lintegral_eq_zero_iff' hm).1 h4
  have h6 := (ae_restrict_iff' isClosed_closedBig.measurableSet.compl).1 h5
  have h7 : ∀ᵐ z : ℍ, z ∈ closedBig → z ∈ bigTable := closedBig_ae.mem_iff.mono fun z h => h.1
  filter_upwards [h6, h7] with z a b
  by_cases hz : z ∈ closedBig
  · rw [indicator_of_mem (b hz)]; simp
  · have h8 : ‖w z‖ₑ ^ 2 = 0 := a hz
    have h9 : w z = 0 := by simpa using h8
    rw [h9, mul_zero]

/-! ## 2. Near the walls -/

variable {Y : ℝ} {Φ : ℂ → ℂ}

theorem convex_boxC (Y : ℝ) : Convex ℝ (boxC Y) := by
  intro z hz w hw a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨h4, h5, h6⟩ := hw
  have hr : (a • z + b • w).re = a * z.re + b * w.re := by simp
  have hi : (a • z + b • w).im = a * z.im + b * w.im := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]
    calc |a * z.re + b * w.re| ≤ |a * z.re| + |b * w.re| := abs_add_le _ _
      _ = a * |z.re| + b * |w.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (2 * Y ^ 2) + b * (2 * Y ^ 2) := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h4 hb)
      _ = 2 * Y ^ 2 := by rw [← add_mul, hab, one_mul]
  · rw [hi]
    calc 1 / (4 * Y) = a * (1 / (4 * Y)) + b * (1 / (4 * Y)) := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h5 hb)
  · rw [hi]
    calc a * z.im + b * w.im ≤ a * Y + b * Y := add_le_add (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left h6 hb)
      _ = Y := by rw [← add_mul, hab, one_mul]

/-- **A cut function is at most a constant times the distance from each wall**, measured by its exponent. -/
theorem wall_bound (h : Cut Y Φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ bigTable, ∀ i, ‖Φ z‖ ≤ M * betaOf 1 z i := by
  have hY := h.one_le
  have hY0 : 0 < Y := by linarith
  have h2Y : 1 ≤ 2 * Y := by linarith
  have hsub := boxC_subset h2Y
  obtain ⟨A, hA⟩ := (isCompact_boxC (2 * Y)).exists_bound_of_continuousOn
    ((h.smooth.continuousOn_fderiv_of_isOpen isOpen_upper (by norm_num)).mono hsub)
  obtain ⟨B, hB⟩ := (isCompact_boxC (2 * Y)).exists_bound_of_continuousOn (h.smooth.continuousOn.mono hsub)
  -- the mean value inequality in the box
  have mv : ∀ z ∈ boxC (2 * Y), ∀ p ∈ boxC (2 * Y), Φ p = 0 → ‖Φ z‖ ≤ |A| * ‖z - p‖ := fun z hz p hp h0 => by
    have := (convex_boxC (2 * Y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ) (C := |A|)
      (fun x hx => (h.smooth_one.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (hsub hx)))
      (fun x hx => (hA x hx).trans (le_abs_self A)) hp hz
    rwa [h0, sub_zero] at this
  have hle : 1 / (4 * (2 * Y)) ≤ 1 / (4 * Y) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hbig : boxC Y ⊆ boxC (2 * Y) := fun z hz => ⟨hz.1.trans (by nlinarith), hle.trans hz.2.1, hz.2.2.trans (by linarith)⟩
  refine ⟨|A| * Y + |B| * (8 * Y), by positivity, fun z hz i => ?_⟩
  have hb := (mem_bigTable_iff one_pos z).1 hz
  by_cases ht : Thick Y z
  swap
  · rw [h.thin z ht, norm_zero]; exact mul_nonneg (by positivity) (hb i).le
  have hzb := mem_box_of_big hY (bigTable_subset hz) ht
  have hzB := hbig hzb
  have hy := z.im_pos
  obtain ⟨hx0, hx1, hx2⟩ := hz
  have hyY : z.im ≤ Y := hzb.2.2
  have hyl : 1 / (4 * Y) ≤ z.im := hzb.2.1
  have h4Y2 : (1 : ℝ) ≤ 2 * (2 * Y) ^ 2 := by nlinarith
  have hAY : 0 ≤ |A| * Y := by positivity
  have hBY : 0 ≤ |B| * (8 * Y) := by positivity
  -- the point of the wall at the same height
  have side : ∀ (a : ℝ) (j : Fin 3), (a = 0 ∨ a = 1) → |z.re - a| = z.im * betaOf 1 z j → ‖Φ z‖ ≤ (|A| * Y + |B| * (8 * Y)) * betaOf 1 z j := by
    intro a j ha hd
    have hpw : OnWall (⟨a, z.im⟩ : ℂ) := by
      rcases ha with rfl | rfl
      · exact ⟨le_rfl, zero_le_one, by show (0 : ℝ) ≤ 0 ^ 2 + z.im ^ 2; positivity, Or.inl rfl⟩
      · exact ⟨zero_le_one, le_rfl, by show (1 : ℝ) ≤ 1 ^ 2 + z.im ^ 2; nlinarith, Or.inr (Or.inl rfl)⟩
    have hp : (⟨a, z.im⟩ : ℂ) ∈ boxC (2 * Y) := by
      refine ⟨?_, hzB.2.1, hzB.2.2⟩
      rcases ha with rfl | rfl
      · show |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
      · show |(1 : ℝ)| ≤ _; rw [abs_one]; exact h4Y2
    have h1 := mv z hzB _ hp (h.walls _ hy hpw)
    have h2 : ‖(z : ℂ) - ⟨a, z.im⟩‖ = |z.re - a| := by
      have : (z : ℂ) - ⟨a, z.im⟩ = ((z.re - a : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [h2, hd] at h1
    calc ‖Φ z‖ ≤ |A| * (z.im * betaOf 1 z j) := h1
      _ ≤ |A| * (Y * betaOf 1 z j) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyY (hb j).le) (abs_nonneg A)
      _ = |A| * Y * betaOf 1 z j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hb j).le
  fin_cases i
  · refine side 0 0 (Or.inl rfl) ?_
    rw [beta_zero, sub_zero, abs_of_pos hx0]; field_simp
  · refine side 1 1 (Or.inr rfl) ?_
    rw [beta_one, abs_of_neg (by linarith)]; field_simp; ring
  · -- the third wall, from above
    show ‖Φ z‖ ≤ _ * betaOf 1 z 2
    set y₀ := √(z.re - z.re ^ 2) with hy₀
    have hnn : 0 ≤ z.re - z.re ^ 2 := by nlinarith
    have hsq : y₀ ^ 2 = z.re - z.re ^ 2 := Real.sq_sqrt hnn
    have hy₀0 : 0 ≤ y₀ := Real.sqrt_nonneg _
    have hy₀y : y₀ < z.im := by
      have : y₀ ^ 2 < z.im ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 hy.le this
    have hb2 : z.im * betaOf 1 z 2 = (z.im - y₀) * (z.im + y₀) := by
      rw [beta_two]; field_simp; linarith [hsq]
    rcases le_total (z.im / 2) y₀ with hcase | hcase
    · have hp : (⟨z.re, y₀⟩ : ℂ) ∈ boxC (2 * Y) := by
        refine ⟨hzB.1, ?_, hy₀y.le.trans hzB.2.2⟩
        show 1 / (4 * (2 * Y)) ≤ y₀
        have : 1 / (4 * (2 * Y)) = 1 / (4 * Y) / 2 := by rw [div_div]; ring_nf
        rw [this]; linarith
      have hyp : 0 < y₀ := by linarith
      have h1 := mv z hzB _ hp (h.walls _ hyp ⟨hx0.le, hx1.le, by show z.re ≤ z.re ^ 2 + y₀ ^ 2; linarith, Or.inr (Or.inr (by
        show z.re = z.re ^ 2 + y₀ ^ 2; linarith))⟩)
      have h2 : ‖(z : ℂ) - ⟨z.re, y₀⟩‖ = z.im - y₀ := by
        have : (z : ℂ) - ⟨z.re, y₀⟩ = ((z.im - y₀ : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [h2] at h1
      have h3 : z.im - y₀ ≤ betaOf 1 z 2 := by
        have : z.im * (z.im - y₀) ≤ z.im * betaOf 1 z 2 := by rw [hb2]; nlinarith
        exact le_of_mul_le_mul_left this hy
      calc ‖Φ z‖ ≤ |A| * betaOf 1 z 2 := h1.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg A))
        _ ≤ |A| * Y * betaOf 1 z 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg A) hY) (hb 2).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hb 2).le
    · -- far from the wall
      have h3 : 1 / (8 * Y) ≤ betaOf 1 z 2 := by
        have h5 : z.im * (z.im / 2) ≤ z.im * betaOf 1 z 2 := by rw [hb2]; nlinarith
        have h6 := le_of_mul_le_mul_left h5 hy
        have : 1 / (8 * Y) = 1 / (4 * Y) / 2 := by rw [div_div]; ring_nf
        rw [this]; linarith
      have h4 : (1 : ℝ) ≤ 8 * Y * betaOf 1 z 2 := by
        rw [div_le_iff₀ (by positivity)] at h3; linarith
      calc ‖Φ z‖ ≤ |B| := (hB z hzB).trans (le_abs_self B)
        _ ≤ |B| * (8 * Y * betaOf 1 z 2) := le_mul_of_one_le_right (abs_nonneg B) h4
        _ = |B| * (8 * Y) * betaOf 1 z 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hb 2).le

end RH.GravityLaw.QuantumWalls
