import Mathlib

/-!
# Hartnoll–Yang's billiard table, its slices and the partial derivatives on it

Hartnoll–Yang (arXiv:2502.02661 eq. 4): the table is `0 ≤ x ≤ ½`, `x² + y² ≥ 1` in the upper half plane.

* `table` is its interior, as a set of `(x, y)`; `Walls ψ` says that `ψ` vanishes on the three walls.
* `mem_table_x`, `mem_table_y`: the slice at height `y` is `√(1 − y²) < x < ½`, the slice at `x` is `√(1 − x²) < y`.
* `lintegral_table`: an integral over the table is the integral over `y` of the integrals over the slices.
* `px`, `py`, `pxx`, `pyy`: the partial derivatives of `ψ : ℂ → ℂ` at `x + iy`, as in `RH.Paths.Scattering.hypLap`,
  with their continuity on the upper half plane.

On the proof path: the vocabulary of `RH.BilliardBound.energy_bound` and `RH.BilliardBound.green`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Real MeasureTheory Set Filter Topology

/-! ## 1. The table -/

/-- The interior of Hartnoll–Yang's table: `0 < x < ½`, `y > 0`, `x² + y² > 1`. -/
def table : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2}

/-- `ψ` vanishes on the three walls `x = 0`, `x = ½`, `x² + y² = 1` of the table. -/
def Walls (ψ : ℂ → ℂ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 < y → 1 ≤ x ^ 2 + y ^ 2 → (x = 0 ∨ x = 1 / 2 ∨ x ^ 2 + y ^ 2 = 1) →
    ψ (x + y * Complex.I) = 0

theorem isOpen_table : IsOpen table := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < 1 / 2} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h4 : IsOpen {p : ℝ × ℝ | 1 < p.1 ^ 2 + p.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurableSet_table : MeasurableSet table := isOpen_table.measurableSet

theorem mem_table_x {x y : ℝ} : (x, y) ∈ table ↔ 0 < y ∧ x ∈ Ioo (√(1 - y ^ 2)) (1 / 2) := by
  simp only [table, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, (Real.sqrt_lt' h1).2 (by linarith), h2⟩
  · rintro ⟨h3, h1, h2⟩
    have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
    exact ⟨hx, h2, h3, by linarith [(Real.sqrt_lt' hx).1 h1]⟩

theorem mem_table_y {x y : ℝ} : (x, y) ∈ table ↔ x ∈ Ioo (0 : ℝ) (1 / 2) ∧ √(1 - x ^ 2) < y := by
  simp only [table, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, (Real.sqrt_lt' h3).2 (by linarith)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hy : 0 < y := lt_of_le_of_lt (Real.sqrt_nonneg _) h3
    exact ⟨h1, h2, hy, by linarith [(Real.sqrt_lt' hy).1 h3]⟩

theorem table_subset_upper : table ⊆ {p : ℝ × ℝ | 0 < p.2} := fun _ hp => hp.2.2.1

/-- On the table `y² > ¾`. -/
theorem table_height {p : ℝ × ℝ} (hp : p ∈ table) : 3 / 4 < p.2 ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  nlinarith

/-- An integral over the table is the integral over the heights of the integrals over the slices. -/
theorem lintegral_table {F : ℝ × ℝ → ENNReal} (hF : AEMeasurable F (volume.restrict table)) :
    ∫⁻ p in table, F p = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo (√(1 - y ^ 2)) (1 / 2), F (x, y) := by
  rw [← lintegral_indicator measurableSet_table, Measure.volume_eq_prod,
    lintegral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]
      exact (aemeasurable_indicator_iff measurableSet_table).2 hF),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo (√(1 - y ^ 2)) (1 / 2)
    · rw [indicator_of_mem hx, indicator_of_mem (mem_table_x.2 ⟨hy, hx⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (mem_table_x.1 h).2]
  · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
    have : ∀ x : ℝ, table.indicator F (x, y) = 0 := fun x =>
      indicator_of_notMem (fun h => hy (mem_table_x.1 h).1) _
    simp only [this, lintegral_zero]

/-! ## 2. Partial derivatives -/

/-- The upper half plane, as a set of complex numbers. -/
def upper : Set ℂ := {z | 0 < z.im}

theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

/-- `∂ψ/∂x` at `x + iy`. -/
noncomputable def px (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun x : ℝ => ψ (x + p.2 * Complex.I)) p.1

/-- `∂ψ/∂y` at `x + iy`. -/
noncomputable def py (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun y : ℝ => ψ (p.1 + y * Complex.I)) p.2

/-- `∂²ψ/∂x²` at `x + iy`. -/
noncomputable def pxx (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun x : ℝ => px ψ (x, p.2)) p.1

/-- `∂²ψ/∂y²` at `x + iy`. -/
noncomputable def pyy (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun y : ℝ => py ψ (p.1, y)) p.2

theorem mem_upper {x y : ℝ} (hy : 0 < y) : (x + y * Complex.I : ℂ) ∈ upper := by
  simpa [upper] using hy

section C1

variable {ψ : ℂ → ℂ}

theorem fderiv_x (h : ContDiffOn ℝ 1 ψ upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ψ (x + y * Complex.I)) (fderiv ℝ ψ (x + y * Complex.I) 1) x := by
  have hd : HasFDerivAt ψ (fderiv ℝ ψ (x + y * Complex.I)) (x + y * Complex.I) :=
    ((h.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (mem_upper hy))).hasFDerivAt
  have hi : HasDerivAt (fun x : ℝ => (x + y * Complex.I : ℂ)) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)
  exact hd.comp_hasDerivAt x hi

theorem fderiv_y (h : ContDiffOn ℝ 1 ψ upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ψ (x + y * Complex.I)) (fderiv ℝ ψ (x + y * Complex.I) Complex.I) y := by
  have hd : HasFDerivAt ψ (fderiv ℝ ψ (x + y * Complex.I)) (x + y * Complex.I) :=
    ((h.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (mem_upper hy))).hasFDerivAt
  have hi : HasDerivAt (fun y : ℝ => (x + y * Complex.I : ℂ)) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  exact hd.comp_hasDerivAt y hi

theorem px_eq (h : ContDiffOn ℝ 1 ψ upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    px ψ p = fderiv ℝ ψ (p.1 + p.2 * Complex.I) 1 := (fderiv_x h hp p.1).deriv

theorem py_eq (h : ContDiffOn ℝ 1 ψ upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    py ψ p = fderiv ℝ ψ (p.1 + p.2 * Complex.I) Complex.I := (fderiv_y h hp p.1).deriv

theorem hasDerivAt_px (h : ContDiffOn ℝ 1 ψ upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ψ (x + y * Complex.I)) (px ψ (x, y)) x := by
  rw [px_eq h (p := (x, y)) hy]; exact fderiv_x h hy x

theorem hasDerivAt_py (h : ContDiffOn ℝ 1 ψ upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ψ (x + y * Complex.I)) (py ψ (x, y)) y := by
  rw [py_eq h (p := (x, y)) hy]; exact fderiv_y h hy x

theorem continuous_pt : Continuous fun p : ℝ × ℝ => (p.1 + p.2 * Complex.I : ℂ) := by fun_prop

theorem mapsTo_pt : MapsTo (fun p : ℝ × ℝ => (p.1 + p.2 * Complex.I : ℂ)) {p | 0 < p.2} upper :=
  fun _ hp => mem_upper hp

theorem continuousOn_pt (h : ContinuousOn ψ upper) :
    ContinuousOn (fun p : ℝ × ℝ => ψ (p.1 + p.2 * Complex.I)) {p | 0 < p.2} :=
  h.comp continuous_pt.continuousOn mapsTo_pt

theorem continuousOn_fderiv (h : ContDiffOn ℝ 1 ψ upper) (v : ℂ) : ContinuousOn (fun z => fderiv ℝ ψ z v) upper :=
  (h.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl).clm_apply continuousOn_const

theorem continuousOn_px (h : ContDiffOn ℝ 1 ψ upper) : ContinuousOn (px ψ) {p | 0 < p.2} :=
  (continuousOn_pt (continuousOn_fderiv h 1)).congr fun _ hp => px_eq h hp

theorem continuousOn_py (h : ContDiffOn ℝ 1 ψ upper) : ContinuousOn (py ψ) {p | 0 < p.2} :=
  (continuousOn_pt (continuousOn_fderiv h Complex.I)).congr fun _ hp => py_eq h hp

end C1

section C2

variable {ψ : ℂ → ℂ}

theorem contDiffOn_fderiv (h : ContDiffOn ℝ 2 ψ upper) (v : ℂ) : ContDiffOn ℝ 1 (fun z => fderiv ℝ ψ z v) upper :=
  (h.fderiv_of_isOpen isOpen_upper (by norm_num)).clm_apply contDiffOn_const

theorem hasDerivAt_pxx (h : ContDiffOn ℝ 2 ψ upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ => px ψ (x, y)) (pxx ψ (x, y)) x := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have e : (fun x : ℝ => px ψ (x, y)) = fun x : ℝ => (fun z => fderiv ℝ ψ z 1) (x + y * Complex.I) :=
    funext fun x => px_eq h1 (p := (x, y)) hy
  have hd := fderiv_x (contDiffOn_fderiv h 1) hy x
  rw [← e] at hd
  exact hd.differentiableAt.hasDerivAt

theorem hasDerivAt_pyy (h : ContDiffOn ℝ 2 ψ upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => py ψ (x, y)) (pyy ψ (x, y)) y := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have e : (fun y : ℝ => py ψ (x, y)) =ᶠ[𝓝 y] fun y : ℝ => (fun z => fderiv ℝ ψ z Complex.I) (x + y * Complex.I) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact py_eq h1 (p := (x, t)) ht
  have hd := (fderiv_y (contDiffOn_fderiv h Complex.I) hy x).congr_of_eventuallyEq e
  exact hd.differentiableAt.hasDerivAt

theorem continuousOn_pxx (h : ContDiffOn ℝ 2 ψ upper) : ContinuousOn (pxx ψ) {p | 0 < p.2} := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  refine (continuousOn_px (contDiffOn_fderiv h 1)).congr fun p hp => ?_
  have e : (fun x : ℝ => px ψ (x, p.2)) = fun x : ℝ => (fun z => fderiv ℝ ψ z 1) (x + p.2 * Complex.I) :=
    funext fun x => px_eq h1 (p := (x, p.2)) hp
  unfold pxx
  rw [e]
  rfl

theorem continuousOn_pyy (h : ContDiffOn ℝ 2 ψ upper) : ContinuousOn (pyy ψ) {p | 0 < p.2} := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  refine (continuousOn_py (contDiffOn_fderiv h Complex.I)).congr fun p hp => ?_
  have e : (fun y : ℝ => py ψ (p.1, y)) =ᶠ[𝓝 p.2]
      fun y : ℝ => (fun z => fderiv ℝ ψ z Complex.I) (p.1 + y * Complex.I) := by
    filter_upwards [lt_mem_nhds (show 0 < p.2 from hp)] with t ht
    exact py_eq h1 (p := (p.1, t)) ht
  unfold pyy
  exact e.deriv_eq

end C2

end RH.BilliardBound
