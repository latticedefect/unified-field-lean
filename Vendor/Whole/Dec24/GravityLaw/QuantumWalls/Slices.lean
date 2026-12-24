import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Walls
import Vendor.Whole.Dec21.BilliardBound.Parts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# A function that vanishes on the walls has no boundary term

`bigC` is the big table in `ℂ`. For a `C¹` function `F` of compact support on `ℂ` that vanishes on the frontier of `bigC`,
`∫_{bigC} ∂F/∂x = ∫_{bigC} ∂F/∂y = 0` (`integral_dx`, `integral_dy`), slice by slice (`slice_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound

/-- On an open set of the line with countable frontier, the derivative of a function of compact support that vanishes on the
frontier has integral `0`. -/
theorem slice_zero {f f' : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O) (hc : (frontier O).Countable)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hs : HasCompactSupport f)
    (h0 : ∀ x ∈ frontier O, f x = 0) : ∫ x, O.indicator f' x = 0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hd : deriv f = f' := funext fun x => (hf x).deriv
  have hs' : HasCompactSupport f' := hd ▸ hs.deriv
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, M ≤ |x| → f x = 0 ∧ f' x = 0 := by
    obtain ⟨A, hA⟩ := hs.isCompact.isBounded.subset_closedBall 0
    obtain ⟨B, hB⟩ := hs'.isCompact.isBounded.subset_closedBall 0
    refine ⟨max A B + 1, fun x hx => ⟨?_, ?_⟩⟩
    · by_contra h
      have := hA (subset_tsupport f h)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith [le_max_left A B]
    · by_contra h
      have := hB (subset_tsupport f' h)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith [le_max_right A B]
  set N := |M| + 1
  have hN : 0 < N := by positivity
  have hMN : M ≤ N := (le_abs_self M).trans (by linarith)
  have hk : Continuous (O.indicator f) := by
    refine continuous_indicator ?_ hcont.continuousOn
    exact h0
  have hint : Integrable (O.indicator f') := (hf'.integrable_of_hasCompactSupport hs').indicator hO.measurableSet
  have key : ∫ x in (-N)..N, O.indicator f' x = O.indicator f N - O.indicator f (-N) := by
    refine integral_eq_of_hasDerivAt_off_countable (O.indicator f) (O.indicator f') hc hk.continuousOn (fun x hx => ?_)
      hint.intervalIntegrable
    have hxf : x ∉ frontier O := hx.2
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO]
      refine (hf x).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hxO] with y hy using indicator_of_mem hy f
    · rw [indicator_of_notMem hxO]
      have hxc : x ∉ closure O := fun h => hxf ⟨h, fun h' => hxO (interior_subset h')⟩
      refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      exact indicator_of_notMem (fun h => hy (subset_closure h)) f
  have hz : ∀ x, N ≤ |x| → O.indicator f x = 0 := fun x hx => by
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO, (hM x (hMN.trans hx)).1]
    · exact indicator_of_notMem hxO f
  rw [hz N (le_abs_self N), hz (-N) (by rw [abs_neg]; exact le_abs_self N), sub_zero,
    intervalIntegral.integral_of_le (by linarith)] at key
  rw [← key, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioc (-N) N
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx]
    have : N ≤ |x| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · exact h.le.trans (le_abs_self x)
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO, (hM x (hMN.trans this)).2]
    · exact indicator_of_notMem hxO f'

/-! ## The big table in the plane -/

/-- The big table in `ℂ`. -/
def bigC : Set ℂ := {z | 0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧ z.re < z.re ^ 2 + z.im ^ 2}

theorem isOpen_bigC : IsOpen bigC := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h3 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have h4 : IsOpen {z : ℂ | z.re < z.re ^ 2 + z.im ^ 2} :=
    isOpen_lt Complex.continuous_re ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2))
  exact h1.inter (h2.inter (h3.inter h4))

theorem coe_mem_bigC (z : UpperHalfPlane) : (z : ℂ) ∈ bigC ↔ z ∈ bigTable :=
  by
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨z.im_pos, h⟩

/-- A point of the closed table on one of its walls. -/
def OnWall (z : ℂ) : Prop :=
  0 ≤ z.re ∧ z.re ≤ 1 ∧ z.re ≤ z.re ^ 2 + z.im ^ 2 ∧ (z.re = 0 ∨ z.re = 1 ∨ z.re = z.re ^ 2 + z.im ^ 2)

/-- `F` vanishes on the walls of the big table that lie in the upper half-plane. -/
def BigWalls (F : ℂ → ℂ) : Prop := ∀ z : ℂ, 0 < z.im → OnWall z → F z = 0

theorem closed_of_closure {z : ℂ} (h : z ∈ closure bigC) :
    0 ≤ z.im ∧ 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.re ≤ z.re ^ 2 + z.im ^ 2 := by
  have h1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have h2 : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h3 : IsClosed {z : ℂ | z.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
  have h4 : IsClosed {z : ℂ | z.re ≤ z.re ^ 2 + z.im ^ 2} :=
    isClosed_le Complex.continuous_re ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2))
  exact closure_minimal (fun z (hz : z ∈ bigC) => And.intro hz.1.le (And.intro hz.2.1.le (And.intro hz.2.2.1.le hz.2.2.2.le)))
    (h1.inter (h2.inter (h3.inter h4))) h

/-- A frontier point of a slice of `bigC` is a point of its closure outside it. -/
theorem frontier_slice {g : ℝ → ℂ} (hg : Continuous g) {t : ℝ} (ht : t ∈ frontier (g ⁻¹' bigC)) :
    g t ∈ closure bigC ∧ g t ∉ bigC := by
  have h1 := hg.frontier_preimage_subset bigC ht
  rw [isOpen_bigC.frontier_eq] at h1
  exact h1

theorem zero_of_frontier {F : ℂ → ℂ} (hw : BigWalls F) (hF : ∀ z : ℂ, z.im ≤ 0 → F z = 0) {z : ℂ}
    (h : z ∈ closure bigC ∧ z ∉ bigC) : F z = 0 := by
  rcases le_or_gt z.im 0 with hy | hy
  · exact hF z hy
  obtain ⟨-, h1, h2, h3⟩ := closed_of_closure h.1
  refine hw z hy ⟨h1, h2, h3, ?_⟩
  by_contra hn
  push Not at hn
  exact h.2 ⟨hy, lt_of_le_of_ne h1 (Ne.symm hn.1), lt_of_le_of_ne h2 hn.2.1, lt_of_le_of_ne h3 hn.2.2⟩

theorem finite_x (y : ℝ) : {x : ℝ | x = 0 ∨ x = 1 ∨ x = x ^ 2 + y ^ 2}.Finite := by
  have h : {x : ℝ | x = x ^ 2 + y ^ 2} ⊆ {1 / 2 + √(1 / 4 - y ^ 2), 1 / 2 - √(1 / 4 - y ^ 2)} := by
    intro x hx
    have hx : x = x ^ 2 + y ^ 2 := hx
    have h1 : (x - 1 / 2) ^ 2 = 1 / 4 - y ^ 2 := by linarith [hx, sq_nonneg x, show (x - 1 / 2) ^ 2 = x ^ 2 - x + 1 / 4 by ring]
    have h2 : √(1 / 4 - y ^ 2) = |x - 1 / 2| := by rw [← h1, Real.sqrt_sq_eq_abs]
    rw [h2]
    rcases abs_cases (x - 1 / 2) with ⟨h3, -⟩ | ⟨h3, -⟩
    · left; rw [h3]; ring
    · right; show x = _; rw [h3]; ring
  have h2 := (Set.toFinite ({1 / 2 + √(1 / 4 - y ^ 2), 1 / 2 - √(1 / 4 - y ^ 2)} : Set ℝ)).subset h
  exact (finite_singleton 0).union ((finite_singleton 1).union h2)

theorem finite_y (x : ℝ) : {y : ℝ | y = 0 ∨ x = x ^ 2 + y ^ 2}.Finite := by
  have h : {y : ℝ | x = x ^ 2 + y ^ 2} ⊆ {√(x - x ^ 2), -√(x - x ^ 2)} := by
    intro y hy
    have hy : x = x ^ 2 + y ^ 2 := hy
    have h2 : √(x - x ^ 2) = |y| := by rw [show x - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rw [h2]
    rcases abs_cases y with ⟨h3, -⟩ | ⟨h3, -⟩
    · left; exact h3.symm
    · right; show y = _; rw [h3]; ring
  exact (finite_singleton 0).union ((Set.toFinite _).subset h)

section

variable {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (hs : HasCompactSupport F) (h0 : ∀ z : ℂ, z.im ≤ 0 → F z = 0) (hw : BigWalls F)

include hF

theorem continuous_fderiv_apply (v : ℂ) : Continuous fun z => fderiv ℝ F z v :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

include hs

omit hF in
theorem compactSupport_fderiv_apply (v : ℂ) : HasCompactSupport fun z => fderiv ℝ F z v :=
  (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl

theorem integrable_plane (v : ℂ) : Integrable (fun p : ℝ × ℝ => bigC.indicator (fun z => fderiv ℝ F z v) (p.1 + p.2 * Complex.I))
    (volume.prod volume) := by
  have h1 : Integrable (bigC.indicator fun z => fderiv ℝ F z v) (volume : Measure ℂ) :=
    ((continuous_fderiv_apply hF v).integrable_of_hasCompactSupport (compactSupport_fderiv_apply hs v)).indicator
      isOpen_bigC.measurableSet
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm _).integrable_comp_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) (g := bigC.indicator fun z => fderiv ℝ F z v)
  have h3 := h2.2 h1
  refine h3.congr (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

include h0 hw

/-- **No boundary term in the direction `x`.** -/
theorem integral_dx : ∫ p : ℝ × ℝ, bigC.indicator (fun z => fderiv ℝ F z 1) (p.1 + p.2 * Complex.I) = 0 := by
  rw [Measure.volume_eq_prod, integral_prod_symm _ (integrable_plane hF hs 1)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  have hg : Continuous fun x : ℝ => (x + y * Complex.I : ℂ) := by fun_prop
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (x + y * Complex.I)) (fderiv ℝ F (x + y * Complex.I) 1) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => (x + y * Complex.I : ℂ)) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)
    exact ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt x h1
  have hcs : HasCompactSupport fun x : ℝ => F (x + y * Complex.I) := by
    refine hs.comp_isClosedEmbedding (g := fun x : ℝ => (x + y * Complex.I : ℂ)) ?_
    refine Isometry.isClosedEmbedding (Isometry.of_dist_eq fun a b => ?_)
    rw [dist_add_right, Complex.dist_of_im_eq (by simp)]
    simp
  have h := slice_zero (O := (fun x : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC) (isOpen_bigC.preimage hg)
    (((finite_x y).subset fun x hx => ?_).countable) hd ((continuous_fderiv_apply hF 1).comp hg) hcs
    fun x hx => zero_of_frontier hw h0 (frontier_slice hg hx)
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h
    by_cases hx : (x + y * Complex.I : ℂ) ∈ bigC
    · simp only [indicator_of_mem hx]; rw [indicator_of_mem (show x ∈ (fun x : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC from hx)]
    · simp only [indicator_of_notMem hx]; rw [indicator_of_notMem (show x ∉ (fun x : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC from hx)]
  · obtain ⟨h1, h2⟩ := frontier_slice hg hx
    obtain ⟨a, b, c, d⟩ := closed_of_closure h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at a b c d
    by_contra hn
    simp only [mem_ofPred_eq, not_or] at hn
    -- if `y = 0` the slice is empty, so its frontier is too
    rcases a.eq_or_lt with ha | ha
    · have he : (fun x : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu => ?_
        have := hu.1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
          mul_zero, add_zero, zero_add] at this
        linarith
      rw [he, frontier_empty] at hx
      exact hx
    · refine h2 ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
          mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      · exact ha
      · exact lt_of_le_of_ne b (Ne.symm hn.1)
      · exact lt_of_le_of_ne c hn.2.1
      · exact lt_of_le_of_ne d hn.2.2

/-- **No boundary term in the direction `y`.** -/
theorem integral_dy : ∫ p : ℝ × ℝ, bigC.indicator (fun z => fderiv ℝ F z Complex.I) (p.1 + p.2 * Complex.I) = 0 := by
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_plane hF hs Complex.I)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have hg : Continuous fun y : ℝ => (x + y * Complex.I : ℂ) := by fun_prop
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => F (x + y * Complex.I)) (fderiv ℝ F (x + y * Complex.I) Complex.I) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (x + y * Complex.I : ℂ)) Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
    exact ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt y h1
  have hcs : HasCompactSupport fun y : ℝ => F (x + y * Complex.I) := by
    refine hs.comp_isClosedEmbedding (g := fun y : ℝ => (x + y * Complex.I : ℂ)) ?_
    refine Isometry.isClosedEmbedding (Isometry.of_dist_eq fun a b => ?_)
    rw [dist_add_left, Complex.dist_of_re_eq (by simp)]
    simp
  have h := slice_zero (O := (fun y : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC) (isOpen_bigC.preimage hg)
    (((finite_y x).subset fun y hy => ?_).countable) hd ((continuous_fderiv_apply hF Complex.I).comp hg) hcs
    fun y hy => zero_of_frontier hw h0 (frontier_slice hg hy)
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h
    by_cases hy : (x + y * Complex.I : ℂ) ∈ bigC
    · simp only [indicator_of_mem hy]; rw [indicator_of_mem (show y ∈ (fun y : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC from hy)]
    · simp only [indicator_of_notMem hy]; rw [indicator_of_notMem (show y ∉ (fun y : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC from hy)]
  · obtain ⟨h1, h2⟩ := frontier_slice hg hy
    obtain ⟨a, b, c, d⟩ := closed_of_closure h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at a b c d
    by_contra hn
    simp only [mem_ofPred_eq, not_or] at hn
    have hy0 : 0 < y := lt_of_le_of_ne a (Ne.symm hn.1)
    by_cases hx01 : 0 < x ∧ x < 1
    · refine h2 ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
          mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      · exact hy0
      · exact hx01.1
      · exact hx01.2
      · exact lt_of_le_of_ne d hn.2
    · have he : (fun y : ℝ => (x + y * Complex.I : ℂ)) ⁻¹' bigC = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu => hx01 ?_
        obtain ⟨-, h3, h4, -⟩ := hu
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
          mul_one, sub_self, add_zero] at h3 h4
        exact ⟨h3, h4⟩
      rw [he, frontier_empty] at hy
      exact hy

end

end RH.GravityLaw.QuantumWalls
