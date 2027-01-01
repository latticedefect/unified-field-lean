import Vendor.Whole.Dec31.MeetIntegers.Translate
import Theorems.Thm_RH_P2M_ConnesRZ_explicit_formula
import Vendor.P2M.Theorems.Thm_ConnesRZ_mellinHat_conv_starInv_critical
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_completedZeta_zeros_strip

/-!
# The geometric side for every test function

Tom, 2026-12-31: "give the geometric side for non-even functions".

`Translate.lean` extended the Weil form to any smooth `f` of compact support as `‖toF f‖² = Σ m_ρ |f̂(γ_ρ)|²`, a sum over the zeros. Here is the other side, in the primes.

Let `g = f ⋆ f*`, `g(t) = ∫ f(s) f(s − t) ds`: how much `f` overlaps its own translate by `t` (`overlap`). It is a test function, even when `f` is not.

* **`geometric_side`**: `‖toF f‖² = W(g)`, where `W` is the Weil distribution of the tree's explicit formula (`ConnesRZ.weilDistribution`): the two poles `ĝ(0) + ĝ(1)`, less the primes `Σ Λ(n) n^{−½} (g(log n) + g(−log n))`, plus the infinite place. At the prime power `n` the form reads how much `f` overlaps itself moved by `log n`, the length of a return of the line (`returns_are`).
* `overlap_eq`: `g(t) = ∫ f(s) f(s − t) ds`.
* `overlap_translate`: moving `f` along the line does not change `g`: the geometric side is translation invariant too, as the zero side was.
* `mult_eq_zeroMult`: the multiplicity used by the Hilbert space (the divisor of `ξ`) is the order of the zero of `ζ`, in the strip. `ξ(s) = s(s − 1)/2 · Λ(s)`, whose factor does not vanish there.

From `ConnesRZ.explicit_formula` (accepted on Prove2me, vendored) and `ConnesRZ.mellinHat_conv_starInv_critical`, with the proved RH putting every zero on the line.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set Filter Topology Complex
open RH.SorryFill.TowerLimitClosed (eq_half_add)

/-! ## 1. The multiplicities agree -/

theorem xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) : RiemannHypothesis.Xi.xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [RiemannHypothesis.Xi.xi, completedRiemannZeta_eq]
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  field_simp
  ring

theorem order_xi_eq {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : analyticOrderAt RiemannHypothesis.Xi.xi ρ = analyticOrderAt riemannZeta ρ := by
  have hs0 : ρ ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
  have hU : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} := isOpen_ne.inter isOpen_ne
  have hΛ : AnalyticAt ℂ completedRiemannZeta ρ :=
    DifferentiableOn.analyticAt (fun z hz => (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt) (hU.mem_nhds ⟨hs0, hs1⟩)
  have hp : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ := by fun_prop
  have hev : RiemannHypothesis.Xi.xi =ᶠ[𝓝 ρ] fun s => s * (s - 1) / 2 * completedRiemannZeta s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs0, isOpen_compl_singleton.mem_nhds hs1] with s h0 h1 using xi_eq s h0 h1
  rw [analyticOrderAt_congr hev, show (fun s => s * (s - 1) / 2 * completedRiemannZeta s) = (fun s : ℂ => s * (s - 1) / 2) * completedRiemannZeta from rfl, analyticOrderAt_mul hp hΛ, (Zeta23.WeilEF.completedZeta_zeros_strip h0 h1).2]
  have hne : (fun s : ℂ => s * (s - 1) / 2) ρ ≠ 0 := by
    simp only; exact div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.2 hs1)) two_ne_zero
  rw [hp.analyticOrderAt_eq_zero.2 hne, zero_add]

/-- **The multiplicity of the Hilbert space is the order of the zero of `ζ`.** -/
theorem mult_eq_zeroMult (ρ : Z) : mult ρ = (ConnesRZ.zeroMult ρ.val : ℝ) := by
  have hstrip := (RiemannHypothesis.Xi.xi_zero_iff ρ.val).1 ρ.property
  have hA : AnalyticAt ℂ RiemannHypothesis.Xi.xi ρ.val := RiemannHypothesis.Xi.xi_differentiable.analyticAt _
  have hmero : MeromorphicOn RiemannHypothesis.Xi.xi (Set.univ : Set ℂ) := fun w _ => (RiemannHypothesis.Xi.xi_differentiable.analyticAt w).meromorphicAt
  have ho := order_xi_eq hstrip.2.1 hstrip.2.2
  have hfin : analyticOrderAt RiemannHypothesis.Xi.xi ρ.val ≠ ⊤ := RiemannHypothesis.Xi.xi_analyticOrderAt_ne_top _
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hd : RiemannHypothesis.Xi.xiDivisor ρ.val = (n : ℤ) := by
    unfold RiemannHypothesis.Xi.xiDivisor
    rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ _), hA.meromorphicOrderAt_eq, ← hn]; rfl
  have hz : ConnesRZ.zeroMult ρ.val = n := by
    rw [ConnesRZ.zeroMult, analyticOrderNatAt, ← ho, ← hn]; rfl
  rw [mult, hd, hz]; push_cast; rfl

/-! ## 2. The overlap of a test function with itself -/

/-- A test function as a complex function. -/
def cf (f : ℝ → ℝ) : ℝ → ℂ := fun w => (f w : ℂ)

theorem IsTest.toConnes {f : ℝ → ℝ} (hf : IsTest f) : ConnesRZ.IsTest (cf f) :=
  ⟨Complex.ofRealCLM.contDiff.comp hf.smooth, hf.compact.comp_left Complex.ofReal_zero⟩

theorem isTest_starInv {g : ℝ → ℂ} (hg : ConnesRZ.IsTest g) : ConnesRZ.IsTest (ConnesRZ.starInv g) := by
  refine ⟨(Complex.conjCLE.contDiff.comp hg.1).comp contDiff_neg, ?_⟩
  have h := (hg.2.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := starRingEnd ℂ) (map_zero _)
  exact h

theorem isTest_conv {g₁ g₂ : ℝ → ℂ} (h₁ : ConnesRZ.IsTest g₁) (h₂ : ConnesRZ.IsTest g₂) : ConnesRZ.IsTest (ConnesRZ.conv g₁ g₂) := by
  change ConnesRZ.IsTest (convolution g₁ g₂ (ContinuousLinearMap.mul ℝ ℂ) volume)
  refine ⟨?_, HasCompactSupport.convolution _ h₁.2 h₂.2⟩
  exact HasCompactSupport.contDiff_convolution_right (n := (⊤ : ℕ∞)) _ h₂.2 (h₁.1.continuous.locallyIntegrable) h₂.1

/-- **The overlap**: `g(t) = ∫ f(s) f(s − t) ds`, how much `f` overlaps its translate by `t`. -/
def overlap (f : ℝ → ℝ) : ℝ → ℂ := ConnesRZ.conv (cf f) (ConnesRZ.starInv (cf f))

theorem overlap_eq (f : ℝ → ℝ) (t : ℝ) : overlap f t = ((∫ s, f s * f (s - t) : ℝ) : ℂ) := by
  rw [overlap, ConnesRZ.conv, ← integral_complex_ofReal]
  congr 1; funext s
  simp [ConnesRZ.starInv, cf, neg_sub]

theorem overlap_isTest {f : ℝ → ℝ} (hf : IsTest f) : ConnesRZ.IsTest (overlap f) := isTest_conv hf.toConnes (isTest_starInv hf.toConnes)

/-- **Moving `f` along the line does not change its overlap.** -/
theorem overlap_translate (f : ℝ → ℝ) (a : ℝ) : overlap (fun w => f (w - a)) = overlap f := by
  funext t
  rw [overlap_eq, overlap_eq]
  congr 1
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun s => f s * f (s - t)) a
  rw [← h]; congr 1; funext s; ring_nf

theorem mellinHat_critical (f : ℝ → ℝ) (r : ℝ) : ConnesRZ.mellinHat (cf f) (1 / 2 + I * r) = fr f r := by
  rw [ConnesRZ.mellinHat, fr]
  congr 1; funext t
  simp only [cf, add_sub_cancel_left]; push_cast; ring_nf

/-! ## 3. The geometric side -/

/-- The zeros of `ξ` are the critical zeros of `ζ`. -/
def zerosEquiv : Z ≃ {s : ℂ // ConnesRZ.IsCriticalZero s} where
  toFun u := ⟨u.val, (RiemannHypothesis.Xi.xi_zero_iff u.val).1 u.property⟩
  invFun s := ⟨s.val, (RiemannHypothesis.Xi.xi_zero_iff s.val).2 s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The geometric side for every test function**: `‖toF f‖²` is the Weil distribution of the overlap of `f` with itself: the poles, less the primes, plus the infinite place. -/
theorem geometric_side {f : ℝ → ℝ} (hf : IsTest f) : ((‖toF hf‖ ^ 2 : ℝ) : ℂ) = ConnesRZ.weilDistribution (overlap f) := by
  have hE := RH.P2M.ConnesRZ.explicit_formula (overlap f) (overlap_isTest hf)
  have hE' := (zerosEquiv.hasSum_iff).2 hE
  have hterm : ∀ u : Z, (ConnesRZ.zeroMult (zerosEquiv u).1 : ℂ) * ConnesRZ.mellinHat (overlap f) (zerosEquiv u).1 = ((‖toF hf u‖ ^ (2 : ℝ) : ℝ) : ℂ) := fun u => by
    have e : (zerosEquiv u).1 = 1 / 2 + I * (ord u : ℂ) := by
      show u.val = _
      rw [eq_half_add u]; simp only [ord]; ring
    have em : (ConnesRZ.zeroMult (zerosEquiv u).1 : ℂ) = ((mult u : ℝ) : ℂ) := by
      rw [mult_eq_zeroMult]; push_cast; rfl
    rw [em, e, overlap, ConnesRZ.mellinHat_conv_starInv_critical _ hf.toConnes, mellinHat_critical, toF_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, mul_pow, Real.sq_sqrt (mult_pos u).le]
    push_cast; ring
  have hE2 : HasSum (fun u : Z => ((‖toF hf u‖ ^ (2 : ℝ) : ℝ) : ℂ)) (ConnesRZ.weilDistribution (overlap f)) := by
    convert hE' using 1; funext u; exact (hterm u).symm
  have hR : HasSum (fun u : Z => ‖toF hf u‖ ^ (2 : ℝ)) (‖toF hf‖ ^ 2) := by
    have := (toFFun_summable hf).hasSum
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (toF hf)
    rw [two_toReal, Real.rpow_two] at h2
    rw [h2]; exact this
  exact (Complex.hasSum_ofReal.2 hR).unique hE2

/-- **The same, written out.** -/
theorem geometric_side_explicit {f : ℝ → ℝ} (hf : IsTest f) : ((‖toF hf‖ ^ 2 : ℝ) : ℂ) =
    ConnesRZ.mellinHat (overlap f) 0 + ConnesRZ.mellinHat (overlap f) 1 - ConnesRZ.primeSum (overlap f) + ConnesRZ.archTerm (overlap f) :=
  geometric_side hf

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.mult_eq_zeroMult
#print axioms RH.MeetIntegers.overlap_eq
#print axioms RH.MeetIntegers.overlap_translate
#print axioms RH.MeetIntegers.geometric_side
#print axioms RH.MeetIntegers.geometric_side_explicit
