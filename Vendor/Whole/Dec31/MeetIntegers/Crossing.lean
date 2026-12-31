import Vendor.Whole.Dec31.MeetIntegers.PrimeMeasure
import Vendor.Whole.Dec31.MeetIntegers.Orbits
import Vendor.Whole.Dec27.SyntheticRR.Unconditional

/-!
# The length where two pieces of the integers cross is OpenAI's Riemann–Roch form, polarised

Tom, 2026-12-31: "Match them".

constantterm/gln: for `ψ`, `ψ'` smooth with compact support, `ψ` to the left of `ψ'`, the sheaf that the two pieces `K(ψ)`, `K(ψ')` span has length `∫ (∫ e^σ ψ(σ) ψ'(σ + ξ) dσ) d(primeMeasure)(ξ)` (`Curve.Zeros.crossing`; `meetLen` here).

OpenAI, on the tree's surface (`RH.SyntheticRR`, WeilLength): the seam `p` has `χ(p) = P(0) P(1) − ½ Σ_ρ m_ρ |P(ρ)|²` at pole bounds of width zero, `P` its Laplace transform; for `p = e^{−t/2} g`, `g` a window, it is `M₀² − ½ W(g)`, `W` the tree's Weil form.

* `meet_isPos`, `laplace_meet`: `ξ ↦ ∫ e^σ ψ(σ) ψ'(σ + ξ) dσ` is a test function on `ξ > 0`, with transform `P_ψ(1 − z) P_ψ'(z)`.
* `meetLen_eq_zeros`: so by `explicit_primeMeasure` their length is `P(1) P'(0) + P(0) P'(1) − Σ_ρ m_ρ P(1 − ρ) P'(ρ)`.
* **`meetLen_eq_polar`**: that is `χ(ψ + ψ') − χ(ψ) − χ(ψ')`, OpenAI's Euler characteristics: the length of the crossing is what `χ` gains when the two pieces are put together.

* **`meetLen_eq_polar_unconditional`**: with OpenAI's cohomology supplied (`RH.SyntheticRR.exists_cohomology`), no hypothesis.
* `meetLen_eq_places`: the length is one term for each place: the density of the infinite place, and `Λ(n)` times the overlap at distance `log n`, which is `log p` for each turn round the closed orbit of `p` (`Orbits.lean`).

The two geometries are not mapped to each other. Their length enters as the formula they prove for it, and what is proved is that the formula is OpenAI's form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Filter Topology Set ConnesRZ RH.Plans.FillM3M7 RH.SyntheticRR
open CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open scoped ContDiff ComplexConjugate

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-- Two pieces, the first to the left of the second. -/
structure Apart2 (ψ ψ' : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  smooth' : ContDiff ℝ ∞ ψ'
  compact : HasCompactSupport ψ
  compact' : HasCompactSupport ψ'
  lt : ∀ x ∈ tsupport ψ, ∀ y ∈ tsupport ψ', x < y

/-- How the two pieces overlap at distance `ξ`. -/
def meetAt (ψ ψ' : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ σ, Real.exp σ * ψ σ * ψ' (σ + ξ)

/-- **Their length of the crossing** (the right side of `Curve.Zeros.crossing`). -/
def meetLen (ψ ψ' : ℝ → ℝ) : ℝ := ∫ ξ, meetAt ψ ψ' ξ ∂primeMeasure

variable {ψ ψ' : ℝ → ℝ}

/-- The second piece, weighted. -/
def right (ψ' : ℝ → ℝ) : ℝ → ℝ := fun t => ψ' t * Real.exp (1 / 2 * t)

/-- The first piece, turned round and weighted. -/
def left (ψ : ℝ → ℝ) : ℝ → ℝ := fun t => Real.exp (-t) * ψ (-t) * Real.exp (1 / 2 * t)

theorem meet_conv (ψ ψ' : ℝ → ℝ) (ξ : ℝ) : ConnesRZ.conv (ofR (right ψ')) (ofR (left ψ)) ξ = ((meetAt ψ ψ' ξ * Real.exp (1 / 2 * ξ) : ℝ) : ℂ) := by
  have h1 : ConnesRZ.conv (ofR (right ψ')) (ofR (left ψ)) ξ = ((∫ s, right ψ' s * left ψ (ξ - s) : ℝ) : ℂ) := by
    rw [ConnesRZ.conv, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp [ofR]
  rw [h1, meetAt, ← integral_mul_const, ← integral_add_right_eq_self (fun s => right ψ' s * left ψ (ξ - s)) ξ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [right, left]
  rw [show ξ - (σ + ξ) = -σ by ring, neg_neg]
  have e : Real.exp (1 / 2 * (σ + ξ)) * Real.exp (1 / 2 * -σ) = Real.exp (1 / 2 * ξ) := by rw [← Real.exp_add]; congr 1; ring
  linear_combination (ψ' (σ + ξ) * Real.exp σ * ψ σ) * e

namespace Apart2

variable (H : Apart2 ψ ψ')
include H

theorem right_smooth : ContDiff ℝ ∞ (right ψ') := H.smooth'.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem left_smooth : ContDiff ℝ ∞ (left ψ) := ((Real.contDiff_exp.comp contDiff_neg).mul (H.smooth.comp contDiff_neg)).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem right_compact : HasCompactSupport (right ψ') := H.compact'.mul_right

theorem left_compact : HasCompactSupport (left ψ) := ((H.compact.comp_homeomorph (Homeomorph.neg ℝ)).mul_left).mul_right

/-- The overlap is a test function on `ξ > 0`. -/
theorem meet_isPos : IsPos (meetAt ψ ψ') := by
  have hsupp : Function.support (meetAt ψ ψ') ⊆ (fun q : ℝ × ℝ => q.2 - q.1) '' (tsupport ψ ×ˢ tsupport ψ') := fun ξ hξ => by
    by_contra hn
    refine hξ (integral_eq_zero_of_ae (Eventually.of_forall fun σ => ?_))
    by_cases h1 : σ ∈ tsupport ψ
    · by_cases h2 : σ + ξ ∈ tsupport ψ'
      · exact absurd ⟨(σ, σ + ξ), ⟨h1, h2⟩, by simp⟩ hn
      · simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  have hK : IsCompact ((fun q : ℝ × ℝ => q.2 - q.1) '' (tsupport ψ ×ˢ tsupport ψ')) := (H.compact.prod H.compact').image (by fun_prop)
  have hts : tsupport (meetAt ψ ψ') ⊆ (fun q : ℝ × ℝ => q.2 - q.1) '' (tsupport ψ ×ˢ tsupport ψ') := closure_minimal hsupp hK.isClosed
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
  · have h1 : ContDiff ℝ ∞ (MeasureTheory.convolution (right ψ') (left ψ) (ContinuousLinearMap.mul ℝ ℝ) volume) :=
      H.left_compact.contDiff_convolution_right _ (H.right_smooth.continuous.locallyIntegrable) H.left_smooth
    have h2 : meetAt ψ ψ' = fun ξ => MeasureTheory.convolution (right ψ') (left ψ) (ContinuousLinearMap.mul ℝ ℝ) volume ξ * Real.exp (-(1 / 2 * ξ)) := by
      funext ξ
      have h3 : ((MeasureTheory.convolution (right ψ') (left ψ) (ContinuousLinearMap.mul ℝ ℝ) volume ξ : ℝ) : ℂ) = ((meetAt ψ ψ' ξ * Real.exp (1 / 2 * ξ) : ℝ) : ℂ) := by
        rw [← meet_conv, ConnesRZ.conv, MeasureTheory.convolution, ← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp [ofR]
      rw [Complex.ofReal_injective h3, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h2]
    exact h1.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact sub_pos.2 (H.lt x hx y hy)

/-- Its transform is the product of the two. -/
theorem laplace_meet (z : ℂ) : ∫ ξ : ℝ, (meetAt ψ ψ' ξ : ℂ) * Complex.exp (z * ξ) = Spectral.laplace ψ (1 - z) * Spectral.laplace ψ' z := by
  rw [← mellin_shift, ← funext (meet_conv ψ ψ'),
    mellinHat_conv (ofR_cont H.right_smooth.continuous) (ofR_cs H.right_compact) (ofR_cont H.left_smooth.continuous) (ofR_cs H.left_compact), mul_comm]
  congr 1
  · rw [mellinHat, ← integral_neg_eq_self, Spectral.laplace]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ofR, left, neg_neg]
    push_cast
    have e : Complex.exp (t : ℂ) * Complex.exp (1 / 2 * -(t : ℂ)) * Complex.exp ((z - 1 / 2) * -(t : ℂ)) = Complex.exp ((1 - z) * t) := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (ψ t : ℂ) * e
  · rw [mellinHat, Spectral.laplace]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ofR, right]
    push_cast
    have e : Complex.exp (1 / 2 * (t : ℂ)) * Complex.exp ((z - 1 / 2) * t) = Complex.exp (z * t) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination (ψ' t : ℂ) * e

end Apart2

theorem laplace_zero (p : ℝ → ℝ) : Spectral.laplace p 0 = Spectral.p0 p := by simp [Spectral.laplace, Spectral.p0, integral_complex_ofReal]

theorem laplace_one (p : ℝ → ℝ) : Spectral.laplace p 1 = Spectral.p1 p := by
  rw [Spectral.laplace, Spectral.p1, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only; push_cast; rw [one_mul]

/-- **Their length, over the zeros.** -/
theorem meetLen_eq_zeros (H : Apart2 ψ ψ') : HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * (Spectral.laplace ψ (1 - ρ.1) * Spectral.laplace ψ' ρ.1))
    ((Spectral.p1 ψ * Spectral.p0 ψ' + Spectral.p0 ψ * Spectral.p1 ψ' - meetLen ψ ψ' : ℝ) : ℂ) := by
  have h1 := explicit_primeMeasure H.meet_isPos
  simp only [H.laplace_meet] at h1
  have e0 : ((∫ ξ, meetAt ψ ψ' ξ : ℝ) : ℂ) = ((Spectral.p1 ψ * Spectral.p0 ψ' : ℝ) : ℂ) := by
    have := H.laplace_meet 0
    rw [sub_zero, laplace_one, laplace_zero] at this
    rw [Complex.ofReal_mul, ← this, ← integral_complex_ofReal]
    simp
  have e1 : ((∫ ξ, Real.exp ξ * meetAt ψ ψ' ξ : ℝ) : ℂ) = ((Spectral.p0 ψ * Spectral.p1 ψ' : ℝ) : ℂ) := by
    have := H.laplace_meet 1
    rw [sub_self, laplace_one, laplace_zero] at this
    rw [Complex.ofReal_mul, ← this, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only; push_cast; rw [one_mul, mul_comm]
  rw [Complex.ofReal_injective e0, Complex.ofReal_injective e1] at h1
  exact h1

theorem laplace_conj (p : ℝ → ℝ) (z : ℂ) : Spectral.laplace p (conj z) = conj (Spectral.laplace p z) := by
  rw [Spectral.laplace, Spectral.laplace, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]

/-- **The length of the crossing is OpenAI's Euler characteristic, polarised**: at pole bounds of width zero, `χ(ψ + ψ') − χ(ψ) − χ(ψ') = ∫∫ e^σ ψ(σ) ψ'(σ + ξ) dσ d(primeMeasure)`. -/
theorem meetLen_eq_polar {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)] [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C] {R : Cohomology C}
    (hZ : Spectral.Zeta w R) (H : Apart2 ψ ψ') : ∃ s s₁ s₂ : Seam, Spectral.Carries (fun t => ψ t + ψ' t) s ∧ Spectral.Carries ψ s₁ ∧ Spectral.Carries ψ' s₂ ∧
      ∀ A B : Pole, w.width A = 0 → w.width B = 0 → chi R (pair A B (-s)) - chi R (pair A B (-s₁)) - chi R (pair A B (-s₂)) = meetLen ψ ψ' := by
  obtain ⟨hi₁, -, -, s₁, hs₁, c₁, hc₁, h₁⟩ := hZ.intro_formula ψ H.smooth H.compact
  obtain ⟨hi₂, -, -, s₂, hs₂, c₂, hc₂, h₂⟩ := hZ.intro_formula ψ' H.smooth' H.compact'
  obtain ⟨-, h0, h1, s, hs, c, hc, h⟩ := hZ.intro_formula (fun t => ψ t + ψ' t) (H.smooth.add H.smooth') (H.compact.add H.compact')
  have hadd : ∀ z, Spectral.laplace (fun t => ψ t + ψ' t) z = Spectral.laplace ψ z + Spectral.laplace ψ' z := fun z => by
    rw [Spectral.laplace, Spectral.laplace, Spectral.laplace, ← integral_add (hi₁ z) (hi₂ z)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; push_cast; ring
  have hp0 : Spectral.p0 (fun t => ψ t + ψ' t) = Spectral.p0 ψ + Spectral.p0 ψ' := by
    have := hadd 0
    rw [laplace_zero, laplace_zero, laplace_zero] at this; exact_mod_cast this
  have hp1 : Spectral.p1 (fun t => ψ t + ψ' t) = Spectral.p1 ψ + Spectral.p1 ψ' := by
    have := hadd 1
    rw [laplace_one, laplace_one, laplace_one] at this; exact_mod_cast this
  have hz := Complex.hasSum_re ((zerosEquiv hZ).hasSum_iff.2 (meetLen_eq_zeros H))
  rw [Complex.ofReal_re] at hz
  have hpol : c = c₁ + c₂ + 2 * (Spectral.p1 ψ * Spectral.p0 ψ' + Spectral.p0 ψ * Spectral.p1 ψ' - meetLen ψ ψ') := by
    refine hc.unique (((hc₁.add hc₂).add (hz.mul_left 2)).congr_fun fun z => ?_)
    have hre := (hZ.zeros_spec z).1
    have h1z : (1 : ℂ) - z.val = conj z.val := by
      apply Complex.ext
      · simp [hre]; norm_num
      · simp
    simp only [Function.comp_apply, zerosEquiv, Equiv.subtypeEquivRight_apply_coe]
    rw [h1z, laplace_conj, hadd, show (zeroMult z.val : ℂ) = ((Spectral.multiplicity z : ℝ) : ℂ) by simp [zeroMult, Spectral.multiplicity], Complex.re_ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have e : (Spectral.laplace ψ z.val * conj (Spectral.laplace ψ' z.val)).re = (conj (Spectral.laplace ψ z.val) * Spectral.laplace ψ' z.val).re := by simp
    rw [e]; ring
  refine ⟨s, s₁, s₂, hs, hs₁, hs₂, fun A B hA hB => ?_⟩
  rw [(h A B).1, (h₁ A B).1, (h₂ A B).1, hA, hB, hp0, hp1, hpol]
  ring

/-- **The same with OpenAI's cohomology supplied**: no hypothesis. `RiemannRoch` is carried beside it, as in `RH.SyntheticRR`. -/
theorem meetLen_eq_polar_unconditional : ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms) (R : Cohomology A.C), RiemannRoch w A.W R ∧
    ∀ ψ ψ' : ℝ → ℝ, Apart2 ψ ψ' → ∃ s s₁ s₂ : Seam, Spectral.Carries (fun t => ψ t + ψ' t) s ∧ Spectral.Carries ψ s₁ ∧ Spectral.Carries ψ' s₂ ∧
      ∀ P Q : Pole, w.width P = 0 → w.width Q = 0 → chi R (pair P Q (-s)) - chi R (pair P Q (-s₁)) - chi R (pair P Q (-s₂)) = meetLen ψ ψ' := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun _ _ H => meetLen_eq_polar hZ H⟩

/-- **One term for each place.** -/
theorem meetLen_eq_places (H : Apart2 ψ ψ') : meetLen ψ ψ' = (∫ ξ in Ioi (0 : ℝ), (1 - Real.exp (-2 * ξ))⁻¹ * meetAt ψ ψ' ξ) + ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * meetAt ψ ψ' (Real.log n) :=
  integral_primeMeasure H.meet_isPos

/-- The `k`-th turn round the closed orbit of `p` weighs its length `log p`, at distance `k log p`. -/
theorem turn_weight (p : Nat.Primes) {k : ℕ} (hk : k ≠ 0) (f : ℝ → ℝ) : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ k) * f (Real.log ((p : ℕ) ^ k : ℕ)) = primes.len p * f (k * primes.len p) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime p.2, Nat.cast_pow, Real.log_pow]; rfl

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.meetLen_eq_zeros
#print axioms RH.MeetIntegers.meetLen_eq_polar
#print axioms RH.MeetIntegers.meetLen_eq_polar_unconditional
#print axioms RH.MeetIntegers.meetLen_eq_places
#print axioms RH.MeetIntegers.turn_weight
