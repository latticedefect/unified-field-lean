import YmGapWick.LetterCoupling
import Vendor.Whole.Nov17.YmGapNewer.ZeroPair

/-!
# The class step of ym_gap, at this pin

ym_gap's class models (`ClassTimeModel`, `ClassBlockModel`, `.lake/ym_gap/YMGap/ClassClock.lean`) speak of one operator: from a
lattice class go to one of its `q + 1` half-step sublattices and carry a holonomy through one normalised kinetic step
(`holonomyStep`, `.lake/ym_gap/YMGap/ClassHolonomy.lean:434`). This module brings that operator and its contraction into the
build, so that the open inputs about it can be compared here.

**Every declaration below is ym_gap's, statement and proof as they stand there** (sources: `.lake/ym_gap/YMGap/KineticDoeblin.lean`,
`ClassHolonomy.lean`, `ClassClock.lean`), in the namespace `RH.YmGapSupplied`. Nothing here is new. Used by name from the build:
the one-link weight `YangMills.LatticeLetter.linkWeight`, `linkZ` (`Ports/OpenaiYm/YmGapWick/LatticeLetter.lean`), the gauge group
`YM.Gauge` with its Haar measure (OpenAI's), `YangMills.HalfStepFamily` (`Definitions/Def_U64_LatticeClasses.lean`), and
`YangMills.HalfStepFamily.contracts`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YmGapSupplied

open MeasureTheory YM Finset YangMills
open YangMills.LatticeLetter YangMills.LetterCoupling
open scoped BigOperators

/-- A real quadratic `C − 2tB + t²A` that is nonnegative for every `t`, with `A ≥ 0`, has `B² ≤ A C`. -/
lemma sq_le_mul_of_quadratic_nonneg {A B C : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ C - 2 * t * B + t ^ 2 * A) : B ^ 2 ≤ A * C := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB : B = 0 := by
      by_contra hB
      have h1 := h ((C + 1) / (2 * B))
      rw [← hA0] at h1
      have e : C - 2 * ((C + 1) / (2 * B)) * B + ((C + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp
        ring
      linarith
    rw [hB, ← hA0]
    simp
  · have h1 := h (B / A)
    have e : C - 2 * (B / A) * B + (B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp
      ring
    rw [e] at h1
    have h2 : B ^ 2 / A ≤ C := by linarith
    rw [div_le_iff₀ hApos] at h2
    linarith

variable (G : Gauge)

/-- **Cauchy–Schwarz against a nonnegative weight on the link.** -/
lemma weighted_cs {m f : G.El → ℝ} (hm : Continuous m) (hf : Continuous f) (hm0 : ∀ y, 0 ≤ m y) :
    (∫ y, m y * f y ∂G.probHaar) ^ 2 ≤
      (∫ y, m y ∂G.probHaar) * ∫ y, m y * f y ^ 2 ∂G.probHaar := by
  have im := integrable_of_continuous G hm
  have imf := integrable_of_continuous G (hm.mul hf)
  have imf2 := integrable_of_continuous G (hm.mul (hf.pow 2))
  refine sq_le_mul_of_quadratic_nonneg (integral_nonneg hm0) fun t => ?_
  have e : ∫ y, m y * (f y - t) ^ 2 ∂G.probHaar =
      (∫ y, m y * f y ^ 2 ∂G.probHaar) - 2 * t * (∫ y, m y * f y ∂G.probHaar)
        + t ^ 2 * ∫ y, m y ∂G.probHaar := by
    have h1 : Integrable (fun y => m y * f y ^ 2) G.probHaar := imf2
    have h2 : Integrable (fun y => 2 * t * (m y * f y)) G.probHaar := imf.const_mul (2 * t)
    have h3 : Integrable (fun y => t ^ 2 * m y) G.probHaar := im.const_mul (t ^ 2)
    have e1 : (fun y => m y * (f y - t) ^ 2) =
        (fun y => m y * f y ^ 2) - (fun y => 2 * t * (m y * f y)) + fun y => t ^ 2 * m y := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [e1, integral_add' (h1.sub h2) h3, integral_sub' h1 h2, integral_const_mul, integral_const_mul]
  rw [← e]
  exact integral_nonneg fun y => mul_nonneg (hm0 y) (sq_nonneg _)

/-- **The one-link kinetic step** (not normalised): `(k f)(x) = ∫ w(x⁻¹ y) f(y) dy`. -/
def linkStep (β : ℝ) (f : G.El → ℝ) (x : G.El) : ℝ :=
  ∫ y, linkWeight G β (x⁻¹ * y) * f y ∂G.probHaar

lemma continuous_left (β : ℝ) (x : G.El) : Continuous fun y : G.El => linkWeight G β (x⁻¹ * y) :=
  (continuous_linkWeight G β).comp (by fun_prop)

lemma continuous_pair (β : ℝ) : Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) :=
  (continuous_linkWeight G β).comp (by fun_prop)

lemma continuous_right (β : ℝ) (y : G.El) : Continuous fun x : G.El => linkWeight G β (x⁻¹ * y) := by
  have h : Continuous fun x : G.El => x⁻¹ * y := continuous_inv.mul continuous_const
  exact Continuous.comp (g := linkWeight G β) (f := fun x : G.El => x⁻¹ * y) (continuous_linkWeight G β) h

/-- The kernel has mass `linkZ` in the second variable. -/
lemma integral_linkWeight_left (β : ℝ) (x : G.El) :
    ∫ y, linkWeight G β (x⁻¹ * y) ∂G.probHaar = linkZ G β :=
  integral_mul_left_eq_self (μ := G.probHaar) (fun y => linkWeight G β y) x⁻¹

/-- The kernel has mass `linkZ` in the first variable. -/
lemma integral_linkWeight_right (β : ℝ) (y : G.El) :
    ∫ x, linkWeight G β (x⁻¹ * y) ∂G.probHaar = linkZ G β := by
  have s1 := integral_inv_eq_self (fun x => linkWeight G β (x * y)) G.probHaar
  have s2 := integral_mul_right_eq_self (μ := G.probHaar) (fun x => linkWeight G β x) y
  exact s1.trans s2

/-- **Schur's test on the link.** A continuous nonnegative kernel with the same mass `A` in each variable has norm at
most `A` on square-integrable functions. -/
lemma kernel_sq_le {m : G.El × G.El → ℝ} (hm : Continuous m) (hm0 : ∀ p, 0 ≤ m p) {A : ℝ}
    (hA1 : ∀ x, ∫ y, m (x, y) ∂G.probHaar = A) (hA2 : ∀ y, ∫ x, m (x, y) ∂G.probHaar = A)
    {f : G.El → ℝ} (hf : Continuous f) :
    ∫ x, (∫ y, m (x, y) * f y ∂G.probHaar) ^ 2 ∂G.probHaar ≤ A ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar := by
  have hmx : ∀ x : G.El, Continuous fun y : G.El => m (x, y) := fun x =>
    Continuous.comp (g := m) (f := fun y : G.El => (x, y)) hm (by fun_prop)
  have hpt : ∀ x, (∫ y, m (x, y) * f y ∂G.probHaar) ^ 2 ≤ A * ∫ y, m (x, y) * f y ^ 2 ∂G.probHaar := by
    intro x
    rw [← hA1 x]
    exact weighted_cs G (hmx x) hf (fun y => hm0 _)
  have hFb0 : Continuous fun p : G.El × G.El => f p.2 := hf.comp continuous_snd
  have hFb : Continuous fun p : G.El × G.El => f p.2 ^ 2 := hFb0.pow 2
  have hFc : Continuous fun p : G.El × G.El => m p * f p.2 ^ 2 := hm.mul hFb
  have hFi := integrable_two G hFc
  have hinner : Integrable (fun x => ∫ y, m (x, y) * f y ^ 2 ∂G.probHaar) G.probHaar :=
    hFi.integral_prod_left
  have hin : ∀ y : G.El, ∫ x, m (x, y) * f y ^ 2 ∂G.probHaar = A * f y ^ 2 := by
    intro y
    rw [integral_mul_const, hA2]
  calc ∫ x, (∫ y, m (x, y) * f y ∂G.probHaar) ^ 2 ∂G.probHaar
      ≤ ∫ x, A * ∫ y, m (x, y) * f y ^ 2 ∂G.probHaar ∂G.probHaar :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) (hinner.const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = A * ∫ y, ∫ x, m (x, y) * f y ^ 2 ∂G.probHaar ∂G.probHaar := by
        rw [integral_const_mul, integral_integral_swap hFi]
    _ = A ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar := by
        simp_rw [hin]
        rw [integral_const_mul]
        ring

/-- The step multiplies a constant by `linkZ`: the constants are its vacuum. -/
theorem linkStep_const (β c : ℝ) (x : G.El) : linkStep G β (fun _ => c) x = linkZ G β * c := by
  unfold linkStep
  rw [integral_mul_const, integral_linkWeight_left]

/-- **The step has norm at most `linkZ`** on every continuous function. -/
theorem linkStep_sq_le_all (β : ℝ) {f : G.El → ℝ} (hf : Continuous f) :
    ∫ x, linkStep G β f x ^ 2 ∂G.probHaar ≤ linkZ G β ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar :=
  kernel_sq_le G (m := fun p => linkWeight G β (p.1⁻¹ * p.2)) (continuous_pair G β)
    (fun _ => (linkWeight_pos G β _).le) (fun x => integral_linkWeight_left G β x)
    (fun y => integral_linkWeight_right G β y) hf

lemma linkWeight_swap (β : ℝ) (x y : G.El) : linkWeight G β (y⁻¹ * x) = linkWeight G β (x⁻¹ * y) := by
  rw [← linkWeight_inv G β (x⁻¹ * y), mul_inv_rev, inv_inv]

/-- **The step is symmetric.** -/
theorem linkStep_symm (β : ℝ) {f g : G.El → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, g x * linkStep G β f x ∂G.probHaar = ∫ y, linkStep G β g y * f y ∂G.probHaar := by
  have hc1 : Continuous fun p : G.El × G.El => g p.1 := hg.comp continuous_fst
  have hc2 : Continuous fun p : G.El × G.El => f p.2 := hf.comp continuous_snd
  have hc : Continuous fun p : G.El × G.El => g p.1 * (linkWeight G β (p.1⁻¹ * p.2) * f p.2) :=
    hc1.mul ((continuous_pair G β).mul hc2)
  have hi := integrable_two G hc
  have e1 : (fun x => g x * linkStep G β f x) =
      fun x => ∫ y, g x * (linkWeight G β (x⁻¹ * y) * f y) ∂G.probHaar := by
    funext x
    exact (integral_const_mul _ _).symm
  have e2 : (fun y => linkStep G β g y * f y) =
      fun y => ∫ x, g x * (linkWeight G β (x⁻¹ * y) * f y) ∂G.probHaar := by
    funext y
    unfold linkStep
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show linkWeight G β (y⁻¹ * x) * g x * f y = g x * (linkWeight G β (x⁻¹ * y) * f y)
    rw [linkWeight_swap]
    ring
  rw [e1, e2]
  exact integral_integral_swap hi

/-- **Doeblin on one link.** For `β ≥ 0` and a continuous function of mean zero, the one-link kinetic step has
square norm at most `(linkZ − e^{−2β})²` times that of the function: the kernel has the floor `e^{−2β}`, and on
functions of mean zero only the part above the floor acts. -/
theorem linkStep_sq_le {β : ℝ} (hβ : 0 ≤ β) {f : G.El → ℝ} (hf : Continuous f)
    (h0 : ∫ y, f y ∂G.probHaar = 0) :
    ∫ x, linkStep G β f x ^ 2 ∂G.probHaar ≤
      (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar := by
  -- on mean-zero functions only the part of the kernel above its floor acts
  have hstep : ∀ x, linkStep G β f x =
      ∫ y, (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) * f y ∂G.probHaar := by
    intro x
    have i1 : Integrable (fun y => linkWeight G β (x⁻¹ * y) * f y) G.probHaar :=
      integrable_of_continuous G ((continuous_left G β x).mul hf)
    have i2 : Integrable (fun y => Real.exp (-(2 * β)) * f y) G.probHaar :=
      (integrable_of_continuous G hf).const_mul (Real.exp (-(2 * β)))
    have e : (fun y => (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) * f y) =
        fun y => linkWeight G β (x⁻¹ * y) * f y - Real.exp (-(2 * β)) * f y := by
      funext y
      ring
    rw [e, integral_sub i1 i2, integral_const_mul, h0, mul_zero, sub_zero]
    rfl
  have hA1 : ∀ x : G.El, ∫ y, (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) ∂G.probHaar =
      linkZ G β - Real.exp (-(2 * β)) := by
    intro x
    rw [integral_sub (integrable_of_continuous G (continuous_left G β x)) (integrable_const _),
      integral_linkWeight_left, integral_const]
    simp
  have hA2 : ∀ y : G.El, ∫ x, (linkWeight G β (x⁻¹ * y) - Real.exp (-(2 * β))) ∂G.probHaar =
      linkZ G β - Real.exp (-(2 * β)) := by
    intro y
    rw [integral_sub (integrable_of_continuous G (continuous_right G β y)) (integrable_const _),
      integral_linkWeight_right, integral_const]
    simp
  have hFa : Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) - Real.exp (-(2 * β)) :=
    (continuous_pair G β).sub continuous_const
  have key := kernel_sq_le G (m := fun p => linkWeight G β (p.1⁻¹ * p.2) - Real.exp (-(2 * β))) hFa
    (fun p => sub_nonneg.mpr (exp_le_linkWeight G hβ _)) hA1 hA2 hf
  simp_rw [hstep]
  exact key

/-- **The one-link contraction relative to the vacuum.** With `ℓ = 1 − e^{−2β}/linkZ`, the step contracts mean-zero
functions by `linkZ · ℓ` in norm, and `0 ≤ ℓ < 1`. -/
theorem linkStep_contraction {β : ℝ} (hβ : 0 ≤ β) {f : G.El → ℝ} (hf : Continuous f)
    (h0 : ∫ y, f y ∂G.probHaar = 0) :
    ∫ x, linkStep G β f x ^ 2 ∂G.probHaar ≤
        (linkZ G β * (1 - Real.exp (-(2 * β)) / linkZ G β)) ^ 2 * ∫ y, f y ^ 2 ∂G.probHaar
      ∧ 0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β ∧ 1 - Real.exp (-(2 * β)) / linkZ G β < 1 := by
  have hZ := linkZ_pos G hβ
  have hle := exp_le_linkZ G hβ
  have e : linkZ G β * (1 - Real.exp (-(2 * β)) / linkZ G β) = linkZ G β - Real.exp (-(2 * β)) := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact linkStep_sq_le G hβ hf h0
  · rw [sub_nonneg, div_le_one hZ]
    exact hle
  · have : 0 < Real.exp (-(2 * β)) / linkZ G β := div_pos (Real.exp_pos _) hZ
    linarith

lemma integral_const_prob (c : ℝ) : ∫ _U : G.El, c ∂G.probHaar = c := by
  rw [integral_const]
  simp

lemma continuous_linkStep (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) : Continuous (linkStep G β φ) := by
  have hc : Continuous (Function.uncurry fun x y : G.El => linkWeight G β (x⁻¹ * y) * φ y) := by
    show Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) * φ p.2
    exact (continuous_pair G β).mul (hφ.comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := G.probHaar) hc isCompact_univ
  show Continuous fun x => ∫ y, linkWeight G β (x⁻¹ * y) * φ y ∂G.probHaar
  simpa [Measure.restrict_univ] using h

/-- The step keeps the mean, up to the vacuum weight. -/
lemma integral_linkStep (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) :
    ∫ x, linkStep G β φ x ∂G.probHaar = linkZ G β * ∫ y, φ y ∂G.probHaar := by
  have h := linkStep_symm G β hφ (continuous_const (y := (1 : ℝ)))
  simp only [one_mul, linkStep_const G, mul_one] at h
  rw [h, integral_const_mul]

lemma linkStep_sub_const (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (b : ℝ) (x : G.El) :
    linkStep G β (fun y => φ y - b) x = linkStep G β φ x - linkZ G β * b := by
  unfold linkStep
  have i1 : Integrable (fun y => linkWeight G β (x⁻¹ * y) * φ y) G.probHaar :=
    integrable_of_continuous G ((continuous_left G β x).mul hφ)
  have i2 : Integrable (fun y => linkWeight G β (x⁻¹ * y) * b) G.probHaar :=
    (integrable_of_continuous G (continuous_left G β x)).mul_const b
  have e : (fun y => linkWeight G β (x⁻¹ * y) * (φ y - b))
      = fun y => linkWeight G β (x⁻¹ * y) * φ y - linkWeight G β (x⁻¹ * y) * b := by
    funext y
    ring
  rw [e, integral_sub i1 i2, integral_mul_const, integral_linkWeight_left]

lemma linkStep_const_mul (β : ℝ) (a : ℝ) (φ : G.El → ℝ) (x : G.El) :
    linkStep G β (fun y => a * φ y) x = a * linkStep G β φ x := by
  unfold linkStep
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_left_comm _ _ _)

lemma linkStep_sum {κ : Type*} (β : ℝ) (s : Finset κ) (φ : κ → G.El → ℝ) (hφ : ∀ k, Continuous (φ k))
    (x : G.El) :
    linkStep G β (fun y => ∑ k ∈ s, φ k y) x = ∑ k ∈ s, linkStep G β (φ k) x := by
  unfold linkStep
  have hi : ∀ k ∈ s, Integrable (fun y => linkWeight G β (x⁻¹ * y) * φ k y) G.probHaar := fun k _ =>
    integrable_of_continuous G ((continuous_left G β x).mul (hφ k))
  rw [← integral_finsetSum s hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => Finset.mul_sum _ _ _)

/-- The square of a function is its mean squared plus the square of its deviation. -/
lemma integral_sq_eq {φ : G.El → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y ^ 2 ∂G.probHaar
      = (∫ y, φ y ∂G.probHaar) ^ 2 + ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar := by
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  rw [← hb]
  have i1 : Integrable (fun y => φ y ^ 2) G.probHaar := integrable_of_continuous G (hφ.pow 2)
  have i2 : Integrable (fun y => 2 * b * φ y) G.probHaar := (integrable_of_continuous G hφ).const_mul _
  have e : (fun y => (φ y - b) ^ 2) = (fun y => φ y ^ 2) - (fun y => 2 * b * φ y) + fun _ => b ^ 2 := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [e, integral_add' (i1.sub i2) (integrable_const _), integral_sub' i1 i2, integral_const_mul, ← hb,
    integral_const_prob]
  ring

/-- **The normalised one-link step, in two parts.** With `ℓ = 1 − e^{−2β}/linkZ β`: the mean is kept and the
deviation from the mean contracts by `ℓ` in norm. -/
theorem linkStep_normalised_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ) :
    ∫ x, (linkStep G β φ x / linkZ G β) ^ 2 ∂G.probHaar
      ≤ (∫ y, φ y ∂G.probHaar) ^ 2
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2
            * ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar := by
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  rw [← hb]
  have hZ := linkZ_pos G hβ
  have hφ₀ : Continuous fun y => φ y - b := hφ.sub continuous_const
  have hmean : ∫ y, (φ y - b) ∂G.probHaar = 0 := by
    rw [integral_sub (integrable_of_continuous G hφ) (integrable_const _), integral_const_prob, ← hb]
    ring
  have hS : ∀ x, linkStep G β φ x / linkZ G β = linkStep G β (fun y => φ y - b) x / linkZ G β + b := by
    intro x
    rw [linkStep_sub_const G β hφ b x]
    field_simp
    ring
  have hSc : Continuous fun x => linkStep G β (fun y => φ y - b) x / linkZ G β :=
    (continuous_linkStep G β hφ₀).div_const _
  have hSint : ∫ x, linkStep G β (fun y => φ y - b) x / linkZ G β ∂G.probHaar = 0 := by
    rw [integral_div, integral_linkStep G β hφ₀, hmean]
    simp
  have hsq := linkStep_sq_le G hβ hφ₀ hmean
  have j1 : Integrable (fun x => (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2) G.probHaar :=
    integrable_of_continuous G (hSc.pow 2)
  have j2 : Integrable (fun x => 2 * b * (linkStep G β (fun y => φ y - b) x / linkZ G β)) G.probHaar :=
    (integrable_of_continuous G hSc).const_mul _
  have e : ∫ x, (linkStep G β φ x / linkZ G β) ^ 2 ∂G.probHaar
      = (∫ x, (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2 ∂G.probHaar) + b ^ 2 := by
    have e1 : (fun x => (linkStep G β φ x / linkZ G β) ^ 2)
        = (fun x => (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2)
          + (fun x => 2 * b * (linkStep G β (fun y => φ y - b) x / linkZ G β)) + fun _ => b ^ 2 := by
      funext x
      simp only [Pi.add_apply]
      rw [hS x]
      ring
    rw [e1, integral_add' (j1.add j2) (integrable_const _), integral_add' j1 j2, integral_const_mul, hSint,
      integral_const_prob]
    ring
  have e2 : ∫ x, (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2 ∂G.probHaar
      = (∫ x, linkStep G β (fun y => φ y - b) x ^ 2 ∂G.probHaar) / linkZ G β ^ 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2 = _
    rw [div_pow]
  have hdiv : (∫ x, linkStep G β (fun y => φ y - b) x ^ 2 ∂G.probHaar) / linkZ G β ^ 2
      ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 * ∫ y, (φ y - b) ^ 2 ∂G.probHaar := by
    rw [div_le_iff₀ (pow_pos hZ 2)]
    have e3 : (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 * (∫ y, (φ y - b) ^ 2 ∂G.probHaar) * linkZ G β ^ 2
        = (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ y, (φ y - b) ^ 2 ∂G.probHaar := by
      field_simp
    rw [e3]
    exact hsq
  rw [e, e2]
  linarith

/-- A reversible walk does not increase the square norm of any observable of the class. -/
theorem walk_ip_step_le {ι : Type*} [Fintype ι] (w : Walk ι) (u : ι → ℝ) :
    w.ip (w.step u) (w.step u) ≤ w.ip u u := by
  have hpt : ∀ i, w.step u i * w.step u i ≤ ∑ j, w.P i j * u j ^ 2 := by
    intro i
    have h0 : 0 ≤ ∑ j, w.P i j * (u j - w.step u i) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (w.P_nonneg i j) (sq_nonneg _)
    have e : ∑ j, w.P i j * (u j - w.step u i) ^ 2
        = ∑ j, w.P i j * u j ^ 2 - 2 * w.step u i * ∑ j, w.P i j * u j
          + w.step u i ^ 2 * ∑ j, w.P i j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs : ∑ j, w.P i j * u j = w.step u i := rfl
    rw [e, hs, w.ward i] at h0
    nlinarith
  calc w.ip (w.step u) (w.step u) = ∑ i, w.π i * (w.step u i * w.step u i) := rfl
    _ ≤ ∑ i, w.π i * ∑ j, w.P i j * u j ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (w.π_pos i).le
    _ = ∑ i, ∑ j, w.π j * w.P j i * u j ^ 2 := Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, w.balance i j]
    _ = ∑ j, ∑ i, w.π j * w.P j i * u j ^ 2 := Finset.sum_comm
    _ = ∑ j, w.π j * (u j * u j) := Finset.sum_congr rfl fun j _ => by
        have e : ∑ i, w.π j * w.P j i * u j ^ 2 = w.π j * u j ^ 2 * ∑ i, w.P j i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, w.ward j]
        ring
    _ = w.ip u u := rfl

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The half-step with a holonomy.** An observable `f j y` of a class `j` and a holonomy `y` there. From the
class `i` with holonomy `g`: go to one of the `q + 1` half-step sublattices, each with the same chance, and carry
the holonomy through one normalised kinetic step. -/
def holonomyStep (β : ℝ) (f : ι → G.El → ℝ) (i : ι) (g : G.El) : ℝ :=
  linkStep G β (fun y => F.walk.step (fun j => f j y) i) g / linkZ G β

/-- The mean of an observable over the holonomy of the class `j`. -/
def classMean (f : ι → G.El → ℝ) (j : ι) : ℝ := ∫ g, f j g ∂G.probHaar

/-- The square norm of an observable of the class and its holonomy. -/
def sqNorm (f : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * ∫ g, f j g ^ 2 ∂G.probHaar

/-- The part between the classes: the square norm of the class means. -/
def between (f : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * classMean G f j ^ 2

/-- The part within the classes: the variance over the holonomy, summed over the classes. -/
def within (f : ι → G.El → ℝ) : ℝ :=
  ∑ j, F.mass j * ∫ g, (f j g - classMean G f j) ^ 2 ∂G.probHaar

lemma between_nonneg (f : ι → G.El → ℝ) : 0 ≤ between G F f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (F.mass_pos j).le (sq_nonneg _)

lemma within_nonneg (f : ι → G.El → ℝ) : 0 ≤ within G F f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (F.mass_pos j).le (integral_nonneg fun _ => sq_nonneg _)

/-- **The square norm is the part between the classes plus the part within.** -/
theorem sqNorm_eq {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    sqNorm G F f = between G F f + within G F f := by
  unfold sqNorm between within classMean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sq_eq G (hf j)]
  ring

lemma continuous_stepAt {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) :
    Continuous fun y => F.walk.step (fun j => f j y) i := by
  show Continuous fun y => ∑ j, F.walk.P i j * f j y
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)

lemma integral_stepAt {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) :
    ∫ y, F.walk.step (fun j => f j y) i ∂G.probHaar = F.walk.step (classMean G f) i := by
  show ∫ y, ∑ j, F.walk.P i j * f j y ∂G.probHaar = ∑ j, F.walk.P i j * ∫ y, f j y ∂G.probHaar
  rw [integral_finsetSum _ fun j _ => (integrable_of_continuous G (hf j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma stepAt_sub (f : ι → G.El → ℝ) (i : ι) (y : G.El) :
    F.walk.step (fun j => f j y) i - F.walk.step (classMean G f) i
      = F.walk.step (fun j => f j y - classMean G f j) i := by
  show ∑ j, F.walk.P i j * f j y - ∑ j, F.walk.P i j * classMean G f j
    = ∑ j, F.walk.P i j * (f j y - classMean G f j)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The half-step with a holonomy contracts both parts.** With the bound of Ramanujan and Deligne, for a
continuous observable whose mean over the classes and the holonomy vanishes: the part between the classes
contracts by `4q/(q+1)²` and the part within the classes by `(1 − e^{−2β}/linkZ β)²`. -/
theorem holonomyStep_sq_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    sqNorm G F (holonomyStep G F β f)
      ≤ F.kappa * between G F f
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 * within G F f := by
  have hrc : ∀ j, Continuous fun y => f j y - classMean G f j := fun j => (hf j).sub continuous_const
  -- one class
  have hcls : ∀ i, ∫ g, holonomyStep G F β f i g ^ 2 ∂G.probHaar
      ≤ F.walk.step (classMean G f) i ^ 2
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2
          * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
    intro i
    have h := linkStep_normalised_sq_le G hβ (continuous_stepAt G F hf i)
    have e1 := integral_stepAt G F hf i
    have e2 : ∫ y, (F.walk.step (fun j => f j y) i
          - ∫ z, F.walk.step (fun j => f j z) i ∂G.probHaar) ^ 2 ∂G.probHaar
        = ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show (F.walk.step (fun j => f j y) i - ∫ z, F.walk.step (fun j => f j z) i ∂G.probHaar) ^ 2 = _
      rw [e1, stepAt_sub G F f i y]
    rw [e2, e1] at h
    exact h
  -- the sum over the classes
  have hsum : sqNorm G F (holonomyStep G F β f)
      ≤ ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2
          * ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
    unfold sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hcls i) (F.mass_pos i).le).trans (le_of_eq ?_)
    ring
  -- between: the bound of Ramanujan and Deligne
  have hbet : ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 ≤ F.kappa * between G F f := by
    have hc := F.contracts hR (classMean G f) h0
    have a1 : F.walk.ip (F.walk.step (classMean G f)) (F.walk.step (classMean G f))
        = ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (classMean G f) (classMean G f) = between G F f :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    rw [a1, a2] at hc
    exact hc
  -- within: the walk does not increase it, pointwise in the holonomy
  have hwit : ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar
      ≤ within G F f := by
    have hsc : ∀ i, Continuous fun y => F.walk.step (fun j => f j y - classMean G f j) i ^ 2 :=
      fun i => (continuous_stepAt G F hrc i).pow 2
    have e1 : ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar
        = ∫ y, ∑ i, F.mass i * F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
      rw [integral_finsetSum _ fun i _ => (integrable_of_continuous G (hsc i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    have e2 : within G F f = ∫ y, ∑ j, F.mass j * (f j y - classMean G f j) ^ 2 ∂G.probHaar := by
      unfold within
      have hi : ∀ j ∈ (Finset.univ : Finset ι),
          Integrable (fun y => F.mass j * (f j y - classMean G f j) ^ 2) G.probHaar :=
        fun j _ => (integrable_of_continuous G ((hrc j).pow 2)).const_mul _
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [e1, e2]
    refine integral_mono
      (integrable_of_continuous G (continuous_finsetSum _ fun i _ => continuous_const.mul (hsc i)))
      (integrable_of_continuous G
        (continuous_finsetSum _ fun j _ => continuous_const.mul ((hrc j).pow 2))) fun y => ?_
    have h := walk_ip_step_le F.walk (fun j => f j y - classMean G f j)
    have a1 : F.walk.ip (F.walk.step fun j => f j y - classMean G f j)
          (F.walk.step fun j => f j y - classMean G f j)
        = ∑ i, F.mass i * F.walk.step (fun j => f j y - classMean G f j) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (fun j => f j y - classMean G f j) (fun j => f j y - classMean G f j)
        = ∑ j, F.mass j * (f j y - classMean G f j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [sq]; rfl
    rw [a1, a2] at h
    exact h
  exact hsum.trans (add_le_add hbet (mul_le_mul_of_nonneg_left hwit (sq_nonneg _)))

/-- `0 ≤ ℓ < 1` for `ℓ = 1 − e^{−2β}/linkZ β`, `β ≥ 0`. -/
lemma ell_mem {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β ∧ 1 - Real.exp (-(2 * β)) / linkZ G β < 1 := by
  have hZ := linkZ_pos G hβ
  have hle := exp_le_linkZ G hβ
  have hpos : 0 < Real.exp (-(2 * β)) / linkZ G β := div_pos (Real.exp_pos _) hZ
  refine ⟨?_, by linarith⟩
  rw [sub_nonneg, div_le_one hZ]
  exact hle

/-- The rate of the half-step with a holonomy is below one. -/
theorem rate_lt_one {β : ℝ} (hβ : 0 ≤ β) {κ : ℝ} (hκ : κ < 1) :
    max κ ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) < 1 := by
  obtain ⟨h0, h1⟩ := ell_mem G hβ
  exact max_lt hκ (pow_lt_one₀ h0 h1 (by norm_num))

/-- **One rate for every observable of the class and its holonomy.** With the bound, the half-step with a
holonomy contracts the square norm of every continuous observable of mean zero by
`max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²`. -/
theorem holonomyStep_contracts {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    sqNorm G F (holonomyStep G F β f)
      ≤ max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G F f := by
  have h := holonomyStep_sq_le G F hβ hR hf h0
  rw [sqNorm_eq G F hf, mul_add]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (between_nonneg G F f))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (within_nonneg G F f)))

/-- The pairing of two observables of the class and its holonomy. -/
def pair (f h : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * ∫ g, f j g * h j g ∂G.probHaar

/-- The mean of an observable over the classes and the holonomy (not normalised by the total mass). -/
def wmean (f : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * classMean G f j

lemma sqNorm_nonneg (f : ι → G.El → ℝ) : 0 ≤ sqNorm G F f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (F.mass_pos j).le (integral_nonneg fun _ => sq_nonneg _)

lemma pair_self (f : ι → G.El → ℝ) : pair G F f f = sqNorm G F f :=
  Finset.sum_congr rfl fun j _ => by
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => (sq (f j g)).symm)

lemma integral_sq_add_mul {φ ψ : G.El → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (t : ℝ) :
    ∫ y, (φ y + t * ψ y) ^ 2 ∂G.probHaar
      = ∫ y, φ y ^ 2 ∂G.probHaar + 2 * t * ∫ y, φ y * ψ y ∂G.probHaar
        + t ^ 2 * ∫ y, ψ y ^ 2 ∂G.probHaar := by
  have i1 : Integrable (fun y => φ y ^ 2) G.probHaar := integrable_of_continuous G (hφ.pow 2)
  have i2 : Integrable (fun y => 2 * t * (φ y * ψ y)) G.probHaar :=
    (integrable_of_continuous G (hφ.mul hψ)).const_mul _
  have i3 : Integrable (fun y => t ^ 2 * ψ y ^ 2) G.probHaar :=
    (integrable_of_continuous G (hψ.pow 2)).const_mul _
  have e : (fun y => (φ y + t * ψ y) ^ 2)
      = (fun y => φ y ^ 2) + (fun y => 2 * t * (φ y * ψ y)) + fun y => t ^ 2 * ψ y ^ 2 := by
    funext y
    simp only [Pi.add_apply]
    ring
  rw [e, integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul, integral_const_mul]

lemma sqNorm_add_mul {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j))
    (t : ℝ) :
    sqNorm G F (fun j y => f j y + t * h j y)
      = sqNorm G F f + 2 * t * pair G F f h + t ^ 2 * sqNorm G F h := by
  unfold sqNorm pair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sq_add_mul G (hf j) (hh j) t]
  ring

/-- The Cauchy–Schwarz inequality of the pairing. -/
theorem pair_sq_le {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) :
    pair G F f h ^ 2 ≤ sqNorm G F f * sqNorm G F h := by
  have key := sq_le_mul_of_quadratic_nonneg (A := sqNorm G F h) (B := pair G F f h)
    (C := sqNorm G F f) (sqNorm_nonneg G F h) (fun t => by
      have h0 := sqNorm_nonneg G F (fun j y => f j y + -t * h j y)
      rw [sqNorm_add_mul G F hf hh (-t)] at h0
      linarith [h0, (by ring : (-t) ^ 2 = t ^ 2)])
  rw [mul_comm]
  exact key

lemma continuous_holonomyStep (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) :
    Continuous (holonomyStep G F β f i) :=
  (continuous_linkStep G β (continuous_stepAt G F hf i)).div_const _

lemma classMean_holonomyStep {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (i : ι) : classMean G (holonomyStep G F β f) i = F.walk.step (classMean G f) i := by
  show ∫ g, linkStep G β (fun y => F.walk.step (fun j => f j y) i) g / linkZ G β ∂G.probHaar = _
  rw [integral_div, integral_linkStep G β (continuous_stepAt G F hf i), integral_stepAt G F hf i,
    mul_div_cancel_left₀ _ (linkZ_pos G hβ).ne']

/-- The half-step keeps the mean over the classes and the holonomy. -/
lemma wmean_holonomyStep {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    wmean G F (holonomyStep G F β f) = wmean G F f :=
  calc wmean G F (holonomyStep G F β f) = ∑ i, F.mass i * F.walk.step (classMean G f) i :=
        Finset.sum_congr rfl fun i _ => by rw [classMean_holonomyStep G F hβ hf i]
    _ = wmean G F f := F.walk.wsum_step (classMean G f)

/-- The rate of the half-step with a holonomy: `max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²`. -/
def rate (β : ℝ) : ℝ := max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2)

lemma continuous_iterate (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (t : ℕ) :
    ∀ j, Continuous ((holonomyStep G F β)^[t] f j) := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact continuous_holonomyStep G F β ih i

lemma wmean_iterate {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (t : ℕ) :
    wmean G F ((holonomyStep G F β)^[t] f) = wmean G F f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', wmean_holonomyStep G F hβ (continuous_iterate G F β hf t), ih]

/-- **`t` half-steps contract a mean-zero observable by `ρᵗ`.** -/
theorem sqNorm_iterate_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (h0 : wmean G F f = 0) (t : ℕ) :
    sqNorm G F ((holonomyStep G F β)^[t] f) ≤ rate G F β ^ t * sqNorm G F f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hc := continuous_iterate G F β hf t
    have hm : ∑ j, F.mass j * classMean G ((holonomyStep G F β)^[t] f) j = 0 := by
      have := wmean_iterate G F hβ hf t
      unfold wmean at this
      rw [this]
      exact h0
    have hstep := holonomyStep_contracts G F hβ hR hc hm
    have hr0 : 0 ≤ rate G F β := le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)
    calc sqNorm G F (holonomyStep G F β ((holonomyStep G F β)^[t] f))
        ≤ rate G F β * sqNorm G F ((holonomyStep G F β)^[t] f) := hstep
      _ ≤ rate G F β * (rate G F β ^ t * sqNorm G F f) := mul_le_mul_of_nonneg_left ih hr0
      _ = rate G F β ^ (t + 1) * sqNorm G F f := by ring

/-- **The covariance after `t` half-steps**: `⟨f, Sᵗ h⟩² ≤ ‖f‖² · ρᵗ ‖h‖²` for `h` of mean zero. -/
theorem pair_iterate_sq_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f h : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) (h0 : wmean G F h = 0) (t : ℕ) :
    pair G F f ((holonomyStep G F β)^[t] h) ^ 2 ≤ sqNorm G F f * (rate G F β ^ t * sqNorm G F h) :=
  (pair_sq_le G F hf (continuous_iterate G F β hh t)).trans
    (mul_le_mul_of_nonneg_left (sqNorm_iterate_le G F hβ hR hh h0 t) (sqNorm_nonneg G F f))

/-- The rate is below one when the family's `κ` is. -/
lemma rate_lt_one' {β : ℝ} (hβ : 0 ≤ β) (hκ : F.kappa < 1) : rate G F β < 1 :=
  rate_lt_one G hβ hκ

/-- The decay constant `Δ₀ = −½ log max(ρ, ½)`, positive when `ρ < 1`. -/
def decayRate (β : ℝ) : ℝ := -Real.log (max (rate G F β) (1 / 2)) / 2

lemma decayRate_pos {β : ℝ} (hβ : 0 ≤ β) (hκ : F.kappa < 1) : 0 < decayRate G F β := by
  have h1 : max (rate G F β) (1 / 2) < 1 := max_lt (rate_lt_one' G F hβ hκ) (by norm_num)
  have h0 : 0 < max (rate G F β) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have := Real.log_neg h0 h1
  unfold decayRate
  linarith

/-- `ρᵗ ≤ exp(−2 Δ₀ t)`. -/
lemma rate_pow_le_exp {β : ℝ} (t : ℕ) :
    rate G F β ^ t ≤ Real.exp (-decayRate G F β * t) ^ 2 := by
  have h0 : 0 < max (rate G F β) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr0 : 0 ≤ rate G F β := le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)
  have e : Real.exp (-decayRate G F β * t) ^ 2 = max (rate G F β) (1 / 2) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_log h0, ← Real.exp_nat_mul]
    congr 1
    unfold decayRate
    ring
  rw [e]
  exact pow_le_pow_left₀ hr0 (le_max_left _ _) t

/-- **The covariance after `t` half-steps, as a decay**: `|⟨f, Sᵗ h⟩| ≤ a b exp(−Δ₀ t)` when `‖f‖² ≤ a²`,
`‖h‖² ≤ b²`. -/
theorem abs_pair_iterate_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f h : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) (h0 : wmean G F h = 0) (t : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : sqNorm G F f ≤ a ^ 2) (hhb : sqNorm G F h ≤ b ^ 2) :
    |pair G F f ((holonomyStep G F β)^[t] h)| ≤ a * b * Real.exp (-decayRate G F β * t) := by
  have hsq := pair_iterate_sq_le G F hβ hR hf hh h0 t
  have hr0 : 0 ≤ rate G F β := le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)
  have hB : 0 ≤ a * b * Real.exp (-decayRate G F β * t) :=
    mul_nonneg (mul_nonneg ha hb) (Real.exp_pos _).le
  have hc0 : 0 ≤ rate G F β ^ t * sqNorm G F h := mul_nonneg (pow_nonneg hr0 t) (sqNorm_nonneg G F h)
  have key : pair G F f ((holonomyStep G F β)^[t] h) ^ 2 ≤ (a * b * Real.exp (-decayRate G F β * t)) ^ 2 := by
    calc pair G F f ((holonomyStep G F β)^[t] h) ^ 2
        ≤ sqNorm G F f * (rate G F β ^ t * sqNorm G F h) := hsq
      _ ≤ a ^ 2 * (rate G F β ^ t * sqNorm G F h) := mul_le_mul_of_nonneg_right hfa hc0
      _ ≤ a ^ 2 * (Real.exp (-decayRate G F β * t) ^ 2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (rate_pow_le_exp G F t) hhb (sqNorm_nonneg G F h)
            (sq_nonneg _)) (sq_nonneg a)
      _ = (a * b * Real.exp (-decayRate G F β * t)) ^ 2 := by ring
  have hk2 : |pair G F f ((holonomyStep G F β)^[t] h)| ^ 2 ≤ (a * b * Real.exp (-decayRate G F β * t)) ^ 2 := by
    rw [sq_abs]; exact key
  exact (sq_le_sq₀ (abs_nonneg _) hB).mp hk2

/-- **A linear clock gives exponential decay in the distance**: `J ≥ c r − c₀` gives
`exp(−Δ₀ J) ≤ e^{Δ₀ c₀} exp(−Δ₀ c r)`. -/
lemma decay_of_clock {Δ₀ c c₀ r : ℝ} (hΔ : 0 ≤ Δ₀) {J : ℕ} (hJ : c * r - c₀ ≤ J) :
    Real.exp (-Δ₀ * J) ≤ Real.exp (Δ₀ * c₀) * Real.exp (-(Δ₀ * c) * r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hJ hΔ]

end RH.YmGapSupplied

#print axioms RH.YmGapSupplied.holonomyStep_contracts
#print axioms RH.YmGapSupplied.abs_pair_iterate_le
