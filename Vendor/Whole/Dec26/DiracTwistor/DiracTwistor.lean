import Vendor.Whole.Dec25.PenroseTwistor.KerrTwistor
import Vendor.Whole.Dec24.GravityLaw.Defs

/-!
# Dirac's equation on Penrose's twistor space

Tom, 2026-12-26: "we don't have dirac twistor in here".

**What the tree had.** The twistor `(Y, ζ − Y v, u + Y ζ')` of a point and a light direction, and the Kerr theorem (`RH.PenroseTwistor.kerr_theorem`): the light
directions of a hole do not change along `(0, Y, 0, 1)` and `(−Y, 0, 1, 0)`. Photon and graviton plane waves with their helicities
(`RH.GravityLaw.Linearised`). Gamma matrices with Clifford's relations (thesis, `Framework.Relativity.DiracCliffordRep`). No spin `½` field equation.

**Penrose** (*Solutions of the zero-rest-mass equations*, 1969): a function of the twistor, integrated over the light directions through a point, solves the
equation of a massless particle, and the equation is used up: it says only that the function depends on the point through the twistor.

* **`weyl_field`**: for every twistor function `f`, every path of directions `Y` and every weight `g`, the spinor `(∫ g f, ∫ Y g f)` solves Dirac's equation
  without mass, for one hand (`Weyl`). `hasFDerivAt_field`: the derivative goes under the integral when `f` is smooth on the path.
* **`every_spin`**: `∫ Yᵏ g f`, `k = 0, …, n`, is a massless field of spin `n/2`.
* **`wave_field`**: each component solves the wave equation.
* `GammaMatrices.lean`: at real events, in Dirac's four components. `KerrSpinor.lean`: the field of Kerr's quadric.
  `TwistorOperator.lean`: twistors are the kernel of the other half of a spinor's derivative.

**What it teaches.** The Kerr theorem and Dirac's equation are about the same two directions. A function of the twistor does not change along `(0, Y, 0, 1)` and
`(−Y, 0, 1, 0)`; set to zero it gives the light rays of a hole, integrated it gives a massless particle.

**Triviality check.** Pointwise the equation is the chain rule: `f` moves with the point only through `ζ − Y v` and `u + Y ζ'`. The content is the passage under the
integral and that one function serves every spin. The theorem is Penrose's, known; new in the tree.

What is not here: the converse, that every solution on a suitable region comes from such an `f`, and which functions give the same field (the cohomology of twistor
space); the homogeneity of `f`, which makes the field one spinor for all observers; mass, for which one twistor is not enough; curved space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex Filter Topology MeasureTheory Set RH.PenroseTwistor

/-! ## The four null directions and the equation -/

/-- The direction of `u`. -/
def eU : Pt := (1, 0, 0, 0)
/-- The direction of `ζ`. -/
def eZ : Pt := (0, 1, 0, 0)
/-- The direction of `ζ'`. -/
def eZ' : Pt := (0, 0, 1, 0)
/-- The direction of `v`. -/
def eV : Pt := (0, 0, 0, 1)

/-- The massless Dirac equation of one hand (Weyl's equation) for the spinor `(ψ₀, ψ₁)` at `p`, in null coordinates. -/
def Weyl (ψ₀ ψ₁ : Pt → ℂ) (p : Pt) : Prop :=
  fderiv ℂ ψ₀ p eV + fderiv ℂ ψ₁ p eZ = 0 ∧ fderiv ℂ ψ₀ p eZ' - fderiv ℂ ψ₁ p eU = 0

/-! ## Twistor functions -/

/-- The part of the incidence relation without `Y`: `(0, ζ, u)`. -/
def incA : Pt →L[ℂ] ℂ × ℂ × ℂ :=
  (0 : Pt →L[ℂ] ℂ).prod (((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).prod
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)))

/-- The part of the incidence relation with `Y`: `(0, −v, ζ')`. -/
def incB : Pt →L[ℂ] ℂ × ℂ × ℂ :=
  (0 : Pt →L[ℂ] ℂ).prod
    ((-((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))))).prod
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ)))))

/-- How the twistor of `(p, Y)` moves with `p`. -/
def inc (Y : ℂ) : Pt →L[ℂ] ℂ × ℂ × ℂ := incA + Y • incB

theorem inc_apply (Y : ℂ) (w : Pt) : inc Y w = (0, w.2.1 - Y * w.2.2.2, w.1 + Y * w.2.2.1) := by
  simp [inc, incA, incB, sub_eq_add_neg]

theorem continuous_inc : Continuous inc := by unfold inc; fun_prop

theorem twistor_eq (p : Pt) (Y : ℂ) : twistor p Y = (Y, 0, 0) + inc Y p := by
  simp [twistor, inc_apply]

theorem hasFDerivAt_twistor (p : Pt) (Y : ℂ) : HasFDerivAt (fun q => twistor q Y) (inc Y) p := by
  simp only [twistor_eq]
  exact (inc Y).hasFDerivAt.const_add _

theorem continuous_twistor : Continuous fun z : Pt × ℂ => twistor z.1 z.2 := by
  unfold twistor; fun_prop

/-- The field of a twistor function `f` along the path of light directions `Y`, with the weight `g`: `∫ g(θ) f(twistor p (Y θ)) dθ`. -/
def field (f : ℂ × ℂ × ℂ → ℂ) (g Y : ℝ → ℂ) (a b : ℝ) (p : Pt) : ℂ := ∫ θ in a..b, g θ * f (twistor p (Y θ))

/-- The derivative of a twistor function in its second place. -/
def D₂ (f : ℂ × ℂ × ℂ → ℂ) (T : ℂ × ℂ × ℂ) : ℂ := fderiv ℂ f T (0, 1, 0)
/-- The derivative of a twistor function in its third place. -/
def D₃ (f : ℂ × ℂ × ℂ → ℂ) (T : ℂ × ℂ × ℂ) : ℂ := fderiv ℂ f T (0, 0, 1)

section Derivative

variable {f : ℂ × ℂ × ℂ → ℂ} {g Y : ℝ → ℂ} {a b : ℝ} {p : Pt}

/-- Where `f` is smooth on the path at `p`, it is smooth on the path at every point near `p`. -/
theorem eventually_smooth {n : ℕ} (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ n f (twistor p (Y θ))) :
    ∀ᶠ q in 𝓝 p, ∀ θ ∈ uIcc a b, ContDiffAt ℂ n f (twistor q (Y θ)) := by
  refine isCompact_uIcc.eventually_forall_of_forall_eventually (P := fun q θ => ContDiffAt ℂ n f (twistor q (Y θ))) fun θ hθ => ?_
  have hc : ContinuousAt (fun z : Pt × ℝ => twistor z.1 (Y z.2)) (p, θ) :=
    (continuous_twistor.comp (continuous_fst.prodMk (hY.comp continuous_snd))).continuousAt
  exact hc.eventually ((hf θ hθ).eventually (by simp))

theorem hasFDerivAt_field (hg : Continuous g) (hY : Continuous Y)
    (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) :
    IntervalIntegrable (fun θ => g θ • (fderiv ℂ f (twistor p (Y θ))).comp (inc (Y θ))) volume a b ∧
    HasFDerivAt (field f g Y a b) (∫ θ in a..b, g θ • (fderiv ℂ f (twistor p (Y θ))).comp (inc (Y θ))) p := by
  set F' : Pt → ℝ → Pt →L[ℂ] ℂ := fun q θ => g θ • (fderiv ℂ f (twistor q (Y θ))).comp (inc (Y θ)) with hF'
  have hT : Continuous fun z : Pt × ℝ => twistor z.1 (Y z.2) :=
    continuous_twistor.comp (continuous_fst.prodMk (hY.comp continuous_snd))
  have hcont : ∀ q θ, ContDiffAt ℂ 1 f (twistor q (Y θ)) → ContinuousAt (fun z : Pt × ℝ => F' z.1 z.2) (q, θ) := by
    intro q θ h
    have h1 : ContinuousAt (fun z : Pt × ℝ => fderiv ℂ f (twistor z.1 (Y z.2))) (q, θ) :=
      ContinuousAt.comp (f := fun z : Pt × ℝ => twistor z.1 (Y z.2)) (g := fderiv ℂ f) (h.continuousAt_fderiv one_ne_zero) hT.continuousAt
    have h2 : ContinuousAt (fun z : Pt × ℝ => inc (Y z.2)) (q, θ) := (continuous_inc.comp (hY.comp continuous_snd)).continuousAt
    exact (hg.comp continuous_snd).continuousAt.smul (h1.clm_comp h2)
  have hcp : ContinuousOn (F' p) (uIcc a b) := fun θ hθ =>
    (ContinuousAt.comp (f := fun s : ℝ => (p, s)) (g := fun z : Pt × ℝ => F' z.1 z.2) (hcont p θ (hf θ hθ))
      (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcp
  have hbd : ∀ᶠ q in 𝓝 p, ∀ θ ∈ uIcc a b, ‖F' q θ‖ < C + 1 := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually (P := fun q θ => ‖F' q θ‖ < C + 1) fun θ hθ => ?_
    exact (hcont p θ (hf θ hθ)).norm.eventually (gt_mem_nhds (lt_of_le_of_lt (hC θ hθ) (lt_add_one C)))
  have hsm := eventually_smooth (n := 1) hY (by simpa using hf)
  have hint : IntervalIntegrable (F' p) volume a b := hcp.intervalIntegrable
  have hFc : ∀ q, (∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor q (Y θ))) →
      ContinuousOn (fun θ => g θ * f (twistor q (Y θ))) (uIcc a b) := fun q hq θ hθ =>
    (hg.continuousAt.mul (ContinuousAt.comp (f := fun s : ℝ => twistor q (Y s)) (g := f) (hq θ hθ).continuousAt
      (hT.comp (by fun_prop : Continuous fun s : ℝ => (q, s))).continuousAt)).continuousWithinAt
  refine ⟨hint, ?_⟩
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := fun q θ => g θ * f (twistor q (Y θ)))
    (F' := F') (bound := fun _ => C + 1) (hbd.and hsm) ?_ ((hFc p hf).intervalIntegrable) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hsm] with q hq
    exact ((hFc q (by simpa using hq)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hcp.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun θ hθ q hq => (hq.1 θ (uIoc_subset_uIcc hθ)).le
  · refine Eventually.of_forall fun θ hθ q hq => ?_
    have h1 : ContDiffAt ℂ 1 f (twistor q (Y θ)) := by simpa using hq.2 θ (uIoc_subset_uIcc hθ)
    exact ((h1.differentiableAt one_ne_zero).hasFDerivAt.comp q (hasFDerivAt_twistor q (Y θ))).const_mul (g θ)

theorem fderiv_field (hg : Continuous g) (hY : Continuous Y)
    (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) (w : Pt) :
    fderiv ℂ (field f g Y a b) p w =
      ∫ θ in a..b, g θ * fderiv ℂ f (twistor p (Y θ)) (0, w.2.1 - Y θ * w.2.2.2, w.1 + Y θ * w.2.2.1) := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_field hg hY hf
  rw [h2.fderiv, ContinuousLinearMap.intervalIntegral_apply h1]
  simp [inc_apply]

theorem fderiv_field_U (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) :
    fderiv ℂ (field f g Y a b) p eU = field (D₃ f) g Y a b p := by
  rw [fderiv_field hg hY hf]; simp [eU, field, D₃]

theorem fderiv_field_Z (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) :
    fderiv ℂ (field f g Y a b) p eZ = field (D₂ f) g Y a b p := by
  rw [fderiv_field hg hY hf]; simp [eZ, field, D₂]

theorem fderiv_field_Z' (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) :
    fderiv ℂ (field f g Y a b) p eZ' = field (D₃ f) (fun θ => Y θ * g θ) Y a b p := by
  rw [fderiv_field hg hY hf]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e : ((0, (0 : ℂ) - Y θ * 0, (0 : ℂ) + Y θ * 1) : ℂ × ℂ × ℂ) = Y θ • (0, 0, 1) := by simp
  simp only [eZ', D₃]
  rw [e, map_smul, smul_eq_mul]; ring

theorem fderiv_field_V (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) :
    fderiv ℂ (field f g Y a b) p eV = -field (D₂ f) (fun θ => Y θ * g θ) Y a b p := by
  rw [fderiv_field hg hY hf, field, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e : ((0, (0 : ℂ) - Y θ * 1, (0 : ℂ) + Y θ * 0) : ℂ × ℂ × ℂ) = (-Y θ) • (0, 1, 0) := by simp
  simp only [eV, D₂]
  rw [e, map_smul, smul_eq_mul]; ring

/-- **Every twistor function solves Dirac's equation.** For any `f` that is smooth on the path, any path of light directions and any weight,
the spinor `(∫ g f, ∫ Y g f)` satisfies Weyl's equation. -/
theorem weyl_field (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) :
    Weyl (field f g Y a b) (field f (fun θ => Y θ * g θ) Y a b) p := by
  have hYg : Continuous fun θ => Y θ * g θ := hY.mul hg
  refine ⟨?_, ?_⟩
  · rw [fderiv_field_V hg hY hf, fderiv_field_Z hYg hY hf, neg_add_cancel]
  · rw [fderiv_field_Z' hg hY hf, fderiv_field_U hYg hY hf, sub_self]

/-- **The same for every spin.** The numbers `∮ Yᵏ g f`, `k = 0, …, n`, are the components of a massless field of spin `n/2`: its equations are
Weyl's for each neighbouring pair. `n = 1` is the neutrino, `n = 2` the photon, `n = 4` the graviton, all from one twistor function. -/
theorem every_spin (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor p (Y θ))) (k : ℕ) :
    Weyl (field f (fun θ => Y θ ^ k * g θ) Y a b) (field f (fun θ => Y θ ^ (k + 1) * g θ) Y a b) p := by
  have e : (fun θ => Y θ ^ (k + 1) * g θ) = fun θ => Y θ * (Y θ ^ k * g θ) := by funext θ; ring
  rw [e]
  exact weyl_field ((hY.pow k).mul hg) hY hf

/-- **Each component is a wave at the speed of light**: `∂_u ∂_v ψ + ∂_ζ ∂_ζ' ψ = 0`. -/
theorem wave_field (hg : Continuous g) (hY : Continuous Y) (hf : ∀ θ ∈ uIcc a b, ContDiffAt ℂ 2 f (twistor p (Y θ))) :
    fderiv ℂ (fun q => fderiv ℂ (field f g Y a b) q eV) p eU + fderiv ℂ (fun q => fderiv ℂ (field f g Y a b) q eZ') p eZ = 0 := by
  have hYg : Continuous fun θ => Y θ * g θ := hY.mul hg
  have hsm : ∀ᶠ q in 𝓝 p, ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 f (twistor q (Y θ)) :=
    (eventually_smooth (n := 2) hY (by simpa using hf)).mono fun q hq θ hθ => (hq θ hθ).of_le (by norm_num)
  have hd : ∀ w : ℂ × ℂ × ℂ, ∀ θ ∈ uIcc a b, ContDiffAt ℂ 1 (fun T => fderiv ℂ f T w) (twistor p (Y θ)) := fun w θ hθ =>
    ((hf θ hθ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have e1 : (fun q => fderiv ℂ (field f g Y a b) q eV) =ᶠ[𝓝 p] fun q => -field (D₂ f) (fun θ => Y θ * g θ) Y a b q :=
    hsm.mono fun q hq => fderiv_field_V hg hY hq
  have e2 : (fun q => fderiv ℂ (field f g Y a b) q eZ') =ᶠ[𝓝 p] field (D₃ f) (fun θ => Y θ * g θ) Y a b :=
    hsm.mono fun q hq => fderiv_field_Z' hg hY hq
  rw [e1.fderiv_eq, e2.fderiv_eq, fderiv_fun_neg, neg_apply, fderiv_field_U (f := D₂ f) hYg hY (hd (0, 1, 0)),
    fderiv_field_Z (f := D₃ f) hYg hY (hd (0, 0, 1)), neg_add_eq_zero]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hdd : DifferentiableAt ℂ (fderiv ℂ f) (twistor p (Y θ)) :=
    ((hf θ hθ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs : IsSymmSndFDerivAt ℂ f (twistor p (Y θ)) := (hf θ hθ).isSymmSndFDerivAt (by simp)
  have k : ∀ w w' : ℂ × ℂ × ℂ, fderiv ℂ (fun T => fderiv ℂ f T w) (twistor p (Y θ)) w' = fderiv ℂ (fderiv ℂ f) (twistor p (Y θ)) w' w := by
    intro w w'
    rw [fderiv_clm_apply hdd (differentiableAt_const w)]
    simp
  show Y θ * g θ * fderiv ℂ (fun T => fderiv ℂ f T (0, 1, 0)) _ (0, 0, 1) = Y θ * g θ * fderiv ℂ (fun T => fderiv ℂ f T (0, 0, 1)) _ (0, 1, 0)
  rw [k, k, hs.eq]

end Derivative

end RH.DiracTwistor
