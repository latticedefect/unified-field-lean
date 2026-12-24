import Vendor.Nov01.RicciBrandt.RicciFlow
import Vendor.Nov17.WalkEntropy
import Definitions.Def_RH_Thesis_RicciClip
import Definitions.Def_U64_LatticeClasses
import Vendor.Whole.Nov16.RicciHorth
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# One Ricci flow step minimises cost plus relative entropy

The record's step on an edge of weight `w` and curvature `κ` is `flowStep h κ w = (1 − hκ) w` (`RH.Thesis.RicciFlow`). Normalised over
the edges it is `lawStep`.

* `step_decomp`, `lawStep_unique_min`: **the step from the law `p` is the only minimiser, over the laws `x` on the edges of `p`, of**
  `stepAction h κ p x = Σ_e C_e x_e + (1/h) Σ_e x_e log (x_e/p_e)`, with the cost `C_e = −(1/h) log (1 − hκ_e)`; the excess of any
  other law is `1/h` times its relative entropy to the step.
* `curvature_le_stepCost`, `tendsto_stepCost`: the cost is at least the curvature and tends to it as `h → 0`.
* `stepAction_lawStep`: the least value is the cost of the mean curvature. `mean_drop`: at fixed curvatures the step lowers the mean
  curvature by `h` times its variance over `1 − h` times the mean.
* `hasDerivAt_stepAction`, `equilibrium_step_iff`: the derivative in the weight of an edge is its chemical potential, and the step is the
  only positive law at which every edge has the same one. `lawStep_fixed_iff`: the step fixes a law exactly when the curvature is the same
  on all its edges.
* `W1`, `ollivier`: the transport distance of two laws on a finite set, and Ollivier's curvature `1 − W₁(P_i, P_j)/d(i, j)` of a walk, `0`
  on a loop. `ollivier_le_one`: it is at most `1`, so the step is defined for every `0 < h < 1`.
* `ricciWalk`: the step on a reversible walk `YangMills.Walk`, again a reversible walk; its conductances are `flowStep h κ_ij c_ij`
  (`ricciWalk_c`). `ricciWalk_row_min`, `ricciWalk_edge_min`: each row of transition probabilities, and the law of the edges, is the
  only minimiser from the old one. `ricciFlow_min`: at every step of the flow, with the curvature of the current walk.
  `family_ricci_min`: at every level, on the walk of a half-step family (`YangMills.HalfStepFamily`).
* The heat flow makes the same kind of step, with the square of the distance for the relative entropy (`form_step_gap`, for any symmetric
  form). `graph_heat_min`: `RH.RicciHorth.dStep` on every finite weighted Brandt matrix, the only minimiser. `level_heat_min`,
  `hecke_heat_min`: `RH.RicciHorth.flowStep` at every cascade level, a minimiser among the vectors with the same photon part, by the
  level's Hodge index. `clip_heat_min`: `RH.Thesis.RicciClip.flowMap`.
* `walk_heat_tendsto`, `stepped_heat_tendsto`: the walk after a curvature step meets the hypotheses of the every-graph heat flow
  (`RH.RicciHorth.dIter_tendsto`) but for its gap, and with a gap that flow goes to the new photon, the new stationary weights.

Why it is here: it makes one step of the curvature flow a chemical equilibrium, on the walks whose entropy
`RH.ChemicalPotential.second_law` dissipates, and puts it beside the heat flow that the doors of `RH.RicciHorth` use. The cost and the
reference law change at every step; no one function is shown to decrease along the flow.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChemicalPotential

open Finset
open RH.Thesis.RicciFlow (flowStep)
open InformationTheory (klFun klFun_nonneg klFun_eq_zero_iff klFun_apply)

/-! ## 1. The step on a law -/

section Step

variable {E : Type*} [Fintype E]

/-- The relative entropy `Σ x log (x/p)` of two laws on a finite set. -/
def relEnt (x p : E → ℝ) : ℝ := ∑ e, x e * Real.log (x e / p e)

/-- The cost of an edge of curvature `k` in a step `h`. -/
def stepCost (h k : ℝ) : ℝ := -(Real.log (1 - h * k) / h)

/-- The cost plus the relative entropy to the law `p`. -/
def stepAction (h : ℝ) (κ p x : E → ℝ) : ℝ := ∑ e, stepCost h (κ e) * x e + relEnt x p / h

/-- The record's step on every edge, normalised. -/
def lawStep (h : ℝ) (κ p : E → ℝ) (e : E) : ℝ := flowStep h (κ e) (p e) / ∑ f, flowStep h (κ f) (p f)

/-- A probability law on the edges of `p`. -/
structure IsLaw (p x : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  total : ∑ e, x e = 1
  supp : ∀ e, p e = 0 → x e = 0

theorem relEnt_eq {x p : E → ℝ} (h : ∀ e, p e = 0 → x e = 0) :
    relEnt x p = ∑ e, p e * klFun (x e / p e) + (∑ e, x e - ∑ e, p e) := by
  rw [relEnt, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : p e = 0
  · simp [hp, h e hp]
  · rw [klFun_apply]
    field_simp
    ring

/-- **The relative entropy is not negative.** -/
theorem relEnt_nonneg {x p : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hp : ∀ e, 0 ≤ p e) (h : ∀ e, p e = 0 → x e = 0)
    (hs : ∑ e, x e = ∑ e, p e) : 0 ≤ relEnt x p := by
  rw [relEnt_eq h, hs, sub_self, add_zero]
  exact sum_nonneg fun e _ => mul_nonneg (hp e) (klFun_nonneg (div_nonneg (hx e) (hp e)))

/-- **It vanishes only for equal laws.** -/
theorem relEnt_eq_zero_iff {x p : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hp : ∀ e, 0 ≤ p e) (h : ∀ e, p e = 0 → x e = 0)
    (hs : ∑ e, x e = ∑ e, p e) : relEnt x p = 0 ↔ x = p := by
  rw [relEnt_eq h, hs, sub_self, add_zero,
    sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (hp e) (klFun_nonneg (div_nonneg (hx e) (hp e)))]
  constructor
  · intro H
    funext e
    by_cases he : p e = 0
    · rw [he, h e he]
    · have h1 := (mul_eq_zero.1 (H e (mem_univ e))).resolve_left he
      exact (div_eq_one_iff_eq he).1 ((klFun_eq_zero_iff (div_nonneg (hx e) (hp e))).1 h1)
  · rintro rfl e -
    by_cases he : x e = 0
    · rw [he, zero_mul]
    · rw [div_self he, InformationTheory.klFun_one, mul_zero]

variable {h : ℝ} {κ p : E → ℝ}

theorem step_mass (hs : ∑ e, p e = 1) : ∑ e, flowStep h (κ e) (p e) = 1 - h * ∑ e, κ e * p e := by
  simp only [flowStep, sub_mul, one_mul, sum_sub_distrib, hs, mul_sum, mul_assoc]

theorem step_mass_pos (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    0 < ∑ e, flowStep h (κ e) (p e) := by
  have h0 : ∀ e ∈ univ, 0 ≤ flowStep h (κ e) (p e) := fun e _ => mul_nonneg (hk e).le (hp e)
  refine lt_of_le_of_ne (sum_nonneg h0) fun h1 => ?_
  have h2 := (sum_eq_zero_iff_of_nonneg h0).1 h1.symm
  have h3 : ∑ e, p e = 0 := sum_eq_zero fun e he => (mul_eq_zero.1 (h2 e he)).resolve_left (hk e).ne'
  rw [hs] at h3
  exact one_ne_zero h3

theorem lawStep_isLaw (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) : IsLaw p (lawStep h κ p) where
  nonneg e := div_nonneg (mul_nonneg (hk e).le (hp e)) (step_mass_pos hk hp hs).le
  total := by unfold lawStep; rw [← sum_div, div_self (step_mass_pos hk hp hs).ne']
  supp e he := by unfold lawStep flowStep; rw [he, mul_zero, zero_div]

/-- The step has the edges of `p`. -/
theorem lawStep_eq_zero_iff (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (e : E) :
    lawStep h κ p e = 0 ↔ p e = 0 := by
  rw [lawStep, div_eq_zero_iff, or_iff_left (step_mass_pos hk hp hs).ne']
  unfold flowStep
  rw [mul_eq_zero, or_iff_right (hk e).ne']

/-- **The action is its least value plus the relative entropy to the step.** -/
theorem step_decomp (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) {x : E → ℝ}
    (hx : IsLaw p x) :
    stepAction h κ p x = stepCost h (∑ e, κ e * p e) + relEnt x (lawStep h κ p) / h := by
  have hZ := step_mass_pos hk hp hs
  have key : ∀ e, x e * Real.log (x e / lawStep h κ p e) =
      x e * Real.log (x e / p e) - x e * Real.log (1 - h * κ e) + x e * Real.log (∑ f, flowStep h (κ f) (p f)) := fun e => by
    by_cases h0 : x e = 0
    · simp [h0]
    · have hpe : p e ≠ 0 := fun h1 => h0 (hx.supp e h1)
      have e1 : x e / lawStep h κ p e = x e / p e / (1 - h * κ e) * ∑ f, flowStep h (κ f) (p f) := by
        have := (hk e).ne'
        have := hZ.ne'
        rw [lawStep, show flowStep h (κ e) (p e) = (1 - h * κ e) * p e from rfl]
        field_simp
      rw [e1, Real.log_mul (div_ne_zero (div_ne_zero h0 hpe) (hk e).ne') hZ.ne', Real.log_div (div_ne_zero h0 hpe) (hk e).ne']
      ring
  have h1 : relEnt x (lawStep h κ p) = relEnt x p - ∑ e, x e * Real.log (1 - h * κ e) + Real.log (∑ f, flowStep h (κ f) (p f)) := by
    rw [relEnt, sum_congr rfl fun e _ => key e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hx.total, one_mul, relEnt]
  have h2 : ∑ e, stepCost h (κ e) * x e = -(∑ e, x e * Real.log (1 - h * κ e)) / h := by
    rw [← sum_neg_distrib, sum_div]
    exact sum_congr rfl fun e _ => by unfold stepCost; ring
  rw [stepAction, h2, h1, step_mass hs, stepCost]
  ring

/-- **The least value is the cost of the mean curvature.** -/
theorem stepAction_lawStep (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    stepAction h κ p (lawStep h κ p) = stepCost h (∑ e, κ e * p e) := by
  have hl := lawStep_isLaw hk hp hs
  rw [step_decomp hk hp hs hl, (relEnt_eq_zero_iff hl.nonneg hl.nonneg (fun _ h => h) rfl).2 rfl, zero_div, add_zero]

/-- **One Ricci step is the only minimiser of the cost plus the relative entropy**: it is a law on the edges of `p`, no other such law
has a smaller action, and a law with the same action is the step. -/
theorem lawStep_unique_min (hh : 0 < h) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    IsLaw p (lawStep h κ p) ∧ ∀ x, IsLaw p x →
      stepAction h κ p (lawStep h κ p) ≤ stepAction h κ p x ∧
        (stepAction h κ p x = stepAction h κ p (lawStep h κ p) ↔ x = lawStep h κ p) := by
  have hl := lawStep_isLaw hk hp hs
  refine ⟨hl, fun x hx => ?_⟩
  have hsupp : ∀ e, lawStep h κ p e = 0 → x e = 0 := fun e he => hx.supp e ((lawStep_eq_zero_iff hk hp hs e).1 he)
  have htot : ∑ e, x e = ∑ e, lawStep h κ p e := by rw [hx.total, hl.total]
  rw [step_decomp hk hp hs hx, stepAction_lawStep hk hp hs]
  refine ⟨le_add_of_nonneg_right (div_nonneg (relEnt_nonneg hx.nonneg hl.nonneg hsupp htot) hh.le), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left hh.ne']
  exact relEnt_eq_zero_iff hx.nonneg hl.nonneg hsupp htot

/-- The step forgets the total weight. -/
theorem lawStep_smul {a : ℝ} (ha : a ≠ 0) : lawStep h κ (fun e => p e / a) = lawStep h κ p := by
  funext e
  have e1 : ∀ f, flowStep h (κ f) (p f / a) = flowStep h (κ f) (p f) / a := fun f => by unfold flowStep; ring
  unfold lawStep
  simp only [e1]
  rw [← sum_div, div_div_div_cancel_right₀ ha]

/-! ## 2. The cost and the curvature -/

/-- **The cost is at least the curvature.** -/
theorem curvature_le_stepCost {k : ℝ} (hh : 0 < h) (hk : 0 < 1 - h * k) : k ≤ stepCost h k := by
  have h1 := Real.log_le_sub_one_of_pos hk
  unfold stepCost
  rw [← neg_div, le_div_iff₀ hh]
  linarith

/-- **The cost tends to the curvature as the step goes to `0`.** -/
theorem tendsto_stepCost (k : ℝ) : Filter.Tendsto (fun h => stepCost h k) (nhdsWithin 0 {0}ᶜ) (nhds k) := by
  have hd : HasDerivAt (fun h : ℝ => -Real.log (1 - h * k)) k 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const k).const_sub 1).log (by simp)).neg
    refine h1.congr_deriv ?_
    simp
  refine (hasDerivAt_iff_tendsto_slope_zero.1 hd).congr fun h => ?_
  simp only [zero_add, zero_mul, sub_zero, Real.log_one, neg_zero, smul_eq_mul, stepCost]
  ring

/-- **At fixed curvatures the step lowers the mean curvature** by `h·Var/(1 − h·mean)`. -/
theorem mean_drop (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    ∑ e, κ e * lawStep h κ p e =
      ∑ e, κ e * p e - h * (∑ e, κ e ^ 2 * p e - (∑ e, κ e * p e) ^ 2) / (1 - h * ∑ e, κ e * p e) := by
  have hZ := step_mass_pos hk hp hs
  rw [step_mass hs] at hZ
  have h1 : ∑ e, κ e * lawStep h κ p e = (∑ e, κ e * p e - h * ∑ e, κ e ^ 2 * p e) / (1 - h * ∑ e, κ e * p e) := by
    rw [← step_mass (κ := κ) (h := h) hs, mul_sum, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun e _ => by unfold lawStep flowStep; ring
  rw [h1, div_eq_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
  ring

theorem variance_nonneg (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) : 0 ≤ ∑ e, κ e ^ 2 * p e - (∑ e, κ e * p e) ^ 2 := by
  have h1 : ∑ e, κ e ^ 2 * p e - (∑ e, κ e * p e) ^ 2 = ∑ e, (κ e - ∑ f, κ f * p f) ^ 2 * p e := by
    have h2 : ∀ e, (κ e - ∑ f, κ f * p f) ^ 2 * p e =
        κ e ^ 2 * p e - 2 * (∑ f, κ f * p f) * (κ e * p e) + (∑ f, κ f * p f) ^ 2 * p e := fun e => by ring
    simp only [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
    ring
  rw [h1]
  exact sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (hp e)

/-- The mean curvature does not rise, at fixed curvatures. -/
theorem mean_le (hh : 0 < h) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    ∑ e, κ e * lawStep h κ p e ≤ ∑ e, κ e * p e := by
  have hZ := step_mass_pos hk hp hs
  rw [step_mass hs] at hZ
  rw [mean_drop hk hp hs]
  exact sub_le_self _ (div_nonneg (mul_nonneg hh.le (variance_nonneg hp hs)) hZ.le)

/-! ## 3. The chemical potential of an edge -/

/-- The chemical potential of an edge at the law `x`. -/
def stepPotential (h : ℝ) (κ p x : E → ℝ) (e : E) : ℝ := stepCost h (κ e) + (Real.log (x e / p e) + 1) / h

/-- **It is the derivative of the action in the weight of the edge.** -/
theorem hasDerivAt_stepAction [DecidableEq E] (x : E → ℝ) (e : E) (hp : 0 < p e) (hx : 0 < x e) :
    HasDerivAt (fun y => stepAction h κ p (Function.update x e y)) (stepPotential h κ p x e) (x e) := by
  have h1 : HasDerivAt (fun y : ℝ => y * Real.log (y / p e)) (Real.log (x e / p e) + 1) (x e) := by
    have h2 := (hasDerivAt_id (x e)).mul (((hasDerivAt_id (x e)).div_const (p e)).log (div_pos hx hp).ne')
    refine h2.congr_deriv ?_
    simp only [id]
    have := hp.ne'
    have := hx.ne'
    field_simp
  have hs : ∀ (g : E → ℝ → ℝ) (g' : ℝ), HasDerivAt (g e) g' (x e) →
      HasDerivAt (fun y => ∑ f, g f (Function.update x e y f)) g' (x e) := fun g g' hg => by
    have h3 : ∀ f ∈ (univ : Finset E), HasDerivAt (fun y => g f (Function.update x e y f)) (if f = e then g' else 0) (x e) := by
      intro f _
      by_cases hf : f = e
      · subst hf; simpa using hg
      · simpa [hf] using hasDerivAt_const (x e) (g f (x f))
    simpa using HasDerivAt.fun_sum h3
  have a := hs (fun f y => stepCost h (κ f) * y) (stepCost h (κ e)) (by simpa using (hasDerivAt_id (x e)).const_mul (stepCost h (κ e)))
  have b := (hs (fun f y => y * Real.log (y / p f)) _ h1).div_const h
  exact a.add b

/-- At the step every edge has the potential `(1 − log (1 − h·mean))/h`. -/
theorem potential_lawStep (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 < p e) (hs : ∑ e, p e = 1) (e : E) :
    stepPotential h κ p (lawStep h κ p) e = (1 - Real.log (1 - h * ∑ f, κ f * p f)) / h := by
  have hZ := step_mass_pos hk (fun f => (hp f).le) hs
  have e1 : lawStep h κ p e / p e = (1 - h * κ e) / (1 - h * ∑ f, κ f * p f) := by
    have := (hp e).ne'
    rw [lawStep, step_mass hs, show flowStep h (κ e) (p e) = (1 - h * κ e) * p e from rfl]
    field_simp
  rw [step_mass hs] at hZ
  rw [stepPotential, e1, Real.log_div (hk e).ne' hZ.ne', stepCost]
  ring

/-- **The step is the chemical equilibrium**: among the positive laws it is the only one at which all edges have the same potential. -/
theorem equilibrium_step_iff (hh : 0 < h) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 < p e) (hs : ∑ e, p e = 1) {x : E → ℝ}
    (hx : ∀ e, 0 < x e) (hxs : ∑ e, x e = 1) :
    (∀ e f, stepPotential h κ p x e = stepPotential h κ p x f) ↔ x = lawStep h κ p := by
  constructor
  · intro H
    have hr : ∀ e f, x e / flowStep h (κ e) (p e) = x f / flowStep h (κ f) (p f) := fun e f => by
      have hfl : ∀ g, x g / flowStep h (κ g) (p g) = x g / p g / (1 - h * κ g) := fun g => by
        rw [div_div, mul_comm]; rfl
      have hpos : ∀ g, 0 < x g / p g / (1 - h * κ g) := fun g => div_pos (div_pos (hx g) (hp g)) (hk g)
      have hlog : ∀ g, Real.log (x g / p g / (1 - h * κ g)) = h * stepPotential h κ p x g - 1 := fun g => by
        rw [Real.log_div (div_pos (hx g) (hp g)).ne' (hk g).ne', stepPotential, stepCost]
        have := hh.ne'
        field_simp
        ring
      rw [hfl, hfl]
      exact Real.log_injOn_pos (hpos e) (hpos f) (by rw [hlog, hlog, H e f])
    funext e
    have hf : ∀ g, 0 < flowStep h (κ g) (p g) := fun g => mul_pos (hk g) (hp g)
    have h1 : x e * ∑ f, flowStep h (κ f) (p f) = flowStep h (κ e) (p e) := by
      rw [mul_sum]
      calc ∑ f, x e * flowStep h (κ f) (p f) = ∑ f, flowStep h (κ e) (p e) * x f :=
            sum_congr rfl fun f _ => by have := (div_eq_div_iff (hf e).ne' (hf f).ne').1 (hr e f); linarith
        _ = flowStep h (κ e) (p e) := by rw [← mul_sum, hxs, mul_one]
    rw [lawStep, eq_div_iff (step_mass_pos hk (fun f => (hp f).le) hs).ne', h1]
  · rintro rfl e f
    rw [potential_lawStep hk hp hs, potential_lawStep hk hp hs]

/-- **The step fixes a law exactly when the curvature is the same on all its edges.** -/
theorem lawStep_fixed_iff (hh : h ≠ 0) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    lawStep h κ p = p ↔ ∀ e, p e ≠ 0 → κ e = ∑ f, κ f * p f := by
  have hZ := (step_mass_pos hk hp hs).ne'
  have key : ∀ e, lawStep h κ p e = p e ↔ (p e ≠ 0 → κ e = ∑ f, κ f * p f) := fun e => by
    rw [lawStep, div_eq_iff hZ, step_mass hs, show flowStep h (κ e) (p e) = (1 - h * κ e) * p e from rfl]
    constructor
    · intro H hpe
      have h1 : 1 - h * κ e = 1 - h * ∑ f, κ f * p f := mul_right_cancel₀ hpe (by linarith)
      exact mul_left_cancel₀ hh (by linarith)
    · intro H
      by_cases hpe : p e = 0
      · rw [hpe]; ring
      · rw [H hpe]; ring
  exact ⟨fun H e => (key e).1 (congrFun H e), fun H => funext fun e => (key e).2 (H e)⟩

end Step

/-! ## 4. Ollivier's curvature -/

section Curvature

variable {ι : Type*} [Fintype ι]

/-- A transport plan from the law `m` to the law `n`. -/
structure IsPlan (T : ι → ι → ℝ) (m n : ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ T i j
  fst : ∀ i, ∑ j, T i j = m i
  snd : ∀ j, ∑ i, T i j = n j

/-- The transport distance of two laws for the distance `d`: the infimum of `Σ T_ij d_ij` over the plans. -/
def W1 (d : ι → ι → ℝ) (m n : ι → ℝ) : ℝ := sInf {c | ∃ T, IsPlan T m n ∧ ∑ i, ∑ j, T i j * d i j = c}

/-- Two laws have a plan, their product. -/
theorem exists_plan {m n : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hm1 : ∑ i, m i = 1) (hn1 : ∑ i, n i = 1) :
    IsPlan (fun i j => m i * n j) m n where
  nonneg i j := mul_nonneg (hm i) (hn j)
  fst i := by rw [← mul_sum, hn1, mul_one]
  snd j := by rw [← sum_mul, hm1, one_mul]

theorem W1_nonneg {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (m n : ι → ℝ) : 0 ≤ W1 d m n := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨T, hT, rfl⟩
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hT.nonneg i j) (hd i j)

theorem W1_symm {d : ι → ι → ℝ} (hd : ∀ i j, d i j = d j i) (m n : ι → ℝ) : W1 d m n = W1 d n m := by
  have key : ∀ m n : ι → ℝ, {c | ∃ T, IsPlan T m n ∧ ∑ i, ∑ j, T i j * d i j = c} ⊆
      {c | ∃ T, IsPlan T n m ∧ ∑ i, ∑ j, T i j * d i j = c} := by
    rintro m n c ⟨T, hT, rfl⟩
    refine ⟨fun i j => T j i, ⟨fun i j => hT.nonneg j i, hT.snd, hT.fst⟩, ?_⟩
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hd]
  unfold W1
  rw [Set.Subset.antisymm (key m n) (key n m)]

variable [DecidableEq ι]

/-- **Ollivier's curvature** of the pair `i ≠ j` for the transition law `P`: `1 − W₁(P_i, P_j)/d(i, j)`; a loop has curvature `0`. -/
def ollivier (d P : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else 1 - W1 d (P i) (P j) / d i j

theorem ollivier_symm {d : ι → ι → ℝ} (hd : ∀ i j, d i j = d j i) (P : ι → ι → ℝ) (i j : ι) : ollivier d P i j = ollivier d P j i := by
  unfold ollivier
  rw [W1_symm hd, hd i j]
  simp only [eq_comm]

/-- **The curvature is at most `1`.** -/
theorem ollivier_le_one {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (P : ι → ι → ℝ) (i j : ι) : ollivier d P i j ≤ 1 := by
  unfold ollivier
  split_ifs
  · exact zero_le_one
  · exact sub_le_self _ (div_nonneg (W1_nonneg hd _ _) (hd i j))

/-- So the step is defined for every `0 < h < 1`. -/
theorem one_sub_pos {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (P : ι → ι → ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : ι) :
    0 < 1 - h * ollivier d P i j := by
  have := mul_le_mul_of_nonneg_left (ollivier_le_one hd P i j) h0.le
  linarith

/-! ## 5. The step on a reversible walk -/

open YangMills

/-- **One Ricci step on a reversible walk**, with Ollivier's curvature for a fixed distance `d`: each row of transition probabilities makes
the step, and the stationary weight of `i` is multiplied by `1 − h` times the mean curvature at `i`. -/
def ricciWalk (d : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (w : Walk ι) :
    Walk ι where
  π i := w.π i * ∑ j, flowStep h (ollivier d w.P i j) (w.P i j)
  P i := lawStep h (ollivier d w.P i) (w.P i)
  π_pos i := mul_pos (w.π_pos i) (step_mass_pos (one_sub_pos hd w.P h0 h1 i) (w.P_nonneg i) (w.ward i))
  P_nonneg i := (lawStep_isLaw (one_sub_pos hd w.P h0 h1 i) (w.P_nonneg i) (w.ward i)).nonneg
  ward i := (lawStep_isLaw (one_sub_pos hd w.P h0 h1 i) (w.P_nonneg i) (w.ward i)).total
  balance i j := by
    have hZ := fun i => (step_mass_pos (one_sub_pos hd w.P h0 h1 i) (w.P_nonneg i) (w.ward i)).ne'
    unfold lawStep
    rw [mul_assoc, mul_div_cancel₀ _ (hZ i), mul_assoc, mul_div_cancel₀ _ (hZ j), ollivier_symm hs w.P j i]
    unfold flowStep
    linear_combination (1 - h * ollivier d w.P i j) * w.balance i j

variable {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (w : Walk ι)

/-- **The conductances make the record's step** `c ↦ (1 − hκ) c`. -/
theorem ricciWalk_c (i j : ι) : (ricciWalk d hd hs h h0 h1 w).c i j = flowStep h (ollivier d w.P i j) (w.c i j) := by
  have hZ := (step_mass_pos (one_sub_pos hd w.P h0 h1 i) (w.P_nonneg i) (w.ward i)).ne'
  show w.π i * (∑ j, flowStep h (ollivier d w.P i j) (w.P i j)) * (flowStep h (ollivier d w.P i j) (w.P i j) / _) = _
  rw [mul_assoc, mul_div_cancel₀ _ hZ]
  unfold flowStep Walk.c
  ring

/-- **Each row of the stepped walk is the only minimiser** of the curvature cost plus the relative entropy to the old row. -/
theorem ricciWalk_row_min (i : ι) :
    IsLaw (w.P i) ((ricciWalk d hd hs h h0 h1 w).P i) ∧ ∀ x, IsLaw (w.P i) x →
      stepAction h (ollivier d w.P i) (w.P i) ((ricciWalk d hd hs h h0 h1 w).P i) ≤ stepAction h (ollivier d w.P i) (w.P i) x ∧
        (stepAction h (ollivier d w.P i) (w.P i) x = stepAction h (ollivier d w.P i) (w.P i) ((ricciWalk d hd hs h h0 h1 w).P i) ↔
          x = (ricciWalk d hd hs h h0 h1 w).P i) :=
  lawStep_unique_min h0 (one_sub_pos hd w.P h0 h1 i) (w.P_nonneg i) (w.ward i)

/-- The law of the edges of a walk: the conductances over their sum. -/
def edgeLaw (w : Walk ι) (e : ι × ι) : ℝ := w.c e.1 e.2 / ∑ f : ι × ι, w.c f.1 f.2

omit [DecidableEq ι] in
theorem sum_c (w : Walk ι) : ∑ f : ι × ι, w.c f.1 f.2 = ∑ i, w.π i := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => w.sum_c_row_vendored i

/-- The law of the edges makes the normalised step. -/
theorem edgeLaw_ricciWalk [Nonempty ι] :
    edgeLaw (ricciWalk d hd hs h h0 h1 w) = lawStep h (fun e : ι × ι => ollivier d w.P e.1 e.2) (edgeLaw w) := by
  have hpos : ∑ f : ι × ι, w.c f.1 f.2 ≠ 0 := by rw [sum_c]; exact (sum_pos (fun i _ => w.π_pos i) univ_nonempty).ne'
  have e1 := lawStep_smul (h := h) (κ := fun e : ι × ι => ollivier d w.P e.1 e.2) (p := fun e : ι × ι => w.c e.1 e.2) hpos
  rw [show edgeLaw w = fun e : ι × ι => w.c e.1 e.2 / ∑ f : ι × ι, w.c f.1 f.2 from rfl, e1]
  funext e
  simp only [edgeLaw, lawStep, ricciWalk_c]

/-- **The law of the edges of the stepped walk is the only minimiser** of the curvature cost plus the relative entropy to the old one. -/
theorem ricciWalk_edge_min [Nonempty ι] :
    IsLaw (edgeLaw w) (edgeLaw (ricciWalk d hd hs h h0 h1 w)) ∧ ∀ x, IsLaw (edgeLaw w) x →
      stepAction h (fun e : ι × ι => ollivier d w.P e.1 e.2) (edgeLaw w) (edgeLaw (ricciWalk d hd hs h h0 h1 w)) ≤
          stepAction h (fun e : ι × ι => ollivier d w.P e.1 e.2) (edgeLaw w) x ∧
        (stepAction h (fun e : ι × ι => ollivier d w.P e.1 e.2) (edgeLaw w) x =
            stepAction h (fun e : ι × ι => ollivier d w.P e.1 e.2) (edgeLaw w) (edgeLaw (ricciWalk d hd hs h h0 h1 w)) ↔
          x = edgeLaw (ricciWalk d hd hs h h0 h1 w)) := by
  have hpos : 0 < ∑ f : ι × ι, w.c f.1 f.2 := by rw [sum_c]; exact sum_pos (fun i _ => w.π_pos i) univ_nonempty
  rw [edgeLaw_ricciWalk]
  refine lawStep_unique_min h0 (fun e => one_sub_pos hd w.P h0 h1 e.1 e.2)
    (fun e => div_nonneg (w.c_nonneg_vendored _ _) hpos.le) ?_
  unfold edgeLaw
  rw [← sum_div, div_self hpos.ne']

/-- The flow: `n` steps, each with the curvature of the current walk. -/
def ricciFlow (d : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (w : Walk ι) :
    Walk ι := (ricciWalk d hd hs h h0 h1)^[n] w

/-- **Every step of the flow is a minimiser**, for the curvature and the law of the walk it starts from. -/
theorem ricciFlow_min [Nonempty ι] (n : ℕ) (x : ι × ι → ℝ) (hx : IsLaw (edgeLaw (ricciFlow d hd hs h h0 h1 n w)) x) :
    stepAction h (fun e : ι × ι => ollivier d (ricciFlow d hd hs h h0 h1 n w).P e.1 e.2) (edgeLaw (ricciFlow d hd hs h h0 h1 n w))
        (edgeLaw (ricciFlow d hd hs h h0 h1 (n + 1) w)) ≤
      stepAction h (fun e : ι × ι => ollivier d (ricciFlow d hd hs h h0 h1 n w).P e.1 e.2) (edgeLaw (ricciFlow d hd hs h h0 h1 n w)) x := by
  have e1 : ricciFlow d hd hs h h0 h1 (n + 1) w = ricciWalk d hd hs h h0 h1 (ricciFlow d hd hs h h0 h1 n w) := by
    unfold ricciFlow; rw [Function.iterate_succ_apply']
  rw [e1]
  exact ((ricciWalk_edge_min hd hs h0 h1 (ricciFlow d hd hs h h0 h1 n w)).2 x hx).1

/-- **At every level**: on the walk of a half-step family (the counts of `q`-neighbours of a class set with their masses), the law of the
edges after a Ricci step is the only minimiser of the curvature cost plus the relative entropy to the old one. -/
theorem family_ricci_min [Nonempty ι] (F : HalfStepFamily ι) :
    IsLaw (edgeLaw F.walk) (edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) ∧ ∀ x, IsLaw (edgeLaw F.walk) x →
      stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) (edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) ≤
          stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) x ∧
        (stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) x =
            stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) (edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) ↔
          x = edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) :=
  ricciWalk_edge_min hd hs h0 h1 F.walk

end Curvature

/-! ## 6. The heat flow -/

section Heat

/-- **The heat step, for any symmetric form**: in `b(a, y) + b(y − x, y − x)/(2 dt)` the excess of `y` over the step `x − dt·a` is
`b(z, z)/(2 dt)`, `z = y − (x − dt·a)`. -/
theorem form_step_gap {V : Type*} [AddCommGroup V] [Module ℝ V] (b : LinearMap.BilinForm ℝ V) (hb : ∀ x y, b x y = b y x) {dt : ℝ}
    (hdt : dt ≠ 0) (a x y : V) :
    b a y + b (y - x) (y - x) / (2 * dt) =
      b a (x - dt • a) + b (x - dt • a - x) (x - dt • a - x) / (2 * dt) + b (y - (x - dt • a)) (y - (x - dt • a)) / (2 * dt) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x - dt • a + z := ⟨y - (x - dt • a), by abel⟩
  have e1 : x - dt • a + z - x = z - dt • a := by abel
  have e2 : x - dt • a - x = -(dt • a) := by abel
  have e3 : x - dt • a + z - (x - dt • a) = z := by abel
  rw [e1, e2, e3]
  simp only [map_sub, map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, hb z a]
  field_simp
  ring

open RH.RicciHorth RH.CascadeBridge

/-- **At every cascade level the flow step is a minimiser**, among the vectors with the same pairing with the photon: the level's form is
not positive off the photon (its Hodge index), so its negative measures the distance there. -/
theorem level_heat_min {L : CascadeLevel} {A : L.V →ₗ[ℝ] L.V} (hA : ∀ a b, L.B (A a) b = L.B a (A b)) (hAH : A L.H = 0) {dt : ℝ}
    (hdt : 0 < dt) (x y : L.V) (hy : L.B y L.H = L.B x L.H) :
    -(L.B (A x) (RH.RicciHorth.flowStep L A dt x) +
        L.B (RH.RicciHorth.flowStep L A dt x - x) (RH.RicciHorth.flowStep L A dt x - x) / (2 * dt)) ≤
      -(L.B (A x) y + L.B (y - x) (y - x) / (2 * dt)) := by
  have h1 := form_step_gap L.B L.symm hdt.ne' (A x) x y
  have h2 : L.B (y - RH.RicciHorth.flowStep L A dt x) L.H = 0 := by
    rw [LinearMap.map_sub₂, B_flowStep_H hA hAH, hy, sub_self]
  have h3 := div_nonpos_of_nonpos_of_nonneg (L.hodge _ h2) (show 0 ≤ 2 * dt by linarith)
  unfold RH.RicciHorth.flowStep at h3 ⊢
  linarith

/-- The Hecke flow of `RH.RicciHorth.rh_of_brandt_banach_heckeClip`, at a prime of the level. -/
theorem hecke_heat_min {L : CascadeLevel} {p : ℕ} (hp : p ∈ L.primes) {dt : ℝ} (hdt : 0 < dt) (x y : L.V) (hy : L.B y L.H = L.B x L.H) :
    -(L.B (heckeLap L p x) (RH.RicciHorth.flowStep L (heckeLap L p) dt x) +
        L.B (RH.RicciHorth.flowStep L (heckeLap L p) dt x - x) (RH.RicciHorth.flowStep L (heckeLap L p) dt x - x) / (2 * dt)) ≤
      -(L.B (heckeLap L p x) y + L.B (y - x) (y - x) / (2 * dt)) :=
  level_heat_min (heckeLap_selfAdj hp) (heckeLap_H hp) hdt x y hy

variable {ι : Type} [Fintype ι]

theorem wip_self_eq_zero {m : ι → ℝ} (hm : ∀ i, 0 < m i) {z : ι → ℝ} (h : wip m z z = 0) : z = 0 := by
  funext i
  have h1 := coord_sq_le hm z i
  rw [h, mul_zero] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

/-- **On every finite weighted graph the heat step is the only minimiser** of `⟨Lap x, y⟩ + ‖y − x‖²/(2 dt)` in the weighted form. -/
theorem graph_heat_min {m : ι → ℝ} (hm : ∀ i, 0 < m i) (μ : ℝ) (B : Matrix ι ι ℝ) {dt : ℝ} (hdt : 0 < dt) (x y : ι → ℝ) :
    wip m (dLap μ B x) (dStep μ dt B x) + wip m (dStep μ dt B x - x) (dStep μ dt B x - x) / (2 * dt) ≤
        wip m (dLap μ B x) y + wip m (y - x) (y - x) / (2 * dt) ∧
      (wip m (dLap μ B x) y + wip m (y - x) (y - x) / (2 * dt) =
          wip m (dLap μ B x) (dStep μ dt B x) + wip m (dStep μ dt B x - x) (dStep μ dt B x - x) / (2 * dt) ↔ y = dStep μ dt B x) := by
  let b : LinearMap.BilinForm ℝ (ι → ℝ) := LinearMap.mk₂ ℝ (wip m) wip_add_left (fun c x y => wip_smul_left c x y) wip_add_right
    (fun c x y => wip_smul_right c x y)
  have hgap : wip m (dLap μ B x) y + wip m (y - x) (y - x) / (2 * dt) =
      wip m (dLap μ B x) (dStep μ dt B x) + wip m (dStep μ dt B x - x) (dStep μ dt B x - x) / (2 * dt) +
        wip m (y - dStep μ dt B x) (y - dStep μ dt B x) / (2 * dt) := form_step_gap b (fun x y => wip_comm x y) hdt.ne' (dLap μ B x) x y
  have h2 : 0 < 2 * dt := by linarith
  rw [hgap]
  refine ⟨le_add_of_nonneg_right (div_nonneg (wip_self_nonneg hm _) h2.le), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left h2.ne']
  exact ⟨fun H => sub_eq_zero.1 (wip_self_eq_zero hm H), fun H => by rw [H, sub_self]; simp [wip]⟩

open RH.Thesis.SpectralBridge RH.Thesis.RicciClip in
open scoped InnerProductSpace in
/-- The heat flow of `RH.Thesis.RicciClip`, on a Euclidean space: the step is the only minimiser of `⟪Tx, y⟫ + ‖y − x‖²/(2 dt)`. -/
theorem clip_heat_min {n : ℕ} {dt : ℝ} (hdt : 0 < dt) (T : Vec n →ₗ[ℝ] Vec n) (x y : Vec n) :
    ⟪T x, flowMap dt T x⟫_ℝ + ‖flowMap dt T x - x‖ ^ 2 / (2 * dt) ≤ ⟪T x, y⟫_ℝ + ‖y - x‖ ^ 2 / (2 * dt) ∧
      (⟪T x, y⟫_ℝ + ‖y - x‖ ^ 2 / (2 * dt) = ⟪T x, flowMap dt T x⟫_ℝ + ‖flowMap dt T x - x‖ ^ 2 / (2 * dt) ↔ y = flowMap dt T x) := by
  let b : LinearMap.BilinForm ℝ (Vec n) := LinearMap.mk₂ ℝ (fun u v => ⟪u, v⟫_ℝ) inner_add_left (fun c u v => real_inner_smul_left u v c)
    inner_add_right (fun c u v => real_inner_smul_right u v c)
  have hgap : ⟪T x, y⟫_ℝ + ⟪y - x, y - x⟫_ℝ / (2 * dt) = ⟪T x, x - dt • T x⟫_ℝ + ⟪x - dt • T x - x, x - dt • T x - x⟫_ℝ / (2 * dt) +
      ⟪y - (x - dt • T x), y - (x - dt • T x)⟫_ℝ / (2 * dt) := form_step_gap b (fun u v => real_inner_comm v u) hdt.ne' (T x) x y
  simp only [real_inner_self_eq_norm_sq] at hgap
  have h2 : 0 < 2 * dt := by linarith
  unfold flowMap
  rw [hgap]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left h2.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-! ## 7. The heat flow after a curvature step -/

open YangMills

/-- **The heat flow on a reversible walk goes to its photon**, the stationary weights, when the walk has a gap. -/
theorem walk_heat_tendsto [Nonempty ι] (w : Walk ι) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip w.π y y ≤ wip w.π y (dLap 1 (Matrix.of w.P) y)) (hg : 0 < g) (hg2 : g ≤ 2) (x : ι → ℝ) :
    dLap 1 (Matrix.of w.P) w.π = 0 ∧
      Filter.Tendsto (fun N => dIter 1 (g / (4 * 1 ^ 2)) (Matrix.of w.P) N x) Filter.atTop
        (nhds (((∑ i, x i) / ∑ i, w.π i) • w.π)) :=
  ⟨dLap_mass w.ward w.balance, dIter_tendsto w.π_pos w.P_nonneg w.ward w.balance hgap hg (by linarith) x⟩

/-- **After a curvature step the heat flow goes to the new photon**: the walk `ricciWalk` meets every hypothesis of the every-graph heat
flow but the gap, which is assumed of the new walk. -/
theorem stepped_heat_tendsto [Nonempty ι] [DecidableEq ι] {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (w : Walk ι) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip (ricciWalk d hd hs h h0 h1 w).π y y ≤
      wip (ricciWalk d hd hs h h0 h1 w).π y (dLap 1 (Matrix.of (ricciWalk d hd hs h h0 h1 w).P) y))
    (hg : 0 < g) (hg2 : g ≤ 2) (x : ι → ℝ) :
    dLap 1 (Matrix.of (ricciWalk d hd hs h h0 h1 w).P) (ricciWalk d hd hs h h0 h1 w).π = 0 ∧
      Filter.Tendsto (fun N => dIter 1 (g / (4 * 1 ^ 2)) (Matrix.of (ricciWalk d hd hs h h0 h1 w).P) N x) Filter.atTop
        (nhds (((∑ i, x i) / ∑ i, (ricciWalk d hd hs h h0 h1 w).π i) • (ricciWalk d hd hs h h0 h1 w).π)) :=
  walk_heat_tendsto _ hgap hg hg2 x

end Heat

end RH.ChemicalPotential
