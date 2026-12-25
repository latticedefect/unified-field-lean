import Vendor.Whole.Dec25.RootIILimit.ThermoFirstLaw

/-!
# Gibbs' relations of the rotating hole, from the readings of its Gowdy metric

**Used by name.** `GowdyReading`, `outer_reading_iff`, `hole_gowdy_first_law`, `hole_gowdy_first_law_hyp`, `holeK`, `holeK_facts`, `energy_deriv`,
`energy_is_not_the_mass` (`ThermoFirstLaw.lean`); `Horizon.first_law`, `kp_spin`, `omp_spin`, `area_spin`, `angMom_spin`, `disc_quartic`
(`Vendor/Whole/Dec24/GravityLaw/Horizon/AreaLaw.lean`; Smarr's formula enters through `hole_gowdy_first_law`); `FlipTemperature.beta`, `temp`
(`Vendor/Whole/Nov08/FlipTemperature.lean`).

**New here.**
* `GibbsAt β ψ E J S logZ x`: the two relations of a Gibbs family with one work term, at a point of any parameter space:
  `S = β E − ψ J + log Z` and `d log Z = −E dβ + J dψ` (`ψ = β Ω`). `GibbsAt.first_law`: they give `dS = β dE − ψ dJ`.
  `gibbsAt_of_first_law`: conversely the first law gives them for `log Z = S − βE + ψJ`.
* `IsHoleReading`: six functions of `(M, J)` that at every sub-extremal hole are the reading of its Gowdy metric.
* `holeAction = β (μ − Ω J) − A/4`. **`hole_action`**: it is `β μ/2`, it is `S + β Ω J`, and it is positive.
* **`hole_gibbs`**: the rotating hole satisfies `GibbsAt` with `log Z = −holeAction`: `dI = M dβ − J d(βΩ)`.
* `hole_free_energy`: `G = I/β = μ/2` has `dG = −S dT − J dΩ`.
* **`hole_ledger`**: `μ = 2TS + 2ΩJ`, `I/β = TS + ΩJ = μ/2`, `E = 4TS = 2(μ − 2ΩJ) = 4(μ − ΩJ − I/β)`.
* **`energy_heat`**: `dE = 4(T dS + S dT)`; `dE = 4 T dS` exactly in the directions with `dT = 0`; where `dΩ = 0`, `E dT = −4 T dG`; and for `J ≠ 0`
  `dE` is no multiple of `dG`. So `E` is four times `TS`, the part of `μ − ΩJ` that is not free energy.

**Triviality check.** `holeAction` is DEFINED as the Legendre transform of the entropy, so the entropy clause of `hole_gibbs` holds by definition and its
derivative clause is equivalent to the first law (`gibbsAt_of_first_law` holds for every family with a first law). What belongs to the hole is
`I = βμ/2`, that is Smarr's formula, with `dG = −S dT − J dΩ` for `G = μ/2`. The Einstein action of the rotating hole is not computed here: that `I` is its value
is the textbook reading (Gibbons–Hawking), not a theorem of this file. For the anti-de Sitter hole the tree does compute it (`AdsHole.tendsto_action_sub`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open RH.GravityLaw.Horizon (spin subExtremal subExtremal_isOpen first_law kp_spin omp_spin area_spin disc_quartic angMom_spin)
open RH.KerrComplexTime (kp omp)
open RH.FabricEntropy (area angMom)
open RH.FlipTemperature (temp beta)
open scoped Topology

/-! ## 1. Gibbs' relations with one work term -/

section General

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Gibbs' relations at a point `x` of a family**: `S = β E − ψ J + log Z` and `d log Z = −E dβ + J dψ`. For a rotating body `ψ = β Ω`. -/
structure GibbsAt (β ψ E J S logZ : X → ℝ) (x : X) : Prop where
  diff_beta : DifferentiableAt ℝ β x
  diff_psi : DifferentiableAt ℝ ψ x
  entropy : S x = β x * E x - ψ x * J x + logZ x
  deriv : HasFDerivAt logZ (-(E x • fderiv ℝ β x) + J x • fderiv ℝ ψ x) x

/-- Gibbs' relations near `x` give the first law `dS = β dE − ψ dJ` at `x`. -/
theorem GibbsAt.first_law {β ψ E J S logZ : X → ℝ} {x : X} (h : ∀ᶠ y in 𝓝 x, GibbsAt β ψ E J S logZ y)
    (hE : DifferentiableAt ℝ E x) (hJ : DifferentiableAt ℝ J x) :
    HasFDerivAt S (β x • fderiv ℝ E x - ψ x • fderiv ℝ J x) x := by
  have hx := h.self_of_nhds
  have h1 := ((hx.diff_beta.hasFDerivAt.fun_mul hE.hasFDerivAt).fun_sub (hx.diff_psi.hasFDerivAt.fun_mul hJ.hasFDerivAt)).fun_add hx.deriv
  refine (h1.congr_of_eventuallyEq (h.mono fun y hy => hy.entropy)).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The first law gives Gibbs' relations for the Legendre transform `log Z = S − β E + ψ J`. For any family. -/
theorem gibbsAt_of_first_law {β ψ E J S : X → ℝ} {x : X} (hβ : DifferentiableAt ℝ β x) (hψ : DifferentiableAt ℝ ψ x)
    (hE : DifferentiableAt ℝ E x) (hJ : DifferentiableAt ℝ J x) (hS : HasFDerivAt S (β x • fderiv ℝ E x - ψ x • fderiv ℝ J x) x) :
    GibbsAt β ψ E J S (fun y => -(β y * E y - ψ y * J y - S y)) x where
  diff_beta := hβ
  diff_psi := hψ
  entropy := by ring
  deriv := by
    have h1 := (((hβ.hasFDerivAt.fun_mul hE.hasFDerivAt).fun_sub (hψ.hasFDerivAt.fun_mul hJ.hasFDerivAt)).fun_sub hS).fun_neg
    refine h1.congr_fderiv ?_
    ext v
    simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
    ring

theorem differentiableAt_quot {f g : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (hg.fun_inv h0)

end General

/-! ## 2. The readings of the family of holes -/

/-- At every sub-extremal `(M, J)` the six numbers are the reading of the Gowdy metric of the hole. -/
def IsHoleReading (κ Ω E A J μ : ℝ × ℝ → ℝ) : Prop :=
  ∀ y ∈ subExtremal, GowdyReading (kerrP y.1 (spin y) (holeK y)) (kerrQ y.1 (spin y) (holeK y))
    (kerrLam y.1 (spin y) (holeK y)) (holeK y) (κ y) (Ω y) (E y) (A y) (J y) (μ y)

/-- There is one. -/
theorem isHoleReading_tree : IsHoleReading (fun y => kp y.1 (spin y)) (fun y => omp y.1 (spin y)) (fun y => 2 * holeK y)
    (fun y => area y.1 (spin y)) (fun y => angMom y.1 (spin y)) (fun y => y.1) := hole_gowdy_first_law_hyp

variable {κ Ω E A J μ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

theorem IsHoleReading.values (hR : IsHoleReading κ Ω E A J μ) {y : ℝ × ℝ} (hy : y ∈ subExtremal) :
    κ y = kp y.1 (spin y) ∧ Ω y = omp y.1 (spin y) ∧ E y = 2 * holeK y ∧ A y = area y.1 (spin y) ∧ J y = y.2 ∧ μ y = y.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (outer_reading_iff hy.1 (holeK_facts hy).1 (holeK_facts hy).2).1 (hR y hy)
  exact ⟨h1, h2, h3, h4, by rw [h5, angMom_spin (ne_of_gt hy.1)], h6⟩

theorem IsHoleReading.pos (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) : 0 < κ x ∧ 0 < A x ∧ 0 < μ x := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := hR.values hx
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [h1, h4, h6, kp_spin hx, area_spin hx]
  exact ⟨by positivity, by positivity, hM⟩

/-- The six readings are differentiable in `(M, J)`. -/
theorem IsHoleReading.diff (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) :
    DifferentiableAt ℝ κ x ∧ DifferentiableAt ℝ Ω x ∧ DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ J x ∧
      DifferentiableAt ℝ μ x := by
  have nb := subExtremal_isOpen.mem_nhds hx
  have hM : 0 < x.1 := hx.1
  have hd := disc_quartic hx
  have hw := Real.sqrt_pos.2 hd
  have dw : DifferentiableAt ℝ (fun y : ℝ × ℝ => √(y.1 ^ 4 - y.2 ^ 2)) x :=
    DifferentiableAt.sqrt (by fun_prop) hd.ne'
  have hden : 2 * x.1 * (x.1 ^ 2 + √(x.1 ^ 4 - x.2 ^ 2)) ≠ 0 := by positivity
  have dden : DifferentiableAt ℝ (fun y : ℝ × ℝ => 2 * y.1 * (y.1 ^ 2 + √(y.1 ^ 4 - y.2 ^ 2))) x :=
    DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.fun_add (by fun_prop) dw)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (differentiableAt_quot dw dden hden).congr_of_eventuallyEq ?_
    filter_upwards [nb] with y hy
    rw [(hR.values hy).1, kp_spin hy]
  · refine (differentiableAt_quot (differentiableAt_snd (𝕜 := ℝ)) dden hden).congr_of_eventuallyEq ?_
    filter_upwards [nb] with y hy
    rw [(hR.values hy).2.1, omp_spin hy]
  · refine (energy_deriv hx).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [nb] with y hy using (hR.values hy).2.2.1
  · refine (first_law hx).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [nb] with y hy using (hR.values hy).2.2.2.1
  · refine (differentiableAt_snd (𝕜 := ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [nb] with y hy using (hR.values hy).2.2.2.2.1
  · refine (differentiableAt_fst (𝕜 := ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [nb] with y hy using (hR.values hy).2.2.2.2.2

/-! ## 3. The action and Gibbs' relations -/

/-- The potential of the hole, `I = β (μ − Ω J) − A/4`, `β = 2π/κ`: the Legendre transform of the entropy. -/
def holeAction (κ Ω A J μ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := beta (κ y) * (μ y - Ω y * J y) - A y / 4

theorem beta_mul_temp {c : ℝ} (hc : c ≠ 0) : beta c * temp c = 1 := by
  have := pi_pos.ne'
  unfold beta temp; field_simp

/-- **The action of the rotating hole is `β M/2`**, equally `S + β Ω J`, and it is positive at every sub-extremal hole. -/
theorem hole_action (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) :
    holeAction κ Ω A J μ x = beta (κ x) * μ x / 2 ∧ holeAction κ Ω A J μ x = A x / 4 + beta (κ x) * (Ω x * J x) ∧
      0 < holeAction κ Ω A J μ x := by
  obtain ⟨-, -, h3, h4, -⟩ := hole_gowdy_first_law hR hx 0
  obtain ⟨hκ, hA, hμ⟩ := hR.pos hx
  have hb := beta_mul_temp hκ.ne'
  have e1 : holeAction κ Ω A J μ x = beta (κ x) * μ x / 2 := by
    unfold holeAction
    linear_combination (beta (κ x) / 2) * h4 + (beta (κ x) / 4) * h3 + (A x / 4) * hb
  refine ⟨e1, ?_, ?_⟩
  · rw [e1]
    linear_combination (beta (κ x) / 2) * h4 + (beta (κ x) / 4) * h3 + (A x / 4) * hb
  · rw [e1]
    have : 0 < beta (κ x) := by unfold beta; positivity
    positivity

/-- **Gibbs' relations of the rotating hole**: `S = β(M − ΩJ) + log Z` and `d log Z = −M dβ + J d(βΩ)`, `log Z = −I`, `S = A/4`, `β = 2π/κ`, every number a
reading of the Gowdy metric. -/
theorem hole_gibbs (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) :
    GibbsAt (fun y => beta (κ y)) (fun y => beta (κ y) * Ω y) μ J (fun y => A y / 4) (fun y => -holeAction κ Ω A J μ y) x := by
  obtain ⟨dκ, dΩ, -, dA, dJ, dμ⟩ := hR.diff hx
  have hκ := (hR.pos hx).1
  have dβ : DifferentiableAt ℝ (fun y => beta (κ y)) x := by
    unfold beta
    exact differentiableAt_quot (differentiableAt_const _) dκ hκ.ne'
  have hS : HasFDerivAt (fun y => A y / 4) (beta (κ x) • fderiv ℝ μ x - (beta (κ x) * Ω x) • fderiv ℝ J x) x := by
    refine (dA.hasFDerivAt.mul_const (4 : ℝ)⁻¹).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := (hole_gowdy_first_law hR hx v).1
    have hpi := pi_pos.ne'
    have hκ' := hκ.ne'
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [h1]
    unfold beta
    field_simp
    ring
  have h := gibbsAt_of_first_law dβ (dβ.fun_mul dΩ) dμ dJ hS
  have e : (fun y => -holeAction κ Ω A J μ y) = fun y => -(beta (κ y) * μ y - beta (κ y) * Ω y * J y - A y / 4) := by
    funext y; unfold holeAction; ring
  rw [e]
  exact h

/-- `dI = M dβ − J d(βΩ)` along the family of holes. -/
theorem hasFDerivAt_holeAction (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) :
    HasFDerivAt (holeAction κ Ω A J μ)
      (μ x • fderiv ℝ (fun y => beta (κ y)) x - J x • fderiv ℝ (fun y => beta (κ y) * Ω y) x) x := by
  have h := (hole_gibbs hR hx).deriv.fun_neg
  simp only [neg_neg] at h
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-! ## 4. The heat -/

/-- **The free energy of the rotating hole is half its mass**, and `dG = −S dT − J dΩ`. -/
theorem hole_free_energy (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) (v : ℝ × ℝ) :
    holeAction κ Ω A J μ x / beta (κ x) = μ x / 2 ∧
      fderiv ℝ μ x v / 2 = -(A x / 4 * fderiv ℝ (fun y => temp (κ y)) x v) - J x * fderiv ℝ Ω x v := by
  have hκ := (hR.pos hx).1
  have hb : beta (κ x) ≠ 0 := by unfold beta; positivity
  refine ⟨by rw [(hole_action hR hx).1]; field_simp, ?_⟩
  obtain ⟨dκ, dΩ, dE, -, dJ, -⟩ := hR.diff hx
  obtain ⟨h1, -, -, -, h5⟩ := hole_gowdy_first_law hR hx v
  have e : μ =ᶠ[𝓝 x] fun y => E y * (1 / 2) + 2 * (Ω y * J y) := by
    filter_upwards [subExtremal_isOpen.mem_nhds hx] with y hy
    rw [(hole_gowdy_first_law hR hy 0).2.2.2.1]; ring
  have h2 : fderiv ℝ μ x v = fderiv ℝ E x v / 2 + 2 * (Ω x * fderiv ℝ J x v + J x * fderiv ℝ Ω x v) := by
    rw [e.fderiv_eq, ((dE.hasFDerivAt.mul_const (1 / 2 : ℝ)).fun_add ((dΩ.hasFDerivAt.fun_mul dJ.hasFDerivAt).const_mul 2)).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hT : κ x / (8 * π) = temp (κ x) / 4 := by unfold temp; ring
  rw [hT] at h1
  linarith

/-- **The ledger of the rotating hole**, every entry a reading of its Gowdy metric (`T = κ/2π`, `S = A/4`, `I = holeAction`): the mass is
`2TS + 2ΩJ`; the free energy `I/β` is `TS + ΩJ`, half the mass; the energy `E = ∫ λ_τ` is `4TS`, twice the mass without `2ΩJ`, and four times what
`μ − ΩJ` has beyond the free energy. -/
theorem hole_ledger (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) :
    μ x = 2 * (temp (κ x) * (A x / 4)) + 2 * (Ω x * J x) ∧
      holeAction κ Ω A J μ x / beta (κ x) = temp (κ x) * (A x / 4) + Ω x * J x ∧
      holeAction κ Ω A J μ x / beta (κ x) = μ x / 2 ∧
      E x = 4 * (temp (κ x) * (A x / 4)) ∧
      E x = 2 * (μ x - 2 * (Ω x * J x)) ∧
      E x = 4 * (μ x - Ω x * J x - holeAction κ Ω A J μ x / beta (κ x)) := by
  obtain ⟨-, -, h3, h4, -⟩ := hole_gowdy_first_law hR hx 0
  have hG := (hole_free_energy hR hx 0).1
  rw [hG]
  refine ⟨by linarith, by linarith, rfl, h3, by linarith, by linarith⟩

/-- **What the energy of the Gowdy metric is in thermodynamics.** `dE = 4(T dS + S dT)`; it is four times the heat `T dS` exactly in the directions of
constant temperature; at constant `Ω`, `E dT = −4 T dG` with `G = I/β` the free energy; against the first law `dE = 2(dμ − 2 d(ΩJ))`; and for `J ≠ 0`, `dE` is
no multiple of `dG`. -/
theorem energy_heat (hR : IsHoleReading κ Ω E A J μ) (hx : x ∈ subExtremal) :
    (∀ v, fderiv ℝ E x v = 4 * (temp (κ x) * (fderiv ℝ A x v / 4) + A x / 4 * fderiv ℝ (fun y => temp (κ y)) x v)) ∧
      (∀ v, fderiv ℝ E x v = 4 * (temp (κ x) * (fderiv ℝ A x v / 4)) ↔ fderiv ℝ (fun y => temp (κ y)) x v = 0) ∧
      (∀ v, fderiv ℝ Ω x v = 0 → E x * fderiv ℝ (fun y => temp (κ y)) x v =
        -(4 * temp (κ x) * fderiv ℝ (fun y => holeAction κ Ω A J μ y / beta (κ y)) x v)) ∧
      (∀ v, fderiv ℝ E x v = 2 * (fderiv ℝ μ x v - 2 * (Ω x * fderiv ℝ J x v + J x * fderiv ℝ Ω x v))) ∧
      (J x ≠ 0 → ¬ ∃ c : ℝ, ∀ v, fderiv ℝ E x v = c * fderiv ℝ (fun y => holeAction κ Ω A J μ y / beta (κ y)) x v) := by
  have hA := (hR.pos hx).2.1
  have nb := subExtremal_isOpen.mem_nhds hx
  have h5 := fun v => (hole_gowdy_first_law hR hx v).2.2.2.2
  have dG : ∀ v, fderiv ℝ (fun y => holeAction κ Ω A J μ y / beta (κ y)) x v = fderiv ℝ μ x v / 2 := fun v => by
    have e : (fun y => holeAction κ Ω A J μ y / beta (κ y)) =ᶠ[𝓝 x] fun y => μ y * (1 / 2) := by
      filter_upwards [nb] with y hy
      rw [(hole_free_energy hR hy 0).1]; ring
    rw [e.fderiv_eq, ((hR.diff hx).2.2.2.2.2.hasFDerivAt.mul_const (1 / 2 : ℝ)).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  refine ⟨h5, fun v => ?_, fun v hv => ?_, fun v => ?_, fun hJ => ?_⟩
  · rw [h5 v]
    constructor
    · intro h
      have : A x * fderiv ℝ (fun y => temp (κ y)) x v = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hA.ne'
    · intro h
      rw [h]; ring
  · have h := (hole_free_energy hR hx v).2
    rw [hv] at h
    rw [dG, (hole_gowdy_first_law hR hx 0).2.2.1]
    linear_combination (4 * temp (κ x)) * h
  · have h := (hole_free_energy hR hx v).2
    have h1 := (hole_gowdy_first_law hR hx v).1
    have hT : κ x / (8 * π) = temp (κ x) / 4 := by unfold temp; ring
    rw [hT] at h1
    rw [h5 v]
    linarith
  · rintro ⟨c, hc⟩
    rw [(hR.values hx).2.2.2.2.1] at hJ
    refine (energy_is_not_the_mass hx).1 hJ ⟨c / 2, fun v => ?_⟩
    have e1 : fderiv ℝ E x = fderiv ℝ (fun y => 2 * holeK y) x := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [nb] with y hy using (hR.values hy).2.2.1
    have e2 : fderiv ℝ μ x v = v.1 := by
      have : μ =ᶠ[𝓝 x] fun y => y.1 := by filter_upwards [nb] with y hy using (hR.values hy).2.2.2.2.2
      rw [this.fderiv_eq, (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]; rfl
    rw [← e1, hc v, dG, e2]
    ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.GibbsAt.first_law
#print axioms RH.GravityLaw.RootIILimit.gibbsAt_of_first_law
#print axioms RH.GravityLaw.RootIILimit.isHoleReading_tree
#print axioms RH.GravityLaw.RootIILimit.hole_action
#print axioms RH.GravityLaw.RootIILimit.hole_gibbs
#print axioms RH.GravityLaw.RootIILimit.hasFDerivAt_holeAction
#print axioms RH.GravityLaw.RootIILimit.hole_free_energy
#print axioms RH.GravityLaw.RootIILimit.hole_ledger
#print axioms RH.GravityLaw.RootIILimit.energy_heat
