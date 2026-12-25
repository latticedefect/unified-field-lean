import Vendor.Whole.Dec25.VortexJoins.RicciHomothety
import Vendor.Whole.Dec24.GravityLaw.Friedmann.Curvature

/-!
# The unit three-sphere under the Ricci flow contracts, while the target of gravity expands

The contracting side of `RicciHomothety.lean`, in the same `IsRicciFlow` and the same Ricci tensor (`GravityLaw/Defs.lean`).

* **`isEinstein_roundThree`**: the round metric `|dx|²/(1 + |x|²/4)²` on `ℝ³` has `Ric = +2g`, computed from the Riemann
  tensor. This is the one real computation of the join.
* `roundThree_ricciFlow`, `roundThree_posDef_iff`, `roundThree_gone`: it flows as `(1 − 4t)` times itself, positive definite
  exactly for `t < 1/4`, zero at `t = 1/4`; `isEinstein_roundThree_flow`: its Einstein constant is `2/(1 − 4t)`.
* **`target_expands_sphere_contracts`**: on `(−1/2, 1/4)` the Gowdy target and the three-sphere are positive definite
  solutions of one equation, the first growing and the second shrinking; when the sphere is gone the target is `3/2` of what
  it was at `t = 0`.

**Used by name.** `ricci_diagExp`, `diagExp`, `ratio` (`GravityLaw/Calculus/Diagonal.lean`); the `coordPartial` rules
(`Calculus/Partial.lean`); `Friedmann.exp_two_log` (`Friedmann/Curvature.lean`, whose `ricci_flrw` is the pattern of the
computation); `isRicciFlow_of_isEinstein`, `isEinstein_smul`, `gowdyTarget_ricciFlow`, `gowdyTarget_posDef_iff`
(`RicciHomothety.lean`).

**How thin it is.** After `isEinstein_roundThree` everything follows from `isRicciFlow_of_isEinstein` and the sign of the
constant. The opposite directions are the opposite signs of the two curvatures, nothing more.

**What it does not say.**

* The chart covers the sphere without one point. That this is the round `S³`, and that `S³` is the group `SU(2)` with a
  bi-invariant metric, are standard facts used here only as names; neither is in Lean. The `2` equals `casimir/4` in the
  colour metric `−½ Re tr(XY)` of `su(2)`, where `casimir = 8`: a check by hand and by computer, not a theorem of the tree.
* For a general simple group ym_gap (`YMGap/RicciFlow.lean`, Lean 4.32, not importable at this pin, cited and not ported) has
  `ricciForm_eq`, `flow_hasDerivAt` and `flow_extinction` for Milnor's formula taken as the definition. `hatBeta_coarse` there
  is exact for the leading term of the running only, `transfer_ricci` holds up to the drift.
* Forward flow time on the gauge side is toward the **coarser** lattice; toward the finer one the sphere grows.
* Nothing in the tree ties the gravity lattice's `Z`, `ħ` or `n` to this flow, the two families are not coupled to each
  other, and the common time `t` in `target_expands_sphere_contracts` is only the parameter of one equation. The
  four-dimensional Gowdy metric is itself Ricci-flat and stands still (`gowdy_fixed_iff`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.TwoDim (gowdyTarget)
open scoped BigOperators Matrix

/-! ## 1. The metric -/

/-- The factor `1 + |x|²/4` of the stereographic chart of the unit three-sphere. -/
def chartThree (p : Coord 3) : ℝ := 1 + (∑ i, p i ^ 2) / 4

/-- The round metric of the unit three-sphere in its stereographic chart, `|dx|²/(1 + |x|²/4)²` on `ℝ³`. -/
def roundThree : MetricField 3 := fun p => Matrix.diagonal fun _ => 1 / (1 + (∑ i, p i ^ 2) / 4) ^ 2

theorem chartThree_pos (p : Coord 3) : 0 < chartThree p := by
  unfold chartThree
  positivity

/-- The metric is positive definite on all of `ℝ³`. -/
theorem posDef_roundThree (p : Coord 3) : (roundThree p).PosDef :=
  Matrix.PosDef.diagonal fun _ => div_pos one_pos (pow_pos (chartThree_pos p) 2)

theorem contDiff_chartThree {k : WithTop ℕ∞} : ContDiff ℝ k chartThree := by
  unfold chartThree
  fun_prop

theorem coordPartial_chartThree (l : Fin 3) (p : Coord 3) : coordPartial l chartThree p = p l / 2 := by
  have h : ∀ j : Fin 3, coordPartial l (fun q : Coord 3 => q j ^ 2) p = 2 * p j * if l = j then 1 else 0 := by
    intro j
    rw [coordPartial_pow (by fun_prop), coordPartial_coord]
    simp
  change coordPartial l (fun q => 1 + (∑ i, q i ^ 2) / 4) p = _
  rw [coordPartial_add (f := fun _ => (1 : ℝ)) (by fun_prop) (by fun_prop), coordPartial_const, coordPartial_div_const,
    coordPartial_sum _ (fun a _ => by fun_prop)]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-! ## 2. The Ricci tensor -/

/-- The exponent `−log (1 + |x|²/4)`. -/
def expoThree (_ : Fin 3) (p : Coord 3) : ℝ := -Real.log (chartThree p)

theorem roundThree_eq_diagExp : roundThree = diagExp (fun _ => 1) expoThree := by
  funext p
  unfold roundThree diagExp expoThree
  congr 1
  funext _
  rw [mul_neg, Real.exp_neg, RH.GravityLaw.Friedmann.exp_two_log (chartThree_pos p).ne', one_mul, one_div]
  rfl

theorem contDiff_expoThree (i : Fin 3) : ContDiff ℝ 2 (expoThree i) :=
  (contDiff_chartThree.log fun p => (chartThree_pos p).ne').neg

theorem coordPartial_expoThree (l i : Fin 3) :
    coordPartial l (expoThree i) = fun p => -(p l / 2 / chartThree p) := by
  funext p
  have hw : DifferentiableAt ℝ chartThree p := (contDiff_chartThree (k := 1)).differentiable (by norm_num) p
  change coordPartial l (fun q => -Real.log (chartThree q)) p = _
  rw [coordPartial_neg, coordPartial_real_comp (Real.differentiableAt_log (chartThree_pos p).ne') hw, Real.deriv_log,
    coordPartial_chartThree]
  ring

theorem coordPartial_coordPartial_expoThree (a l i : Fin 3) (p : Coord 3) :
    coordPartial a (coordPartial l (expoThree i)) p =
      -(((if a = l then 1 else 0) / 2 * chartThree p - p l / 2 * (p a / 2)) / chartThree p ^ 2) := by
  have hw : DifferentiableAt ℝ chartThree p := (contDiff_chartThree (k := 1)).differentiable (by norm_num) p
  rw [coordPartial_expoThree, coordPartial_neg,
    coordPartial_div (f := fun q => q l / 2) (by fun_prop) hw (chartThree_pos p).ne', coordPartial_div_const,
    coordPartial_coord, coordPartial_chartThree]

/-- **The round metric of the unit three-sphere is Einstein with constant `+2`**, from the Riemann tensor. -/
theorem isEinstein_roundThree : IsEinstein roundThree 2 Set.univ := by
  intro p _ k j
  have hr : ∀ a b, ratio (fun _ : Fin 3 => (1 : ℝ)) expoThree a b p = 1 := fun a b => by simp [ratio, expoThree]
  have hv : roundThree p k j = if k = j then 1 / chartThree p ^ 2 else 0 := Matrix.diagonal_apply ..
  rw [hv, roundThree_eq_diagExp, ricci_diagExp (fun _ => Or.inl rfl) fun i => (contDiff_expoThree i).contDiffAt]
  simp only [coordPartial_coordPartial_expoThree, hr, Fin.sum_univ_three]
  simp only [coordPartial_expoThree]
  have hw := (chartThree_pos p).ne'
  have hW : chartThree p = 1 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 4 := by simp [chartThree, Fin.sum_univ_three]
  generalize chartThree p = w at hw hW ⊢
  fin_cases k <;> fin_cases j <;> simp <;> field_simp <;> (try rw [hW]) <;> ring

/-! ## 3. The flow -/

/-- **The unit three-sphere under the Ricci flow is `(1 − 4t)` times itself.** -/
theorem roundThree_ricciFlow :
    IsRicciFlow (fun t => (1 - 4 * t) • roundThree) {t | t ≠ 1 / 4} Set.univ := by
  have h := isRicciFlow_of_isEinstein isEinstein_roundThree
  have e : homothety roundThree 2 = fun t => (1 - 4 * t) • roundThree := by
    funext t
    unfold homothety
    congr 1
    ring
  rw [e] at h
  exact fun t ht => h t fun h0 => ht (by linarith)

/-- It is positive definite exactly for `t < 1/4`. -/
theorem roundThree_posDef_iff (t : ℝ) (p : Coord 3) : ((1 - 4 * t) • roundThree p).PosDef ↔ t < 1 / 4 := by
  constructor
  · intro h
    have h1 := h.diag_pos (i := 0)
    rw [Matrix.smul_apply, smul_eq_mul] at h1
    have h2 := pos_of_mul_pos_left h1 (posDef_roundThree p).diag_pos.le
    linarith
  · intro h
    exact (posDef_roundThree p).smul (by linarith)

/-- At `t = 1/4` nothing is left of it. -/
theorem roundThree_gone : (1 - 4 * (1 / 4 : ℝ)) • roundThree = 0 := by
  norm_num

/-- At flow time `t` it is Einstein with constant `2/(1 − 4t)`, unbounded as `t → 1/4`. -/
theorem isEinstein_roundThree_flow {t : ℝ} (ht : t ≠ 1 / 4) :
    IsEinstein ((1 - 4 * t) • roundThree) (2 / (1 - 4 * t)) Set.univ :=
  isEinstein_smul (fun h0 => ht (by linarith)) isEinstein_roundThree

/-- **One flow, two directions.** On `(−1/2, 1/4)` both families are positive definite solutions of the same equation; as
`t` grows the target of the Gowdy wave map grows and the three-sphere shrinks; at `t = 1/4` the sphere is zero and the target
is `3/2` of what it was at `t = 0`. -/
theorem target_expands_sphere_contracts :
    IsRicciFlow (fun t => (1 + 2 * t) • gowdyTarget) (Set.Ioo (-1 / 2) (1 / 4)) Set.univ ∧
    IsRicciFlow (fun t => (1 - 4 * t) • roundThree) (Set.Ioo (-1 / 2) (1 / 4)) Set.univ ∧
    (∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 4), (∀ p, ((1 + 2 * t) • gowdyTarget p).PosDef) ∧
      ∀ p, ((1 - 4 * t) • roundThree p).PosDef) ∧
    (∀ s t : ℝ, s < t → (∀ p, ((1 + 2 * t) • gowdyTarget p - (1 + 2 * s) • gowdyTarget p).PosDef) ∧
      ∀ p, ((1 - 4 * s) • roundThree p - (1 - 4 * t) • roundThree p).PosDef) ∧
    (1 + 2 * (1 / 4 : ℝ)) • gowdyTarget = (3 / 2 : ℝ) • gowdyTarget ∧ (1 - 4 * (1 / 4 : ℝ)) • roundThree = 0 := by
  refine ⟨fun t ht => gowdyTarget_ricciFlow t ht.1.ne', fun t ht => roundThree_ricciFlow t ht.2.ne, fun t ht =>
    ⟨fun p => (gowdyTarget_posDef_iff t p).2 ht.1, fun p => (roundThree_posDef_iff t p).2 ht.2⟩, fun s t hst =>
    ⟨fun p => ?_, fun p => ?_⟩, by norm_num, roundThree_gone⟩
  · rw [← sub_smul]
    exact (posDef_gowdyTarget p).smul (by linarith)
  · rw [← sub_smul]
    exact (posDef_roundThree p).smul (by linarith)

end RH.VortexJoins

#print axioms RH.VortexJoins.isEinstein_roundThree
#print axioms RH.VortexJoins.roundThree_ricciFlow
#print axioms RH.VortexJoins.roundThree_posDef_iff
#print axioms RH.VortexJoins.roundThree_gone
#print axioms RH.VortexJoins.isEinstein_roundThree_flow
#print axioms RH.VortexJoins.target_expands_sphere_contracts
