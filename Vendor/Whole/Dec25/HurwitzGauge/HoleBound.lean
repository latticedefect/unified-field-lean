import Vendor.Whole.Dec25.HurwitzWalk.Ramanujan
import Vendor.Whole.Dec25.PictureJoins.InnerHorizon

/-!
# Ramanujan for the Hurwitz walk as a bound by a hole: the inner horizon and the mined share

* **`ramanujan_iff_inner_horizon`**: `RamanujanAtTwo n p` holds exactly when the walk on the unit-invariant forms of spin `n/2` is
  bounded by the angular velocity `Ω₋` of the inner horizon of the hole of `p` (`M = (p+1)/4`, `a = √p/2`).
* `mined q = 1 - irrShare`: the share of the mass of the hole of `q` that the Penrose process can mine; `mined_eq`: it is
  `1/(q + 1)`.
* **`ramanujan_iff_mined`**: `RamanujanAtTwo n p` holds exactly when `‖W v‖² ≤ 4 m (1 - m) ‖v‖²` on those forms, `m = mined p`.
* **`ramanujan_iff_mined_weight`**: and exactly when `‖T_p v‖² ≤ (p^{n+1} + 1)² · 4 m (1 - m) ‖v‖²`, `m = mined (p^{n+1})`, the hole
  of the form's own weight.

**Triviality.** Each is `ramanujanAtTwo_iff_walk` or `ramanujanAtTwo_iff_op` with the number written as a quantity of the hole:
`4 m (1 - m) = 4q/(q+1)²` at `m = 1/(q+1)`. They are changes of name of one bound, not new bounds.

Used by name: `inner_omega_eq_spin` (`PictureJoins/InnerHorizon.lean`), `mined_eq_stiffness`, `irrShare_photon`, `spin_sq_eq`,
`photon_spin` (`PenroseProcess/`).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open RH.EichlerHurwitz RH.EichlerLink RH.HurwitzWalk RH.PenroseProcess RH.KerrComplexTime RH.FabricEntropy

theorem spin_number {q : ℝ} (hq : 0 < q) : √q / 2 / ((q + 1) / 4) = 2 * √q / (q + 1) := by
  field_simp; ring

/-- **Ramanujan for the Hurwitz walk is the bound by the inner horizon's angular velocity.** -/
theorem ramanujan_iff_inner_horizon (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RamanujanAtTwo n p ↔ ∀ v : V n, heckeOp n 1 v = v →
      ‖walk n p v‖ ≤ omm (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2) * ‖v‖ := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [RH.PictureJoins.inner_omega_eq_spin h1, spin_number (by linarith)]
  exact ramanujanAtTwo_iff_walk n hp hp2

/-- **The share of the hole of `q` that can be mined.** -/
def mined (q : ℝ) : ℝ := 1 - irrShare ((q + 1) / 4) (√q / 2)

theorem mined_eq {q : ℝ} (hq : 1 < q) : mined q = 1 / (q + 1) := by
  have h : q + 1 ≠ 0 := by linarith
  rw [mined, irrShare_photon hq.le]; field_simp; ring

theorem four_mined {q : ℝ} (hq : 1 < q) : 4 * mined q * (1 - mined q) = (2 * √q / (q + 1)) ^ 2 := by
  have h : q + 1 ≠ 0 := by linarith
  rw [mined_eq hq, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp; ring

/-- **Ramanujan for the walk is a bound by the mined share of the hole of `p`.** -/
theorem ramanujan_iff_mined (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RamanujanAtTwo n p ↔ ∀ v : V n, heckeOp n 1 v = v →
      ‖walk n p v‖ ^ 2 ≤ 4 * mined p * (1 - mined p) * ‖v‖ ^ 2 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [ramanujanAtTwo_iff_walk n hp hp2, four_mined h1]
  refine forall₂_congr fun v _ => ?_
  rw [← mul_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).symm

/-- **And by the mined share of the hole of `p^{n+1}`**, the hole of the form's own weight. -/
theorem ramanujan_iff_mined_weight (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ v : V n, heckeOp n 1 v = v → ‖heckeOp n p v‖ ^ 2 ≤
      ((p : ℝ) ^ (n + 1) + 1) ^ 2 * (4 * mined ((p : ℝ) ^ (n + 1)) * (1 - mined ((p : ℝ) ^ (n + 1)))) * ‖v‖ ^ 2 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP : (1 : ℝ) < (p : ℝ) ^ (n + 1) := one_lt_pow₀ h1 (Nat.succ_ne_zero n)
  have hs : √((p : ℝ) ^ (n + 1)) = √(p : ℝ) ^ (n + 1) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by linarith)]
  have e : ((p : ℝ) ^ (n + 1) + 1) ^ 2 * (2 * √((p : ℝ) ^ (n + 1)) / ((p : ℝ) ^ (n + 1) + 1)) ^ 2 =
      (2 * √(p : ℝ) ^ (n + 1)) ^ 2 := by
    have : (p : ℝ) ^ (n + 1) + 1 ≠ 0 := by positivity
    rw [hs, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 this)]
  rw [ramanujanAtTwo_iff_op, four_mined hP, e]
  refine forall₂_congr fun v _ => ?_
  rw [← mul_pow, rpow_eq_sqrt_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).symm

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.ramanujan_iff_inner_horizon
#print axioms RH.HurwitzGauge.mined_eq
#print axioms RH.HurwitzGauge.ramanujan_iff_mined
#print axioms RH.HurwitzGauge.ramanujan_iff_mined_weight
