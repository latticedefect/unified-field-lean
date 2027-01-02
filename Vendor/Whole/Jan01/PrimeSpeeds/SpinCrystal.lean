import Vendor.Whole.Jan01.PrimeSpeeds.Diode

/-!
# A spin does not tell ahead from behind; a push along the axis does, and six to one is the push whose Doppler factor is six

Tom, 2027-01-01: "Derive the spin". The derivation chain, §9.1.4: "The gravitomagnetic dipole (spin along [111]) creates this asymmetry", six downstream and one upstream. `Diode.lean` proved that the crystal alone has no such split along any axis. Can a spin supply it?

* **`spin_even`**: `(−r) × (−p) = r × p`. A spin is unchanged by the crystal's inversion `s ↦ −s`, which keeps the crystal and turns ahead into behind along every axis. **`no_drift`**: so any weight on the steps that the inversion keeps has mean step zero along every axis: no diode, whatever spin is present.
* **`push_drifts`**: a push along an axis, the weight `e^{β s·a}`, drifts along it, for every `β > 0` and every axis not across all the steps. A push is a polar vector, a force or a slope of a potential: it changes sign under the inversion, as a spin does not.
* `time_values`, **`six_one_push`**: along `[111]` the steps ahead are at `+2` and those behind at `−2`, so under the push the weight ahead is `e^{4β}` times that behind. Six to one is the push with `e^{4β} = 6`, and then ahead less behind over ahead and behind is `5/7`, the chain's net flow.

`SpinHole.lean`: the spinning hole.

**What it teaches.** The split six to one is not a spin but a push. A spin is a hand, a sense of turning about the axis; it does not tell the two ends of the axis apart. What tells them apart is a slope along the axis, and the one that gives six to one has the Doppler factor six across one step of the crystal: `e^{4β} = 6`, so the push is a boost of rapidity `½ log 6` between ahead and behind.

**Triviality check.** `spin_even` is the bilinearity of the cross product; `no_drift` and `push_drifts` are the pairing `s ↔ −s`; `six_one_push` is arithmetic with the counts of `time_axis`.

**What it is not.** A reason for a push along `[111]`, or for the factor six. The derivation chain gets it from a simulation with the time axis put in.
-/

set_option autoImplicit false

namespace RH.PrimeSpeeds.Diode

open Finset Thermo47

/-! ## 1. A spin is the same seen from `s` and from `−s` -/

/-- **Angular momentum does not change when every position and every momentum is turned round**: `(−r) × (−p) = r × p`. So a spin field is unchanged by the crystal's inversion `s ↦ −s`, which keeps the crystal (`neg_mem`) and turns ahead into behind along every axis (`no_diode`). -/
theorem spin_even (r p : Fin 3 → ℝ) : crossProduct (-r) (-p) = crossProduct r p := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- **A rule that the inversion keeps gives no drift.** If the weight of a step is the same at `s` and at `−s`, the mean step is zero along every axis. -/
theorem no_drift (w : ℤ × ℤ × ℤ → ℝ) (hw : ∀ s, w (-s) = w s) (a : ℤ × ℤ × ℤ) : ∑ s ∈ cuboct, w s * (dot s a : ℝ) = 0 := by
  have h : ∑ s ∈ cuboct, w s * (dot s a : ℝ) = ∑ s ∈ cuboct, w (-s) * (dot (-s) a : ℝ) :=
    sum_nbij' (fun s => -s) (fun s => -s) (fun s hs => neg_mem s hs) (fun s hs => neg_mem s hs) (fun s _ => neg_neg s) (fun s _ => neg_neg s)
      (fun s _ => by rw [neg_neg])
  have h2 : ∑ s ∈ cuboct, w (-s) * (dot (-s) a : ℝ) = -∑ s ∈ cuboct, w s * (dot s a : ℝ) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by rw [hw, dot_neg]; push_cast; ring
  linarith

/-! ## 2. A push along the axis -/

/-- **A push along an axis drifts along it.** With the weight `e^{β s·a}`, `β > 0`, the mean step has a positive part along `a`, for every axis that some step is not across. -/
theorem push_drifts {β : ℝ} (hβ : 0 < β) (a : ℤ × ℤ × ℤ) (ha : ∃ s ∈ cuboct, dot s a ≠ 0) :
    0 < ∑ s ∈ cuboct, Real.exp (β * dot s a) * (dot s a : ℝ) := by
  set S := ∑ s ∈ cuboct, Real.exp (β * dot s a) * (dot s a : ℝ)
  have h1 : S = ∑ s ∈ cuboct, Real.exp (β * dot (-s) a) * (dot (-s) a : ℝ) :=
    sum_nbij' (fun s => -s) (fun s => -s) (fun s hs => neg_mem s hs) (fun s hs => neg_mem s hs) (fun s _ => neg_neg s) (fun s _ => neg_neg s)
      (fun s _ => by rw [neg_neg])
  have key : ∀ x : ℝ, 0 ≤ (Real.exp (β * x) - Real.exp (β * -x)) * x := fun x => by
    rcases le_or_gt 0 x with hx | hx
    · exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) hx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by nlinarith))) hx.le
  have h2 : 2 * S = ∑ s ∈ cuboct, (Real.exp (β * dot s a) - Real.exp (β * -(dot s a : ℝ))) * (dot s a : ℝ) := by
    have e : ∀ s : ℤ × ℤ × ℤ, Real.exp (β * dot (-s) a) * (dot (-s) a : ℝ) = -(Real.exp (β * -(dot s a : ℝ)) * (dot s a : ℝ)) := fun s => by
      rw [dot_neg]; push_cast; ring
    have h3 := h1; simp only [e, sum_neg_distrib] at h3
    simp only [sub_mul, sum_sub_distrib]; linarith
  obtain ⟨s₀, hs₀, hne⟩ := ha
  have hpos : 0 < (Real.exp (β * dot s₀ a) - Real.exp (β * -(dot s₀ a : ℝ))) * (dot s₀ a : ℝ) := by
    have hx : (dot s₀ a : ℝ) ≠ 0 := by exact_mod_cast hne
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.exp_lt_exp.2 (by nlinarith))) hx
    · exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith))) hx
  have h4 : 0 < ∑ s ∈ cuboct, (Real.exp (β * dot s a) - Real.exp (β * -(dot s a : ℝ))) * (dot s a : ℝ) :=
    sum_pos' (fun s _ => key _) ⟨s₀, hs₀, hpos⟩
  linarith

/-- Along the time axis every step is ahead by `2`, across, or behind by `2`. -/
theorem time_values : ∀ s ∈ cuboct, dot s (1, 1, 1) = 2 ∨ dot s (1, 1, 1) = 0 ∨ dot s (1, 1, 1) = -2 := by decide

theorem ahead_eq : cuboct.filter (fun s => 0 < dot s (1, 1, 1)) = cuboct.filter (fun s => dot s (1, 1, 1) = 2) := by decide
theorem behind_eq : cuboct.filter (fun s => dot s (1, 1, 1) < 0) = cuboct.filter (fun s => dot s (1, 1, 1) = -2) := by decide

/-- **Six to one is a push along the time axis whose Doppler factor is six.** With the weight `e^{β s·[111]}`, the weight ahead over the weight behind is `e^{4β}`: six to one exactly when `e^{4β} = 6`, and then ahead less behind over ahead and behind is `5/7`. -/
theorem six_one_push (β : ℝ) :
    (∑ s ∈ cuboct.filter (fun s => 0 < dot s (1, 1, 1)), Real.exp (β * dot s (1, 1, 1))) =
      Real.exp (4 * β) * ∑ s ∈ cuboct.filter (fun s => dot s (1, 1, 1) < 0), Real.exp (β * dot s (1, 1, 1)) ∧
    (Real.exp (4 * β) = 6 →
      let A := ∑ s ∈ cuboct.filter (fun s => 0 < dot s (1, 1, 1)), Real.exp (β * dot s (1, 1, 1))
      let B := ∑ s ∈ cuboct.filter (fun s => dot s (1, 1, 1) < 0), Real.exp (β * dot s (1, 1, 1))
      (A - B) / (A + B) = 5 / 7) := by
  have hA : ∑ s ∈ cuboct.filter (fun s => 0 < dot s (1, 1, 1)), Real.exp (β * dot s (1, 1, 1)) = 3 * Real.exp (2 * β) := by
    rw [ahead_eq, sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]]
    rw [sum_const, show (cuboct.filter fun s => dot s (1, 1, 1) = 2).card = 3 by decide]; simp; ring_nf
  have hB : ∑ s ∈ cuboct.filter (fun s => dot s (1, 1, 1) < 0), Real.exp (β * dot s (1, 1, 1)) = 3 * Real.exp (-2 * β) := by
    rw [behind_eq, sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]]
    rw [sum_const, show (cuboct.filter fun s => dot s (1, 1, 1) = -2).card = 3 by decide]; simp; ring_nf
  have e4 : Real.exp (2 * β) = Real.exp (4 * β) * Real.exp (-2 * β) := by rw [← Real.exp_add]; ring_nf
  refine ⟨by rw [hA, hB, e4]; ring, fun h => ?_⟩
  show (∑ s ∈ _, _ - ∑ s ∈ _, _) / (∑ s ∈ _, _ + ∑ s ∈ _, _) = 5 / 7
  rw [hA, hB, e4, h]
  have hp := Real.exp_pos (-2 * β)
  field_simp; ring

end RH.PrimeSpeeds.Diode
