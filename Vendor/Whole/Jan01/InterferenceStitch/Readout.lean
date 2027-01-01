import Vendor.Whole.Dec30.MeasurementFrobenius.Readout
import Vendor.Whole.Dec30.OpenEnd.Echo
import Vendor.Whole.Jan01.SchrodingerJoin.Washes

/-!
# The readout is what a turning clock leaves when the fringes have washed out

Tom, 2027-01-01: "wave cancelingation", "interferences".

**What the tree had**, used by name. The readout of a two-outcome measurement, `ρ ↦ ½(ρ + WρW)` (`RH.MeasurementFrobenius.readout`, 30 December), and its slow form `monitor`. The mean over time of a link that turns is zero (`RH.SchrodingerJoin.link_mean`, 1 January). Join 835 names the readout among the pieces of interference and has no theorem on it.

`turned W ρ t`: the state `ρ` after the time `t` under the clock that turns the outcome `+1` by `e^{it}` and the outcome `−1` by `e^{−it}`.

* `turned_eq`: it is the readout, plus the two cross blocks turning at the rates `2` and `−2`. **`readout_is_time`**: so its mean over time is the readout. **`kept_iff`**: a state is its own mean over time exactly when the readout does not change it.
* **`monitor_is_visibility`**: watching for a time multiplies the cross block by `r`, as the overlap of two records does in `RH.SchrodingerJoin.seen_two`, and leaves both outcomes' blocks.
* **`odd_is_dark`**: a mode that a swap of the cells sends to minus itself is zero at every cell the swap fixes, so an opening there does not see it: the opened determinant still vanishes at its energy (`RH.OpenEnd.dark_zero`).

**What it teaches.** The measurement of chapter 11 needs no collapse put in: its two outcomes turn against each other, and time takes their fringes away.

**Triviality check.** `turned_eq` is the product written out; `odd_is_dark` is `v = −v` at a fixed cell with `dark_zero`.

**What it is not.** The choice of one outcome. That a physical system has the swap for its clock.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InterferenceStitch

open Filter Topology Matrix RH.MeasurementFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A rational matrix read over `ℂ`. -/
def toC (M : Matrix ι ι ℚ) : Matrix ι ι ℂ := M.map (Rat.castHom ℂ)

omit [DecidableEq ι] in
theorem toC_mul (M N : Matrix ι ι ℚ) : toC (M * N) = toC M * toC N := Matrix.map_mul

/-- The clock: `e^{it}` on the outcome `+1`, `e^{−it}` on the outcome `−1`. -/
def turn (W : Matrix ι ι ℚ) (t : ℝ) : Matrix ι ι ℂ := Complex.exp (Complex.I * t) • toC (pPlus W) + Complex.exp (-(Complex.I * t)) • toC (pMinus W)

/-- The state after the time `t`. -/
def turned (W ρ : Matrix ι ι ℚ) (t : ℝ) : Matrix ι ι ℂ := turn W t * toC ρ * turn W (-t)

/-- **The clock runs**: `turn W (s + t) = turn W s * turn W t`. -/
theorem turn_add {W : Matrix ι ι ℚ} (hW : W * W = 1) (s t : ℝ) : turn W (s + t) = turn W s * turn W t := by
  have h1 : toC (pPlus W) * toC (pPlus W) = toC (pPlus W) := by rw [← toC_mul, pPlus_mul_self hW]
  have h2 : toC (pMinus W) * toC (pMinus W) = toC (pMinus W) := by rw [← toC_mul, pMinus_mul_self hW]
  have h3 : toC (pPlus W) * toC (pMinus W) = 0 := by rw [← toC_mul, pPlus_mul_pMinus hW]; ext; simp [toC]
  have h4 : toC (pMinus W) * toC (pPlus W) = 0 := by rw [← toC_mul, pMinus_mul_pPlus hW]; ext; simp [toC]
  simp only [turn, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4, smul_zero, add_zero, zero_add, smul_smul, ← Complex.exp_add]
  congr 3 <;> push_cast <;> ring

/-- **The turning state is the readout plus the two cross blocks, which turn.** -/
theorem turned_eq (W ρ : Matrix ι ι ℚ) (t : ℝ) (i j : ι) :
    turned W ρ t i j = toC (readout W ρ) i j + toC (pPlus W * ρ * pMinus W) i j * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * t) +
      toC (pMinus W * ρ * pPlus W) i j * Complex.exp (Complex.I * ((-2 : ℝ) : ℂ) * t) := by
  obtain ⟨e, he⟩ : ∃ e, e = Complex.exp (Complex.I * t) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Complex.exp (-(Complex.I * t)) := ⟨_, rfl⟩
  have ef : e * f = 1 := by rw [he, hf, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e2 : Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * t) = e * e := by rw [he, ← Complex.exp_add]; congr 1; push_cast; ring
  have f2 : Complex.exp (Complex.I * ((-2 : ℝ) : ℂ) * t) = f * f := by rw [hf, ← Complex.exp_add]; congr 1; push_cast; ring
  have n1 : Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) = f := by rw [hf]; congr 1; push_cast; ring
  have n2 : Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ))) = e := by rw [he]; congr 1; push_cast; ring
  have hR : toC (readout W ρ) = toC (pPlus W) * toC ρ * toC (pPlus W) + toC (pMinus W) * toC ρ * toC (pMinus W) := by
    rw [readout_eq_proj, ← toC_mul, ← toC_mul, ← toC_mul, ← toC_mul]; ext; simp [toC]
  rw [hR, toC_mul, toC_mul, toC_mul, toC_mul, e2, f2, turned, turn, turn, n1, n2, ← he, ← hf]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((toC (pPlus W) * toC ρ * toC (pPlus W)) i j + (toC (pMinus W) * toC ρ * toC (pMinus W)) i j) * ef

/-- **The mean over time is the readout.** -/
theorem readout_is_time (W ρ : Matrix ι ι ℚ) (i j : ι) :
    Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, turned W ρ t i j) atTop (𝓝 (toC (readout W ρ) i j)) := by
  have c : ∀ (z : ℂ) (δ : ℝ) (T : ℝ), IntervalIntegrable (fun t : ℝ => z * Complex.exp (Complex.I * δ * t)) MeasureTheory.volume 0 T := fun z δ T =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := ((RH.SchrodingerJoin.const_mean (toC (readout W ρ) i j)).add (RH.SchrodingerJoin.link_mean (toC (pPlus W * ρ * pMinus W) i j) 2)).add
    (RH.SchrodingerJoin.link_mean (toC (pMinus W * ρ * pPlus W) i j) (-2))
  rw [if_neg two_ne_zero, if_neg (neg_ne_zero.2 two_ne_zero), add_zero, add_zero] at h
  refine h.congr fun T => ?_
  simp only [turned_eq]
  rw [intervalIntegral.integral_add ((continuous_const.intervalIntegrable _ _).add (c _ _ _)) (c _ _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (c _ _ _), mul_add, mul_add]

theorem toC_inj {M N : Matrix ι ι ℚ} (h : ∀ i j, toC M i j = toC N i j) : M = N := by
  ext i j
  have := h i j
  simpa [toC] using this

/-- **A state is its own mean over time exactly when the readout leaves it alone.** -/
theorem kept_iff (W ρ : Matrix ι ι ℚ) :
    (∀ i j, Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, turned W ρ t i j) atTop (𝓝 (toC ρ i j))) ↔ readout W ρ = ρ :=
  ⟨fun h => toC_inj fun i j => tendsto_nhds_unique (readout_is_time W ρ i j) (h i j), fun h i j => by simpa only [h] using readout_is_time W ρ i j⟩

/-- **Watching for a time is a visibility `r`**: the cross block is multiplied by `r`, and each outcome's own block is kept. -/
theorem monitor_is_visibility {W : Matrix ι ι ℚ} (hW : W * W = 1) (r : ℚ) (ρ : Matrix ι ι ℚ) :
    pPlus W * monitor W r ρ * pMinus W = r • (pPlus W * ρ * pMinus W) ∧ pPlus W * monitor W r ρ * pPlus W = pPlus W * ρ * pPlus W ∧
      pMinus W * monitor W r ρ * pMinus W = pMinus W * ρ * pMinus W := by
  have a : pPlus W * W = pPlus W := by rw [pPlus, smul_mul_assoc, add_mul, one_mul, hW, add_comm]
  have b : W * pPlus W = pPlus W := by rw [pPlus, mul_smul_comm, mul_add, mul_one, hW, add_comm]
  have c : pMinus W * W = -pMinus W := by rw [pMinus, smul_mul_assoc, sub_mul, one_mul, hW, ← smul_neg, neg_sub]
  have d : W * pMinus W = -pMinus W := by rw [pMinus, mul_smul_comm, mul_sub, mul_one, hW, ← smul_neg, neg_sub]
  have k : ∀ X Y : Matrix ι ι ℚ, X * (W * ρ * W) * Y = X * W * ρ * (W * Y) := fun X Y => by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩ <;> rw [monitor, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, k]
  · rw [a, d, mul_neg, smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
  · rw [a, b, ← add_smul]; ring_nf; rw [one_smul]
  · rw [c, d, neg_mul, neg_mul_neg, ← add_smul]; ring_nf; rw [one_smul]

/-- **An odd mode is dark at a fixed cell**: what the swap sends to minus itself is zero there, and opening the cell leaves its energy where it was. -/
theorem odd_is_dark (σ : Equiv.Perm ι) {v : ι → ℂ} (hodd : ∀ i, v (σ i) = -v i) {c : ι} (hc : σ c = c) {B : Matrix ι ι ℂ} {lam : ℂ} (hv : B *ᵥ v = lam • v)
    (hv0 : v ≠ 0) (κ w : ℂ) : v c = 0 ∧ RH.OpenEnd.D (B - RH.OpenEnd.P c) c κ lam w = 0 := by
  have h : v c = 0 := by
    have h1 := hodd c
    rw [hc] at h1
    exact self_eq_neg.1 h1
  exact ⟨h, RH.OpenEnd.dark_zero B c κ w lam v hv h hv0⟩

end RH.InterferenceStitch
