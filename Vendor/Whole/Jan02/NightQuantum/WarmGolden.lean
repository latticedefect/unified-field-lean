import Vendor.Whole.Dec31.ThermalFlow.Thermal
import Vendor.Whole.Dec30.MeasurementFrobenius.GoldenBell
import Vendor.Whole.Jan01.ThesisCh11.Bell

/-!
# The warm golden pair breaks Bell's inequality at every temperature but zero

**Tom's idea** (thesis, chapter 11, §11.5.2): two golden cells joined reach `2√2` in Bell's experiment, where any two cells that only share a record reach 2.

The golden cell has two waves, of the energies `E₁ = 1/φ`, `E₂ = −φ`, a distance `√5` apart. Join two of them so that each by itself is warm, at the inverse temperature `β`: both in the same wave, with the amplitude `e^{−βE/2}` (`RH.NightQuantum.JoinedPair.joined`). In the two places of the cell that state is the matrix `half β = e^{−βA/2}`, `A` the golden block.

* `half_wave`: on a wave of `A` with the value `λ`, `half β` is `e^{−βλ/2}`. **`half_is_joined`**: so, in the two waves, it is the joined pair.
* `overlap β = 1/cosh(√5 β/2)`. **`overlap_eq`**: it is the overlap of the two energies, `2√(w₁w₂)/(w₁ + w₂)` for the weights `w = e^{−βE}`: 1 if they weigh the same, 0 if only one is left.
* **`means`**: in this state `⟨Z ⊗ Z⟩ = 1`, `⟨X ⊗ X⟩ = overlap β`, and the two mixed means are 0. `Z`, `X` are the golden pair `gZ`, `gX`.
* **`bell_value`**: with the near axes `Z`, `X` and the far axes `(Z ± kX)/√(1 + k²)`, `k` the overlap, Bell's sum is `2√(1 + k²)`.
* **`always_above_two`**: it is above 2 for every `β`. `at_zero`: `2√2` at `β = 0`, chapter 11's `chsh_golden`. **`cold_limit`**: it tends to 2 as `β → ∞` and, being above 2 at every `β`, reaches it only there.

**What it teaches.** What two cells share in Bell's experiment is how little their energies tell the two waves apart. Only when nothing but the lowest wave is left is there nothing to share.

**What it is not.** The pair is one pure state, and `β` is the warmth of one half seen alone. Nothing is said of a pair that is itself warm, in a bath: that is another state. That these axes are the best for this state is known (Horodecki) and not proved here.

**Triviality check.** Two-by-two matrices. New is the value with `√5` of the golden cell, and that it never falls to 2.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.WarmGolden

open Matrix RH.MeasurementFrobenius Filter Topology
open scoped Kronecker

/-- The golden block, over the real numbers. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, -1]

theorem Z_form : gZ = (√5)⁻¹ • !![1, -2; -2, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [gZ, gZc, gM]

theorem X_form : gX = (√5)⁻¹ • !![2, 1; 1, -2] := by ext i j; fin_cases i <;> fin_cases j <;> simp [gX, gXc, gN]

/-- `e^{−βA/2}`, written with `A = (√5 Z − 1)/2`. -/
def half (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Real.exp (β / 4) • (Real.cosh (√5 * β / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sinh (√5 * β / 4) • gZ)

theorem s5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem s5_pos : 0 < √5 := Real.sqrt_pos.2 (by norm_num)

theorem A_eq : A = (1 / 2 : ℝ) • (√5 • gZ - 1) := by
  rw [Z_form, smul_smul, mul_inv_cancel₀ s5_pos.ne', one_smul]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]

/-- **On a wave of the golden block `half β` is `e^{−βλ/2}`.** -/
theorem half_wave {v : Fin 2 → ℝ} {lam : ℝ} (hv : A *ᵥ v = lam • v) (β : ℝ) : half β *ᵥ v = Real.exp (-(β * lam) / 2) • v := by
  have z : √5 • (gZ *ᵥ v) = (2 * lam + 1) • v := by
    have h : (2 : ℝ) • (A *ᵥ v) = √5 • (gZ *ᵥ v) - v := by
      rw [A_eq, smul_mulVec, smul_smul, sub_mulVec, smul_mulVec, one_mulVec]; norm_num
    rw [hv, smul_smul] at h
    rw [add_smul, one_smul, h, sub_add_cancel]
  by_cases h0 : v = 0
  · rw [h0, mulVec_zero, smul_zero]
  have q : (2 * lam + 1) ^ 2 = 5 := by
    have h1 : √5 • (gZ *ᵥ (√5 • (gZ *ᵥ v))) = (2 * lam + 1) ^ 2 • v := by rw [z, mulVec_smul, smul_comm, z, smul_smul, sq]
    rw [mulVec_smul, smul_smul, s5, mulVec_mulVec, Z_sq, one_mulVec] at h1
    have h2 : ((5 : ℝ) - (2 * lam + 1) ^ 2) • v = 0 := by rw [sub_smul, h1, sub_self]
    linarith [(smul_eq_zero.1 h2).resolve_right h0]
  have z' : gZ *ᵥ v = ((2 * lam + 1) / √5) • v := by
    rw [div_eq_inv_mul, ← smul_smul, ← z, smul_smul, inv_mul_cancel₀ s5_pos.ne', one_smul]
  have r : 2 * lam + 1 = √5 ∨ 2 * lam + 1 = -√5 := by
    rcases mul_eq_zero.1 (show (2 * lam + 1 - √5) * (2 * lam + 1 + √5) = 0 by nlinarith [s5]) with h | h
    · left; linarith
    · right; linarith
  rw [half, smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, z', smul_smul, ← sub_smul, smul_smul]
  congr 1
  rcases r with h | h
  · rw [h, div_self s5_pos.ne', mul_one, Real.cosh_sub_sinh, ← Real.exp_add]; congr 1; rw [← h]; ring
  · rw [h, neg_div, div_self s5_pos.ne', mul_neg_one, sub_neg_eq_add, Real.cosh_add_sinh, ← Real.exp_add]; congr 1
    have : √5 = -(2 * lam + 1) := by linarith
    rw [this]; ring

/-- **In the two waves it is the joined pair**: both in the same wave, with the amplitude `e^{−βE/2}`. The columns of `V` are the waves. -/
theorem half_is_joined {V : Matrix (Fin 2) (Fin 2) ℝ} {E : Fin 2 → ℝ} (hV : V * Vᵀ = 1) (hE : A * V = V * diagonal E) (β : ℝ) :
    half β = V * diagonal (fun a => Real.exp (-(β * E a) / 2)) * Vᵀ := by
  have h : half β * V = V * diagonal (fun a => Real.exp (-(β * E a) / 2)) := by
    ext i a
    have w : A *ᵥ (fun k => V k a) = E a • fun k => V k a := by
      funext k
      have := congrFun (congrFun hE k) a
      rw [mul_diagonal] at this
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← this]; rfl
    have := congrFun (half_wave w β) i
    rw [mul_diagonal, mul_comm]
    exact this
  rw [← h, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- The state of the pair in the places of the two cells. -/
def state (β : ℝ) (p : Fin 2 × Fin 2) : ℝ := half β p.1 p.2

/-- The mean of `P` near and `Q` far. -/
def mean (β : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (state β ⬝ᵥ ((P ⊗ₖ Q) *ᵥ state β)) / (state β ⬝ᵥ state β)

/-- **The overlap of the two energies.** -/
def overlap (β : ℝ) : ℝ := 1 / Real.cosh (√5 * β / 2)

theorem overlap_eq {E₁ E₂ : ℝ} (h : E₁ - E₂ = √5) (β : ℝ) :
    overlap β = 2 * √(Real.exp (-(β * E₁)) * Real.exp (-(β * E₂))) / (Real.exp (-(β * E₁)) + Real.exp (-(β * E₂))) := by
  have m : √(Real.exp (-(β * E₁)) * Real.exp (-(β * E₂))) = Real.exp (-(β * (E₁ + E₂)) / 2) := by
    rw [← Real.exp_add, show -(β * E₁) + -(β * E₂) = -(β * (E₁ + E₂)) / 2 + -(β * (E₁ + E₂)) / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have s : Real.exp (-(β * E₁)) + Real.exp (-(β * E₂)) = Real.exp (-(β * (E₁ + E₂)) / 2) * (2 * Real.cosh (√5 * β / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Real.exp_add, ← Real.exp_add, ← h, add_comm]
    congr 2 <;> ring
  rw [m, s, overlap]
  have := Real.exp_pos (-(β * (E₁ + E₂)) / 2)
  have := Real.cosh_pos (√5 * β / 2)
  field_simp

theorem overlap_pos (β : ℝ) : 0 < overlap β := one_div_pos.2 (Real.cosh_pos _)

theorem double (β : ℝ) : Real.cosh (√5 * β / 2) = Real.cosh (√5 * β / 4) ^ 2 + Real.sinh (√5 * β / 4) ^ 2 := by
  rw [← Real.cosh_two_mul]; congr 1; ring

theorem inv_sq : (√5)⁻¹ * (√5)⁻¹ = 1 / 5 := by rw [← mul_inv, s5]; norm_num

theorem norm_state (β : ℝ) : state β ⬝ᵥ state β = 2 * Real.exp (β / 4) ^ 2 * Real.cosh (√5 * β / 2) := by
  rw [double]
  simp only [state, half, Z_form, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  simp
  linear_combination (10 * Real.exp (β / 4) ^ 2 * Real.sinh (√5 * β / 4) ^ 2) * inv_sq

/-- **The four means of the warm golden pair.** -/
theorem means (β : ℝ) : mean β gZ gZ = 1 ∧ mean β gX gX = overlap β ∧ mean β gZ gX = 0 ∧ mean β gX gZ = 0 := by
  have e := Real.exp_pos (β / 4)
  have c := Real.cosh_pos (√5 * β / 2)
  have cs := Real.cosh_sq (√5 * β / 4)
  have n : state β ⬝ᵥ state β ≠ 0 := by rw [norm_state]; positivity
  have r := inv_sq
  have zz : state β ⬝ᵥ ((gZ ⊗ₖ gZ) *ᵥ state β) = state β ⬝ᵥ state β := by
    rw [norm_state, double]
    simp only [state, half, Z_form, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp
    generalize (√5)⁻¹ = s at r ⊢
    generalize Real.cosh (√5 * β / 4) = C
    generalize Real.sinh (√5 * β / 4) = S
    generalize Real.exp (β / 4) = x
    linear_combination (x ^ 2 * (10 * C ^ 2 + 50 * S ^ 2 * s ^ 2 + 10 * S ^ 2)) * r
  have xx : state β ⬝ᵥ ((gX ⊗ₖ gX) *ᵥ state β) = 2 * Real.exp (β / 4) ^ 2 := by
    simp only [state, half, X_form, Z_form, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp
    generalize (√5)⁻¹ = s at r ⊢
    generalize Real.cosh (√5 * β / 4) = C at cs ⊢
    generalize Real.sinh (√5 * β / 4) = S at cs ⊢
    generalize Real.exp (β / 4) = x
    linear_combination (x ^ 2 * (10 * C ^ 2 - 50 * S ^ 2 * s ^ 2 - 10 * S ^ 2)) * r + 2 * x ^ 2 * cs
  have zx : state β ⬝ᵥ ((gZ ⊗ₖ gX) *ᵥ state β) = 0 := by
    simp only [state, half, X_form, Z_form, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp
    ring
  have xz : state β ⬝ᵥ ((gX ⊗ₖ gZ) *ᵥ state β) = 0 := by
    simp only [state, half, X_form, Z_form, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp
    ring
  refine ⟨by rw [mean, zz, div_self n], ?_, by rw [mean, zx, zero_div], by rw [mean, xz, zero_div]⟩
  rw [mean, xx, norm_state, overlap]
  field_simp

theorem mean_far (β a b : ℝ) (P Q R : Matrix (Fin 2) (Fin 2) ℝ) : mean β P (a • Q + b • R) = a * mean β P Q + b * mean β P R := by
  simp only [mean, kronecker_add, kronecker_smul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- **Bell's sum** with the near axes `Z`, `X` and the far axes `(Z ± kX)/√(1 + k²)`. -/
def bell (β : ℝ) : ℝ :=
  let n := (√(1 + overlap β ^ 2))⁻¹
  let P := n • gZ + (n * overlap β) • gX
  let Q := n • gZ + (-(n * overlap β)) • gX
  mean β gZ P + mean β gZ Q + mean β gX P - mean β gX Q

theorem bell_value (β : ℝ) : bell β = 2 * √(1 + overlap β ^ 2) := by
  obtain ⟨zz, xx, zx, xz⟩ := means β
  have p : 0 < 1 + overlap β ^ 2 := by positivity
  have s := Real.mul_self_sqrt p.le
  have s0 := Real.sqrt_pos.2 p
  simp only [bell, mean_far, zz, xx, zx, xz]
  generalize overlap β = k at *
  field_simp
  nlinarith

/-- **Above 2 at every temperature but zero.** -/
theorem always_above_two (β : ℝ) : 2 < bell β := by
  rw [bell_value]
  have : 1 < √(1 + overlap β ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith [pow_pos (overlap_pos β) 2]
  linarith

/-- With no coldness at all it is chapter 11's `2√2`. -/
theorem at_zero : bell 0 = 2 * √2 := by rw [bell_value, overlap]; norm_num

/-- **It tends to 2 as all warmth goes.** -/
theorem cold_limit : Tendsto bell atTop (𝓝 2) := by
  have c : Tendsto (fun β : ℝ => Real.cosh (√5 * β / 2)) atTop atTop := by
    have g : Tendsto Real.cosh atTop atTop :=
      tendsto_atTop_mono (fun x => by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
    refine g.comp ?_
    have := tendsto_id.const_mul_atTop (show 0 < √5 / 2 by have := s5_pos; positivity)
    exact this.congr fun β => by show √5 / 2 * β = _; ring
  have o : Tendsto overlap atTop (𝓝 0) := by
    have := c.inv_tendsto_atTop
    exact this.congr fun β => by show (Real.cosh _)⁻¹ = _; rw [overlap, one_div]
  have h : Tendsto (fun β => 2 * √(1 + overlap β ^ 2)) atTop (𝓝 (2 * √(1 + 0 ^ 2))) := ((((o.pow 2).const_add 1).sqrt).const_mul 2)
  have e : 2 * √(1 + (0 : ℝ) ^ 2) = 2 := by norm_num
  rw [e] at h
  exact h.congr fun β => (bell_value β).symm

end RH.NightQuantum.WarmGolden

#print axioms RH.NightQuantum.WarmGolden.half_is_joined
#print axioms RH.NightQuantum.WarmGolden.overlap_eq
#print axioms RH.NightQuantum.WarmGolden.means
#print axioms RH.NightQuantum.WarmGolden.bell_value
#print axioms RH.NightQuantum.WarmGolden.always_above_two
#print axioms RH.NightQuantum.WarmGolden.at_zero
#print axioms RH.NightQuantum.WarmGolden.cold_limit
