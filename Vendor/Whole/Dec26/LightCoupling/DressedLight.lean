import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits

/-!
# The coupling of light dressed by the walks at level 167: what the equation says, and that it is not the measured number

Tom, 2026-12-26: "the electron is leaky"; "not full confienment and the coupling between that leak and the lattice is alpha"; "prve it". The equation is Chapter 6's with no digits,
`β = 137 + Tr[B (β − B)⁻¹] + 1/240`, `B = B₂(167)`, `β = 1/α`.

* **`steps_is_mean`**: put walkers on the level-167 graph and let every step cost `α`. Their partition function is `gas β = 1/det(1 − α B)`, and the term that dresses the coupling is their mean number of
  steps, `−β d/dβ log gas`. So the equation says: the inverse coupling is a bare value plus the mean number of steps of walkers who pay the coupling itself for every step (`Dressed`).
* **`light_at_167`**: with the bare value `137 + 1/240` there is exactly one such coupling, and `137.036032 < β < 137.036033`.
* **`every_coupling`**: every `β > 3` is the dressed coupling of exactly one bare value. The walks single out none; what decides is the `137 + 1/240` that is put in.
* **`not_measured`**: it is not the measured number. CODATA 2022 has `137.035999177(21)`; the difference is `3.35·10⁻⁵`, more than a thousand times the error. `bare_of_measured`: the measured number would need a bare
  value smaller by more than `3·10⁻⁵`.

**What was asked and is not proved.** That the coupling of light *is* the level-167 number. As an equality with the measured number it is false for this equation, by `not_measured`. The version with eight digits
(`RH.AlphaDigits.alpha_fixed_point`, `137.0359990840`) agrees with CODATA 2018, `137.035999084(21)`, and is 4.4 errors below CODATA 2022; where the digits come from is on record in
`review_checks_2026-10-18/alpha_rhs_test.md`. Nothing here is a lattice gauge theory: on a lattice of light alone the coupling is a free number, and no theorem of the tree gives one in which matter that hops by
`B₂(167)` moves it to `137 + 1/240` plus the steps. Three things would have to come out and not be put in: `137`, `1/240`, and why each step costs `α`. How far each does is in
`RH.OneUnit` and `RH.TwelveRound`: the cost of a step does, `144 − 7` does as a count of couplings between contacts (why the seven hold no share does not), and the `1/240` does not.

**Triviality check.** `every_coupling` and `dressed_unique` are one line each from the walk series being decreasing. `steps_is_mean` is the derivative of the logarithm of a determinant. The bracket is `AlphaDigits`'
method with other constants.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DressedLight

open Matrix RH.GapSurvival RH.AlphaDigits

/-! ### The gas of walkers -/

/-- The mean number of steps: `Tr[B (β − B)⁻¹]`, over the spectrum. -/
def steps (β : ℝ) : ℝ := ∑ i, spec167 i / (β - spec167 i)

/-- The partition function of walkers on the level-167 graph, every step paid with `α = 1/β`: `1/det(1 − α B)`. -/
def gas (β : ℝ) : ℝ := ((1 - (1 / β) • BR).det)⁻¹

lemma steps_eq_trace {β : ℝ} (hβ : 3 < β) : steps β = (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace := by
  have h := alpha167_eq_trace hβ
  unfold alpha167 alphaMap at h
  unfold steps; linarith

lemma factor_pos {β : ℝ} (hβ : 3 < β) (i : Fin 15) : 0 < 1 - spec167 i / β := by
  have h := spec167_le i
  rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma det_eq {β : ℝ} : (1 - (1 / β) • BR).det = ∏ i, (1 - spec167 i / β) := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  have e : 1 - (1 / β) • BR = P167 * diagonal (fun i => 1 - spec167 i / β) * Q167 := by
    have d : diagonal (fun i => 1 - spec167 i / β) = (1 : Matrix (Fin 15) (Fin 15) ℝ) - (1 / β) • diagonal spec167 := by
      ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    rw [d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ, Matrix.mul_smul, Matrix.smul_mul, ← B167_diag]
  rw [e, det_mul, det_mul, det_diagonal]
  have h : P167.det * Q167.det = 1 := by rw [← det_mul, hPQ, det_one]
  calc P167.det * (∏ i, (1 - spec167 i / β)) * Q167.det = (P167.det * Q167.det) * ∏ i, (1 - spec167 i / β) := by ring
    _ = _ := by rw [h, one_mul]

lemma gas_pos {β : ℝ} (hβ : 3 < β) : 0 < gas β := by
  rw [gas, det_eq]; exact inv_pos.mpr (Finset.prod_pos fun i _ => factor_pos hβ i)

lemma log_gas {β : ℝ} (hβ : 3 < β) : Real.log (gas β) = -∑ i, Real.log (1 - spec167 i / β) := by
  rw [gas, det_eq, Real.log_inv, Real.log_prod fun i _ => (factor_pos hβ i).ne']

/-- **What dresses the coupling is a mean number of steps**: `−β d/dβ` of the logarithm of the gas is `Tr[B (β − B)⁻¹]`. -/
theorem steps_is_mean {β : ℝ} (hβ : 3 < β) : HasDerivAt (fun b => Real.log (gas b)) (-(steps β / β)) β := by
  have hb : β ≠ 0 := by linarith
  have h1 : ∀ i, HasDerivAt (fun b => Real.log (1 - spec167 i / b)) (spec167 i / β / (β - spec167 i)) β := fun i => by
    have hi := spec167_le i
    have hd : β - spec167 i ≠ 0 := by linarith
    have hf : 1 - spec167 i * β⁻¹ ≠ 0 := by simpa [div_eq_mul_inv] using (factor_pos hβ i).ne'
    have h := (((hasDerivAt_inv hb).const_mul (spec167 i)).const_sub 1).log hf
    have e : (fun b => Real.log (1 - spec167 i / b)) = fun b => Real.log (1 - spec167 i * b⁻¹) := by funext b; rw [div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    have hf' : 1 - spec167 i * β⁻¹ = (β - spec167 i) / β := by field_simp
    rw [hf']; field_simp
  have h2 : HasDerivAt (fun b => -∑ i, Real.log (1 - spec167 i / b)) (-∑ i, spec167 i / β / (β - spec167 i)) β := (HasDerivAt.fun_sum fun i _ => h1 i).neg
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hβ] with b hb' using log_gas hb'
  · rw [steps, Finset.sum_div]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [div_div, div_div, mul_comm]

/-! ### The dressed coupling -/

/-- The coupling dresses itself: its inverse is a bare value and the mean number of steps of walkers who pay the coupling itself for every step. -/
def Dressed (bare β : ℝ) : Prop := 3 < β ∧ β = bare + steps β

lemma steps_shift (β : ℝ) : steps β = alphaFull β - 137 - delta := by unfold steps alphaFull alphaMap; ring

lemma gap_strictMono : StrictMonoOn (fun β => β - steps β) (Set.Ioi 3) := by
  intro x hx y hy hxy
  have h := resolvent_strictAnti hx hxy
  show x - steps x < y - steps y
  unfold steps; linarith

/-- **The bare value decides everything**: every coupling is the dressed one of exactly one bare value. The walks by themselves single out none. -/
theorem every_coupling {β : ℝ} (hβ : 3 < β) : ∃! bare, Dressed bare β :=
  ⟨β - steps β, ⟨hβ, by ring⟩, fun b hb => by have := hb.2; linarith⟩

/-- A bare value has at most one dressed coupling. -/
theorem dressed_unique {bare x y : ℝ} (hx : Dressed bare x) (hy : Dressed bare y) : x = y :=
  gap_strictMono.injOn hx.1 hy.1 (by have h1 := hx.2; have h2 := hy.2; show x - steps x = y - steps y; linarith)

/-- The bare value of the closed equation at level 167, with no digits. -/
def bare167 : ℝ := 137 + 1 / 240

lemma counts : sigma 1 = 4 ∧ sigma 2 = 50 ∧ sigma 3 = 34 ∧ sigma 4 = 278 ∧ sigma 5 = 284 ∧ sigma 6 = 1844 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma lo : (137.036032 : ℝ) < bare167 + steps 137.036032 := by
  have h := alphaFull_lower (β := (137.036032 : ℝ)) (by norm_num) (N := 5) (by decide)
  rw [steps_shift]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := counts
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4, s5] at h
  have : (137.036032 : ℝ) < bare167 + (((4 : ℤ) : ℝ) / 137.036032 ^ 1 + ((50 : ℤ) : ℝ) / 137.036032 ^ 2 + ((34 : ℤ) : ℝ) / 137.036032 ^ 3 + ((278 : ℤ) : ℝ) / 137.036032 ^ 4 +
      ((284 : ℤ) : ℝ) / 137.036032 ^ 5) := by unfold bare167; norm_num
  linarith

lemma hi : bare167 + steps 137.036033 < (137.036033 : ℝ) := by
  have h := alphaFull_upper (β := (137.036033 : ℝ)) (by norm_num) (N := 5) (by decide)
  rw [steps_shift]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := counts
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4, s5, s6] at h
  have : bare167 + (((4 : ℤ) : ℝ) / 137.036033 ^ 1 + ((50 : ℤ) : ℝ) / 137.036033 ^ 2 + ((34 : ℤ) : ℝ) / 137.036033 ^ 3 + ((278 : ℤ) : ℝ) / 137.036033 ^ 4 +
      ((284 : ℤ) : ℝ) / 137.036033 ^ 5) + ((1844 : ℤ) : ℝ) / (137.036033 ^ 5 * (137.036033 - 3)) < (137.036033 : ℝ) := by unfold bare167; norm_num
  linarith

lemma steps_continuousOn : ContinuousOn steps (Set.Ioi 3) := by
  unfold steps
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun b hb => ?_
  have h := spec167_le i
  have hb' : (3 : ℝ) < b := hb
  have h2 : 0 < b - spec167 i := by linarith
  exact h2.ne'

/-- **The level-167 equation has one coupling**, between `137.036032` and `137.036033`. -/
theorem light_at_167 : ∃! β, Dressed bare167 β ∧ 137.036032 < β ∧ β < 137.036033 := by
  have hc : ContinuousOn (fun β => β - (bare167 + steps β)) (Set.Icc 137.036032 137.036033) :=
    (continuousOn_id.sub (continuousOn_const.add (steps_continuousOn.mono fun b hb => by have := hb.1; show (3 : ℝ) < b; norm_num at this ⊢; linarith)))
  obtain ⟨β, hβ, h0⟩ := intermediate_value_Icc (by norm_num) hc (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by have := lo; linarith, by have := hi; linarith⟩)
  have h0' : β = bare167 + steps β := by
    have h0 : β - (bare167 + steps β) = 0 := h0
    linarith
  have h1 : (137.036032 : ℝ) < β := lt_of_le_of_ne hβ.1 fun h => by have := lo; rw [← h] at h0'; linarith
  have h2 : β < (137.036033 : ℝ) := lt_of_le_of_ne hβ.2 fun h => by have := hi; rw [h] at h0'; linarith
  have h3 : (3 : ℝ) < β := by linarith
  exact ⟨β, ⟨⟨h3, h0'⟩, h1, h2⟩, fun y hy => dressed_unique hy.1 ⟨h3, h0'⟩⟩

/-- **It is not the measured number**: the measured inverse coupling, `137.035999177` with an error of `0.000000021` (CODATA 2022), is at least a thousand times that error away from it. -/
theorem not_measured {β : ℝ} (h : Dressed bare167 β) : 1000 * 0.000000021 < β - 137.035999177 := by
  obtain ⟨b, ⟨hb, h1, -⟩, -⟩ := light_at_167
  rw [dressed_unique h hb]; norm_num at h1 ⊢; linarith

/-- The bare value the measured number would need: less than `137 + 1/240` by more than `0.00003`. -/
theorem bare_of_measured {bare : ℝ} (h : Dressed bare 137.035999177) : bare < bare167 - 0.00003 := by
  have h2 := h.2
  have h3 : (137.035999177 : ℝ) - steps 137.035999177 < 137.036032 - steps 137.036032 := gap_strictMono (show (137.035999177 : ℝ) ∈ Set.Ioi 3 by norm_num) (show (137.036032 : ℝ) ∈ Set.Ioi 3 by norm_num) (by norm_num)
  have h4 := alphaFull_lower (β := (137.035999177 : ℝ)) (by norm_num) (N := 3) (by decide)
  have s1 := sigma_one; have s2 := sigma_two; have s3 := sigma_three
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3] at h4
  have h5 := steps_shift 137.035999177
  have : (137.035999177 : ℝ) - (((4 : ℤ) : ℝ) / 137.035999177 ^ 1 + ((50 : ℤ) : ℝ) / 137.035999177 ^ 2 + ((34 : ℤ) : ℝ) / 137.035999177 ^ 3) < bare167 - 0.00003 := by unfold bare167; norm_num
  linarith

end RH.DressedLight

end
