import Vendor.Whole.Dec28.CellDefect.Cell

/-!
# The count on the grid: twenty-four taken by the sheet, one given back by each direction off it

Tom, 2026-12-29: "Count on ℤ⁴ / Count idle walls against turn-carrying surfaces on blocks of the real 4D grid".

A turn lies in one sheet of the grid. To leading order at weak coupling the links wander as charges in the turn.

* **`off_sheet_split`**: with `D μ` the covariant step along `μ`, the faces and the gauge condition together are the sum over all links of the charge's own Laplacian, and one more term that holds only links of the sheet. So each link that points off the sheet is a free charge that goes round in the turn, by itself, and nothing else of it sees the turn. `of_shifts`: the steps of the grid qualify, whatever the turn in the sheet.
* `landau`: a charge that goes round a flat sheet with the turn `x` weighs `x/sinh x` of what it weighs with none (the sum over the levels `(2n + 1) x`). `back x = 1 − x/sinh x` is what one direction off the sheet gives back; the two links of the sheet, with their own spin and less the two gauge directions, take `taken x = (2 cosh 2x − 2) x/sinh x`.
* **`taken_gt`**: at every turn `x > 0` the sheet takes more than `24` times what one direction gives back. **`taken_wins`**: so with at most `24` directions off the sheet more is taken than given back, at every turn. Four dimensions have two.
* **`back_limit`, `taken_limit`**: for a small turn they are `x²/6` and `4 x²`: `24` to `1`.
* **`count`**: with the tree's integral over the cell (`RH.CellDefect.cell_running`), two directions of the grid and `s` further ones that are one link long at each site leave `(24 − (2 + s))/6`, and nothing at `s = 22` (`balance_iff`).

**Not Lean**: that the determinants are the leading order of the partition function. The drift of finite blocks of `ℤ⁴`, held at a turn on the boundary, is computed in `compute/z4_drift.py`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OffSheet

open Real Finset Filter Topology

/-! ## Links off the sheet are free charges -/

section split

open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} [Fintype ι]

/-- **The faces and the gauge condition split**: every link carries the Laplacian of a charge, and what is left holds only links of the sheet `P`. -/
theorem off_sheet_split [DecidableEq ι] (D : ι → E →L[ℂ] E) (P : Finset ι) (h : ∀ μ ν, ¬(μ ∈ P ∧ ν ∈ P) → ∀ v, adjoint (D ν) (D μ v) = D μ (adjoint (D ν) v)) (a : ι → E) :
    1 / 2 * ∑ μ, ∑ ν, ‖D μ (a ν) - D ν (a μ)‖ ^ 2 + ‖∑ μ, adjoint (D μ) (a μ)‖ ^ 2 =
      ∑ ν, ∑ μ, ‖D μ (a ν)‖ ^ 2 + ∑ μ ∈ P, ∑ ν ∈ P, ((⟪adjoint (D μ) (a μ), adjoint (D ν) (a ν)⟫_ℂ).re - (⟪D μ (a ν), D ν (a μ)⟫_ℂ).re) := by
  have e1 : ∀ μ ν, ‖D μ (a ν) - D ν (a μ)‖ ^ 2 = ‖D μ (a ν)‖ ^ 2 + ‖D ν (a μ)‖ ^ 2 - 2 * (⟪D μ (a ν), D ν (a μ)⟫_ℂ).re := fun μ ν => by
    have := @norm_sub_sq ℂ E _ _ _ (D μ (a ν)) (D ν (a μ))
    rw [show (⟪D μ (a ν), D ν (a μ)⟫_ℂ).re = RCLike.re ⟪D μ (a ν), D ν (a μ)⟫_ℂ from rfl, this]; ring
  have e2 : ‖∑ μ, adjoint (D μ) (a μ)‖ ^ 2 = ∑ μ, ∑ ν, (⟪adjoint (D μ) (a μ), adjoint (D ν) (a ν)⟫_ℂ).re := by
    have := @inner_self_eq_norm_sq ℂ E _ _ _ (∑ μ, adjoint (D μ) (a μ))
    rw [← this, sum_inner, map_sum]
    exact sum_congr rfl fun μ _ => by rw [inner_sum, map_sum]; rfl
  have e3 : ∑ μ, ∑ ν, ‖D ν (a μ)‖ ^ 2 = ∑ μ, ∑ ν, ‖D μ (a ν)‖ ^ 2 := sum_comm
  have e4 : ∑ μ, ∑ ν, ((⟪adjoint (D μ) (a μ), adjoint (D ν) (a ν)⟫_ℂ).re - (⟪D μ (a ν), D ν (a μ)⟫_ℂ).re) =
      ∑ μ ∈ P, ∑ ν ∈ P, ((⟪adjoint (D μ) (a μ), adjoint (D ν) (a ν)⟫_ℂ).re - (⟪D μ (a ν), D ν (a μ)⟫_ℂ).re) := by
    have z : ∀ μ ν, ¬(μ ∈ P ∧ ν ∈ P) → (⟪adjoint (D μ) (a μ), adjoint (D ν) (a ν)⟫_ℂ).re - (⟪D μ (a ν), D ν (a μ)⟫_ℂ).re = 0 := fun μ ν hn => by
      rw [sub_eq_zero, ← adjoint_inner_left (D ν) (a μ) (D μ (a ν)), h μ ν hn, ← adjoint_inner_right (D μ) (adjoint (D ν) (a ν)) (a μ)]
      exact inner_re_symm (𝕜 := ℂ) _ _
    rw [← sum_subset (subset_univ P) fun μ _ hμ => sum_eq_zero fun ν _ => z μ ν fun hh => hμ hh.1]
    exact sum_congr rfl fun μ _ => (sum_subset (subset_univ P) fun ν _ hν => z μ ν fun hh => hν hh.2).symm
  rw [e2, ← e4]
  simp only [e1, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [e3]
  ring

/-- **The steps of the grid qualify**: shifts that keep the norm and commute give steps `T μ − 1` for the split. -/
theorem of_shifts {T T' : E →L[ℂ] E} (h : T * T' = T' * T) (hu : adjoint T' * T' = 1) (hu' : T' * adjoint T' = 1) (v : E) :
    adjoint (T' - 1) ((T - 1) v) = (T - 1) (adjoint (T' - 1) v) := by
  have k : adjoint T' * T = T * adjoint T' := by
    calc adjoint T' * T = adjoint T' * (T * T') * adjoint T' := by rw [mul_assoc, mul_assoc, hu', mul_one]
      _ = T * adjoint T' := by rw [h, ← mul_assoc, hu, one_mul]
  have k' : ∀ w, adjoint T' (T w) = T (adjoint T' w) := fun w => congrArg (fun S : E →L[ℂ] E => S w) k
  have o : adjoint (1 : E →L[ℂ] E) = 1 := by
    have := star_one (R := E →L[ℂ] E); rwa [star_eq_adjoint] at this
  have i : ∀ w, (1 : E →L[ℂ] E) w = w := fun _ => rfl
  rw [map_sub, o]
  simp only [sub_apply, i, map_sub, k']
  abel

end split

/-! ## A charge going round -/

/-- What one direction off the sheet gives back, at the turn `x`. -/
def back (x : ℝ) : ℝ := 1 - x / sinh x

/-- What the two links of the sheet take, with their spin and less the two gauge directions. -/
def taken (x : ℝ) : ℝ := (2 * cosh (2 * x) - 2) * (x / sinh x)

/-- The levels of a charge in the turn `x`. -/
theorem landau {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ => 2 * x * exp (-((2 * n + 1) * x))) (x / sinh x) := by
  have h1 : exp (-(2 * x)) < 1 := by have := exp_lt_exp.2 (show -(2 * x) < 0 by linarith); rwa [exp_zero] at this
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le h1).mul_left (2 * x * exp (-x))
  have e : 2 * x * exp (-x) * (1 - exp (-(2 * x)))⁻¹ = x / sinh x := by
    have h2 : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
    have h3 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    have h4 : 0 < sinh x := sinh_pos_iff.2 hx
    have h5 : 1 - exp (-(2 * x)) ≠ 0 := by linarith
    rw [← div_eq_mul_inv, div_eq_div_iff h5 h4.ne', sinh_eq, h2]
    linear_combination x * h3
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [← exp_nat_mul, mul_assoc (2 * x), ← exp_add]
  congr 2; ring

theorem taken_eq {x : ℝ} (hx : 0 < x) : taken x = 4 * (x * sinh x) := by
  have h4 : 0 < sinh x := sinh_pos_iff.2 hx
  unfold taken
  rw [cosh_two_mul, cosh_sq]
  field_simp; ring

/-- `6 (sinh x − x) ≤ x² sinh x`, term by term. -/
lemma sinh_up {x : ℝ} (hx : 0 ≤ x) : 6 * (sinh x - x) ≤ x ^ 2 * sinh x := by
  have h := hasSum_sinh x
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [range_one, sum_singleton] at h1
  have h2 := h1.mul_left 6
  have h3 := h.mul_left (x ^ 2)
  have := hasSum_le (fun n => ?_) h2 h3
  · simpa using this
  · have f : ((2 * (n + 1) + 1).factorial : ℝ) = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have p : (0 : ℝ) < (2 * n + 1).factorial := by positivity
    rw [f, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) p]
    have e : x ^ (2 * (n + 1) + 1) = x ^ 2 * x ^ (2 * n + 1) := by rw [← pow_add]; congr 1; ring
    rw [e]
    have q : 0 ≤ x ^ 2 * x ^ (2 * n + 1) * (2 * n + 1).factorial := by positivity
    have r : (6 : ℝ) ≤ (2 * n + 3) * (2 * n + 2) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left r q]

/-- `x + x³/6 ≤ sinh x`. -/
lemma sinh_low {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ sinh x := by
  have h := sum_le_hasSum (range 2) (fun n _ => by positivity) (hasSum_sinh x)
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem back_pos {x : ℝ} (hx : 0 < x) : 0 < back x := by
  have h4 : 0 < sinh x := sinh_pos_iff.2 hx
  unfold back
  rw [sub_pos, div_lt_one h4]; exact self_lt_sinh_iff.2 hx

theorem back_le {x : ℝ} (hx : 0 < x) : back x ≤ x ^ 2 / 6 := by
  have h4 : 0 < sinh x := sinh_pos_iff.2 hx
  have h := sinh_up hx.le
  unfold back
  rw [show 1 - x / sinh x = (sinh x - x) / sinh x by field_simp, div_le_div_iff₀ h4 (by norm_num)]
  linarith

/-- **At every turn the sheet takes more than twenty-four times what one direction off it gives back.** -/
theorem taken_gt {x : ℝ} (hx : 0 < x) : 24 * back x < taken x := by
  have h1 := back_le hx
  have h2 := self_lt_sinh_iff.2 hx
  rw [taken_eq hx]
  nlinarith

/-- **With at most twenty-four directions off the sheet more is taken than given back**, at every turn. -/
theorem taken_wins {k x : ℝ} (hk : k ≤ 24) (hx : 0 < x) : k * back x < taken x := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (back_pos hx).le) (taken_gt hx)

lemma sinh_div : Tendsto (fun x : ℝ => sinh x / x) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_sinh 0).tendsto_slope_zero_right
  simp only [zero_add, sinh_zero, sub_zero, cosh_zero, smul_eq_mul] at h
  exact h.congr fun x => by rw [div_eq_inv_mul]

/-- For a small turn the sheet takes `4 x²`. -/
theorem taken_limit : Tendsto (fun x => taken x / x ^ 2) (𝓝[>] 0) (𝓝 4) := by
  have h := sinh_div.const_mul 4
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt hx
  rw [taken_eq hx]; field_simp

/-- For a small turn one direction off the sheet gives back `x²/6`. -/
theorem back_limit : Tendsto (fun x => back x / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have h := (sinh_div.inv₀ one_ne_zero).const_mul (1 / 6)
  rw [inv_one, mul_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have h4 : 0 < sinh x := sinh_pos_iff.2 hx'
    have hl := sinh_low hx'.le
    unfold back
    rw [show 1 / 6 * (sinh x / x)⁻¹ = x ^ 3 / 6 / (x ^ 2 * sinh x) by field_simp, show (1 - x / sinh x) / x ^ 2 = (sinh x - x) / (x ^ 2 * sinh x) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    rw [div_le_iff₀ (by positivity)]
    linarith [back_le hx']

/-! ## The count -/

/-- **The count**: the grid has two directions off the sheet; with `s` more, one link long at each site, `(24 − (2 + s))/6` is left. -/
theorem count (s : ℝ) : ∫ x in (0 : ℝ)..1, RH.CellDefect.density 0 s x = (24 - (2 + s)) / 6 := by rw [RH.CellDefect.cell_running]; ring

/-- **Nothing is left at twenty-two more, and at no other number.** -/
theorem balance_iff (s : ℝ) : ∫ x in (0 : ℝ)..1, RH.CellDefect.density 0 s x = 0 ↔ s = 22 := by
  rw [count]; constructor <;> intro h <;> linarith

end RH.OffSheet

end

#print axioms RH.OffSheet.off_sheet_split
#print axioms RH.OffSheet.of_shifts
#print axioms RH.OffSheet.landau
#print axioms RH.OffSheet.taken_gt
#print axioms RH.OffSheet.taken_wins
#print axioms RH.OffSheet.taken_limit
#print axioms RH.OffSheet.back_limit
#print axioms RH.OffSheet.count
#print axioms RH.OffSheet.balance_iff
