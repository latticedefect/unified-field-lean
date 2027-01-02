import Vendor.Whole.Jan01.PairWaves.FreeBody

/-!
# A body at rest, alone: `SmallBody` is not empty

The theorem `body_falls` (`FreeBody.lean`) is about everything that meets `SmallBody`. Here is one that does, for every mass.

* `rest_d1`, `rest_d2`: the first and the second changes of `1/r`. `spot_le`: so they are at most `1/r²` and `4/r³`.
* `iso_ricci`: a field that is the same in every direction, still and without a source, has no Ricci tensor to the first order.
* **`body_at_rest`**: the flat metric with `2m/r` on top, and a path that stays where it is.

**What it is not.** A body in the field of others: for that `SmallBody` asks for a solution of the first-order equations on a metric that is not flat, and none is built here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped ContDiff

/-- The path of a body at rest. -/
def atRest : ℝ → Coord 3 := fun _ => 0

/-- The place, without the time. -/
def inSpace (a : Fin 4) (q : Coord 4) : ℝ := if a = 0 then 0 else q a

theorem rest_smooth : ContDiff ℝ ∞ atRest := contDiff_const

theorem spot_d (a b : Fin 4) (q : Coord 4) : coordPartial b (inSpace a) q = if a ≠ 0 ∧ b = a then 1 else 0 := by
  by_cases h : a = 0
  · have : inSpace a = fun _ => 0 := by funext q; simp [inSpace, h]
    rw [this, coordPartial_const]; simp [h]
  · have : inSpace a = fun q => q a := by funext q; simp [inSpace, h]
    rw [this, coordPartial_coord]; simp [h]

section rest
variable {q : Coord 4}

theorem rest_half (a : Fin 4) (q : Coord 4) : coordPartial a (far2 atRest) q / 2 = inSpace a q := by
  obtain ⟨e1, e2, e3, e0⟩ := far2_half rest_smooth q
  have v : ∀ i, velC atRest i q = 0 := fun i => by simp [velC, atRest]
  fin_cases a
  · exact e0.trans (by simp [onto, v, inSpace])
  · exact e1.trans (by simp [off, atRest, inSpace])
  · exact e2.trans (by simp [off, atRest, inSpace])
  · exact e3.trans (by simp [off, atRest, inSpace])

/-- The first and the second changes of `1/r`. -/
theorem rest_d1 (h : far2 atRest q ≠ 0) (a : Fin 4) : coordPartial a (farK atRest) q = -(farK atRest q ^ 3 * inSpace a q) := by rw [(far_d rest_smooth h a).2, rest_half]

theorem rest_d2 (h : far2 atRest q ≠ 0) (b a : Fin 4) : coordPartial b (coordPartial a (farK atRest)) q = 3 * farK atRest q ^ 5 * inSpace a q * inSpace b q - farK atRest q ^ 3 * (if a ≠ 0 ∧ b = a then 1 else 0) := by
  have K := (farK_smooth rest_smooth h).differentiableAt (by simp)
  have O : DifferentiableAt ℝ (inSpace a) q := by unfold inSpace; split_ifs <;> fun_prop
  have ev : coordPartial a (farK atRest) =ᶠ[𝓝 q] fun q => -1 * (farK atRest q * (farK atRest q * farK atRest q) * inSpace a q) := by
    filter_upwards [far_open rest_smooth h] with y hy; rw [rest_d1 hy]; ring
  rw [Covariance.coordPartial_congr b ev, coordPartial_const_mul, Covariance.coordPartial_mul b (K.fun_mul (K.fun_mul K)) O, Covariance.coordPartial_mul b K (K.fun_mul K), Covariance.coordPartial_mul b K K, rest_d1 h, spot_d]; ring

/-- No place is farther off in one direction than in all. -/
theorem spot_le (h : far2 atRest q ≠ 0) (a : Fin 4) : 0 < farK atRest q ∧ |farK atRest q * inSpace a q| ≤ 1 := by
  have p : 0 < farK atRest q := by rw [farK]; exact inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (far2_nonneg q) h.symm))
  refine ⟨p, abs_le_one_iff_mul_self_le_one.2 ?_⟩
  have k := K_sq h
  have s : inSpace a q ^ 2 ≤ far2 atRest q := by
    fin_cases a <;> simp [inSpace, far2, off, atRest] <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
  have := mul_le_mul_of_nonneg_left s (sq_nonneg (farK atRest q))
  nlinarith
end rest

/-- A field that is the same in every direction, still and without a source, has no Ricci tensor to the first order. -/
theorem iso_ricci (D : Fin 4 → Fin 4 → ℝ) (c : ℝ) (sym : ∀ x y, D x y = D y x) (still : ∀ x, D 0 x = 0) (lap : D 1 1 + D 2 2 + D 3 3 = 0) (k j : Fin 4) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * ((if b = j then c * D a k else 0) + (if b = k then c * D a j else 0) - (if k = j then c * D a b else 0) - (if a = b then c * D k j else 0)) = 0 := by
  have s' : ∀ x, D x 0 = 0 := fun x => by rw [sym, still]
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, eta, Matrix.diagonal_apply, still, s', sym 2 1, sym 3 1, sym 3 2] <;> first | ring1 | linear_combination (-c) * lap | linear_combination (-(c / 2)) * lap

/-- **A body at rest with nothing else near**: its field `2m/r` and the flat metric are a `SmallBody`, for every mass. So the conditions of `SmallBody` can hold. -/
theorem body_at_rest (m : ℝ) : SmallBody (fun _ => eta 4) (fun q => Matrix.of fun a b => ownField m atRest a b q) atRest m := by
  have F : ∀ a b, ownField m atRest a b = fun q => if a = b then 2 * m * farK atRest q else 0 := fun a b => by
    have v : ∀ j q, bodyV m atRest j q = 0 := fun j q => by
      have : velV atRest j (q 0) = 0 := by fin_cases j <;> simp [velV, atRest]
      rw [bodyV, this]; ring
    funext q; unfold ownField partA partB; simp only [v, mul_zero, ite_self, add_zero, bodyU]
    split_ifs <;> ring
  have F0 : ∀ a b, (fun q => (Matrix.of fun a b => ownField m atRest a b q : Matrix (Fin 4) (Fin 4) ℝ) a b) = if a = b then fun q => 2 * m * farK atRest q else fun _ => 0 := fun a b => by
    show ownField m atRest a b = _; rw [F]; split_ifs <;> rfl
  have d1 : ∀ c a b q, coordPartial c (fun q => (Matrix.of fun a b => ownField m atRest a b q : Matrix (Fin 4) (Fin 4) ℝ) a b) q = if a = b then 2 * m * coordPartial c (farK atRest) q else 0 := fun c a b q => by
    rw [F0]; split_ifs <;> simp only [coordPartial_const_mul, coordPartial_const]
  have d2 : ∀ x c a b q, coordPartial x (coordPartial c fun q => (Matrix.of fun a b => ownField m atRest a b q : Matrix (Fin 4) (Fin 4) ℝ) a b) q = if a = b then 2 * m * coordPartial x (coordPartial c (farK atRest)) q else 0 := fun x c a b q => by
    rw [show (coordPartial c fun q => (Matrix.of fun a b => ownField m atRest a b q : Matrix (Fin 4) (Fin 4) ℝ) a b) = if a = b then fun q => 2 * m * coordPartial c (farK atRest) q else fun _ => 0 from funext fun q => by rw [d1]; split_ifs <;> rfl]
    split_ifs <;> simp only [coordPartial_const_mul, coordPartial_const]
  have sy : ∀ q : Coord 4, (Matrix.of fun a b => ownField m atRest a b q : Matrix (Fin 4) (Fin 4) ℝ).IsSymm := fun q => by
    ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply, F, eq_comm]
  refine ⟨⟨fun a b => contDiffAt_const, rfl, fun c a b => coordPartial_const _ _ _⟩, rest_smooth, rfl, fun i => by simp [atRest], sy, 8 * |m|, 1, one_pos, fun q _ hq => ?_⟩
  have sm : ∀ a b, ContDiffAt ℝ ∞ (fun q => (Matrix.of fun a b => ownField m atRest a b q : Matrix (Fin 4) (Fin 4) ℝ) a b) q := fun a b => by
    rw [F0]; split_ifs
    · exact contDiffAt_const.mul (farK_smooth rest_smooth hq)
    · exact contDiffAt_const
  have K := (spot_le hq 0).1
  have S := fun a => (spot_le hq a).2
  have m0 := abs_nonneg m
  have pow : ∀ {x : ℝ} {n : ℕ}, |x| ≤ 4 * farK atRest q ^ n → |2 * m * x| ≤ 8 * |m| * farK atRest q ^ n := fun {x n} h => by
    rw [abs_mul, abs_mul, abs_two]; have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * |m|); linarith
  have cut : ∀ {P : Prop} [Decidable P] {x y : ℝ}, 0 ≤ y → |x| ≤ y → |if P then x else 0| ≤ y := fun {P _ x y} h0 h => by split_ifs <;> simpa
  refine ⟨sm, fun k j => ?_, fun a b => ?_, fun c a b => ?_, fun c d a b => ?_, fun c a b => ?_⟩
  · have r := hasDerivAt_ricci (h := fun q => Matrix.of fun a b => ownField m atRest a b q) eta_det_ne eta_isSymm sy (fun a b => (sm a b).of_le two_top) k j
    refine r.congr_deriv ?_
    simp only [linRicci, eta_inv, d2]
    have lap : coordPartial 1 (coordPartial 1 (farK atRest)) q + coordPartial 2 (coordPartial 2 (farK atRest)) q + coordPartial 3 (coordPartial 3 (farK atRest)) q = 0 := (lapl_far rest_smooth hq).1
    have sym : ∀ x y, coordPartial x (coordPartial y (farK atRest)) q = coordPartial y (coordPartial x (farK atRest)) q := fun x y => by
      rw [rest_d2 hq, rest_d2 hq]
      by_cases e : x = y
      · subst e; rfl
      · rw [if_neg fun c => e c.2, if_neg fun c => e c.2.symm]; ring
    exact iso_ricci (fun x y => coordPartial x (coordPartial y (farK atRest)) q) (2 * m) sym (fun x => by show coordPartial 0 (coordPartial x (farK atRest)) q = 0; rw [rest_d2 hq]; by_cases e : x = 0 <;> simp [inSpace, e, eq_comm]) lap k j
  · show |ownField m atRest a b q| ≤ _
    rw [F]; refine cut (by positivity) ?_
    have := pow (x := farK atRest q) (n := 1) (by rw [pow_one, abs_of_pos K]; linarith); rwa [pow_one] at this
  · rw [d1]; refine cut (by positivity) (pow ?_)
    rw [rest_d1 hq, show -(farK atRest q ^ 3 * inSpace c q) = -(farK atRest q ^ 2 * (farK atRest q * inSpace c q)) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < farK atRest q ^ 2)]
    have := mul_le_mul_of_nonneg_left (S c) (by positivity : 0 ≤ farK atRest q ^ 2); have p : 0 < farK atRest q ^ 2 := by positivity
    linarith
  · rw [d2]; refine cut (by positivity) (pow ?_)
    have p : 0 < farK atRest q ^ 3 := by positivity
    have e : coordPartial c (coordPartial d (farK atRest)) q = farK atRest q ^ 3 * (3 * ((farK atRest q * inSpace d q) * (farK atRest q * inSpace c q)) - if d ≠ 0 ∧ c = d then 1 else 0) := by rw [rest_d2 hq]; ring
    have u : |(farK atRest q * inSpace d q) * (farK atRest q * inSpace c q)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (S d) (abs_nonneg _) (S c)
    have w : |3 * ((farK atRest q * inSpace d q) * (farK atRest q * inSpace c q)) - if d ≠ 0 ∧ c = d then 1 else 0| ≤ 4 := by
      have := abs_le.1 u; rw [abs_le]; split_ifs <;> constructor <;> linarith [this.1, this.2]
    rw [e, abs_mul, abs_of_pos p]; have := mul_le_mul_of_nonneg_left w p.le; linarith
  · have e : (fun p => (Matrix.of fun a b => ownField m atRest a b p : Matrix (Fin 4) (Fin 4) ℝ) a b - ownField m atRest a b p) = fun _ => 0 := funext fun p => sub_self _
    rw [e, coordPartial_const, abs_zero]; positivity

end RH.PairWaves

end

#print axioms RH.PairWaves.body_at_rest
