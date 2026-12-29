import Vendor.Whole.Dec29.FractalFabric.Count
import Vendor.Whole.Dec28.CellDefect.Shared
import Vendor.Whole.Dec25.ToricCode.WalshDual

/-!
# The words of the cell in a steady flux: one word cannot hold it, and each other word gives back what it weighs on the cell

Tom, 2026-12-29: "is the flux constant e.g. glugging?"; "shouldn't the codes be showing you on the amplitudehedron?".

On the cell of `Gr(2, 4)` four copies choose between two ways, and the sixteen words of four letters are what can go round (`RH.CellDefect.four_words`, `fourteen`): the two constant words are the gluons, the words with one or three ones the eight fermions, those with two the six scalars. So a word with `k` ones has the spin `1 − k/2`. In a sheet with the turn `x` its levels are `(2n + 1) x − 2 (1 − k/2) x`.

* **`below_iff`**: the only level below zero is the lowest level of the word `0000`. The lowest level of a word is its number of ones less one (`lowest`). So a steady flux is no resting place, and one word says so. **`one_glug`**: every linear code holds that word, so this is so for every set of states that is a code, the amplituhedron's sixteen included.
* **`word_same`**: for a small turn each of the fourteen other words gives back `cellShare w`, what the word weighs on the cell against `dx/(x (1 − x))`: `1/3` for one or three ones, `1/6` for two. **`steady_takes`**: each of the two constant words takes `11/6`. **`fourteen_give`**: the fourteen give back `11/3`, which is all that the two take.
* **`code_drift`**: so for a code `C` that holds both constant words the drift in the flux is the weight on the cell of the words that are missing from `C`.
* **`dual_drift`**: and that is `|C| (A₂/4 + A₄/3)`, with `A₂`, `A₄` the numbers of words with two and with four ones in the dual code. **`drift_nonneg`**, **`drift_zero_iff`**: it is never negative, and zero only for all sixteen words.
* `crossed`: two sheets that cross without a common direction, turned by `x` and `y`: the lowest level of a gluon is `−|x − y|`, so a steady flux can rest only if both turn alike.

**What it says.** Whether a flux flows steadily and whether the coupling drifts are two questions. The first is settled by the word `0000`, which is always there. The second is settled by which words are missing. In the amplituhedron's theory the flux does not flow steadily either, and nothing drifts.

**Not here**: what the flux breaks into. In the tree, a flux that is a closed word on the faces of `(ℤ/L)⁴` is the same through every place (`RH.ToricCode.wrapAt_eq_wrap`) and needs at least `L²` faces (`RH.ToricCode.sq_le_weight`). That the word `0000` settles into such a word is not shown.

**Physics, not Lean**: that a state of spin `σ` and unit charge has these levels in a steady turn, and that the determinants are the leading order.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxWords

open Real Finset Filter Topology RH.OffSheet RH.CellDefect RH.ToricCode

/-- A word of four letters. -/
abbrev Word := Fin 4 → ZMod 2

/-- The number of ones. -/
def ones (w : Word) : ℕ := (univ.filter fun i => w i = 1).card

lemma ones_zero_iff (w : Word) : ones w = 0 ↔ w = 0 := by revert w; decide
lemma ones_four_iff (w : Word) : ones w = 4 ↔ w = 1 := by revert w; decide
lemma ones_le (w : Word) : ones w ≤ 4 := by revert w; decide

/-! ## Levels -/

/-- The levels of the word `w` in the turn `x`: spin `1 − ones/2`. -/
def level (n : ℕ) (w : Word) (x : ℝ) : ℝ := (2 * n + 1) * x - 2 * (1 - (ones w : ℝ) / 2) * x

/-- **The lowest level of a word is its number of ones, less one.** -/
theorem lowest (n : ℕ) (w : Word) (x : ℝ) : level n w x = ((ones w : ℝ) - 1) * x + 2 * n * x := by unfold level; ring

/-- **Only the word `0000` goes below zero**, and only in its lowest level. -/
theorem below_iff {x : ℝ} (hx : 0 < x) (n : ℕ) (w : Word) : level n w x < 0 ↔ n = 0 ∧ w = 0 := by
  rw [lowest]
  constructor
  · intro h
    have h1 : ((ones w : ℝ) - 1) + 2 * n < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hc hx.le]
    have h2 : (ones w + 2 * n : ℕ) < 1 := by
      have : ((ones w + 2 * n : ℕ) : ℝ) < ((1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact ⟨by omega, (ones_zero_iff w).1 (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    have : ones 0 = 0 := by decide
    rw [this]; push_cast; linarith

/-- **Every code holds exactly one state that a steady flux cannot hold.** -/
theorem one_glug (C : Submodule (ZMod 2) Word) {x : ℝ} (hx : 0 < x) : {p : ℕ × Word | p.2 ∈ C ∧ level p.1 p.2 x < 0} = {(0, 0)} := by
  ext ⟨n, w⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, below_iff hx]
  exact ⟨fun h => h.2, fun h => ⟨h.2 ▸ C.zero_mem, h⟩⟩

/-- A word going round, both charges in the mean: against no turn. -/
def round (w : Word) (x : ℝ) : ℝ := x / sinh x * cosh ((2 - (ones w : ℝ)) * x)

/-- The levels of one charge add up to its part of `round`. -/
theorem levels_sum (w : Word) {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ => 2 * x * exp (-level n w x)) (x / sinh x * exp ((2 - (ones w : ℝ)) * x)) := by
  refine ((landau hx).mul_right (exp ((2 - (ones w : ℝ)) * x))).congr_fun fun n => ?_
  rw [mul_assoc (2 * x) (exp _) (exp _), ← exp_add]
  congr 2; unfold level; ring

/-! ## What a word weighs on the cell -/

/-- The weight of a word on the cell, against the cell's own form. -/
def cellShare (w : Word) : ℝ := ∫ x in (0 : ℝ)..1, (∏ i, way x (w i)) / (x * (1 - x))

lemma prod_way (x : ℝ) (w : Word) : ∏ i, way x (w i) = x ^ (4 - ones w) * (1 - x) ^ ones w := by
  have h : ∀ b : ZMod 2, way x b = if b = 1 then 1 - x else x := fun b => by
    rcases bit b with h | h <;> subst h <;> simp [way]
  simp only [h, prod_ite, prod_const]
  have h2 : (univ.filter fun i => ¬ w i = 1).card = 4 - ones w := by revert w; decide
  rw [h2, mul_comm]; rfl

/-- The same as a fraction. -/
def shareQ (w : Word) : ℚ := if ones w = 2 then 1 / 6 else if ones w = 1 ∨ ones w = 3 then 1 / 3 else 0

lemma share_int {p : ℝ → ℝ} (hp : Continuous p) {w : Word} (h : ∀ x : ℝ, x ^ (4 - ones w) * (1 - x) ^ ones w = p x * (x * (1 - x))) : cellShare w = ∫ x in (0 : ℝ)..1, p x := by
  unfold cellShare
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h0 : x * (1 - x) ≠ 0 := mul_ne_zero hx.1.ne' (by linarith [hx.2])
  show (∏ i, way x (w i)) / (x * (1 - x)) = p x
  rw [prod_way, h, mul_div_cancel_right₀ _ h0]

/-- **One or three ones weigh `1/3`, two weigh `1/6`.** -/
theorem cellShare_eq {w : Word} (h0 : w ≠ 0) (h1 : w ≠ 1) : cellShare w = (shareQ w : ℝ) := by
  have a := ones_le w
  have b : ones w ≠ 0 := fun h => h0 ((ones_zero_iff w).1 h)
  have c : ones w ≠ 4 := fun h => h1 ((ones_four_iff w).1 h)
  have hd : ∀ (f F : ℝ → ℝ), Continuous f → (∀ x, HasDerivAt F (f x) x) → ∫ x in (0 : ℝ)..1, f x = F 1 - F 0 := fun f F hf hF =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)
  obtain h | h | h : ones w = 1 ∨ ones w = 2 ∨ ones w = 3 := by omega
  · rw [share_int (p := fun x => x ^ 2) (by fun_prop) fun x => by rw [h]; ring, hd _ (fun x => x ^ 3 / 3) (by fun_prop) fun x => ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by norm_num)]
    unfold shareQ; rw [h]; norm_num
  · rw [share_int (p := fun x => x * (1 - x)) (by fun_prop) fun x => by rw [h]; ring, hd _ (fun x => x ^ 2 / 2 - x ^ 3 / 3) (by fun_prop) fun x => (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by norm_num; ring)]
    unfold shareQ; rw [h]; norm_num
  · rw [share_int (p := fun x => (1 - x) ^ 2) (by fun_prop) fun x => by rw [h]; ring, hd _ (fun x => x - x ^ 2 + x ^ 3 / 3) (by fun_prop) fun x => (((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).add ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by norm_num; ring)]
    unfold shareQ; rw [h]; norm_num

/-! ## What a word gives back in the flux -/

lemma cosh_limit (c : ℝ) : Tendsto (fun x : ℝ => (cosh (c * x) - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (c ^ 2 / 2)) := by
  have h1 : Tendsto (fun x : ℝ => sinh (c / 2 * x) / x) (𝓝[>] 0) (𝓝 (c / 2)) := by
    have hd : HasDerivAt (fun x : ℝ => sinh (c / 2 * x)) (c / 2) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul (c / 2)).sinh
      simpa using this
    have h := hd.tendsto_slope_zero_right
    simp only [zero_add, mul_zero, sinh_zero, sub_zero, smul_eq_mul] at h
    exact h.congr fun x => (div_eq_inv_mul _ _).symm
  have h2 := (h1.pow 2).const_mul 2
  rw [show 2 * (c / 2) ^ 2 = c ^ 2 / 2 by ring] at h2
  refine h2.congr fun x => ?_
  have e : cosh (c * x) = 1 + 2 * sinh (c / 2 * x) ^ 2 := by
    rw [show c * x = 2 * (c / 2 * x) by ring, cosh_two_mul, cosh_sq]; ring
  rw [e]; ring

/-- For a small turn a word of spin `σ = 1 − ones/2` takes `(2 − ones)²/2 − 1/6`. -/
theorem round_limit (w : Word) : Tendsto (fun x => (round w x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 ((2 - (ones w : ℝ)) ^ 2 / 2 - 1 / 6)) := by
  have hr : Tendsto (fun x : ℝ => x / sinh x) (𝓝[>] 0) (𝓝 1) := by
    have := sinh_div.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun x => by rw [inv_div]
  have h := (hr.mul (cosh_limit (2 - (ones w : ℝ)))).sub back_limit
  rw [one_mul] at h
  refine h.congr fun x => ?_
  unfold round back; ring

/-- **Each of the fourteen gives back in the flux what it weighs on the cell.** -/
theorem word_same {w : Word} (h0 : w ≠ 0) (h1 : w ≠ 1) : Tendsto (fun x => (-1) ^ ones w * ((1 - round w x) / x ^ 2)) (𝓝[>] 0) (𝓝 (cellShare w)) := by
  have h := (round_limit w).const_mul (-(-1) ^ ones w)
  have a := ones_le w
  have b : ones w ≠ 0 := fun h => h0 ((ones_zero_iff w).1 h)
  have c : ones w ≠ 4 := fun h => h1 ((ones_four_iff w).1 h)
  rw [show -(-1 : ℝ) ^ ones w * ((2 - (ones w : ℝ)) ^ 2 / 2 - 1 / 6) = cellShare w by
    rw [cellShare_eq h0 h1]
    obtain e | e | e : ones w = 1 ∨ ones w = 2 ∨ ones w = 3 := by omega
    all_goals unfold shareQ; rw [e]; norm_num] at h
  exact h.congr fun x => by ring

/-- **Each of the two constant words takes `11/6`.** -/
theorem steady_takes {w : Word} (h : w = 0 ∨ w = 1) : Tendsto (fun x => (round w x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (11 / 6)) := by
  have h2 := round_limit w
  have e : (2 - (ones w : ℝ)) ^ 2 / 2 - 1 / 6 = 11 / 6 := by
    rcases h with rfl | rfl
    · rw [(ones_zero_iff 0).2 rfl]; norm_num
    · rw [(ones_four_iff 1).2 rfl]; norm_num
  rwa [e] at h2

lemma shareQ_const : shareQ 0 = 0 ∧ shareQ 1 = 0 := by decide

/-- **The fourteen give back all that the two take.** -/
theorem fourteen_give : ∑ w ∈ univ.filter (fun w : Word => w ≠ 0 ∧ w ≠ 1), cellShare w = 11 / 3 := by
  have h : ∑ w ∈ univ.filter (fun w : Word => w ≠ 0 ∧ w ≠ 1), shareQ w = 11 / 3 := by decide +kernel
  rw [sum_congr rfl fun w hw => cellShare_eq (mem_filter.1 hw).2.1 (mem_filter.1 hw).2.2, ← Rat.cast_sum, h]; norm_num

/-! ## Codes -/

open Classical in
/-- The words of a code going round, fermions with their sign. -/
def codeRound (C : Submodule (ZMod 2) Word) (x : ℝ) : ℝ := ∑ w : Word with w ∈ C, (-1) ^ ones w * round w x

open Classical in
/-- What is missing from a code, weighed on the cell. -/
def missing (C : Submodule (ZMod 2) Word) : ℝ := ∑ w : Word with w ∉ C, cellShare w

/-- What a word takes. -/
def takeQ (w : Word) : ℚ := (-1) ^ ones w * ((2 - (ones w : ℚ)) ^ 2 / 2 - 1 / 6)

lemma takeQ_eq (w : Word) : takeQ w = (if w = 0 ∨ w = 1 then 11 / 6 else 0) - shareQ w := by revert w; decide +kernel

lemma takeQ_all : ∑ w : Word, takeQ w = 0 := by decide +kernel

open Classical in
lemma missing_eq {C : Submodule (ZMod 2) Word} (h1 : (1 : Word) ∈ C) : missing C = ((∑ w : Word with w ∈ C, takeQ w : ℚ) : ℝ) := by
  have e : ∑ w : Word with w ∉ C, shareQ w = ∑ w : Word with w ∈ C, takeQ w := by
    have h := sum_filter_add_sum_filter_not univ (fun w : Word => w ∈ C) takeQ
    rw [takeQ_all] at h
    have h2 : ∑ w : Word with w ∉ C, takeQ w = ∑ w : Word with w ∉ C, -shareQ w := sum_congr rfl fun w hw => by
      have hw' := (mem_filter.1 hw).2
      rw [takeQ_eq, if_neg (fun hh => hw' (by rcases hh with rfl | rfl; exacts [C.zero_mem, h1]))]; ring
    rw [h2, sum_neg_distrib] at h
    linarith
  unfold missing
  rw [← e, Rat.cast_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' := (mem_filter.1 hw).2
  exact cellShare_eq (fun hh => hw' (hh ▸ C.zero_mem)) fun hh => hw' (hh ▸ h1)

open Classical in
/-- **The drift of a code in the flux is the weight on the cell of the words it lacks.** -/
theorem code_drift {C : Submodule (ZMod 2) Word} (h1 : (1 : Word) ∈ C) :
    Tendsto (fun x => (codeRound C x - ∑ w : Word with w ∈ C, (-1) ^ ones w) / x ^ 2) (𝓝[>] 0) (𝓝 (missing C)) := by
  have h := tendsto_finsetSum (univ.filter fun w : Word => w ∈ C) fun w _ => (round_limit w).const_mul ((-1) ^ ones w)
  rw [show ∑ w : Word with w ∈ C, (-1 : ℝ) ^ ones w * ((2 - (ones w : ℝ)) ^ 2 / 2 - 1 / 6) = missing C by
    rw [missing_eq h1, Rat.cast_sum]; exact sum_congr rfl fun w _ => by unfold takeQ; push_cast; ring] at h
  refine h.congr fun x => ?_
  unfold codeRound
  rw [← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun w _ => by ring

/-- The dual words that a word's take is made of: four ones, and two. -/
def coef (d : Word) : ℚ := if ones d = 4 then 1 / 3 else if ones d = 2 then 1 / 4 else 0

lemma takeQ_dual (w : Word) : takeQ w = ∑ d : Word, coef d * codeOn ℚ w d := by revert w; decide +kernel

open Classical in
/-- The number of dual words with `k` ones. -/
def dualCount (C : Submodule (ZMod 2) Word) (k : ℕ) : ℕ := (univ.filter fun d : Word => d ∈ perp C ∧ ones d = k).card

open Classical in
/-- **The drift is read off the dual code**: its words with two ones and with four. -/
theorem dual_drift {C : Submodule (ZMod 2) Word} (h1 : (1 : Word) ∈ C) : missing C = Nat.card C * (dualCount C 2 / 4 + dualCount C 4 / 3) := by
  have e : ∑ w : Word with w ∈ C, takeQ w = Nat.card C * ((dualCount C 2 : ℚ) / 4 + (dualCount C 4 : ℚ) / 3) := by
    have h : ∀ d : Word, ∑ w : Word with w ∈ C, codeOn ℚ w d = if d ∈ perp C then (Nat.card C : ℚ) else 0 := fun d => by
      rw [← walshOn_indicator ℚ two_ne_zero C d]
      unfold walshOn
      rw [sum_filter]
      exact sum_congr rfl fun w _ => by by_cases hw : w ∈ C <;> simp [hw]
    simp only [takeQ_dual]
    rw [sum_comm]
    simp only [← mul_sum, h]
    have s : ∀ d : Word, coef d * (if d ∈ perp C then (Nat.card C : ℚ) else 0) = (Nat.card C : ℚ) * ((if d ∈ perp C ∧ ones d = 2 then 1 else 0) / 4 + (if d ∈ perp C ∧ ones d = 4 then 1 else 0) / 3) := fun d => by
      unfold coef
      by_cases a : d ∈ perp C
      · by_cases b : ones d = 4
        · simp [a, b]; ring
        · by_cases c : ones d = 2 <;> simp [a, b, c]; ring
      · simp [a]
    simp only [s]
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
    unfold dualCount
    simp only [sum_boole]
  rw [missing_eq h1, e]; push_cast; ring

/-- **It is never negative.** -/
theorem drift_nonneg {C : Submodule (ZMod 2) Word} (h1 : (1 : Word) ∈ C) : 0 ≤ missing C := by rw [dual_drift h1]; positivity

/-- **It is zero only for all sixteen words**, the amplituhedron's theory. -/
theorem drift_zero_iff {C : Submodule (ZMod 2) Word} (h1 : (1 : Word) ∈ C) : missing C = 0 ↔ C = ⊤ := by
  classical
  constructor
  · intro h
    rw [dual_drift h1] at h
    have hc : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
    have h2 : (dualCount C 2 : ℝ) / 4 + (dualCount C 4 : ℝ) / 3 = 0 := (mul_eq_zero.1 h).resolve_left hc.ne'
    have a2 : (0 : ℝ) ≤ dualCount C 2 := Nat.cast_nonneg _
    have a4 : (0 : ℝ) ≤ dualCount C 4 := Nat.cast_nonneg _
    have b2 : dualCount C 2 = 0 := by exact_mod_cast (by linarith : (dualCount C 2 : ℝ) = 0)
    have b4 : dualCount C 4 = 0 := by exact_mod_cast (by linarith : (dualCount C 4 : ℝ) = 0)
    have hp : perp C = ⊥ := by
      rw [eq_bot_iff]
      intro d hd
      have even : ∀ d : Word, ∑ i, d i = 0 → ones d = 0 ∨ ones d = 2 ∨ ones d = 4 := by decide
      have hs : ∑ i, d i = 0 := by have := hd 1 h1; simpa using this
      rcases even d hs with k | k | k
      · exact (ones_zero_iff d).1 k
      · have m : d ∈ univ.filter fun d : Word => d ∈ perp C ∧ ones d = 2 := mem_filter.2 ⟨mem_univ d, hd, k⟩
        rw [card_eq_zero.1 b2] at m; simp at m
      · have m : d ∈ univ.filter fun d : Word => d ∈ perp C ∧ ones d = 4 := mem_filter.2 ⟨mem_univ d, hd, k⟩
        rw [card_eq_zero.1 b4] at m; simp at m
    rw [← perp_perp C, hp, eq_top_iff]
    intro y _ x hx
    rw [(Submodule.mem_bot _).1 hx]; simp
  · rintro rfl
    unfold missing
    simp

/-! ## Two sheets that cross -/

/-- **A steady flux in two crossed sheets**, turned by `x` and `y`: of the four spins of a gluon, `±2x` and `±2y`, the lowest level is `−|x − y|`. -/
theorem crossed (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : min (min (x + y - 2 * x) (x + y + 2 * x)) (min (x + y - 2 * y) (x + y + 2 * y)) = -|x - y| := by
  have a : min (x + y - 2 * x) (x + y + 2 * x) = x + y - 2 * x := min_eq_left (by linarith)
  have b : min (x + y - 2 * y) (x + y + 2 * y) = x + y - 2 * y := min_eq_left (by linarith)
  rw [a, b]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring

end RH.FluxWords

end

#print axioms RH.FluxWords.below_iff
#print axioms RH.FluxWords.one_glug
#print axioms RH.FluxWords.levels_sum
#print axioms RH.FluxWords.word_same
#print axioms RH.FluxWords.steady_takes
#print axioms RH.FluxWords.fourteen_give
#print axioms RH.FluxWords.code_drift
#print axioms RH.FluxWords.dual_drift
#print axioms RH.FluxWords.drift_zero_iff
#print axioms RH.FluxWords.crossed
