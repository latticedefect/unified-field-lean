import Vendor.Whole.Dec28.CellDefect.Cell
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# Glued cells, in four dimensions or any other, and the defect as four copies that do not agree

Tom, 2026-12-28: "you can glue it in 4d and also defects as well maybe you are lost here buddy".

A way of exchanging has a weight `a i`. The amplituhedron's theory adds up four independent copies of it, `(∑ a)⁴`; the gluons are the part where the four copies are the same, `∑ a⁴`.

* **`four_words`**: so the defect is the sum over the words of four letters that are not one letter four times. `fourteen`: on one cell, two ways, there are fourteen such words, eight fermions and six scalars.
* `disagree a`: the chance that four copies do not agree. **`disagree_cell`**: on one cell it is `x (1 - x) (4 - 2 x (1 - x))`, the defect less the screening. `disagree_pos`: it is positive as soon as two ways are open, whatever is glued and by whatever rule. `two_four`: with `d` the same for two copies, it is at least `d (2 - d)`.
* **`agree_glue`**: gluing two pieces with no link between their ways multiplies the chance to agree. **`cells_agree`**: for any number of cells it is `∏ (x⁴ + (1 - x)⁴)`, and **`cells_lose`** at most `exp (-(7/2) ∑ x (1 - x))`. So the defects of the cells add in the exponent and the screening, at each cell at most an eighth, never catches up.
* **`in_four_dims`**: on the `6 L⁴` faces of the lattice in four dimensions.

**The box.** The states of a gluon box of the lattice have such weights too, `λᵢ^{L₀}/Z`.
* **`box_copies`**: `boxDefect`, the number the tree's criterion for the gap is about, is the chance that two copies of the box do not agree, and `boxFour` that four do not. **`box_two_four`**: `d (2 - d) ≤ boxFour ≤ 2 d - d²/2`.
* **`uniformGap_of_four`**: so one box in which four copies fail to agree with a chance below `159/6400` gives the gap, the same for every volume.

**What it says.** The defect of the gluons on the amplituhedron's cell and the defect of the box in the gap criterion are one function of the weights. On the cell the copies disagree, and that drives the running. The gap is that on a large box they agree.

**What is not here.** That the box at weak coupling reaches that, `SmallBox`. The weights of the cell and those of the box are not derived from each other. In `cells_agree` the ways of different cells are free of each other; where cells share what they exchange the ways are bound by a rule, and there only `disagree_pos` and `two_four` are claimed.

**Triviality check.** `four_words` is the expansion of a fourth power, `box_two_four` the tree's `hasSum_sq_le` and `hasSum_four_le` read for the ratio.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CellDefect

open Real Set Finset RH.OneBox RH.TransferOperator

section Copies

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The defect is the words of four that are not one letter four times.** -/
theorem four_words (a : ι → ℝ) [DecidableEq ι] : (∑ i, a i) ^ 4 - ∑ i, a i ^ 4 = ∑ w : Fin 4 → ι with ¬ ∀ k, w k = w 0, ∏ k, a (w k) := by
  have h1 : ∑ w : Fin 4 → ι with ∀ k, w k = w 0, ∏ k, a (w k) = ∑ i, a i ^ 4 := by
    refine Finset.sum_nbij' (fun w => w 0) (fun i _ => i) (fun _ _ => Finset.mem_univ _) (fun i _ => by simp) (fun w hw => ?_) (fun _ _ => rfl) fun w hw => ?_
    · funext k; exact ((Finset.mem_filter.1 hw).2 k).symm
    · have h := (Finset.mem_filter.1 hw).2
      simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.sum_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin 4 → ι => ∀ k, w k = w 0), h1]; ring

/-- On one cell: fourteen words, four times two fermions and six scalars. -/
theorem fourteen : (Finset.univ.filter fun w : Fin 4 → Bool => ¬ ∀ k, w k = w 0).card = 14 ∧ (Finset.univ.filter fun w : Fin 4 → Bool => (Finset.univ.filter fun k => w k = true).card = 1).card = 4 ∧
    (Finset.univ.filter fun w : Fin 4 → Bool => (Finset.univ.filter fun k => w k = true).card = 3).card = 4 ∧ (Finset.univ.filter fun w : Fin 4 → Bool => (Finset.univ.filter fun k => w k = true).card = 2).card = 6 := by decide

/-- The chance that four copies agree. -/
def agree (a : ι → ℝ) : ℝ := (∑ i, a i ^ 4) / (∑ i, a i) ^ 4

/-- The chance that four copies do not agree. -/
def disagree (a : ι → ℝ) : ℝ := 1 - agree a

/-- The two ways on one cell. -/
def side (x : ℝ) (b : Bool) : ℝ := if b then 1 - x else x

lemma sum_side (x : ℝ) : ∑ b, side x b = 1 := by simp [side]

lemma sum_side_four (x : ℝ) : ∑ b, side x b ^ 4 = x ^ 4 + (1 - x) ^ 4 := by simp [side]; ring

/-- **On one cell** it is the defect less the screening. -/
theorem disagree_cell (x : ℝ) : disagree (side x) = x * (1 - x) * (4 - 2 * (x * (1 - x))) := by
  unfold disagree agree; rw [sum_side, sum_side_four]; ring

/-- **Two ways open are enough**, whatever is glued and by whatever rule. -/
theorem disagree_pos {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) {i j : ι} (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j) : 0 < disagree a := by
  classical
  have hs : 0 < ∑ k, a k := Finset.sum_pos' (fun k _ => h0 k) ⟨i, Finset.mem_univ _, hi⟩
  unfold disagree agree
  rw [sub_pos, div_lt_one (by positivity), ← sub_pos, four_words]
  refine Finset.sum_pos' (fun w _ => Finset.prod_nonneg fun k _ => h0 _) ⟨fun k => if k = 0 then i else j, ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => hij ?_⟩
    have := h 1; simpa using this.symm
  · refine Finset.prod_pos fun k _ => ?_
    show 0 < a (if k = 0 then i else j)
    split_ifs <;> assumption

/-- With `d` the chance that two copies do not agree, four do not with a chance of at least `d (2 - d)`. -/
theorem two_four {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (hs : 0 < ∑ i, a i) : (1 - (∑ i, a i ^ 2) / (∑ i, a i) ^ 2) * (2 - (1 - (∑ i, a i ^ 2) / (∑ i, a i) ^ 2)) ≤ disagree a := by
  have h1 : ∑ i, a i ^ 4 ≤ (∑ i, a i ^ 2) ^ 2 := by
    have := finset_sq_le (y := fun i => a i ^ 2) (fun i => sq_nonneg _) Finset.univ
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold disagree agree
  have h2 : (∑ i, a i ^ 4) / (∑ i, a i) ^ 4 ≤ ((∑ i, a i ^ 2) / (∑ i, a i) ^ 2) ^ 2 := by
    rw [div_pow, ← pow_mul]; exact div_le_div_of_nonneg_right h1 (by positivity)
  nlinarith

/-! ### Gluing -/

/-- **Gluing multiplies the chance to agree.** -/
theorem agree_glue (a : ι → ℝ) (b : κ → ℝ) : agree (fun p : ι × κ => a p.1 * b p.2) = agree a * agree b := by
  unfold agree
  have h1 : ∑ p : ι × κ, a p.1 * b p.2 = (∑ i, a i) * ∑ j, b j := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have h2 : ∑ p : ι × κ, (a p.1 * b p.2) ^ 4 = (∑ i, a i ^ 4) * ∑ j, b j ^ 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  rw [h1, h2, mul_pow, mul_div_mul_comm]

/-- **Any number of cells**, their ways free of each other. -/
theorem cells_agree [DecidableEq ι] (x : ι → ℝ) : agree (fun w : ι → Bool => ∏ c, side (x c) (w c)) = ∏ c, (x c ^ 4 + (1 - x c) ^ 4) := by
  have h : ∀ f : ι → Bool → ℝ, ∑ w : ι → Bool, ∏ c, f c (w c) = ∏ c, ∑ b, f c b := fun f => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  unfold agree
  have h1 : ∑ w : ι → Bool, (∏ c, side (x c) (w c)) ^ 4 = ∏ c, (x c ^ 4 + (1 - x c) ^ 4) := by
    simp only [← Finset.prod_pow]
    rw [h fun c b => side (x c) b ^ 4]
    exact Finset.prod_congr rfl fun c _ => sum_side_four _
  rw [h1, h fun c => side (x c)]
  simp only [sum_side, Finset.prod_const_one, one_pow, div_one]

lemma keep_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ^ 4 + (1 - x) ^ 4 ≤ exp (-(7 / 2 * (x * (1 - x)))) := by
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  have h2 := quarter x
  have h3 := add_one_le_exp (-(7 / 2 * (x * (1 - x))))
  have h4 : x ^ 4 + (1 - x) ^ 4 = 1 - x * (1 - x) * (4 - 2 * (x * (1 - x))) := by ring
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-- **The defects of the glued cells add in the exponent.** -/
theorem cells_lose [DecidableEq ι] {x : ι → ℝ} (hx : ∀ c, x c ∈ Icc (0 : ℝ) 1) : agree (fun w : ι → Bool => ∏ c, side (x c) (w c)) ≤ exp (-(7 / 2 * ∑ c, x c * (1 - x c))) := by
  rw [cells_agree, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  exact Finset.prod_le_prod (fun c _ => by positivity) fun c _ => keep_le (hx c)

/-- **On the faces of the lattice in four dimensions**: with every place at least `m` from both ends, four copies agree with a chance of at most `exp (-21 m (1 - m) L⁴)`. -/
theorem in_four_dims (L : ℕ) {m : ℝ} (hm : 0 ≤ m) {x : (Fin 4 → Fin L) × {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ} (hx : ∀ c, x c ∈ Icc m (1 - m)) :
    agree (fun w : (Fin 4 → Fin L) × {p : Fin 4 × Fin 4 // p.1 < p.2} → Bool => ∏ c, side (x c) (w c)) ≤ exp (-(21 * (m * (1 - m)) * (L : ℝ) ^ 4)) := by
  refine (cells_lose fun c => ⟨hm.trans (hx c).1, by linarith [(hx c).2]⟩).trans (exp_le_exp.2 (neg_le_neg ?_))
  have h1 : ∀ c, m * (1 - m) ≤ x c * (1 - x c) := fun c => by nlinarith [mul_nonneg (sub_nonneg.2 (hx c).1) (sub_nonneg.2 (hx c).2)]
  have h2 := Finset.card_nsmul_le_sum Finset.univ (fun c => x c * (1 - x c)) (m * (1 - m)) fun c _ => h1 c
  have h3 : (Finset.univ : Finset ((Fin 4 → Fin L) × {p : Fin 4 × Fin 4 // p.1 < p.2})).card = L ^ 4 * 6 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl
  rw [h3, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

end Copies

/-! ### The box -/

/-- The chance that four copies of the box do not agree. -/
def boxFour (N : ℕ) (β : ℝ) (L₀ : ℕ) : ℝ := 1 - boxZ N β (4 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 4

/-- **The box is weights too**: `boxDefect` is the chance that two copies do not agree, `boxFour` that four do not. -/
theorem box_copies (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    ∃ (ι : Type) (p : ι → ℝ), (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ HasSum (fun i => p i ^ 2) (1 - boxDefect N β L₀) ∧ HasSum (fun i => p i ^ 4) (1 - boxFour N β L₀) := by
  obtain ⟨ι, lam, h0, hs⟩ := (box_boxZ N hβ).spec (2 * L₀) (2 * L₀) (2 * L₀)
  have hZ := (box_boxZ N hβ).pos L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  refine ⟨ι, fun i => lam i ^ L₀ / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀), fun i => div_nonneg (pow_nonneg (h0 i) _) hZ.le, ?_, ?_, ?_⟩
  · have := (hs L₀ hL₀).div_const (boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀))
    rwa [div_self hZ.ne'] at this
  · have := (hs (2 * L₀) (by omega)).div_const (boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2)
    unfold boxDefect
    rw [sub_sub_cancel]
    refine this.congr_fun fun i => ?_
    rw [div_pow, ← pow_mul, mul_comm L₀ 2]
  · have := (hs (4 * L₀) (by omega)).div_const (boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 4)
    unfold boxFour
    rw [sub_sub_cancel]
    refine this.congr_fun fun i => ?_
    rw [div_pow, ← pow_mul, mul_comm L₀ 4]

/-- **Two copies and four**: `d (2 - d) ≤ boxFour ≤ 2 d - d²/2`, and `d` is between 0 and 1. -/
theorem box_two_four (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    (0 ≤ boxDefect N β L₀ ∧ boxDefect N β L₀ ≤ 1) ∧ boxDefect N β L₀ * (2 - boxDefect N β L₀) ≤ boxFour N β L₀ ∧ boxFour N β L₀ ≤ 2 * boxDefect N β L₀ - boxDefect N β L₀ ^ 2 / 2 := by
  obtain ⟨ι, p, h0, h1, h2, h4⟩ := box_copies N hβ hL₀
  have a1 := hasSum_sq_le h0 h1 h2
  have a2 := hasSum_sq_le (fun i => sq_nonneg (p i)) h2 (h4.congr_fun fun i => by ring)
  have a3 := hasSum_four_le h0 h1 h2 h4
  have a4 : 0 ≤ 1 - boxDefect N β L₀ := h2.nonneg fun i => sq_nonneg _
  refine ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

/-- **The gap from four copies**: one box in which four copies fail to agree with a chance below `159/6400`. -/
theorem uniformGap_of_four {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxFour N β L₀ < 159 / 6400) : UniformGap N β := by
  obtain ⟨⟨h0, h1⟩, h2, -⟩ := box_two_four N hβ hL₀
  refine uniformGap_of_box hβ hL₀ ?_
  by_contra hc
  push Not at hc
  nlinarith

end RH.CellDefect

end
