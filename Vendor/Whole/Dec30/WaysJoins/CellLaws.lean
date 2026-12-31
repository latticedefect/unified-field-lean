import Vendor.Whole.Dec30.WaysJoins.HoleTable
import Vendor.Whole.Dec30.WaysJoins.HoleTableB

/-!
# Four exact laws of the cells

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

These are laws of the rule of 29 lengths, `wayCurv`, which is Regge's equation to first order in the change of the lengths. For that rule they hold for every field, and no wave is put in.

* **`strain_law`**: let `E` be the difference of the strains of a cell in two crosses. `E` of the curvature is `4 E` and half the sum of `E` over the 24 points that Hurwitz's units lead to; the 8 of the hole's own class lead to sites and give nothing. So where no way has a curvature, **`8 E(Y) + Σ E(Y + z) = 0`**, `z` over Hurwitz's 24 units.
* **`move_strain`**: no move of the sites gives a cell such an `E`.
* **`hole_curv`**: put numbers on the holes, give each way the sum of the six beside it, and multiply by one number for each cross, the three with the sum 0. The curvature of that field is again such a field, with `4 u + ½ Σ u(· + z)` on the holes. `holeField_back`: it is the same for a way and its reverse, as lengths are.
* **`own_strain`**: the strain of such a field.

**What it teaches.** The rule of 29 lengths becomes on the holes a rule of 17 numbers, and the steps in it are Hurwitz's units. The three numbers of the crosses with the sum 0 are the two that `left_over_any` found to be heavy, and that `heavy_frobenius` turns. For a field that is the same everywhere the spread is `4 + ½·16 = 12`, which is the number found there.

**Triviality check.** Each law is a table of whole numbers. `strain_law` and `hole_curv` are one table read from its two sides, since the rule is symmetric. The units enter `strain_law` as steps from hole to hole; their product is not used. That they are the 24 automorphisms of the supersingular curve at 2 is Deuring's theorem, in the tree in words (`RH.EichlerHurwitz`).
**What it is not.** `E = 0` in every cell does not say, here, that the field is a move. For fields that are the same for a way and its reverse the numbers say so for waves away from the cubic of `CellWaves.lean`; for others it is false (at `K = (π, 0, 0, 0)` there are three more).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.ThesisDirac RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

theorem mem_wayL {v : V4} : v ∈ wayL ↔ v ∈ ways := by rw [ways_list.1, List.mem_toFinset]

theorem eval_short (ψ : V4 → V4 → ℝ) (x : V4) {v : V4} (hv : v ∈ ways) : eval ψ x (shortForm v) = 4 * wayCurv ψ x v := by
  have := eval_isNil ψ x (List.all_eq_true.1 short_table v (mem_wayL.2 hv))
  rw [eval_append, eval_curv, eval_moveBy, add_zero] at this; push_cast at this; linarith

theorem strainForm_ways {h : V4} {k : Fin 3} {e : (V4 × V4) × ℤ} (he : e ∈ strainForm h k) : e.1.2 ∈ ways ∧ e.2 = 1 ∧ cross e.1.2 = k := by
  rw [strainForm, List.mem_flatMap] at he
  obtain ⟨w, hw, he⟩ := he
  split_ifs at he with c
  · rw [List.mem_flatMap] at he
    obtain ⟨z, -, he⟩ := he
    split_ifs at he
    · rw [List.mem_singleton] at he; subst he; exact ⟨mem_wayL.1 hw, rfl, c⟩
    · simp at he
  · simp at he

theorem eval_curvAt (ψ : V4 → V4 → ℝ) (x h : V4) (k : Fin 3) (n : ℤ) : eval ψ x (curvAt h k n) = 4 * n * eval (wayCurv ψ) x (strainForm h k) := by
  rw [curvAt, eval_flatMap, eval, ← List.sum_map_mul_left]; congr 1
  exact List.map_congr_left fun e he => by rw [eval_moveBy, eval_short ψ _ (strainForm_ways he).1]; push_cast; ring

/-- A hole of the lattice, in half units: it is twice a site and one of the three `(2,0,0,0)`, `(1,1,1,1)`, `(1,1,1,−1)`. -/
def isHole (Y : V4) : Prop := ∃ x, even4 x ∧ ∃ c, Y = x + x + spine c

/-- **Two steps of the strain of a cell.** Let `E` be the difference of the strains of a cell in two crosses. For every field on the ways, `E` of its curvature is `4 E` and half the sum of `E` over the 24 cells that Hurwitz's units lead to. -/
theorem strain_law (ψ : V4 → V4 → ℝ) {Y : V4} (hY : isHole Y) (k l : Fin 3) :
    strain (wayCurv ψ) Y k - strain (wayCurv ψ) Y l = 4 * (strain ψ Y k - strain ψ Y l) + 1 / 2 * ∑ z ∈ hurw, (strain ψ (Y + z) k - strain ψ (Y + z) l) := by
  obtain ⟨x, hx, c, rfl⟩ := hY
  have m : ∀ {k l}, isNil (lawForm (spine c) k l) = true → strain (wayCurv ψ) (x + x + spine c) k - strain (wayCurv ψ) (x + x + spine c) l
      = 4 * (strain ψ (x + x + spine c) k - strain ψ (x + x + spine c) l) + 1 / 2 * ∑ z ∈ hurw, (strain ψ (x + x + spine c + z) k - strain ψ (x + x + spine c + z) l) := fun {k l} h => by
    have := eval_isNil ψ x h
    rw [lawForm, eval_append, eval_append, eval_append, eval_append, eval_curvAt, eval_curvAt, eval_moveBy, eval_moveBy, eval_flatMap, add_zero, eval_strain _ hx, eval_strain _ hx, eval_strain _ hx, eval_strain _ hx] at this
    have s : (hurL.map fun z => eval ψ x (moveBy (-2) 0 (strainForm (spine c + z) k) ++ moveBy 2 0 (strainForm (spine c + z) l))).sum = -2 * ∑ z ∈ hurw, (strain ψ (x + x + spine c + z) k - strain ψ (x + x + spine c + z) l) := by
      rw [sum_hur, ← List.sum_map_mul_left]; congr 1
      exact List.map_congr_left fun z _ => by rw [eval_append, eval_moveBy, eval_moveBy, add_zero, eval_strain _ hx, eval_strain _ hx, add_assoc]; push_cast; ring
    rw [s] at this; push_cast at this; linarith
  have a := m (law_table c).1; have b := m (law_table c).2
  have s : ∀ i j : Fin 3, ∑ z ∈ hurw, (strain ψ (x + x + spine c + z) i - strain ψ (x + x + spine c + z) j) = ∑ z ∈ hurw, strain ψ (x + x + spine c + z) i - ∑ z ∈ hurw, strain ψ (x + x + spine c + z) j := fun i j => Finset.sum_sub_distrib _ _
  rw [s] at a b ⊢
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- **No move of the sites strains a cell**: what a move does to a cell is the same in all three crosses. -/
theorem move_strain (ξ : V4 → Fin 4 → ℝ) {Y : V4} (hY : isHole Y) (k l : Fin 3) : strain (moved ξ) Y k = strain (moved ξ) Y l := by
  obtain ⟨x, hx, c, rfl⟩ := hY
  let φ : V4 → V4 → ℝ := fun y t => ∑ μ, (t μ : ℝ) * ξ y μ
  have ax : ∀ y μ, φ y (axis μ) = ξ y μ := fun y μ => by simp [φ, axis]
  have e : ∀ (k : Fin 3) (s : ℤ), eval φ x ((strainForm (spine c) k).flatMap fun e => (List.finRange 4).flatMap fun μ => [((e.1.1 + e.1.2, axis μ), s * e.1.2 μ), ((e.1.1, axis μ), -(s * e.1.2 μ))]) = s * eval (moved ξ) x (strainForm (spine c) k) := fun k s => by
    rw [eval_flatMap]; conv_rhs => rw [eval, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun e he => ?_
    rw [(strainForm_ways he).2.1, eval_flatMap, list_sum_fin, moved, Int.cast_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ax, ← add_assoc]; push_cast; ring
  have m : ∀ {k l}, isNil (moveForm (spine c) k l) = true → strain (moved ξ) (x + x + spine c) k = strain (moved ξ) (x + x + spine c) l := fun {k l} h => by
    have := eval_isNil φ x h
    have a := e k 1; have b := e l (-1)
    simp only [one_mul, neg_mul, neg_neg] at a b
    rw [moveForm, eval_append, a, b, eval_strain _ hx, eval_strain _ hx] at this; push_cast at this; linarith
  have a := m (move_table c).1; have b := m (move_table c).2
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-! ## Fields that come from the holes -/

/-- The numbers of a cross and a hole, as a field for the forms. -/
def pot (c : Fin 3 → ℝ) (u : V4 → ℝ) (y t : V4) : ℝ := (if t 0 = 0 then c 0 else c 1) * u y

theorem eval_crossTerm {c : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 0) (u : V4 → ℝ) (x : V4) (k : Fin 3) (y : V4) (n : ℤ) : eval (pot c u) x (crossTerm k y n) = n * (c k * u (x + y)) := by
  have h2 : c 2 = -c 0 - c 1 := by linarith
  fin_cases k <;> simp [crossTerm, eval, pot, h2]
  ring

/-- **The curvature of a field that comes from the holes comes from the holes again**, by `spread`, if the three numbers of the crosses add up to nothing. -/
theorem hole_curv {c : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 0) (u : V4 → ℝ) {x : V4} (hx : even4 x) {v : V4} (hv : v ∈ ways) : wayCurv (holeField c u) x v = holeField c (spread u) x v := by
  have := eval_isNil (pot c u) (x + x) (List.all_eq_true.1 pot_table v (mem_wayL.2 hv))
  have a : eval (pot c u) (x + x) ((shortForm v).flatMap fun e => hurL.flatMap fun z => if beside e.1.2 z then crossTerm (cross e.1.2) (e.1.1 + e.1.1 + z) e.2 else []) = 4 * wayCurv (holeField c u) x v := by
    rw [← eval_short _ _ hv, eval_flatMap, eval]; congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [eval_flatMap, holeField, sum_hur, ← List.sum_map_mul_left, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun z _ => ?_
    rw [eval_if, eval_crossTerm hc]; split_ifs
    · rw [show x + x + (e.1.1 + e.1.1 + z) = x + e.1.1 + (x + e.1.1) + z by abel]
    · ring
  have b : eval (pot c u) (x + x) (hurL.flatMap fun z => if beside v z then crossTerm (cross v) z (-16) ++ hurL.flatMap fun y => if onSite (z + y) then [] else crossTerm (cross v) (z + y) (-2) else []) = -4 * holeField c (spread u) x v := by
    rw [eval_flatMap, holeField, sum_hur, ← List.sum_map_mul_left, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun z _ => ?_
    rw [eval_if]; split_ifs
    · rw [eval_append, eval_crossTerm hc, eval_flatMap, spread, sum_hur]
      have : (hurL.map fun y => eval (pot c u) (x + x) (if onSite (z + y) then [] else crossTerm (cross v) (z + y) (-2))).sum = -2 * c (cross v) * (hurL.map fun y => if onSite (x + x + z + y) then 0 else u (x + x + z + y)).sum := by
        rw [← List.sum_map_mul_left]; congr 1
        refine List.map_congr_left fun y _ => ?_
        rw [show x + x + z + y = x + x + (z + y) by abel]; simp only [onSite_add hx]
        split_ifs
        · simp [eval]
        · rw [eval_crossTerm hc]; push_cast; ring
      rw [this]; push_cast; ring
    · ring
  rw [potForm, eval_append, a, b] at this; linarith

theorem back_units : ∀ v ∈ ways, ∀ z ∈ hurw, (beside (-v) z → z + (v + v) ∈ hurw ∧ beside v (z + (v + v))) ∧ (beside v z → z - (v + v) ∈ hurw ∧ beside (-v) (z - (v + v))) := by decide +kernel

theorem cross_neg : ∀ v ∈ ways, cross (-v) = cross v := by decide +kernel

/-- Such a field is the same for a way and its reverse, as lengths are. -/
theorem holeField_back (c : Fin 3 → ℝ) (u : V4 → ℝ) (x : V4) {v : V4} (hv : v ∈ ways) : holeField c u (x + v) (-v) = holeField c u x v := by
  rw [holeField, holeField, cross_neg v hv, ← Finset.sum_filter, ← Finset.sum_filter]; congr 1
  refine Finset.sum_nbij' (fun z => z + (v + v)) (fun z => z - (v + v)) (fun z hz => ?_) (fun z hz => ?_) (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun z _ => by congr 1; abel)
  · obtain ⟨h, b⟩ := Finset.mem_filter.1 hz; exact Finset.mem_filter.2 ((back_units v hv z h).1 b)
  · obtain ⟨h, b⟩ := Finset.mem_filter.1 hz; exact Finset.mem_filter.2 ((back_units v hv z h).2 b)

/-- **The strain of such a field**: with `u` at the hole, at the eight holes two ways of the cross away, and at the holes next to it. -/
theorem own_strain (c : Fin 3 → ℝ) (u : V4 → ℝ) {Y : V4} (hY : isHole Y) (k : Fin 3) :
    strain (holeField c u) Y k = c k * (16 * u Y + 2 * (∑ r ∈ ways, if cross r = k then u (Y + (r + r)) else 0) + 4 * ∑ z ∈ hurw, if onSite (Y + z) then 0 else u (Y + z)) := by
  obtain ⟨x, hx, i, rfl⟩ := hY
  let φ : V4 → V4 → ℝ := fun y _ => u y
  have := eval_isNil φ (x + x) (own_table i k)
  have a : c k * eval φ (x + x) ((strainForm (spine i) k).flatMap fun e => hurL.flatMap fun z => if beside e.1.2 z then [((e.1.1 + e.1.1 + z, ![0, 0, 0, 0]), e.2)] else []) = strain (holeField c u) (x + x + spine i) k := by
    rw [← eval_strain _ hx, eval_flatMap, eval, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun e he => ?_
    rw [eval_flatMap, holeField, sum_hur, (strainForm_ways he).2.1, (strainForm_ways he).2.2, Int.cast_one, one_mul]; congr 2
    refine List.map_congr_left fun z _ => ?_
    rw [eval_if]; split_ifs
    · simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, φ, Int.cast_one, one_mul]; congr 1; abel
    · rfl
  have b : eval φ (x + x) (wayL.flatMap fun r => if cross r = k then [((spine i + (r + r), ![0, 0, 0, 0]), -2)] else []) = -2 * ∑ r ∈ ways, if cross r = k then u (x + x + spine i + (r + r)) else 0 := by
    rw [eval_flatMap, sum_ways, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [eval_if]; split_ifs <;> simp [eval, φ, add_assoc]
  have d : eval φ (x + x) (hurL.flatMap fun z => if onSite (spine i + z) then [] else [((spine i + z, ![0, 0, 0, 0]), -4)]) = -4 * ∑ z ∈ hurw, if onSite (x + x + spine i + z) then 0 else u (x + x + spine i + z) := by
    rw [eval_flatMap, sum_hur, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun z _ => ?_
    rw [show x + x + spine i + z = x + x + (spine i + z) by abel]; simp only [onSite_add hx]
    split_ifs <;> simp [eval, φ]
  have s : eval φ (x + x) [((spine i, ![0, 0, 0, 0]), -16)] = -16 * u (x + x + spine i) := by simp [eval, φ]
  rw [ownForm, eval_append, eval_append, eval_append, s, b, d] at this
  rw [← a]; congr 1; linarith

end RH.WaysJoins
