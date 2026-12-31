import Vendor.Whole.Dec30.WaysJoins.Regge
import Vendor.Whole.Dec30.WaysJoins.Crosses

/-!
# The holes of the lattice, the strain of a cell, and the forms of four laws

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

**The picture.** The sites of the lattice are the points with an even sum, and each has 24 ways, the long roots of `F₄`. Between the sites are holes, each with eight sites round it: the cells, 16-cells. From a site the 24 nearest holes are Hurwitz's 24 units, the short roots, in three classes of eight, `8_v`, `8_s`, `8_c` (`RH.ThesisCh8.q8`, `spinE`, `spinO`). Points are counted in half units, so that both sites and holes are whole.

* `beside`: a way has 6 holes beside it, two of each class. **`strain`**: of the ways between the eight sites of a cell, each from both ends, add up those of one cross. For a move of the sites the three numbers are the same (`CellLaws.lean`), so their differences say what is done to a cell that is no move.
* **`holeField`**: a field on the ways made from numbers on the holes, with one number for each cross. **`spread`**: what the curvature makes of the numbers on the holes.
* `isNil`, `eval_isNil`: a form in the links that adds up to nothing link by link, checked by whole numbers, as in `ReggeTable.lean`.

**Used by name.** `RH.ThesisDirac.wayCurv`, `spoke`, `rim`, `moved`; `cross`; `RH.ThesisCh8.hurw`; the forms of `ReggeTable.lean`, and `spine` of `Simplex.lean`, which are the holes of the three classes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.ThesisDirac RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Holes, cells, strain -/

/-- A point in half units, that is twice a site: all four even, and their sum a multiple of 4. -/
def onSite (Y : V4) : Prop := Y 0 % 2 = 0 ∧ Y 1 % 2 = 0 ∧ Y 2 % 2 = 0 ∧ Y 3 % 2 = 0 ∧ (Y 0 + Y 1 + Y 2 + Y 3) % 4 = 0

instance (Y : V4) : Decidable (onSite Y) := by unfold onSite; infer_instance

def halved (Y : V4) : V4 := fun i => Y i / 2

/-- The holes next to both ends of the way `w`, seen from its first end, in half units: 6 of Hurwitz's 24 units. -/
def beside (w z : V4) : Prop := gramL z w = 2

instance (w z : V4) : Decidable (beside w z) := by unfold beside; infer_instance

/-- **The strain of a cell.** Round a hole `Y` stand eight sites. Of the ways between them, each taken from both its ends, add up those of the cross `k`. -/
def strain (ψ : V4 → V4 → ℝ) (Y : V4) (k : Fin 3) : ℝ := ∑ w ∈ ways, if cross w = k then ∑ z ∈ hurw, if beside w z ∧ onSite (Y - z) then ψ (halved (Y - z)) w else 0 else 0

/-- Hurwitz's 24 units as a list, in half units. -/
def hurL : List V4 := [![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2]] ++
  [-1, 1].flatMap fun a => [-1, 1].flatMap fun b => [-1, 1].flatMap fun c => [-1, 1].flatMap fun d => [![a, b, c, d]]

theorem hur_list : hurw = hurL.toFinset ∧ hurL.Nodup := by constructor <;> decide +kernel

theorem sum_hur {M : Type*} [AddCommMonoid M] (f : V4 → M) : ∑ w ∈ hurw, f w = (hurL.map f).sum := by rw [hur_list.1, List.sum_toFinset _ hur_list.2]

/-! ## 2. Forms without a first end -/

/-- The entries that are not 0, as whole numbers, each link as it is. -/
def rawForm (L : Form) : List (ℕ × ℤ) := (L.filter fun e => decide (e.2 ≠ 0)).map fun e => (code e.1, e.2)

theorem eval_rawForm (ψ : V4 → V4 → ℝ) (x : V4) {L : Form} (h : (L.all fun e => decide (e.2 = 0) || decide (link (code e.1) = e.1)) = true) : evalN ψ x (rawForm L) = eval ψ x L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have e : eval ψ x (a :: L) = a.2 * ψ (x + a.1.1) a.1.2 + eval ψ x L := by simp [eval]
    rw [e, ← ih h.2]
    by_cases z : a.2 = 0
    · simp [rawForm, z]
    · have l : link (code a.1) = a.1 := by have := h.1; simpa [z] using this
      have : rawForm (a :: L) = (code a.1, a.2) :: rawForm L := by simp [rawForm, z]
      rw [this]; simp only [evalN, List.map_cons, List.sum_cons]; rw [l]

/-- Every way taken by itself: the entries of the way of the first one are collected, and must be 0; then the rest. -/
def clears : ℕ → List (ℕ × ℤ) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, a :: L => ((collect (a :: L.filter fun e => Nat.beq (e.1 / 6561) (a.1 / 6561))).all fun e => decide (e.2 = 0)) && clears n (L.filter fun e => !Nat.beq (e.1 / 6561) (a.1 / 6561))

theorem eval_filter (ψ : V4 → V4 → ℝ) (x : V4) (p : ℕ × ℤ → Bool) (L : List (ℕ × ℤ)) : evalN ψ x L = evalN ψ x (L.filter p) + evalN ψ x (L.filter fun e => !p e) := by
  induction L with
  | nil => simp [evalN]
  | cons a L ih =>
    have e : ∀ (a : ℕ × ℤ) M, evalN ψ x (a :: M) = a.2 * ψ (x + (link a.1).1) (link a.1).2 + evalN ψ x M := fun _ _ => by simp [evalN]
    cases h : p a
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]), e, e, ih]; ring
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h]), e, e, ih]; ring

theorem eval_clears (ψ : V4 → V4 → ℝ) (x : V4) : ∀ (n : ℕ) (L : List (ℕ × ℤ)), clears n L = true → evalN ψ x L = 0
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp [clears] at h
  | n + 1, a :: L, h => by
    rw [clears, Bool.and_eq_true] at h
    have e : ∀ M, evalN ψ x (a :: M) = a.2 * ψ (x + (link a.1).1) (link a.1).2 + evalN ψ x M := fun _ => by simp [evalN]
    have z := eval_zero ψ x h.1
    rw [eval_collect, e] at z
    rw [e, eval_filter ψ x (fun e => Nat.beq (e.1 / 6561) (a.1 / 6561)) L, eval_clears ψ x n _ h.2]; linarith

/-- A form that is nothing: every link in it adds up to 0. -/
def isNil (L : Form) : Bool := (L.all fun e => decide (e.2 = 0) || decide (link (code e.1) = e.1)) && clears 40 (rawForm L)

theorem eval_isNil (ψ : V4 → V4 → ℝ) (x : V4) {L : Form} (h : isNil L = true) : eval ψ x L = 0 := by
  rw [isNil, Bool.and_eq_true] at h
  rw [← eval_rawForm ψ x h.1, eval_clears ψ x _ _ h.2]

/-- A form times a number, from another site. -/
def moveBy (n : ℤ) (s : V4) (L : Form) : Form := L.map fun e => ((s + e.1.1, e.1.2), n * e.2)

theorem eval_moveBy (ψ : V4 → V4 → ℝ) (x : V4) (n : ℤ) (s : V4) (L : Form) : eval ψ x (moveBy n s L) = n * eval ψ (x + s) L := by
  rw [eval, eval, moveBy, List.map_map, ← List.sum_map_mul_left]; congr 1
  exact List.map_congr_left fun e _ => by simp only [Function.comp, add_assoc]; push_cast; ring

/-- The strain as a form, from a site `x` with `Y = 2 x + h`. -/
def strainForm (h : V4) (k : Fin 3) : Form := wayL.flatMap fun w => if cross w = k then hurL.flatMap fun z => if beside w z ∧ onSite (h - z) then [((halved (h - z), w), 1)] else [] else []

/-- A site of the lattice: the sum of its four numbers is even. -/
def even4 (x : V4) : Prop := (x 0 + x 1 + x 2 + x 3) % 2 = 0

theorem onSite_add {x : V4} (hx : even4 x) (d : V4) : onSite (x + x + d) ↔ onSite d := by
  simp only [onSite, even4, Pi.add_apply] at *; omega

theorem halved_add (x : V4) {d : V4} (hd : onSite d) : halved (x + x + d) = x + halved d := by
  obtain ⟨h0, h1, h2, h3, -⟩ := hd
  funext i; simp only [halved, Pi.add_apply]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem eval_strain (ψ : V4 → V4 → ℝ) {x : V4} (hx : even4 x) (h : V4) (k : Fin 3) : eval ψ x (strainForm h k) = strain ψ (x + x + h) k := by
  rw [strainForm, strain, eval_flatMap, sum_ways]; congr 1
  refine List.map_congr_left fun w _ => ?_
  rw [eval_if]; split_ifs with c
  · rw [eval_flatMap, sum_hur]; congr 1
    refine List.map_congr_left fun z _ => ?_
    rw [eval_if, show x + x + h - z = x + x + (h - z) by abel]
    simp only [onSite_add hx]
    split_ifs with e
    · rw [halved_add x e.2]; simp [eval]
    · rfl
  · rfl

/-! ## 3. The forms of the four laws -/

/-- The ways that make a triangle with `v` at its first end. -/
def tri (v : V4) : List V4 := wayL.filter fun w => decide (gramL v w = 1)

/-- Four times the curvature of a way, the same rule without its zeros: 8, sixteen times `−2`, and the opposite ways, each from both ends. -/
def shortForm (v : V4) : Form := [((0, v), 8)] ++ (((tri v).flatMap fun w => [((0, w), -2), ((w, v - w), -2)]) ++ (tri v).flatMap fun a => (tri v).flatMap fun b => if gramL a b = 1 then [((a, b - a), 1)] else [])

/-- `4 n` times the strain of the curvature, as a form in the field. -/
def curvAt (h : V4) (k : Fin 3) (n : ℤ) : Form := (strainForm h k).flatMap fun e => moveBy (n * e.2) e.1.1 (shortForm e.1.2)

/-- The strain law of a cell as a form that has to be nothing. -/
def lawForm (h : V4) (k l : Fin 3) : Form := curvAt h k 1 ++ (curvAt h l (-1) ++ (moveBy (-16) 0 (strainForm h k) ++ (moveBy 16 0 (strainForm h l) ++
  hurL.flatMap fun z => moveBy (-2) 0 (strainForm (h + z) k) ++ moveBy 2 0 (strainForm (h + z) l))))

/-- One number `n c(k) u(y)` with `c 2 = −c 0 − c 1`, as a form. -/
def crossTerm (k : Fin 3) (y : V4) (n : ℤ) : Form := if k = 0 then [((y, ![0, 0, 0, 0]), n)] else if k = 1 then [((y, ![1, 0, 0, 0]), n)] else [((y, ![0, 0, 0, 0]), -n), ((y, ![1, 0, 0, 0]), -n)]

/-- The field on the ways that numbers `u` on the holes make: each way has the sum over the 6 holes beside it, times a number for its cross. -/
def holeField (c : Fin 3 → ℝ) (u : V4 → ℝ) (x v : V4) : ℝ := c (cross v) * ∑ z ∈ hurw, if beside v z then u (x + x + z) else 0

/-- What the curvature makes of the numbers on the holes: `4 u` and half the sum over the holes that a unit of Hurwitz leads to. -/
def spread (u : V4 → ℝ) (Y : V4) : ℝ := 4 * u Y + 1 / 2 * ∑ z ∈ hurw, if onSite (Y + z) then 0 else u (Y + z)

def potForm (v : V4) : Form := ((shortForm v).flatMap fun e => hurL.flatMap fun z => if beside e.1.2 z then crossTerm (cross e.1.2) (e.1.1 + e.1.1 + z) e.2 else []) ++
  hurL.flatMap fun z => if beside v z then crossTerm (cross v) z (-16) ++ hurL.flatMap fun y => if onSite (z + y) then [] else crossTerm (cross v) (z + y) (-2) else []

/-- The strain of such a field at its own holes. -/
def ownForm (h : V4) (k : Fin 3) : Form := ((strainForm h k).flatMap fun e => hurL.flatMap fun z => if beside e.1.2 z then [((e.1.1 + e.1.1 + z, ![0, 0, 0, 0]), e.2)] else []) ++
  ([((h, ![0, 0, 0, 0]), -16)] ++ ((wayL.flatMap fun r => if cross r = k then [((h + (r + r), ![0, 0, 0, 0]), -2)] else []) ++ hurL.flatMap fun z => if onSite (h + z) then [] else [((h + z, ![0, 0, 0, 0]), -4)]))

/-- The axis `μ`. -/
def axis (μ : Fin 4) : V4 := fun i => if i = μ then 1 else 0

/-- The strain of a move of the sites, less that of another cross. -/
def moveForm (h : V4) (k l : Fin 3) : Form := ((strainForm h k).flatMap fun e => (List.finRange 4).flatMap fun μ => [((e.1.1 + e.1.2, axis μ), e.1.2 μ), ((e.1.1, axis μ), -e.1.2 μ)]) ++
  (strainForm h l).flatMap fun e => (List.finRange 4).flatMap fun μ => [((e.1.1 + e.1.2, axis μ), -e.1.2 μ), ((e.1.1, axis μ), e.1.2 μ)]

end RH.WaysJoins
