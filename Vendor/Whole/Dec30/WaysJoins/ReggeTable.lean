import Vendor.Whole.Dec30.WaysJoins.Simplex

/-!
# The table behind Regge's equation of a link

Tom, 2026-12-30: "okay how do we join and strenthen and update the viewer please with all this".

`rowZ`: what each edge of one simplex gives to Regge's equation of another, as a whole number. `reggeForm`, `curvForm`: the two sides as lists of links with whole numbers. `collect`, `eval_collect`, `eval_coded`: adding up the entries of each link, with every link written as one number to keep the check small. `table_a`, `table_b`: for the first twelve ways the sum is 0 on every link.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

/-! ## 1. One simplex -/

/-- What the edge from `p` to `q` of a simplex gives to Regge's equation of its edge from `i` to `j`, 384 times. -/
def rowZ (i j p q : Fin 5) : ℤ := ((List.finRange 5).map fun l => ((List.finRange 5).map fun m => ((List.finRange 5).map fun n => if five i j l m n then weightZ i j m n * (4 * (normZ m p * normZ n q) - normZ m n * (normZ m p * normZ m q + normZ n p * normZ n q)) else 0).sum).sum).sum

/-- The same numbers, written out: for each edge from `i` to `j` the 25 numbers of the pairs `p`, `q`. -/
def rowL : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, 8, -4, 8, -16, -8, 0, -8, 20, -4, 12, 8, 4, -12, -12, -16, -20, 4, -4, 36, 8, 4, 4, -12, -4],
  [4, 8, 8, -4, -16, -8, 0, 20, -8, -4, -16, -20, -4, 4, 36, 12, 8, -12, 4, -12, 8, 4, -12, 4, -4],
  [4, 8, 8, -16, -4, -8, 0, 20, -4, -8, -16, -20, -4, 36, 4, 8, 4, -12, -4, 4, 12, 8, -12, -12, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -8, -8, 20, -4, 8, 4, -4, 8, -16, 8, 12, 4, -12, -12, -20, -16, 4, -4, 36, 4, 8, 4, -12, -4],
  [0, -8, 20, -8, -4, 8, 4, 8, -4, -16, -20, -16, -4, 4, 36, 8, 12, -12, 4, -12, 4, 8, -12, 4, -4],
  [0, -8, 20, -4, -8, 8, 4, 8, -16, -4, -20, -16, -4, 36, 4, 4, 8, -12, -4, 4, 8, 12, -12, -12, 4],
  [4, 8, -4, 8, -16, -8, 0, -8, 20, -4, 12, 8, 4, -12, -12, -16, -20, 4, -4, 36, 8, 4, 4, -12, -4],
  [0, -8, -8, 20, -4, 8, 4, -4, 8, -16, 8, 12, 4, -12, -12, -20, -16, 4, -4, 36, 4, 8, 4, -12, -4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-4, 12, -16, -16, 24, -12, -4, -8, -8, 32, 8, 0, 8, 8, -24, 8, 0, 8, 8, -24, 0, -8, 8, 8, -8],
  [-4, 12, -16, 24, -16, -12, -4, -8, 32, -8, 8, 0, 8, -24, 8, 0, -8, 8, -8, 8, 8, 0, 8, -24, 8],
  [4, 8, 8, -4, -16, -8, 0, 20, -8, -4, -16, -20, -4, 4, 36, 12, 8, -12, 4, -12, 8, 4, -12, 4, -4],
  [0, -8, 20, -8, -4, 8, 4, 8, -4, -16, -20, -16, -4, 4, 36, 8, 12, -12, 4, -12, 4, 8, -12, 4, -4],
  [-4, 12, -16, -16, 24, -12, -4, -8, -8, 32, 8, 0, 8, 8, -24, 8, 0, 8, 8, -24, 0, -8, 8, 8, -8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-4, 12, 24, -16, -16, -12, -4, 32, -8, -8, 0, -8, -8, 8, 8, 8, 0, -24, 8, 8, 8, 0, -24, 8, 8],
  [4, 8, 8, -16, -4, -8, 0, 20, -4, -8, -16, -20, -4, 36, 4, 8, 4, -12, -4, 4, 12, 8, -12, -12, 4],
  [0, -8, 20, -4, -8, 8, 4, 8, -16, -4, -20, -16, -4, 36, 4, 4, 8, -12, -4, 4, 8, 12, -12, -12, 4],
  [-4, 12, -16, 24, -16, -12, -4, -8, 32, -8, 8, 0, 8, -24, 8, 0, -8, 8, -8, 8, 8, 0, 8, -24, 8],
  [-4, 12, 24, -16, -16, -12, -4, 32, -8, -8, 0, -8, -8, 8, 8, 8, 0, -24, 8, 8, 8, 0, -24, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def rowT (i j p q : Fin 5) : ℤ := (rowL.getD (5 * i.val + j.val) []).getD (5 * p.val + q.val) 0

theorem row_table (i j p q : Fin 5) : rowZ i j p q = rowT i j p q := by
  have := all_five (p := fun i j p q n => decide (n ≠ 0) || decide (rowZ i j p q = rowT i j p q)) (by decide +kernel) i j p q 0
  exact of_decide_eq_true (by simpa only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] using this)

theorem list_sum_fin {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) : ((List.finRange n).map f).sum = ∑ i, f i := by rw [← List.ofFn_eq_map, List.sum_ofFn]

/-! ## 2. Linear forms in the links -/

/-- A list of links, each from a site in a direction, with numbers: a linear form in a change of the links. -/
abbrev Form := List ((V4 × V4) × ℤ)

def eval (ψ : V4 → V4 → ℝ) (x : V4) (L : Form) : ℝ := (L.map fun e => (e.2 : ℝ) * ψ (x + e.1.1) e.1.2).sum

theorem eval_append (ψ : V4 → V4 → ℝ) (x : V4) (L M : Form) : eval ψ x (L ++ M) = eval ψ x L + eval ψ x M := by simp [eval]

theorem eval_flatMap {α : Type*} (ψ : V4 → V4 → ℝ) (x : V4) (l : List α) (f : α → Form) : eval ψ x (l.flatMap f) = (l.map fun a => eval ψ x (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

/-- Every link from its end that comes first. -/
def canon (e : V4 × V4) : V4 × V4 := if 0 < e.2 0 ∨ (e.2 0 = 0 ∧ (0 < e.2 1 ∨ (e.2 1 = 0 ∧ (0 < e.2 2 ∨ (e.2 2 = 0 ∧ 0 < e.2 3))))) then e else (e.1 + e.2, -e.2)

theorem canon_eq {ψ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (x : V4) (e : V4 × V4) : ψ (x + (canon e).1) (canon e).2 = ψ (x + e.1) e.2 := by
  rw [canon]; split_ifs
  · rfl
  · rw [← add_assoc]; exact hψ _ _

/-- A link as one whole number, base 9. -/
def code (e : V4 × V4) : ℕ := (e.1 0 + 4 + 9 * (e.1 1 + 4 + 9 * (e.1 2 + 4 + 9 * (e.1 3 + 4 + 9 * (e.2 0 + 4 + 9 * (e.2 1 + 4 + 9 * (e.2 2 + 4 + 9 * (e.2 3 + 4)))))))).toNat

def digit (n k : ℕ) : ℤ := ((n / 9 ^ k % 9 : ℕ) : ℤ) - 4

/-- The link of a whole number. -/
def link (n : ℕ) : V4 × V4 := (![digit n 0, digit n 1, digit n 2, digit n 3], ![digit n 4, digit n 5, digit n 6, digit n 7])

def evalN (ψ : V4 → V4 → ℝ) (x : V4) (L : List (ℕ × ℤ)) : ℝ := (L.map fun e => (e.2 : ℝ) * ψ (x + (link e.1).1) (link e.1).2).sum

/-- Adding one entry to a collected list. -/
def put (k : ℕ) (c : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(k, c)]
  | (k', c') :: L => if k = k' then (k', c + c') :: L else (k', c') :: put k c L

theorem eval_put (ψ : V4 → V4 → ℝ) (x : V4) (k : ℕ) (c : ℤ) (L : List (ℕ × ℤ)) : evalN ψ x (put k c L) = c * ψ (x + (link k).1) (link k).2 + evalN ψ x L := by
  induction L with
  | nil => simp [put, evalN]
  | cons a L ih =>
    obtain ⟨k', c'⟩ := a
    rw [put]; split_ifs with h
    · subst h; simp only [evalN, List.map_cons, List.sum_cons]; push_cast; ring
    · have : evalN ψ x ((k', c') :: put k c L) = c' * ψ (x + (link k').1) (link k').2 + evalN ψ x (put k c L) := by simp [evalN]
      rw [this, ih]; simp only [evalN, List.map_cons, List.sum_cons]; ring

/-- Collecting the entries of one link. -/
def collect : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | e :: L => put e.1 e.2 (collect L)

theorem eval_collect (ψ : V4 → V4 → ℝ) (x : V4) (L : List (ℕ × ℤ)) : evalN ψ x (collect L) = evalN ψ x L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [collect, eval_put, ih]; simp [evalN]

theorem eval_zero (ψ : V4 → V4 → ℝ) (x : V4) {L : List (ℕ × ℤ)} (h : (L.all fun e => decide (e.2 = 0)) = true) : evalN ψ x L = 0 := by
  rw [evalN]; refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  have := of_decide_eq_true (List.all_eq_true.1 h e he); rw [this]; simp

/-- The entries that are not 0, each link from its first end, as whole numbers. -/
def coded (L : Form) : List (ℕ × ℤ) := (L.filter fun e => decide (e.2 ≠ 0)).map fun e => (code (canon e.1), e.2)

theorem eval_coded {ψ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (x : V4) {L : Form} (h : (L.all fun e => decide (e.2 = 0) || decide (link (code (canon e.1)) = canon e.1)) = true) : evalN ψ x (coded L) = eval ψ x L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have e : eval ψ x (a :: L) = a.2 * ψ (x + a.1.1) a.1.2 + eval ψ x L := by simp [eval]
    rw [e, ← ih h.2]
    by_cases z : a.2 = 0
    · simp [coded, z]
    · have l : link (code (canon a.1)) = canon a.1 := by have := h.1; simpa [z] using this
      have : coded (a :: L) = (code (canon a.1), a.2) :: coded L := by simp [coded, z]
      rw [this]; simp only [evalN, List.map_cons, List.sum_cons]; rw [l, canon_eq hψ]

/-- The 24 ways as a list. -/
def wayL : List V4 := [-1, 0, 1].flatMap fun a => [-1, 0, 1].flatMap fun b => [-1, 0, 1].flatMap fun c => [-1, 0, 1].flatMap fun d => if a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (2 : ℤ) then [![a, b, c, d]] else []

/-- Regge's equation of a way as a linear form, 384 times and with the other sign. -/
def reggeForm (v : V4) : Form := (List.finRange 3).flatMap fun c => (List.finRange 2).flatMap fun s₁ => (List.finRange 2).flatMap fun s₂ => (List.finRange 2).flatMap fun s₃ => (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun j =>
  if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then (List.finRange 5).flatMap fun p => (List.finRange 5).flatMap fun q => if p = q then [] else [((vert c s₁ s₂ s₃ p - vert c s₁ s₂ s₃ i, vert c s₁ s₂ s₃ q - vert c s₁ s₂ s₃ p), rowT i j p q)] else []

/-- The weights of the rule of `FreeWays.lean`, over again (`spoke`, `rim`). -/
def gramL (v w : V4) : ℤ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3
def spokeL (v w : V4) : ℤ := (if w = v then 8 else 0) - (if gramL v w = 1 then 2 else 0)
def rimL (v a b : V4) : ℤ := (if gramL v a = 1 ∧ gramL v b = 1 then 1 else 0) - (if b = v then 2 else 0)

/-- The curvature of a way as a linear form, 96 times and with the other sign. -/
def curvForm (v : V4) : Form := (wayL.flatMap fun w => [((0, w), -24 * spokeL v w)]) ++ wayL.flatMap fun a => wayL.flatMap fun b => if rimL v a b = 0 then [] else if b - a ∈ wayL then [((a, b - a), -24 * rimL v a b)] else []

/-- **The table**: link by link the two forms are the same, for each of the 24 ways. -/
def tableOf (v : V4) : Bool := ((reggeForm v ++ curvForm v).all fun e => decide (e.2 = 0) || decide (link (code (canon e.1)) = canon e.1)) && (collect (coded (reggeForm v ++ curvForm v))).all fun e => decide (e.2 = 0)


theorem table_a : ((wayL.take 6).all tableOf) = true := by decide +kernel

theorem table_b : (((wayL.drop 6).take 6).all tableOf) = true := by decide +kernel

end RH.WaysJoins
