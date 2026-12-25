import Vendor.Whole.Dec24.NiemeierClasses.GlueWords

/-!
# The components in numbers

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). For each type `t` on nodes `0, …, rk − 1` numbered as in `aDiag`, `dDiag`,
`eDiag`: the Cartan matrix `cN`, `size` times its inverse `mN`, the node `node a` of the minuscule weight with label `a`, and
the diagram automorphisms `autN`. `CompNum t` is the list of facts that `GlueLattice.lean` uses, a kernel check for each
type in the table: `C · M = size · 1`, every weight is congruent to a label, the labels add by `GT.add`, their products
are `GT.ip`, a nonzero label is not in the root lattice, and `GT.aut` is induced by `autN`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses.Glue.GT

/-- The rank. -/
def rk : GT → ℕ
  | A n => n | D n => n | E6 => 6 | E7 => 7 | E8 => 8

/-- The edges of `D_n`. -/
def eD (n x y : ℕ) : Bool := (x + 1 == y && Nat.ble (y + 2) n) || (x + 3 == n && y + 1 == n)

/-- The edges of `E_n`. -/
def eE (n x y : ℕ) : Bool := (x + 1 == y && Nat.ble (y + 2) n) || (x == 2 && y + 1 == n)

def adj : GT → ℕ → ℕ → Bool
  | A _, x, y => x + 1 == y || y + 1 == x
  | D n, x, y => eD n x y || eD n y x
  | E6, x, y => eE 6 x y || eE 6 y x
  | E7, x, y => eE 7 x y || eE 7 y x
  | E8, x, y => eE 8 x y || eE 8 y x

/-- The Cartan matrix. -/
def cN (t : GT) (i j : ℕ) : ℤ := if i = j then 2 else if t.adj i j then -1 else 0

def tab (l : List (List ℕ)) (i k : ℕ) : ℕ := (l.getD i []).getD k 0

/-- `size` times the inverse of the Cartan matrix. -/
def mN : GT → ℕ → ℕ → ℕ
  | A n, i, k => (min i k + 1) * (n - max i k)
  | D n, i, k => if Nat.blt i (n - 2) then (if Nat.blt k (n - 2) then 4 * (min i k + 1) else 2 * (i + 1))
      else if Nat.blt k (n - 2) then 2 * (k + 1) else if i == k then n else n - 2
  | E6, i, k => tab [[4, 5, 6, 4, 2, 3], [5, 10, 12, 8, 4, 6], [6, 12, 18, 12, 6, 9], [4, 8, 12, 10, 5, 6], [2, 4, 6, 5, 4, 3], [3, 6, 9, 6, 3, 6]] i k
  | E7, i, k => tab [[4, 6, 8, 6, 4, 2, 4], [6, 12, 16, 12, 8, 4, 8], [8, 16, 24, 18, 12, 6, 12], [6, 12, 18, 15, 10, 5, 9], [4, 8, 12, 10, 8, 4, 6], [2, 4, 6, 5, 4, 3, 3], [4, 8, 12, 9, 6, 3, 7]] i k
  | E8, i, k => tab [[4, 7, 10, 8, 6, 4, 2, 5], [7, 14, 20, 16, 12, 8, 4, 10], [10, 20, 30, 24, 18, 12, 6, 15], [8, 16, 24, 20, 15, 10, 5, 12], [6, 12, 18, 15, 12, 8, 4, 9], [4, 8, 12, 10, 8, 6, 3, 6], [2, 4, 6, 5, 4, 3, 2, 3], [5, 10, 15, 12, 9, 6, 3, 8]] i k

/-- The node of a nonzero label. -/
def node : GT → ℕ → ℕ
  | A _, a => a - 1
  | D n, a => if a == 1 then n - 2 else if isV n a then 0 else n - 1
  | E6, a => if a == 1 then 0 else 4
  | E7, _ => 5
  | E8, _ => 0

/-- `size` times coordinate `i` of the weight of label `a` in the root basis. -/
def mv (t : GT) (i a : ℕ) : ℤ := if a = 0 then 0 else (t.mN i (t.node a) : ℤ)

/-- The diagram automorphisms on nodes. -/
def autN (t : GT) (k i : ℕ) : ℕ :=
  if k = 0 then
    match t with
    | A n => n - 1 - i
    | D n => if i = n - 2 then n - 1 else if i = n - 1 then n - 2 else i
    | E6 => if i < 5 then 4 - i else i
    | _ => i
  else if k = 1 then
    if t = D 4 then (if i = 0 then 2 else if i = 2 then 0 else i) else i
  else i

/-- **The facts on a component.** -/
structure CompNum (t : GT) : Prop where
  inv : ∀ i k : Fin t.rk, ∑ j : Fin t.rk, t.cN i j * (t.mN j k : ℤ) = if i = k then (t.size : ℤ) else 0
  red : ∀ k : Fin t.rk, ∃ a < t.size, ∀ i : Fin t.rk, (t.size : ℤ) ∣ (t.mN i k : ℤ) - t.mv i a
  add : ∀ a < t.size, ∀ b < t.size, ∀ i : Fin t.rk, (t.size : ℤ) ∣ t.mv i a + t.mv i b - t.mv i (t.add a b)
  neg : ∀ a < t.size, ∃ b < t.size, t.add a b = 0
  node_lt : ∀ a < t.size, a ≠ 0 → t.node a < t.rk
  ip : ∀ a < t.size, ∀ b < t.size, t.ip a b = if a = 0 ∨ b = 0 then 0 else t.mN (t.node a) (t.node b)
  ne : ∀ a < t.size, a ≠ 0 → ∃ i : Fin t.rk, ¬ (t.size : ℤ) ∣ t.mv i a
  aut_lt : ∀ k < 2, ∀ i : Fin t.rk, t.autN k i < t.rk ∧ t.autN k (t.autN k i) = i
  aut_adj : ∀ k < 2, ∀ i j : Fin t.rk, t.adj (t.autN k i) (t.autN k j) = t.adj i j
  aut_node : ∀ k < 2, ∀ a < t.size, t.aut k a < t.size ∧ (t.aut k a = 0 ↔ a = 0) ∧
    (a ≠ 0 → t.node (t.aut k a) = t.autN k (t.node a))

theorem compA2 : CompNum (A 2) := by constructor <;> decide +kernel
theorem compA3 : CompNum (A 3) := by constructor <;> decide +kernel
theorem compA4 : CompNum (A 4) := by constructor <;> decide +kernel
theorem compA5 : CompNum (A 5) := by constructor <;> decide +kernel
theorem compA6 : CompNum (A 6) := by constructor <;> decide +kernel
theorem compA7 : CompNum (A 7) := by constructor <;> decide +kernel
theorem compA8 : CompNum (A 8) := by constructor <;> decide +kernel
theorem compA9 : CompNum (A 9) := by constructor <;> decide +kernel
theorem compA11 : CompNum (A 11) := by constructor <;> decide +kernel
theorem compA12 : CompNum (A 12) := by constructor <;> decide +kernel
theorem compA15 : CompNum (A 15) := by constructor <;> decide +kernel
theorem compA17 : CompNum (A 17) := by constructor <;> decide +kernel
theorem compA24 : CompNum (A 24) := by constructor <;> decide +kernel
theorem compD4 : CompNum (D 4) := by constructor <;> decide +kernel
theorem compD5 : CompNum (D 5) := by constructor <;> decide +kernel
theorem compD6 : CompNum (D 6) := by constructor <;> decide +kernel
theorem compD7 : CompNum (D 7) := by constructor <;> decide +kernel
theorem compD8 : CompNum (D 8) := by constructor <;> decide +kernel
theorem compD9 : CompNum (D 9) := by constructor <;> decide +kernel
theorem compD10 : CompNum (D 10) := by constructor <;> decide +kernel
theorem compD12 : CompNum (D 12) := by constructor <;> decide +kernel
theorem compD16 : CompNum (D 16) := by constructor <;> decide +kernel
theorem compD24 : CompNum (D 24) := by constructor <;> decide +kernel
theorem compE6 : CompNum E6 := by constructor <;> decide +kernel
theorem compE7 : CompNum E7 := by constructor <;> decide +kernel
theorem compE8 : CompNum E8 := by constructor <;> decide +kernel

end RH.NiemeierClasses.Glue.GT

#print axioms RH.NiemeierClasses.Glue.GT.compA2
#print axioms RH.NiemeierClasses.Glue.GT.compA3
#print axioms RH.NiemeierClasses.Glue.GT.compA4
#print axioms RH.NiemeierClasses.Glue.GT.compA5
#print axioms RH.NiemeierClasses.Glue.GT.compA6
#print axioms RH.NiemeierClasses.Glue.GT.compA7
#print axioms RH.NiemeierClasses.Glue.GT.compA8
#print axioms RH.NiemeierClasses.Glue.GT.compA9
#print axioms RH.NiemeierClasses.Glue.GT.compA11
#print axioms RH.NiemeierClasses.Glue.GT.compA12
#print axioms RH.NiemeierClasses.Glue.GT.compA15
#print axioms RH.NiemeierClasses.Glue.GT.compA17
#print axioms RH.NiemeierClasses.Glue.GT.compA24
#print axioms RH.NiemeierClasses.Glue.GT.compD4
#print axioms RH.NiemeierClasses.Glue.GT.compD5
#print axioms RH.NiemeierClasses.Glue.GT.compD6
#print axioms RH.NiemeierClasses.Glue.GT.compD7
#print axioms RH.NiemeierClasses.Glue.GT.compD8
#print axioms RH.NiemeierClasses.Glue.GT.compD9
#print axioms RH.NiemeierClasses.Glue.GT.compD10
#print axioms RH.NiemeierClasses.Glue.GT.compD12
#print axioms RH.NiemeierClasses.Glue.GT.compD16
#print axioms RH.NiemeierClasses.Glue.GT.compD24
#print axioms RH.NiemeierClasses.Glue.GT.compE6
#print axioms RH.NiemeierClasses.Glue.GT.compE7
#print axioms RH.NiemeierClasses.Glue.GT.compE8
