import Vendor.Whole.Dec29.PositroidBoundary.Cells

/-!
# Signs on the positroid boundary operator with `∂² = 0` over `ℤ`

arXiv:1212.5605, p. 64: "it remains an open and important problem to refine the definition of `∂` so that elements in `∂(C)` are
decorated with signs `±1` such that `∂² = 0` directly — not merely modulo 2." Existence of such signs follows from Galashin–Karp–Lam
(arXiv:1707.02010, 1904.00527: `Gr≥0(k, n)` with its positroid cells is a regular CW complex, and a regular CW complex has cellular
incidence numbers `±1` on covering pairs). Here is an explicit rule, and the kernel's check that it gives `∂² = 0` over `ℤ`.

**The rule.** A cell is a bounded affine permutation `f` (`Cells.lean`); write `f = τᵏ w` with `τ(i) = i + 1` and `w` in the affine
symmetric group, so the top cell is `w = 1` and `dim = k(n − k) − ℓ(w)`. A boundary of `f` is `g = f ∘ (a b)` with `ℓ(g) = ℓ(f) + 1`.

1. `word n g`: a reduced word `u = (i₁, …, i_l)` of `g`, `g = τᵏ s_{i₁} ⋯ s_{i_l}`, `l = ℓ(g)`, found by removing the first right descent
   until the top cell is reached (`peel`); `s_i` exchanges the positions `i, i + 1` (periodically, `s_{n−1}` exchanges `n − 1` and `n`).
2. `rinv n u`: the right inversions `r_p = s_{i_l} ⋯ s_{i_{p+1}} s_{i_p} s_{i_{p+1}} ⋯ s_{i_l}` in the order of the word, each an affine
   transposition `(x y)`, `x < y`, written with `0 ≤ x < n`. `j` is the place of `(a b)` among them; removing the letter `j` from `u`
   gives `g ∘ r_j = f` (`erase_two_four`, `erase_two_five` check this on every boundary).
3. `oexp n u`: the number of pairs of inversions out of lexicographic order, plus the number of triples `(y z), (x z), (x y)`,
   `x < y < z`, that occur in that order (an `A₂` subsystem `β, α + β, α` read backwards).
4. **`signAt n a b g = (−1)^(j + oexp(u) + oexp(u with letter j removed))`**, the sign of `g` in `∂f`.

**Where it comes from** (heuristic, not in Lean). For the Bruhat order of a Coxeter group, each reduced word `u` of `w` gives Lusztig's
chart `t ↦ x_{i₁}(t₁) ⋯ x_{i_l}(t_l)` of the cell of `w` in the totally nonnegative unipotent group. A commutation move exchanges two
coordinates: orientation `−1`. A braid move changes them by `(a, b, c) ↦ (bc/(a + c), a + c, ab/(a + c))`, whose Jacobian is
`b/(a + c) > 0`: orientation `+1`. Every move reverses a block of the inversion sequence, and a braid move reverses exactly one `A₂`
triple, so the parity of the commutations between two words is the change of `oexp`; `(−1)^{oexp u}` times the chart of `u` is one
orientation, whatever the word. Sending `t_j → 0` reaches the face `u` minus letter `j`, with boundary orientation `(−1)^j`. That is the
rule. The positroid poset is the Bruhat order on bounded affine permutations turned upside down (Knutson–Lam–Speyer), and the condition
`∂² = 0` on a diamond reads the same in both directions, so the rule is used here with the word of the boundary `g`.

**What is proved.**

* **`erase_two_four`**, **`erase_two_five`**: on every boundary pair of `Gr≥0(2, 4)` and `Gr≥0(2, 5)`, `word n g` is a word of `g` of
  length `ℓ(g)`, `(a b)` is among its inversions, and removing that letter gives `f`.
* `table k n`: every cell with its signed boundary, the input of `Complex.lean`.

`∂² = 0` is in `CW.lean` (`Gr≥0(2, 4)`, `Gr≥0(2, 5)`), `CWLarge.lean` (`Gr≥0(2, 6)`) and `CWThreeSix.lean` (`Gr≥0(3, 6)`). Off Lean, the
same definitions in Python give `∂² = 0` on `Gr≥0(2, 7)` (1611 cells), `Gr≥0(3, 7)` (5111) and `Gr≥0(4, 8)` (44929): a computation, not
a proof.

**What is open.** A proof for all `k, n`. The paper's (6.5) lists the four ways two transpositions on three labels compose; a general
proof would show that the rule gives opposite signs to the two paths in each case and in the commuting case. Not done.

**Triviality check.** The sign is not fitted: it is computed from the boundary cell `g` alone (its word) and the place of `(a b)`, with
no reference to any other path, and `∂² = 0` needs opposite signs on the two paths of every diamond (74 on `Gr≥0(2, 4)`, 670 on
`Gr≥0(2, 5)`, 4200 on `Gr≥0(2, 6)`, 9723 on `Gr≥0(3, 6)`). Rules of the form `(−1)^{linear in the hook data}` (the positions `a, b`, the
values `σ(a), σ(b)`, the hooks inside `(a, b)`, the dimension, counts of hooks left of `a` and `b`) fail already on `Gr≥0(2, 4)`, even
after changing the orientation of each cell freely (an `F₂` linear system with no solution; a computation, not in Lean).
-/

set_option autoImplicit false

namespace RH.PositroidBoundary

/-! ## 1. Words -/

/-- The top cell `f(i) = i + k`. -/
def topCell (k n : Nat) : List Nat := (List.range n).map (· + k)

/-- `f ∘ s_i`: the positions `i` and `i + 1` exchanged; for `i = n − 1` the positions `n − 1` and `n`. -/
def rs (n : Nat) (f : List Nat) (i : Nat) : List Nat :=
  if i + 1 < n then (f.set i (f.getD (i + 1) 0)).set (i + 1) (f.getD i 0)
  else (f.set (n - 1) (f.getD 0 0 + n)).set 0 (f.getD (n - 1) 0 - n)

/-- The first right descent `i` (`f(i + 1) < f(i)`), if any. -/
def descent (n : Nat) (f : List Nat) : Option Nat := (List.range n).find? fun i => ev n f (i + 1) < ev n f i

/-- Remove right descents until none is left (at most `m` times). -/
def peel (n : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | m + 1, f =>
    match descent n f with
    | none => []
    | some i => i :: peel n m (rs n f i)

/-- **The reduced word of `g`**: `g = τᵏ s_{u₀} ⋯ s_{u_{l−1}}`. -/
def word (n : Nat) (g : List Nat) : List Nat := (peel n (len n g) g).reverse

/-- `start ∘ s_{u₀} ∘ ⋯ ∘ s_{u_{l−1}}`. -/
def evalW (n : Nat) (start : List Nat) (u : List Nat) : List Nat := u.foldl (rs n) start

/-! ## 2. Right inversions and orientation -/

/-- The value at `x ≥ 0` of the periodic extension of an integer window. -/
def evZ (n : Nat) (A : List Int) (x : Nat) : Int := A.getD (x % n) 0 + (n : Int) * ((x / n : Nat) : Int)

/-- `A ∘ s_i` on integer windows. -/
def rsZ (n : Nat) (A : List Int) (i : Nat) : List Int :=
  if i + 1 < n then (A.set i (A.getD (i + 1) 0)).set (i + 1) (A.getD i 0)
  else (A.set (n - 1) (A.getD 0 0 + n)).set 0 (A.getD (n - 1) 0 - n)

/-- The identity window. -/
def idZ (n : Nat) : List Int := (List.range n).map fun (i : Nat) => (i : Int)

/-- An affine transposition `(p q)`, `p < q`, written with `0 ≤ p < n`. -/
def normP (n : Nat) (p q : Int) : Int × Int := (p - (n : Int) * (p / n), q - (n : Int) * (p / n))

/-- Read the reversed word, carrying `A = s_{i_l} ⋯ s_{i_{p+1}}`; the inversion at `p` is the transposition of `A(i_p)` and `A(i_p + 1)`. -/
def rinvAux (n : Nat) : List Nat → List Int → List (Int × Int) → List (Int × Int)
  | [], _, R => R
  | i :: rest, A, R =>
    rinvAux n rest (rsZ n A i) (normP n (min (evZ n A i) (evZ n A (i + 1))) (max (evZ n A i) (evZ n A (i + 1))) :: R)

/-- **The right inversions of the word, in order.** -/
def rinv (n : Nat) (u : List Nat) : List (Int × Int) := rinvAux n u.reverse (idZ n) []

/-- Lexicographic order on transpositions. -/
def lexLt (x y : Int × Int) : Bool := decide (x.1 < y.1) || (decide (x.1 = y.1) && decide (x.2 < y.2))

/-- Pairs out of lexicographic order. -/
def invCount : List (Int × Int) → Nat
  | [] => 0
  | x :: xs => (xs.filter fun y => lexLt y x).length + invCount xs

/-- `s, t, u` are `(y z), (x z), (x y)` with `x < y < z` (with `t = (x z)` written with `0 ≤ x < n`). -/
def isRev (n : Nat) (s t u : Int × Int) : Bool :=
  decide ((t.2 - s.2) % (n : Int) = 0) && decide (t.1 < s.1 + (t.2 - s.2)) && decide (s.1 + (t.2 - s.2) < t.2) &&
    decide (u = (t.1, s.1 + (t.2 - s.2)))

/-- Reversed triples whose first member is `s`. -/
def revFrom (n : Nat) (s : Int × Int) : List (Int × Int) → Nat
  | [] => 0
  | t :: ts => (ts.filter fun u => isRev n s t u).length + revFrom n s ts

/-- Reversed `A₂` triples. -/
def revTriples (n : Nat) : List (Int × Int) → Nat
  | [] => 0
  | s :: ss => revFrom n s ss + revTriples n ss

/-- **The orientation exponent of a word.** -/
def oexp (n : Nat) (u : List Nat) : Nat := invCount (rinv n u) + revTriples n (rinv n u)

/-- `(−1)^e`. -/
def sgn (e : Nat) : Int := if e % 2 = 0 then 1 else -1

/-! ## 3. The sign -/

/-- `(−1)^(j + oexp u + oexp (u with letter j removed))`, and `0` if `j` is not a place of `u`. -/
def signOf (n j : Nat) (u : List Nat) : Int :=
  if j < u.length then sgn (j + oexp n u + oexp n (u.eraseIdx j)) else 0

/-- **The incidence sign of the boundary `g = f ∘ (a b)` of `f`.** `j` is the place of the transposition `(a b)` among the right
inversions of `g`'s word: removing the letter `j` multiplies `g` on the right by that inversion, which gives `f` (`erase_two_four`). -/
def signAt (n a b : Nat) (g : List Nat) : Int :=
  signOf n ((rinv n (word n g)).idxOf ((a : Int), (b : Int))) (word n g)

/-! ## 4. The table -/

/-- A cell as one number, its window in base 64. -/
def code : List Nat → Nat
  | [] => 0
  | x :: xs => x + 64 * code xs

/-- **The signed boundaries of all cells of `Gr≥0(k, n)`**: for each cell `f`, the cells `σ ∘ (a b)` of the rule (6.2)–(6.3) with
their signs. -/
def table (k n : Nat) : List (Nat × List (Nat × Int)) :=
  (cells k n).map fun f => (code f, (bdryP n f).map fun p => (code p.2.2, signAt n p.1 p.2.1 p.2.2))

/-! ## 5. The word and the removed letter -/

/-- For every boundary `g = f ∘ (a b)` of every cell: `g`'s word gives `g`, its length is `ℓ(g)`, `(a b)` is one of its inversions, and
removing that letter gives `f`. -/
def wordsCheck (k n : Nat) : Bool :=
  (cells k n).all fun f => (bdryP n f).all fun p =>
    evalW n (topCell k n) (word n p.2.2) == p.2.2 && (word n p.2.2).length == len n p.2.2 &&
      decide ((rinv n (word n p.2.2)).idxOf ((p.1 : Int), (p.2.1 : Int)) < (word n p.2.2).length) &&
      evalW n (topCell k n) ((word n p.2.2).eraseIdx ((rinv n (word n p.2.2)).idxOf ((p.1 : Int), (p.2.1 : Int)))) == f

/-- **The words on `Gr≥0(2, 4)`**: every boundary is its word with the letter of `(a b)` removed. -/
theorem erase_two_four : wordsCheck 2 4 = true := by decide +kernel

/-- The same on `Gr≥0(2, 5)`. -/
theorem erase_two_five : wordsCheck 2 5 = true := by decide +kernel

end RH.PositroidBoundary
