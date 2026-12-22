import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# The finite winding sums of the reference minimum, evaluated by the kernel

Lengths are in units of `2π`, times `10⁶`, so every winding vector at the centre has integer doubled components. For the
windings of squared length at most `(4·10⁸)²` (length `200` in units of `2π`), `moment i k` is the sum of
`2⁵⁰⁰ q^(−15/2) Pᵢ Pₖ`, rounded up, with `q` the squared length and `P` its six parts: the five squared components and the
product of the two components the shear mixes.

Why it is here: these twenty integers are the only data the certified minimum of `RH.ReferenceWell` takes from the winding
sum.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

/-- Sum of `f 0, …, f (n − 1)`, by recursion. -/
def sumTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℤ) : sumTo n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

/-- `f` holds below `n`, by recursion. -/
def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allTo n f && f n

theorem allTo_iff (n : ℕ) (f : ℕ → Bool) : allTo n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    rw [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- The doubled components of the winding `(u, v, z, s, k)` at the centre. -/
def cU (u : ℕ) : ℤ := 29492518 * (2 * u + 1)
def cV (v : ℕ) : ℤ := 19515171 * (2 * v + 1)
def cZ (z : ℕ) : ℤ := 31272683 * (2 * z + 1)
def cS (s : ℕ) : ℤ := 14839138 * (2 * s + 1)
def cT (s k : ℕ) : ℤ := 32985477 * (2 * s + 1 - 12 * k) - 8960 * (2 * s + 1)

/-- The three transverse squares. -/
def base (u v z : ℕ) : ℤ := cU u * cU u + cV v * cV v + cZ z * cZ z

/-- The squared length. -/
def len (u v z s k : ℕ) : ℤ := base u v z + (cT s k * cT s k + cS s * cS s)

/-- The square of the cut-off. -/
def cut : ℤ := 160000000000000000

/-- One Newton step for the square root, rounded up. -/
def step (q s : ℕ) : ℕ := (s + q / s) / 2 + 1

/-- An upper bound for the square root, by six Newton steps. -/
def root (q : ℕ) : ℕ := step q (step q (step q (step q (step q (step q (2 ^ (q.log2 / 2 + 2)))))))

/-- `2⁵⁰⁰ q^(−15/2)`, rounded up. -/
def weight (q : ℤ) : ℤ := ((2 ^ 500 * root q.toNat / q.toNat ^ 8 + 1 : ℕ) : ℤ)

/-- The six parts of a winding. -/
def part (u v z s k : ℕ) : ℕ → ℤ
  | 0 => cU u * cU u
  | 1 => cV v * cV v
  | 2 => cT s k * cT s k
  | 3 => cS s * cS s
  | 4 => cZ z * cZ z
  | _ => cT s k * cS s

/-- One term of a moment. -/
def cell (i j u v z s k : ℕ) : ℤ :=
  if len u v z s k ≤ cut then weight (len u v z s k) * (part u v z s k i * part u v z s k j) else 0

/-- The moment of the parts `i`, `j`. -/
def moment (i j : ℕ) : ℤ :=
  sumTo 7 fun u => sumTo 11 fun v => sumTo 7 fun z =>
    if base u v z ≤ cut then sumTo 14 fun s => sumTo 4 fun k => cell i j u v z s k else 0

/-- The square roots are good to `2⁻²⁴`. -/
def goodRoot (q : ℕ) : Bool := q ≤ root q * root q && 16777216 * (root q * root q) ≤ 16777217 * q

/-- Every winding inside the cut-off has a good square root and is not zero. -/
def goodCells : Bool :=
  allTo 7 fun u => allTo 11 fun v => allTo 7 fun z =>
    if base u v z ≤ cut then allTo 14 fun s => allTo 4 fun k =>
      if len u v z s k ≤ cut then goodRoot (len u v z s k).toNat else true else true

set_option maxRecDepth 100000 in
theorem goodCells_true : goodCells = true := by decide +kernel

/-- The moments are symmetric in the two parts. -/
theorem moment_comm (i j : ℕ) : moment i j = moment j i := by
  have h : ∀ u v z s k, cell i j u v z s k = cell j i u v z s k := by
    intro u v z s k
    unfold cell
    rw [mul_comm (part u v z s k i)]
  unfold moment
  simp only [h]

end RH.ReferenceWell
