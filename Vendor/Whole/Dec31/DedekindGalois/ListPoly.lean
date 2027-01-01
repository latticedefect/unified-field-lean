import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Polynomial arithmetic modulo `f` and `p`, computed by the kernel and proved correct

Tom, 2026-12-31: Dedekind's theorem for the thesis's `Q_b` (ch. 5 items 79, 96, 164) and the degree-16 `α` polynomial
(ch. 6 items 170–171). Neither Mathlib nor the tree computes in `𝔽_p[X]/(f)`, and Dedekind's theorem needs, at a root `y`
of `f` in a field of characteristic `p`, facts like `y^{p^n} = y` and `y^{p^m} ≠ y`. Here those facts are read off a
computation the kernel runs (`decide`), by functions whose meaning is proved once for every commutative ring of
characteristic `p` and every root: no Sage certificate enters, only the list identities the kernel evaluates.

* A polynomial is a list of integer coefficients, lowest degree first; `ev a y = a₀ + y(a₁ + y(a₂ + ⋯))`.
* `addL`, `mulL`, `modL`: sum, product, reduction of the coefficients mod `p` (`ev_addL`, `ev_mulL`, `ev_modL`).
* `red p t n a`: reduction modulo a monic `f = X^d − (t₀ + t₁X + ⋯ + t_{d−1}X^{d−1})` (`t` has length `d`), correct at
  every `y` with `y^d = ev t y` (`ev_red`). `mulRed`, `powR` (square and multiply), `ev_powR`.
* `eqz`: equality up to trailing zeros (`ev_eq_of_eqz`).
* `root_red`: a root `y` of the monic list `lower ++ [1]` satisfies `y^d = ev t y` when `lower + t ≡ 0 (mod p)`.
* `toPolyZ`: the list as a polynomial over `ℤ`, with `eval_map_toPolyZ` (evaluation is `ev`) and `natDegree_toPolyZ_le`.
* `frob_step`, `frob_ne`: the two facts Dedekind's theorem uses, `y^{p^n}` from a chain of kernel-checked powers, and
  `y^{p^m} ≠ y` from an inverse of `X^{p^m} − X` modulo `f`.
-/

set_option autoImplicit false

namespace RH.DedekindGalois

open Polynomial

/-- Evaluation of a coefficient list (lowest degree first) at `y`. -/
def ev {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | c :: a, y => (c : R) + y * ev a y

/-- Sum of coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | c :: a, [] => c :: a
  | c :: a, d :: b => (c + d) :: addL a b

/-- Product of coefficient lists. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: a, b => addL (b.map (c * ·)) (0 :: mulL a b)

/-- Coefficients reduced mod `p`. -/
def modL (p : ℕ) (a : List ℤ) : List ℤ := a.map (· % (p : ℤ))

/-- Reduction modulo `f = X^d − ev t`, `d = t.length`, with `n` steps of fuel, coefficients mod `p`. -/
def red (p : ℕ) (t : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, a => a
  | n + 1, a => if a.length ≤ t.length then a else
      red p t n (modL p (addL (a.take t.length) (mulL t (a.drop t.length))))

/-- Product modulo `f` and `p`. -/
def mulRed (p : ℕ) (t a b : List ℤ) : List ℤ := red p t (a.length + b.length) (modL p (mulL a b))

/-- `a^n` modulo `f` and `p`, by squaring, with `k` bits of fuel (`n < 2^k`). -/
def powR (p : ℕ) (t a : List ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => [1]
  | k + 1, n => if n = 0 then [1] else
      if n % 2 = 1 then mulRed p t (mulRed p t (powR p t a k (n / 2)) (powR p t a k (n / 2))) a
      else mulRed p t (powR p t a k (n / 2)) (powR p t a k (n / 2))

/-- Equality of coefficient lists up to trailing zeros. -/
def eqz : List ℤ → List ℤ → Bool
  | [], b => b.all (· == 0)
  | c :: a, [] => (c :: a).all (· == 0)
  | c :: a, d :: b => c == d && eqz a b

/-- The list as a polynomial over `ℤ`. -/
noncomputable def toPolyZ : List ℤ → ℤ[X]
  | [] => 0
  | c :: a => C c + X * toPolyZ a

section Ring

variable {R : Type*} [CommRing R]

@[simp] theorem ev_nil (y : R) : ev [] y = 0 := rfl

@[simp] theorem ev_cons (c : ℤ) (a : List ℤ) (y : R) : ev (c :: a) y = (c : R) + y * ev a y := rfl

theorem ev_addL (a b : List ℤ) (y : R) : ev (addL a b) y = ev a y + ev b y := by
  induction a generalizing b with
  | nil => simp [addL]
  | cons c a ih =>
    cases b with
    | nil => simp [addL]
    | cons d b => simp only [addL, ev_cons, ih]; push_cast; ring

theorem ev_map_mul (c : ℤ) (b : List ℤ) (y : R) : ev (b.map (c * ·)) y = c * ev b y := by
  induction b with
  | nil => simp
  | cons d b ih => simp only [List.map_cons, ev_cons, ih]; push_cast; ring

theorem ev_mulL (a b : List ℤ) (y : R) : ev (mulL a b) y = ev a y * ev b y := by
  induction a with
  | nil => simp [mulL]
  | cons c a ih => simp only [mulL, ev_addL, ev_map_mul, ev_cons, ih]; push_cast; ring

theorem ev_modL (p : ℕ) [CharP R p] (a : List ℤ) (y : R) : ev (modL p a) y = ev a y := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    simp only [modL, List.map_cons, ev_cons] at ih ⊢
    rw [ih, (CharP.intCast_eq_intCast R p).2 (Int.mod_modEq c p)]

theorem ev_append (a b : List ℤ) (y : R) : ev (a ++ b) y = ev a y + y ^ a.length * ev b y := by
  induction a with
  | nil => simp
  | cons c a ih => simp only [List.cons_append, ev_cons, ih, List.length_cons, pow_succ]; ring

theorem ev_take_drop (d : ℕ) (a : List ℤ) (y : R) :
    ev a y = ev (a.take d) y + y ^ d * ev (a.drop d) y := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    cases a with
    | nil => simp
    | cons c a => simp only [List.take_succ_cons, List.drop_succ_cons, ev_cons, ih a, pow_succ]; ring

theorem ev_red (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y) (n : ℕ) (a : List ℤ) :
    ev (red p t n a) y = ev a y := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [red]
    split_ifs
    · rfl
    · rw [ih, ev_modL, ev_addL, ev_mulL, ← hy, ← ev_take_drop]

theorem ev_mulRed (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y) (a b : List ℤ) :
    ev (mulRed p t a b) y = ev a y * ev b y := by
  rw [mulRed, ev_red p t y hy, ev_modL, ev_mulL]

theorem ev_powR (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y) (a : List ℤ) (k : ℕ) :
    ∀ n, n < 2 ^ k → ev (powR p t a k n) y = ev a y ^ n := by
  induction k with
  | zero => intro n hn; simp at hn; subst hn; simp [powR]
  | succ k ih =>
    intro n hn
    have h2 : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    simp only [powR]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ev_mulRed p t y hy, ev_mulRed p t y hy, ih _ h2, ← pow_add, ← pow_succ]
      congr 1; omega
    · rw [ev_mulRed p t y hy, ih _ h2, ← pow_add]
      congr 1; omega

theorem ev_all_zero (a : List ℤ) (h : a.all (· == 0) = true) (y : R) : ev a y = 0 := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih (by simpa using h.2)]

theorem ev_eq_of_eqz (a b : List ℤ) (h : eqz a b = true) (y : R) : ev a y = ev b y := by
  induction a generalizing b with
  | nil => simp only [eqz] at h; rw [ev_nil, ev_all_zero b h]
  | cons c a ih =>
    cases b with
    | nil => simp only [eqz] at h; rw [ev_all_zero _ h, ev_nil]
    | cons d b =>
      simp only [eqz, Bool.and_eq_true, beq_iff_eq] at h
      rw [ev_cons, ev_cons, h.1, ih b h.2]

/-- A root of the monic list `lower ++ [1]` (degree `d = lower.length`) satisfies `y^d = ev t y` when
`lower + t ≡ 0 (mod p)`. -/
theorem root_red (p : ℕ) [CharP R p] (lower t : List ℤ) (ht : eqz (modL p (addL lower t)) [] = true)
    (y : R) (hy : ev (lower ++ [1]) y = 0) : y ^ lower.length = ev t y := by
  have h0 := ev_eq_of_eqz _ _ ht y
  rw [ev_modL, ev_addL, ev_nil] at h0
  rw [ev_append] at hy
  simp only [ev_cons, Int.cast_one, ev_nil, mul_zero, add_zero, mul_one] at hy
  linear_combination hy - h0

theorem eval_map_toPolyZ (a : List ℤ) (y : R) : ((toPolyZ a).map (Int.castRingHom R)).eval y = ev a y := by
  induction a with
  | nil => simp [toPolyZ]
  | cons c a ih => simp [toPolyZ, ih]

theorem aeval_toPolyZ (a : List ℤ) (y : R) : aeval y (toPolyZ a) = ev a y := by
  rw [aeval_def, eval₂_eq_eval_map, ← eval_map_toPolyZ]; rfl

end Ring

theorem natDegree_toPolyZ_le (a : List ℤ) : (toPolyZ a).natDegree ≤ a.length - 1 := by
  induction a with
  | nil => simp [toPolyZ]
  | cons c a ih =>
    simp only [toPolyZ, List.length_cons, Nat.add_sub_cancel]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    rcases a with _ | ⟨d, a⟩
    · simp [toPolyZ]
    · refine (natDegree_mul_le).trans ?_
      simp only [natDegree_X, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      omega

theorem natDegree_map_toPolyZ_le {R : Type*} [CommRing R] (a : List ℤ) :
    ((toPolyZ a).map (Int.castRingHom R)).natDegree ≤ a.length - 1 :=
  (natDegree_map_le).trans (natDegree_toPolyZ_le a)

/-- The last coefficient of a list ending in `1` is `1`, so its polynomial over a nontrivial ring is nonzero. -/
theorem map_toPolyZ_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (lower : List ℤ) :
    (toPolyZ (lower ++ [1])).map (Int.castRingHom R) ≠ 0 := by
  have key : ∀ l : List ℤ, ((toPolyZ (l ++ [1])).map (Int.castRingHom R)).coeff l.length = 1 := by
    intro l
    induction l with
    | nil => simp [toPolyZ]
    | cons c l ih =>
      simp only [List.cons_append, toPolyZ, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
        List.length_cons, coeff_add, coeff_C, coeff_X_mul, ih]
      simp
  intro h
  have := key lower
  rw [h, coeff_zero] at this
  exact zero_ne_one this

section Frob

variable {R : Type*} [CommRing R]

/-- One link of a Frobenius chain: if `h` represents `y^{p^n}` then `powR … h … p` represents `y^{p^{n+1}}`. -/
theorem frob_step (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y) (h h' : List ℤ) (n : ℕ)
    (hp : p < 2 ^ 64) (hh : ev h y = y ^ p ^ n) (hstep : eqz (powR p t h 64 p) h' = true) :
    ev h' y = y ^ p ^ (n + 1) := by
  rw [← ev_eq_of_eqz _ _ hstep, ev_powR p t y hy h 64 p hp, hh, ← pow_mul, pow_succ]

/-- `y^{p^m} ≠ y` when `v · (h − X) ≡ 1 (mod f, p)` and `h` represents `y^{p^m}`. -/
theorem frob_ne [Nontrivial R] (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y)
    (h v : List ℤ) (m : ℕ) (hh : ev h y = y ^ p ^ m) (hinv : eqz (mulRed p t v (addL h [0, -1])) [1] = true) :
    y ^ p ^ m ≠ y := by
  intro heq
  have h1 := ev_eq_of_eqz _ _ hinv y
  rw [ev_mulRed p t y hy, ev_addL, hh, heq] at h1
  simp at h1

/-- The start of a chain: `X` reduced modulo `f` represents `y = y^{p^0}`. -/
theorem frob_zero (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y) (h : List ℤ)
    (h0 : eqz (red p t 2 [0, 1]) h = true) : ev h y = y ^ p ^ 0 := by
  rw [← ev_eq_of_eqz _ _ h0, ev_red p t y hy]
  simp

end Frob

end RH.DedekindGalois
