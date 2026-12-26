import Mathlib.LinearAlgebra.Matrix.CharP
import Vendor.Dec12.Chirality
import Vendor.Nov02.Hum167
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Vendor.Whole.Dec25.PositiveGeometry.PenroseLenses

/-!
# Frobenius turns or scales every lens of the amplituhedron's benches

Tom, 2026-12-25: "The tree already has the φ case (frob_golden). I prove the rule for every lens corner at every prime
in Lean?", and "we were tying the amplutiude hedron to the work".

A triangulation of an `n`-gon is a whole point of the positive Grassmannian `Gr(2, n)` with unit boundary minors
(`RH.PositiveGeometry.exists_unique_tri`, `tri_mem_amplituhedron`), and the same triangulation is a bench of Penrose's
lenses: at the vertex `j` a lens of power `2 − (triangles at j)` and a unit gap (`Tri.bench`, `tri_bench`). Over the reals
a step of trace `τ` turns the light when `τ² < 4` and scales it when `τ² > 4`. This file proves the same choice at every
prime, with the Legendre symbol of `τ² − 4` in place of its sign, and reads `τ` off the amplituhedron point.

* **`frob_root`, the rule.** In any ring of characteristic `p ≠ 2` (not necessarily commutative), an `x` with
  `x² = Px − Q` (`P, Q ∈ ℤ`, `p ∤ P² − 4Q`) has `xᵖ = x` when `P² − 4Q` is a square mod `p` and `xᵖ = P − x`, the other
  root, when it is not. `frob_order`: at `Q = 1`, `x^(p−1) = 1` or `x^(p+1) = 1`.
* **`frob_golden_of_rule`**: Chirality's `RH.GluedGenus.frob_golden` is the case `P = 1`, `Q = −1`, `P² − 4Q = 5`, with
  `five_isSquare_iff_vendored`. The tree's φ case is one instance of the rule.
* **`matrix_frob`, `sl2_frob`**: the rule applies to the matrix itself. Every whole `2 × 2` matrix read mod `p` satisfies
  `Aᵖ = A` or `Aᵖ = tr A − A`; on `SL(2, ℤ)`, `A^(p−1) = 1` or `A^(p+1) = 1`.
* **`corner`, `corner_real`, `corner_frob`**: the step of a bench at a vertex with `t` triangles, `flight 1 · lens (2 − t)`,
  is the whole matrix `!![t − 1, 1; t − 2, 1]` of trace `t` and determinant `1`. So the corner with `t` triangles turns at
  `p` when `t² − 4` is not a square mod `p` and scales when it is: `t = 1` decides by `ℚ(√−3)`, `t = 0` by `ℚ(i)`,
  `t = 3` (Penrose's inflation, `φ²`) by `ℚ(√5)`.
* **`tri_bench_trace`, the amplituhedron.** The bench of a triangulation after `k` vertices has trace
  `Δ(k, n) − Δ(0, k − 1)`, a difference of two Plücker coordinates of its point of `Gr(2, n)`. **`tri_frob`**: for every
  triangulation, every `k` and every odd prime `p` not dividing `τ² − 4`, the partial bench mod `p` has order dividing
  `p − 1` or `p + 1` by the Legendre symbol of `τ² − 4`; **`amplituhedron_frob`** states it with
  `τ = Δ(k, n) − Δ(0, k − 1)` written out. `tri_bench_int`: the whole bench is `−1` over `ℤ`, so at every prime.
* **`lucas_frob`, `fib_frob`**: read through the companion matrix the rule is Lucas's congruences (1878):
  `U_p(P, Q) ≡ (D/p)`, `p ∣ U_{p+1}` at inert `p`, `p ∣ Q U_{p−1}` at split `p`, for `RH.LucasDiophantine.lucasU`. At
  `(1, −1)`: `p ∣ F(p − 1)` when `p ≡ ±1 (mod 5)` and `p ∣ F(p + 1)` when `p ≡ ±2`, the general form of
  E8Arithmetic's `fib_ranks_chain` (`41 ∣ F(40)`, `83 ∣ F(84)`, `167 ∣ F(168)`).
* **`conj_root`, the real place.** Complex conjugation does the same at `∞`: a root of `z² = Pz − Q` with `P, Q` real is
  fixed by conjugation when `P² − 4Q > 0` and sent to `P − z` when `P² − 4Q < 0`. Frobenius at `p` is conjugation with
  the sign of `D` replaced by its Legendre symbol.
* **At 167** (`corners_turn_167`, `corners_scale_167`): by Hum167's three inert fields the corners with `0`, `1` and `3`
  triangles all turn (`M¹⁶⁸ = 1`); the corners with `4`, `5`, `6` triangles scale (`M¹⁶⁶ = 1`).
* **Which primes turn the three basic corners** (`three_inert_iff`, `three_corners_turn`): the corners with `0`, `1` and `3`
  triangles all turn at `p` exactly when `p ≡ 23` or `47 (mod 60)`; `167 ≡ 47`. From Mathlib's quadratic reciprocity
  (`ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`, `_three`, `legendreSym.mul`, `ZMod.exists_sq_eq_neg_one_iff`):
  `isSquare_neg_three_iff`, `−3` is a square mod `p ∉ {2, 3}` iff `p ≡ 1 (mod 3)`, whose one direction is the tree's
  `RH.CdData.sq_add_three_sq_eq_zero_of_mod_three`; `isSquare_neg_four_iff`; Chirality's `five_isSquare_iff_vendored`.

**Triviality check.** `frob_root` is Euler's criterion carried through `(2x − P)ᵖ = 2xᵖ − P`; `lucas_frob` is Lucas's
classical theorem. What is new here is where they are put: on the lens itself (any ring, so the matrix of a bench, not only
its eigenvalue) and on the amplituhedron point, whose minors decide the prime-by-prime choice (`tri_bench_trace`). The
167 statements are instances, and `three_inert_iff` is quadratic reciprocity three times. Not here: the order of a corner
exactly.
-/

set_option autoImplicit false

namespace RH.LensFrobenius

open Matrix RH.PenroseFocusing RH.PositiveGeometry
open scoped MatrixGroups

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## 1. The rule on one root, in any ring of characteristic `p` -/

section Rule

variable {R : Type*} [Ring R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

/-- Frobenius fixes every whole number. -/
theorem intCast_pow_char (a : ℤ) : (a : R) ^ p = a := by
  have h := congrArg (ZMod.castHom (dvd_refl p) R) (ZMod.pow_card (a : ZMod p))
  rwa [map_pow, map_intCast] at h

/-- In odd characteristic `2` is a unit. -/
theorem isUnit_two_of_char (hp2 : p ≠ 2) : IsUnit (2 : R) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h'))
  have h := (Ne.isUnit h2).map (ZMod.castHom (dvd_refl p) R)
  rwa [map_ofNat] at h

/-- **Frobenius at `p` on a root of `X² − PX + Q`.** It fixes the root when `P² − 4Q` is a square mod `p` and sends it to
the other root `P − x` when it is not. `x` need not commute with anything but the whole numbers, so `x` can be a matrix. -/
theorem frob_root (hp2 : p ≠ 2) (P Q : ℤ) {x : R} (hx : x ^ 2 = (P : R) * x - (Q : R))
    (hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0) :
    (IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p) → x ^ p = x) ∧
      (¬ IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p) → x ^ p = (P : R) - x) := by
  have hPx : (P : R) * x = x * (P : R) := (Int.cast_commute P x).eq
  have hr2 : (2 * x - (P : R)) ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : R) := by
    have e : (2 * x - (P : R)) ^ 2 =
        4 * (x * x) - 2 * (x * (P : R)) - 2 * ((P : R) * x) + (P : R) * (P : R) := by
      noncomm_ring
    rw [e, ← hPx, ← sq, hx]
    push_cast
    noncomm_ring
  have hc : Commute (2 * x) (P : R) := (Commute.ofNat_left 2 (P : R)).mul_left (Int.cast_commute P x).symm
  have h2p : (2 : R) ^ p = 2 := by
    have := intCast_pow_char (R := R) (p := p) 2
    exact_mod_cast this
  have hfrob : (2 * x - (P : R)) ^ p = 2 * x ^ p - (P : R) := by
    rw [sub_pow_char_of_commute (p := p) hc, (Commute.ofNat_left 2 x).mul_pow, h2p, intCast_pow_char]
  generalize hDdef : P ^ 2 - 4 * Q = D at hD hr2 ⊢
  have hodd : 2 * (p / 2) + 1 = p := Nat.two_mul_div_two_add_one_of_odd (hp.out.odd_of_ne_two hp2)
  have hrp : (2 * x - (P : R)) ^ p = (D : R) ^ (p / 2) * (2 * x - (P : R)) := by
    conv_lhs => rw [← hodd]
    rw [pow_succ, pow_mul, hr2]
  have hcast : (D : R) ^ (p / 2) = ZMod.castHom (dvd_refl p) R ((D : ZMod p) ^ (p / 2)) := by
    rw [map_pow, map_intCast]
  have h2u : IsUnit (2 : R) := isUnit_two_of_char hp2
  constructor
  · intro hsq
    have h1 : (D : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p hD).1 hsq
    have e : 2 * x ^ p - (P : R) = 2 * x - (P : R) := by
      rw [← hfrob, hrp, hcast, h1, map_one, one_mul]
    exact h2u.mul_left_cancel (sub_left_injective e)
  · intro hsq
    have h1 : (D : ZMod p) ^ (p / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one p hD).resolve_left fun h => hsq ((ZMod.euler_criterion p hD).2 h)
    have e : 2 * x ^ p - (P : R) = -(2 * x - (P : R)) := by
      rw [← hfrob, hrp, hcast, h1, map_neg, map_one, neg_one_mul]
    refine h2u.mul_left_cancel ?_
    rw [mul_sub, two_mul (P : R)]
    calc 2 * x ^ p = (2 * x ^ p - (P : R)) + (P : R) := by abel
      _ = -(2 * x - (P : R)) + (P : R) := by rw [e]
      _ = (P : R) + (P : R) - 2 * x := by abel

/-- The other root: `x (P − x) = Q = (P − x) x`. -/
theorem other_root (P Q : ℤ) {x : R} (hx : x ^ 2 = (P : R) * x - (Q : R)) :
    x * ((P : R) - x) = (Q : R) ∧ ((P : R) - x) * x = (Q : R) := by
  have hPx : (P : R) * x = x * (P : R) := (Int.cast_commute P x).eq
  constructor
  · rw [mul_sub, ← hPx, ← sq, hx]; abel
  · rw [sub_mul, ← sq, hx]; abel

/-- **At determinant `1`: the order divides `p − 1` (split) or `p + 1` (inert).** -/
theorem frob_order (hp2 : p ≠ 2) (P : ℤ) {x : R} (hx : x ^ 2 = (P : R) * x - 1)
    (hD : ((P ^ 2 - 4 : ℤ) : ZMod p) ≠ 0) :
    (IsSquare ((P ^ 2 - 4 : ℤ) : ZMod p) → x ^ (p - 1) = 1) ∧
      (¬ IsSquare ((P ^ 2 - 4 : ℤ) : ZMod p) → x ^ (p + 1) = 1) := by
  have hx' : x ^ 2 = (P : R) * x - ((1 : ℤ) : R) := by rw [Int.cast_one]; exact hx
  have hD' : ((P ^ 2 - 4 * 1 : ℤ) : ZMod p) ≠ 0 := by rwa [mul_one]
  obtain ⟨h1, h2⟩ := frob_root hp2 P 1 hx' hD'
  obtain ⟨o1, o2⟩ := other_root P 1 hx'
  rw [Int.cast_one] at o1 o2
  rw [mul_one] at h1 h2
  constructor
  · intro hs
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
    calc x ^ (p - 1) = x ^ (p - 1) * (x * ((P : R) - x)) := by rw [o1, mul_one]
      _ = x ^ p * ((P : R) - x) := by rw [← mul_assoc, ← pow_succ, hp1]
      _ = 1 := by rw [h1 hs, o1]
  · intro hs
    rw [pow_succ, h2 hs, o2]

end Rule

/-! ## 2. The tree's φ case is one instance -/

/-- **Chirality's `frob_golden` from the rule**: `P = 1`, `Q = −1`, `P² − 4Q = 5`. -/
theorem frob_golden_of_rule {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {x : K} (hx : x ^ 2 = x + 1) :
    ((p % 5 = 1 ∨ p % 5 = 4) → x ^ p = x) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → x ^ p = 1 - x) := by
  have hx' : x ^ 2 = ((1 : ℤ) : K) * x - ((-1 : ℤ) : K) := by push_cast; rw [hx]; ring
  have h5 : ((1 ^ 2 - 4 * (-1) : ℤ) : ZMod p) = 5 := by norm_num
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1 ((CharP.cast_eq_zero_iff (ZMod p) p 5).1 h'))
  obtain ⟨h1, h2⟩ := frob_root hp2 1 (-1) hx' (by rw [h5]; exact h5ne)
  rw [h5, RH.GluedGenus.five_isSquare_iff_vendored p hp2 hp5] at h1 h2
  refine ⟨h1, fun h => ?_⟩
  rw [h2 (by omega), Int.cast_one]

/-! ## 3. The rule on whole matrices -/

/-- A whole matrix read in `S`. -/
abbrev red (S : Type*) [CommRing S] (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) S :=
  (Int.castRingHom S).mapMatrix A

theorem red_apply (S : Type*) [CommRing S] (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) : red S A i j = (A i j : S) := by
  simp [red]

/-- Cayley–Hamilton for a whole `2 × 2` matrix read in any commutative ring. -/
theorem red_sq (S : Type*) [CommRing S] (A : Matrix (Fin 2) (Fin 2) ℤ) :
    red S A ^ 2 = ((A.trace : ℤ) : Matrix (Fin 2) (Fin 2) S) * red S A - ((A.det : ℤ) : Matrix (Fin 2) (Fin 2) S) := by
  rw [Matrix.det_fin_two A, Matrix.trace_fin_two A]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.intCast_apply, red_apply] <;>
    ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Every whole `2 × 2` matrix mod `p`**: `Aᵖ = A` when `tr² − 4 det` is a square mod `p`, `Aᵖ = tr A − A` when not. -/
theorem matrix_frob (hp2 : p ≠ 2) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hD : ((A.trace ^ 2 - 4 * A.det : ℤ) : ZMod p) ≠ 0) :
    (IsSquare ((A.trace ^ 2 - 4 * A.det : ℤ) : ZMod p) → red (ZMod p) A ^ p = red (ZMod p) A) ∧
      (¬ IsSquare ((A.trace ^ 2 - 4 * A.det : ℤ) : ZMod p) →
        red (ZMod p) A ^ p = ((A.trace : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p)) - red (ZMod p) A) :=
  frob_root hp2 A.trace A.det (red_sq (ZMod p) A) hD

/-- **Every element of `SL(2, ℤ)` mod `p`** has order dividing `p − 1` or `p + 1` by the Legendre symbol of `tr² − 4`. -/
theorem sl2_frob (hp2 : p ≠ 2) (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1)
    (hD : ((A.trace ^ 2 - 4 : ℤ) : ZMod p) ≠ 0) :
    (IsSquare ((A.trace ^ 2 - 4 : ℤ) : ZMod p) → red (ZMod p) A ^ (p - 1) = 1) ∧
      (¬ IsSquare ((A.trace ^ 2 - 4 : ℤ) : ZMod p) → red (ZMod p) A ^ (p + 1) = 1) := by
  have h := red_sq (ZMod p) A
  rw [hdet, Int.cast_one] at h
  exact frob_order hp2 A.trace h hD

/-! ## 4. The corners of a bench -/

/-- **The corner with `t` triangles**: a lens of power `2 − t` and a unit gap, as a whole matrix. -/
def corner (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![t - 1, 1; t - 2, 1]

theorem corner_trace (t : ℤ) : (corner t).trace = t := by
  simp [corner, Matrix.trace_fin_two]

theorem corner_det (t : ℤ) : (corner t).det = 1 := by
  rw [corner, Matrix.det_fin_two_of]; ring

/-- The corner is the bench's step `flight 1 · lens (2 − t)`. -/
theorem corner_real (t : ℤ) : (flight 1 * lens (2 - (t : ℝ))).1 = red ℝ (corner t) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flight, lens, corner, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The rule at every corner and every prime**: the corner with `t` triangles scales at `p` (`M^(p−1) = 1`) when `t² − 4`
is a square mod `p` and turns (`M^(p+1) = 1`) when it is not. -/
theorem corner_frob (hp2 : p ≠ 2) (t : ℤ) (hD : ((t ^ 2 - 4 : ℤ) : ZMod p) ≠ 0) :
    (IsSquare ((t ^ 2 - 4 : ℤ) : ZMod p) → red (ZMod p) (corner t) ^ (p - 1) = 1) ∧
      (¬ IsSquare ((t ^ 2 - 4 : ℤ) : ZMod p) → red (ZMod p) (corner t) ^ (p + 1) = 1) := by
  have h := sl2_frob hp2 (corner t) (corner_det t)
  rw [corner_trace] at h
  exact h hD

/-! ## 5. The bench of a triangulation, and its point of the amplituhedron -/

/-- The bench with whole powers, as a product of corners. -/
def intBench (a : ℕ → ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => corner (a k) * intBench a k

theorem intBench_det (a : ℕ → ℤ) (k : ℕ) : (intBench a k).det = 1 := by
  induction k with
  | zero => simp [intBench]
  | succ k ih => rw [intBench, Matrix.det_mul, corner_det, ih, one_mul]

theorem bench_eq_intBench (a : ℕ → ℤ) (k : ℕ) : (bench (fun j => (a j : ℝ)) k).1 = red ℝ (intBench a k) := by
  induction k with
  | zero => simp [bench, intBench]
  | succ k ih =>
    rw [bench, Matrix.SpecialLinearGroup.coe_mul, corner_real, ih, intBench]
    exact (map_mul _ _ _).symm

/-- A triangulation's bench is the product of its corners. -/
theorem tri_bench_eq (T : Tri) (k : ℕ) : (T.bench k).1 = red ℝ (intBench (fun j => (T.count j : ℤ)) k) := by
  rw [← bench_eq_intBench]
  simp only [Int.cast_natCast]
  rfl

/-- **The whole bench is `−1` over `ℤ`**, hence at every prime. -/
theorem tri_bench_int (T : Tri) : intBench (fun j => (T.count j : ℤ)) (T.sides + 1) = -1 := by
  have h := congrArg Subtype.val (tri_bench T)
  rw [tri_bench_eq, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, ← map_one (Int.castRingHom ℝ).mapMatrix,
    ← map_neg] at h
  simp only [red, RingHom.mapMatrix_apply] at h
  exact Matrix.map_injective (f := Int.castRingHom ℝ) (fun a b hab => by simpa using hab) h

/-- **The trace of a partial bench is a difference of two Plücker coordinates** of the triangulation's point of
`Gr(2, n)`: after the vertices `0, …, k − 1` it is `Δ(k, n) − Δ(0, k − 1)`, with `Δ(i, j) = dt (vec i) (vec j)`,
`vec 0 = (1, 0)` and `vec n = (0, 1)`. -/
theorem tri_bench_trace (T : Tri) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ T.sides) :
    Matrix.trace (T.bench k).1 = (dt (T.vec (1, 0) (0, 1) k) (0, 1) - dt (1, 0) (T.vec (1, 0) (0, 1) (k - 1)) : ℤ) := by
  rw [show T.bench k = bench (fun j => (T.count j : ℝ)) k from rfl]
  obtain ⟨H, h0, h1, _, h3⟩ := tri_carries T (1, 0) (0, 1) (LinearMap.fst ℤ ℤ ℤ)
  obtain ⟨G, g0, g1, _, g3⟩ := tri_carries T (1, 0) (0, 1) (LinearMap.snd ℤ ℤ ℤ)
  have bH := bench_carries h3 k (by omega)
  have bG := bench_carries g3 k (by omega)
  have eH1 : H 1 = 1 := by rw [h1 0 (Nat.zero_le _), T.vec_zero]; simp
  have eG1 : G 1 = 0 := by rw [g1 0 (Nat.zero_le _), T.vec_zero]; simp
  have eH0 : H 0 = 0 := by rw [h0]; simp
  have eG0 : G 0 = -1 := by rw [g0]; simp
  have eHk : H (k + 1) = ((T.vec (1, 0) (0, 1) k).1 : ℝ) := by rw [h1 k hk]; simp
  have eGk : G (k + 1) = ((T.vec (1, 0) (0, 1) k).2 : ℝ) := by rw [g1 k hk]; simp
  have eHk' : H k = ((T.vec (1, 0) (0, 1) (k - 1)).1 : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [h1 m (by omega)]; simp
  have eGk' : G k = ((T.vec (1, 0) (0, 1) (k - 1)).2 : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [g1 m (by omega)]; simp
  rw [eH1, eH0, eHk, eHk'] at bH
  rw [eG1, eG0, eGk, eGk'] at bG
  have a0 := congrFun bH 0
  have a1 := congrFun bH 1
  have c0 := congrFun bG 0
  have c1 := congrFun bG 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1 c0 c1
  rw [Matrix.trace_fin_two]
  simp only [dt]
  push_cast
  linear_combination a0 - c0 + c1

/-- **Frobenius on the amplituhedron's benches.** For every triangulation, every partial bench of trace `τ` (a difference
of two Plücker coordinates, `tri_bench_trace`) and every odd prime `p ∤ τ² − 4`, the bench mod `p` has order dividing
`p − 1` (it scales) when `τ² − 4` is a square mod `p` and `p + 1` (it turns) when it is not. -/
theorem tri_frob (hp2 : p ≠ 2) (T : Tri) (k : ℕ)
    (hD : (((intBench (fun j => (T.count j : ℤ)) k).trace ^ 2 - 4 : ℤ) : ZMod p) ≠ 0) :
    (IsSquare (((intBench (fun j => (T.count j : ℤ)) k).trace ^ 2 - 4 : ℤ) : ZMod p) →
        red (ZMod p) (intBench (fun j => (T.count j : ℤ)) k) ^ (p - 1) = 1) ∧
      (¬ IsSquare (((intBench (fun j => (T.count j : ℤ)) k).trace ^ 2 - 4 : ℤ) : ZMod p) →
        red (ZMod p) (intBench (fun j => (T.count j : ℤ)) k) ^ (p + 1) = 1) :=
  sl2_frob hp2 _ (intBench_det _ k) hD

/-- The whole trace of the partial bench is the Plücker difference. -/
theorem intBench_trace (T : Tri) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ T.sides) :
    (intBench (fun j => (T.count j : ℤ)) k).trace =
      dt (T.vec (1, 0) (0, 1) k) (0, 1) - dt (1, 0) (T.vec (1, 0) (0, 1) (k - 1)) := by
  have h := tri_bench_trace T hk1 hk
  rw [tri_bench_eq, Matrix.trace_fin_two, red_apply, red_apply] at h
  rw [Matrix.trace_fin_two]
  exact_mod_cast h

/-- **The amplituhedron decides the prime.** For every triangulation and every `1 ≤ k ≤ n − 1`, put
`τ = Δ(k, n) − Δ(0, k − 1)`, two Plücker coordinates of its point of `Gr(2, n)`. At every odd prime `p ∤ τ² − 4` the bench
after `k` vertices, read mod `p`, scales (`B^(p−1) = 1`) when `τ² − 4` is a square mod `p` and turns (`B^(p+1) = 1`)
when it is not. -/
theorem amplituhedron_frob (hp2 : p ≠ 2) (T : Tri) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ T.sides)
    (hD : (((dt (T.vec (1, 0) (0, 1) k) (0, 1) - dt (1, 0) (T.vec (1, 0) (0, 1) (k - 1))) ^ 2 - 4 : ℤ) : ZMod p) ≠ 0) :
    (IsSquare (((dt (T.vec (1, 0) (0, 1) k) (0, 1) - dt (1, 0) (T.vec (1, 0) (0, 1) (k - 1))) ^ 2 - 4 : ℤ) : ZMod p) →
        red (ZMod p) (intBench (fun j => (T.count j : ℤ)) k) ^ (p - 1) = 1) ∧
      (¬ IsSquare (((dt (T.vec (1, 0) (0, 1) k) (0, 1) - dt (1, 0) (T.vec (1, 0) (0, 1) (k - 1))) ^ 2 - 4 : ℤ) :
          ZMod p) →
        red (ZMod p) (intBench (fun j => (T.count j : ℤ)) k) ^ (p + 1) = 1) := by
  have h := tri_frob hp2 T k
  rw [intBench_trace T hk1 hk] at h
  exact h hD

/-! ## 6. Lucas's congruences -/

/-- The companion matrix of `X² − PX + Q`. -/
def companion (P Q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![P, -Q; 1, 0]

open RH.LucasDiophantine in
theorem companion_pow (P Q : ℤ) (n : ℕ) :
    companion P Q ^ (n + 1) =
      !![lucasU P Q (n + 2), -Q * lucasU P Q (n + 1); lucasU P Q (n + 1), -Q * lucasU P Q n] := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, lucasU_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [companion]
  | succ n ih =>
    rw [pow_succ, ih, show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl, lucasU_add_two P Q (n + 1)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [companion, Matrix.mul_apply, Fin.sum_univ_two, lucasU_add_two] <;> ring

open RH.LucasDiophantine in
/-- **Lucas's congruences (1878) from the rule.** `U_p ≡ (D/p)`; `p ∣ Q U_{p−1}` at split `p`, `p ∣ U_{p+1}` at inert `p`. -/
theorem lucas_frob (hp2 : p ≠ 2) (P Q : ℤ) (hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0) :
    (IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p) →
        ((lucasU P Q p : ℤ) : ZMod p) = 1 ∧ ((Q * lucasU P Q (p - 1) : ℤ) : ZMod p) = 0) ∧
      (¬ IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p) →
        ((lucasU P Q p : ℤ) : ZMod p) = -1 ∧ ((lucasU P Q (p + 1) : ℤ) : ZMod p) = 0) := by
  have htr : (companion P Q).trace = P := by simp [companion, Matrix.trace_fin_two]
  have hdet : (companion P Q).det = Q := by rw [companion, Matrix.det_fin_two_of]; ring
  have h := matrix_frob hp2 (companion P Q)
  rw [htr, hdet] at h
  obtain ⟨h1, h2⟩ := h hD
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
  have hpow : red (ZMod (m + 1)) (companion P Q) ^ (m + 1) = red (ZMod (m + 1)) (companion P Q ^ (m + 1)) :=
    (map_pow _ _ _).symm
  constructor
  · intro hs
    have e := h1 hs
    rw [hpow, companion_pow] at e
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp [red_apply, companion] at e10 e11
    refine ⟨by simpa using e10, ?_⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rcases e11 with h | h <;> simp [h]
  · intro hs
    have e := h2 hs
    have hsq := red_sq (ZMod (m + 1)) (companion P Q)
    rw [htr, hdet] at hsq
    have e2 : red (ZMod (m + 1)) (companion P Q) ^ (m + 1 + 1) = ((Q : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod (m + 1))) := by
      rw [pow_succ, e]
      exact (other_root P Q hsq).2
    rw [hpow, companion_pow] at e
    rw [← map_pow, companion_pow] at e2
    have e10 := congrFun (congrFun e 1) 0
    have f10 := congrFun (congrFun e2 1) 0
    simp [red_apply, companion, Matrix.intCast_apply] at e10 f10
    exact ⟨by simpa using e10, by simpa using f10⟩

/-- **The golden step**: `p ∣ F(p − 1)` when `p ≡ ±1 (mod 5)` and `p ∣ F(p + 1)` when `p ≡ ±2 (mod 5)`. -/
theorem fib_frob (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ((p % 5 = 1 ∨ p % 5 = 4) → p ∣ Nat.fib (p - 1)) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → p ∣ Nat.fib (p + 1)) := by
  have h5 : ((1 ^ 2 - 4 * (-1) : ℤ) : ZMod p) = 5 := by norm_num
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1 ((CharP.cast_eq_zero_iff (ZMod p) p 5).1 h'))
  obtain ⟨h1, h2⟩ := lucas_frob hp2 1 (-1) (by rw [h5]; exact h5ne)
  rw [h5, RH.GluedGenus.five_isSquare_iff_vendored p hp2 hp5] at h1 h2
  simp only [RH.LucasDiophantine.lucasU_fib, Int.cast_natCast, Int.cast_mul, Int.cast_neg, Int.cast_one,
    neg_one_mul, neg_eq_zero] at h1 h2
  refine ⟨fun h => (CharP.cast_eq_zero_iff (ZMod p) p _).1 (h1 h).2, fun h => ?_⟩
  exact (CharP.cast_eq_zero_iff (ZMod p) p _).1 (h2 (by omega)).2

/-! ## 7. The real place -/

/-- **Complex conjugation is the Frobenius at `∞`.** A root of `z² = Pz − Q`, `P, Q` real, is fixed by conjugation when
`P² − 4Q > 0` (the bench scales) and sent to the other root `P − z` when `P² − 4Q < 0` (it turns). -/
theorem conj_root (P Q : ℝ) {z : ℂ} (hz : z ^ 2 = (P : ℂ) * z - (Q : ℂ)) :
    (0 < P ^ 2 - 4 * Q → (starRingEnd ℂ) z = z) ∧ (P ^ 2 - 4 * Q < 0 → (starRingEnd ℂ) z = (P : ℂ) - z) := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im] at hre him
  have hfac : z.im * (2 * z.re - P) = 0 := by linear_combination him
  constructor
  · intro hD
    have him0 : z.im = 0 := by
      rcases mul_eq_zero.1 hfac with h | h
      · exact h
      · exfalso
        have hr : z.re = P / 2 := by linarith
        rw [hr] at hre
        nlinarith [sq_nonneg z.im]
    exact Complex.conj_eq_iff_im.2 him0
  · intro hD
    have hr : 2 * z.re - P = 0 := by
      rcases mul_eq_zero.1 hfac with h | h
      · exfalso
        rw [h] at hre
        nlinarith [sq_nonneg (2 * z.re - P)]
      · exact h
    apply Complex.ext <;> simp <;> linarith

/-! ## 8. At 167 -/

instance fact_prime_167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

theorem not_isSquare_of_forall {a : ZMod 167} (h : ∀ y : ZMod 167, y ^ 2 ≠ a) : ¬ IsSquare a := by
  rintro ⟨r, hr⟩
  exact h r (by rw [sq, hr])

/-- **At 167 the corners with `0`, `1` and `3` triangles all turn**, by Hum167's three inert fields `ℚ(i)`, `ℚ(√−3)`,
`ℚ(√5)`. -/
theorem corners_turn_167 :
    red (ZMod 167) (corner 0) ^ 168 = 1 ∧ red (ZMod 167) (corner 1) ^ 168 = 1 ∧ red (ZMod 167) (corner 3) ^ 168 = 1 := by
  have h2 : (167 : ℕ) ≠ 2 := by norm_num
  have n4 : ¬ IsSquare (((0 : ℤ) ^ 2 - 4 : ℤ) : ZMod 167) := by
    rintro ⟨r, hr⟩
    apply RH.Hum167.inert_i_167_vendored (r * 84)
    have e : ((((0 : ℤ) ^ 2 - 4 : ℤ)) : ZMod 167) = -4 := by norm_num
    rw [e] at hr
    rw [mul_pow, sq r, ← hr]
    decide
  have n3 : ¬ IsSquare (((1 : ℤ) ^ 2 - 4 : ℤ) : ZMod 167) := by
    have e : ((((1 : ℤ) ^ 2 - 4 : ℤ)) : ZMod 167) = -3 := by norm_num
    rw [e]
    exact not_isSquare_of_forall RH.Hum167.inert_omega_167_vendored
  have n5 : ¬ IsSquare (((3 : ℤ) ^ 2 - 4 : ℤ) : ZMod 167) := by
    have e : ((((3 : ℤ) ^ 2 - 4 : ℤ)) : ZMod 167) = 5 := by norm_num
    rw [e]
    exact not_isSquare_of_forall RH.Hum167.inert_sqrt5_167_vendored
  exact ⟨(corner_frob h2 0 (by decide)).2 n4, (corner_frob h2 1 (by decide)).2 n3, (corner_frob h2 3 (by decide)).2 n5⟩

/-- **At 167 the corners with `4`, `5` and `6` triangles scale**: `12 = 43²`, `21 = 45²`, `32 = 52²` mod 167. -/
theorem corners_scale_167 :
    red (ZMod 167) (corner 4) ^ 166 = 1 ∧ red (ZMod 167) (corner 5) ^ 166 = 1 ∧ red (ZMod 167) (corner 6) ^ 166 = 1 := by
  have h2 : (167 : ℕ) ≠ 2 := by norm_num
  exact ⟨(corner_frob h2 4 (by decide)).1 ⟨43, by decide⟩, (corner_frob h2 5 (by decide)).1 ⟨45, by decide⟩,
    (corner_frob h2 6 (by decide)).1 ⟨52, by decide⟩⟩

/-! ## 9. Which primes turn the three basic corners -/

section ThreeCorners

variable {p : ℕ} [hp : Fact p.Prime]

theorem cast_ne_zero_of_prime {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : ((q : ℤ) : ZMod p) ≠ 0 := by
  intro h
  have h' : ((q : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 ((CharP.cast_eq_zero_iff (ZMod p) p q).1 h'))

/-- Two nonzero residues: the product is a square exactly when both or neither are (`legendreSym.mul`). -/
theorem isSquare_mul_iff {a b : ℤ} (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    IsSquare ((a * b : ℤ) : ZMod p) ↔ (IsSquare (a : ZMod p) ↔ IsSquare (b : ZMod p)) := by
  have hab : ((a * b : ℤ) : ZMod p) ≠ 0 := by push_cast; exact mul_ne_zero ha hb
  rw [← legendreSym.eq_one_iff p hab, legendreSym.mul, ← legendreSym.eq_one_iff p ha, ← legendreSym.eq_one_iff p hb]
  rcases legendreSym.eq_one_or_neg_one p ha with h1 | h1 <;> rcases legendreSym.eq_one_or_neg_one p hb with h2 | h2 <;>
    norm_num [h1, h2]

/-- `−4` is a square mod an odd prime `p` iff `p ≢ 3 (mod 4)`: the corner with no triangle and `ℚ(i)`. -/
theorem isSquare_neg_four_iff (hp2 : p ≠ 2) : IsSquare ((-4 : ℤ) : ZMod p) ↔ p % 4 ≠ 3 := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast cast_ne_zero_of_prime Nat.prime_two hp2
  have h4 : ((4 : ℤ) : ZMod p) ≠ 0 := by
    have e : ((4 : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) * ((2 : ℤ) : ZMod p) := by push_cast; norm_num
    rw [e]; exact mul_ne_zero h2 h2
  have hm1 : ((-1 : ℤ) : ZMod p) ≠ 0 := by push_cast; exact neg_ne_zero.2 one_ne_zero
  have hsq4 : IsSquare ((4 : ℤ) : ZMod p) := ⟨2, by push_cast; norm_num⟩
  rw [show (-4 : ℤ) = -1 * 4 by norm_num, isSquare_mul_iff hm1 h4]
  simp only [hsq4, iff_true]
  push_cast
  exact ZMod.exists_sq_eq_neg_one_iff

/-- **`−3` is a square mod a prime `p ∉ {2, 3}` iff `p ≡ 1 (mod 3)`**: the corner with one triangle and `ℚ(√−3)`, from
quadratic reciprocity for `3` and the value at `−1`. -/
theorem isSquare_neg_three_iff (hp2 : p ≠ 2) (hp3 : p ≠ 3) : IsSquare ((-3 : ℤ) : ZMod p) ↔ p % 3 = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : ((3 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast cast_ne_zero_of_prime Nat.prime_three hp3
  have hm1 : ((-1 : ℤ) : ZMod p) ≠ 0 := by push_cast; exact neg_ne_zero.2 one_ne_zero
  rw [show (-3 : ℤ) = -1 * 3 by norm_num, isSquare_mul_iff hm1 h3]
  have hm1' : IsSquare ((-1 : ℤ) : ZMod p) ↔ p % 4 ≠ 3 := by push_cast; exact ZMod.exists_sq_eq_neg_one_iff
  have h3c : IsSquare ((3 : ℤ) : ZMod p) ↔ IsSquare ((3 : ℕ) : ZMod p) := by simp
  have hp30 : p % 3 ≠ 0 := by
    intro h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have hZ3 : IsSquare ((p : ℕ) : ZMod 3) ↔ p % 3 = 1 := by
    rw [← ZMod.natCast_mod p 3]
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize p % 3 = r at hlt hp30 ⊢
    interval_cases r
    · exact absurd rfl hp30
    · simp only [IsSquare]; decide +revert
    · simp only [IsSquare]; decide +revert
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  rw [hm1', h3c]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num : (3 : ℕ) ≠ 2), hZ3]
    simp [h4]
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num : 3 % 4 = 3) hp3, hZ3]
    simp [h4]

/-- **The three basic corners are all inert at `p` exactly when `p ≡ 23` or `47 (mod 60)`.** -/
theorem three_inert_iff (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    (¬ IsSquare (((0 : ℤ) ^ 2 - 4 : ℤ) : ZMod p) ∧ ¬ IsSquare (((1 : ℤ) ^ 2 - 4 : ℤ) : ZMod p) ∧
      ¬ IsSquare (((3 : ℤ) ^ 2 - 4 : ℤ) : ZMod p)) ↔ p % 60 = 23 ∨ p % 60 = 47 := by
  have e0 : ((0 : ℤ) ^ 2 - 4 : ℤ) = -4 := by norm_num
  have e1 : ((1 : ℤ) ^ 2 - 4 : ℤ) = -3 := by norm_num
  have e3 : ((((3 : ℤ) ^ 2 - 4 : ℤ)) : ZMod p) = 5 := by norm_num
  rw [e0, e1, e3, isSquare_neg_four_iff hp2, isSquare_neg_three_iff hp2 hp3,
    RH.GluedGenus.five_isSquare_iff_vendored p hp2 hp5]
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  have hp30 : p % 3 ≠ 0 := by
    intro h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp50 : p % 5 ≠ 0 := by
    intro h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  constructor
  · rintro ⟨h1, h2, h3⟩
    omega
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **At every `p ≡ 23, 47 (mod 60)` the corners with `0`, `1` and `3` triangles all turn**: `M^(p+1) = 1`. -/
theorem three_corners_turn (h60 : p % 60 = 23 ∨ p % 60 = 47) :
    red (ZMod p) (corner 0) ^ (p + 1) = 1 ∧ red (ZMod p) (corner 1) ^ (p + 1) = 1 ∧
      red (ZMod p) (corner 3) ^ (p + 1) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp5 : p ≠ 5 := by omega
  obtain ⟨n0, n1, n3⟩ := (three_inert_iff hp2 hp3 hp5).2 h60
  have nz : ∀ a : ZMod p, ¬ IsSquare a → a ≠ 0 := fun a h h0 => h ⟨0, by rw [h0, mul_zero]⟩
  exact ⟨(corner_frob hp2 0 (nz _ n0)).2 n0, (corner_frob hp2 1 (nz _ n1)).2 n1, (corner_frob hp2 3 (nz _ n3)).2 n3⟩

end ThreeCorners

end RH.LensFrobenius

#print axioms RH.LensFrobenius.frob_root
#print axioms RH.LensFrobenius.frob_order
#print axioms RH.LensFrobenius.frob_golden_of_rule
#print axioms RH.LensFrobenius.matrix_frob
#print axioms RH.LensFrobenius.sl2_frob
#print axioms RH.LensFrobenius.corner_real
#print axioms RH.LensFrobenius.corner_frob
#print axioms RH.LensFrobenius.tri_bench_int
#print axioms RH.LensFrobenius.tri_bench_trace
#print axioms RH.LensFrobenius.intBench_trace
#print axioms RH.LensFrobenius.tri_frob
#print axioms RH.LensFrobenius.amplituhedron_frob
#print axioms RH.LensFrobenius.lucas_frob
#print axioms RH.LensFrobenius.fib_frob
#print axioms RH.LensFrobenius.conj_root
#print axioms RH.LensFrobenius.corners_turn_167
#print axioms RH.LensFrobenius.corners_scale_167
#print axioms RH.LensFrobenius.isSquare_neg_three_iff
#print axioms RH.LensFrobenius.three_inert_iff
#print axioms RH.LensFrobenius.three_corners_turn
