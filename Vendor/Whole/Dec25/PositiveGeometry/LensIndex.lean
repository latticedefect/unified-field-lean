import Vendor.Whole.Dec25.PositiveGeometry.PenroseLenses
import Vendor.Whole.Dec25.IndexFlow.InertiaFlow

/-!
# One negative square per focus, and the Fibonacci bound on the amplituhedron's coordinates

Tom, 2026-12-25: "prove the index-one theorem and the Fibonacci bound in Lean".

A triangulation `T` of an `n`-gon, `n = N + 1`, is a bench of Penrose's lenses (`RH.PositiveGeometry.tri_bench`: once
around, every ray comes back upside down, and it comes back to the axis exactly once, `tri_focus`) and a whole point of the
positive Grassmannian `Gr(2, n)` with unit boundary minors (`exists_unique_tri`). Here the two are read as a quadratic form
and as a size.

**The row of lenses.** Put the lenses in a row and take the form of the row,
`rowForm T x = Σ_{j ≤ N} c_j x_j² − 2 Σ_{j < N} x_j x_{j+1}`, `c_j` the triangles at the vertex `j` (the recursion
`H_{j+2} = c_j H_{j+1} − H_j` that the bench carries is its Jacobi operator).

* `ground T j = (vec j).1 + (vec j).2`: the sum of the two coordinates of the frieze vector, the height of the ray that
  enters at `(1, 1)`. It is positive at every vertex and `1` at both ends (`ground_pos`, `ground_zero`, `ground_sides`).
* **`picone`**: `Σ_k g_k g_{k+1} (x_k/g_k − x_{k+1}/g_{k+1})² = rowForm T x + x_0² + x_N²`, the discrete ground-state
  identity, with `g = ground T`.
* **`weights_sum`**: `Σ_k 1/(g_k g_{k+1}) = 1`, because neighbouring minors are `1` (`Tri.dt_succ`): the weights
  telescope.
* **`row_form_ge`**: so, by Titu's lemma (`Finset.sq_sum_div_le_sum_sq_div`), `rowForm T x ≥ −2 x_0 x_N` for every `x`.
  Read as a ring: the row closed by the coupling `+1`, the sign of the whole bench `−1`, is positive semidefinite, and
  `row_form_ground`, `rowForm T g = −2`, says the ground ray is its null vector.
* **`row_form_pos`**: on the hyperplane `x_0 + x_N = 0` the row's form is positive definite.
* **`tri_index_one`**, in `IndexFlow/InertiaFlow`'s words for the operator `rowOp T` on `ℝⁿ`: `HasNeg (rowOp T) 1`
  (the ground ray) and `¬ HasNeg (rowOp T) 2`, from `HasPos (rowOp T) N` and `not_hasNeg_and_hasPos`. **Exactly one
  negative square**: the light focuses once, and the row has one negative direction.

**The Fibonacci bound.**

* **`Tri.fib_bound`**: for every triangulation with `N` sides and every base `u, w` with `dt u w = 1`, every minor
  `dt (vec i) (vec j)`, `i ≤ j`, is at most `F(N)`, and at every vertex the two end minors add up to at most `F(N + 1)`.
  `fib_add` closes the step: a minor across the cut is `p p' + (p + q) q' ≤ F_L F_{R+1} + F_{L−1} F_R = F_{L+R}`.
* **`tri_plucker_le_fib`**: so every Plücker coordinate of the triangulation's point of `Gr(2, n)` is at most `F(n − 1)`.
* **`Tri.fib_sharp`**, **`fib_attained`**: both bounds are attained, for every `N`, by the zigzag triangulations: at the
  vertex where the zigzag turns, the end minors are `F(N)` and `F(N − 1)`.

**Triviality check.** `tri_index_one` is not a rewriting of `tri_bench`: it needs the positivity of the frieze (`ground_pos`),
the unit minors (`weights_sum`) and Cauchy–Schwarz, and its content is a count of negative squares. The Fibonacci bound on
frieze entries is known in the combinatorics of friezes; here it is proved from the tree's `Tri.vec`, at every base, with
its sharpness. Not here: the index `m` of the row taken `m` times around (one negative square per focus, checked in numbers
only), and the determinant `−1` of the row.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.LensIndex

open Finset RH.PositiveGeometry YangMills.InertiaFlow Module

/-! ## 1. The Fibonacci bound -/

theorem dt_self (x : ℤ × ℤ) : dt x x = 0 := by simp only [dt]; ring

theorem dt_comb_left (a b : ℤ) (x y z : ℤ × ℤ) : dt (a • x + b • y) z = a * dt x z + b * dt y z := by
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dt_comb_right (a b : ℤ) (x y z : ℤ × ℤ) : dt z (a • x + b • y) = a * dt z x + b * dt z y := by
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem Tri.minor_nonneg (T : Tri) (u w : ℤ × ℤ) (h : 0 < dt u w) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T.sides) :
    0 ≤ dt (T.vec u w i) (T.vec u w j) := by
  rcases hij.eq_or_lt with rfl | h'
  · rw [dt_self]
  · exact (T.dt_pos u w h i j h' hj).le

/-- **The Fibonacci bound.** Every minor of a triangulation with `N` sides is at most `F(N)`, and the two end minors at a
vertex add up to at most `F(N + 1)`, in every base of determinant `1`. -/
theorem Tri.fib_bound : ∀ (T : Tri) (u w : ℤ × ℤ), dt u w = 1 →
    (∀ i j, i ≤ j → j ≤ T.sides → dt (T.vec u w i) (T.vec u w j) ≤ (Nat.fib T.sides : ℤ)) ∧
    (∀ i, i ≤ T.sides → dt (T.vec u w i) w + dt u (T.vec u w i) ≤ (Nat.fib (T.sides + 1) : ℤ))
  | .side, u, w, h => by
    refine ⟨fun i j hij hj => ?_, fun i hi => ?_⟩
    · simp only [Tri.sides] at hj
      interval_cases j <;> interval_cases i <;> simp [Tri.vec, Tri.sides, dt_self, h]
    · simp only [Tri.sides] at hi
      interval_cases i <;> simp [Tri.vec, Tri.sides, dt_self, h]
  | .tri l r, u, w, h => by
    have hl := l.sides_pos
    have hr := r.sides_pos
    have h1 : dt u (u + w) = 1 := by rwa [dt_add_left]
    have h2 : dt (u + w) w = 1 := by rwa [dt_add_right]
    obtain ⟨Ml, El⟩ := Tri.fib_bound l u (u + w) h1
    obtain ⟨Mr, Er⟩ := Tri.fib_bound r (u + w) w h2
    have hs : (Tri.tri l r).sides = l.sides + r.sides := rfl
    -- Fibonacci numbers
    obtain ⟨L', hL'⟩ : ∃ L', l.sides = L' + 1 := ⟨l.sides - 1, by omega⟩
    obtain ⟨R', hR'⟩ : ∃ R', r.sides = R' + 1 := ⟨r.sides - 1, by omega⟩
    have fadd : (Nat.fib (l.sides + r.sides) : ℤ) =
        Nat.fib L' * Nat.fib r.sides + Nat.fib l.sides * Nat.fib (r.sides + 1) := by
      rw [hL', show L' + 1 + r.sides = L' + r.sides + 1 by omega, Nat.fib_add]
      push_cast; ring
    have fL1 : (Nat.fib (l.sides + 1) : ℤ) = Nat.fib l.sides + Nat.fib L' := by
      rw [hL', Nat.fib_add_two]; push_cast; ring
    have fR1 : (Nat.fib (r.sides + 1) : ℤ) = Nat.fib r.sides + Nat.fib R' := by
      rw [hR', Nat.fib_add_two]; push_cast; ring
    have monoL : (Nat.fib l.sides : ℤ) ≤ Nat.fib (l.sides + r.sides) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have monoR : (Nat.fib r.sides : ℤ) ≤ Nat.fib (l.sides + r.sides) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have f0 : ∀ n, (0 : ℤ) ≤ Nat.fib n := fun n => by positivity
    have mono2L : (Nat.fib (l.sides + 2) : ℤ) ≤ Nat.fib (l.sides + r.sides + 1) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have mono2R : (Nat.fib (r.sides + 2) : ℤ) ≤ Nat.fib (l.sides + r.sides + 1) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have f2L : (Nat.fib (l.sides + 2) : ℤ) = Nat.fib l.sides + Nat.fib (l.sides + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have f2R : (Nat.fib (r.sides + 2) : ℤ) = Nat.fib r.sides + Nat.fib (r.sides + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    -- the coordinates of a left and a right vector
    have left : ∀ i, i ≤ l.sides → ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ p ≤ Nat.fib l.sides ∧ q ≤ Nat.fib l.sides ∧
        p + q ≤ Nat.fib (l.sides + 1) ∧ (Tri.tri l r).vec u w i = p • u + q • (u + w) := by
      intro i hi
      set a := l.vec u (u + w) i with ha
      refine ⟨dt a (u + w), dt u a, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := Tri.minor_nonneg l u (u + w) (by rw [h1]; exact one_pos) hi le_rfl
        rwa [l.vec_sides] at this
      · have := Tri.minor_nonneg l u (u + w) (by rw [h1]; exact one_pos) (Nat.zero_le i) hi
        rwa [l.vec_zero] at this
      · have := Ml i l.sides hi le_rfl
        rwa [l.vec_sides] at this
      · have := Ml 0 i (Nat.zero_le i) hi
        rwa [l.vec_zero] at this
      · exact El i hi
      · rw [Tri.vec_left hi]; exact cramer h1 a
    have right : ∀ j, l.sides ≤ j → j ≤ l.sides + r.sides → ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ p ≤ Nat.fib r.sides ∧
        q ≤ Nat.fib r.sides ∧ p + q ≤ Nat.fib (r.sides + 1) ∧ (Tri.tri l r).vec u w j = p • (u + w) + q • w := by
      intro j hj hj'
      have hk : j - l.sides ≤ r.sides := by omega
      set b := r.vec (u + w) w (j - l.sides) with hb
      refine ⟨dt b w, dt (u + w) b, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := Tri.minor_nonneg r (u + w) w (by rw [h2]; exact one_pos) hk le_rfl
        rwa [r.vec_sides] at this
      · have := Tri.minor_nonneg r (u + w) w (by rw [h2]; exact one_pos) (Nat.zero_le _) hk
        rwa [r.vec_zero] at this
      · have := Mr _ r.sides hk le_rfl
        rwa [r.vec_sides] at this
      · have := Mr 0 _ (Nat.zero_le _) hk
        rwa [r.vec_zero] at this
      · exact Er _ hk
      · rw [Tri.vec_right hj]; exact cramer h2 b
    refine ⟨fun i j hij hj => ?_, fun i hi => ?_⟩
    · rw [hs] at hj ⊢
      by_cases hjL : j ≤ l.sides
      · rw [Tri.vec_left (le_trans hij hjL), Tri.vec_left hjL]
        exact (Ml i j hij hjL).trans monoL
      · by_cases hiL : l.sides ≤ i
        · rw [Tri.vec_right hiL, Tri.vec_right (le_trans hiL hij)]
          exact (Mr _ _ (by omega) (by omega)).trans monoR
        · obtain ⟨p, q, hp, hq, hpL, -, hpq, ea⟩ := left i (by omega)
          obtain ⟨p', q', hp', hq', -, hq'R, hpq', eb⟩ := right j (by omega) hj
          rw [ea, eb, dt_comb, h, mul_one, fadd]
          have e1 : p * p' ≤ Nat.fib l.sides * p' := mul_le_mul_of_nonneg_right hpL hp'
          have e2 : (p + q) * q' ≤ Nat.fib (l.sides + 1) * q' := mul_le_mul_of_nonneg_right hpq hq'
          have e3 : (Nat.fib l.sides : ℤ) * (p' + q') ≤ Nat.fib l.sides * Nat.fib (r.sides + 1) :=
            mul_le_mul_of_nonneg_left hpq' (f0 _)
          have e4 : (Nat.fib L' : ℤ) * q' ≤ Nat.fib L' * Nat.fib r.sides := mul_le_mul_of_nonneg_left hq'R (f0 _)
          rw [fL1] at e2
          nlinarith [e1, e2, e3, e4]
    · rw [hs] at hi ⊢
      by_cases hiL : i ≤ l.sides
      · obtain ⟨p, q, hp, hq, -, hqL, hpq, ea⟩ := left i hiL
        rw [ea]
        simp only [dt_comb_left, dt_comb_right, dt_add_right, dt_add_left, dt_self, h]
        linarith
      · obtain ⟨p', q', hp', hq', hp'R, -, hpq', eb⟩ := right i (by omega) hi
        rw [eb]
        simp only [dt_comb_left, dt_comb_right, dt_add_right, dt_add_left, dt_self, h]
        linarith

/-- **Every Plücker coordinate of a triangulation's point of `Gr(2, n)` is at most `F(n − 1)`.** -/
theorem tri_plucker_le_fib (T : Tri) (g : Fin 2 → Fin (T.sides + 1)) (hg : StrictMono g) :
    RH.GrassmannJoin.minor T.mat g ≤ Nat.fib T.sides := by
  have h := (Tri.fib_bound T (1, 0) (0, 1) (by simp [dt])).1 (g 0) (g 1) (hg (by decide)).le (by have := (g 1).2; omega)
  have e : RH.GrassmannJoin.minor T.mat g = ((dt (T.vec (1, 0) (0, 1) (g 0)) (T.vec (1, 0) (0, 1) (g 1)) : ℤ) : ℝ) := by
    rw [RH.GrassmannJoin.minor, Matrix.det_fin_two]
    simp [Tri.mat, dt]
    ring
  rw [e]
  exact_mod_cast h

/-- **The bound is attained.** For every `N ≥ 1` a zigzag triangulation has a vertex whose end minors are `F(N)` and
`F(N − 1)`, in some order, in every base. -/
theorem Tri.fib_sharp : ∀ N : ℕ, 1 ≤ N → ∃ T : Tri, T.sides = N ∧ ∃ i, i ≤ N ∧
    ((∀ u w : ℤ × ℤ, dt u w = 1 → dt (T.vec u w i) w = Nat.fib N ∧ dt u (T.vec u w i) = Nat.fib (N - 1)) ∨
      (∀ u w : ℤ × ℤ, dt u w = 1 → dt (T.vec u w i) w = Nat.fib (N - 1) ∧ dt u (T.vec u w i) = Nat.fib N))
  | 0, h => absurd h (by norm_num)
  | 1, _ => ⟨.side, rfl, 0, by norm_num, Or.inl fun u w h => by simp [Tri.vec, h, dt_self]⟩
  | N + 2, _ => by
    obtain ⟨T, hT, i, hi, hc⟩ := Tri.fib_sharp (N + 1) (by omega)
    have fN : (Nat.fib (N + 2) : ℤ) = Nat.fib N + Nat.fib (N + 1) := by rw [Nat.fib_add_two]; push_cast; ring
    rcases hc with hA | hB
    · -- a side on the left: the pair `(p, q)` becomes `(p, p + q)`
      refine ⟨.tri .side T, by simp only [Tri.sides, hT]; omega, i + 1, by omega, Or.inr fun u w h => ?_⟩
      have h2 : dt (u + w) w = 1 := by rwa [dt_add_right]
      have hv : (Tri.tri .side T).vec u w (i + 1) = T.vec (u + w) w i := by
        rw [Tri.vec_right (by simp [Tri.sides])]; simp [Tri.sides]
      obtain ⟨e1, e2⟩ := hA (u + w) w h2
      simp only [Nat.add_sub_cancel] at e1 e2
      rw [hv]
      refine ⟨by rw [e1]; simp, ?_⟩
      rw [cramer h2 (T.vec (u + w) w i), dt_comb_right, dt_add_left, h, e1, e2]
      linarith [fN]
    · -- a side on the right: the pair `(p, q)` becomes `(p + q, q)`
      refine ⟨.tri T .side, by simp only [Tri.sides, hT], i, by omega, Or.inl fun u w h => ?_⟩
      have h1 : dt u (u + w) = 1 := by rwa [dt_add_left]
      have hv : (Tri.tri T .side).vec u w i = T.vec u (u + w) i := Tri.vec_left (by omega)
      obtain ⟨e1, e2⟩ := hB u (u + w) h1
      simp only [Nat.add_sub_cancel] at e1 e2
      rw [hv]
      refine ⟨?_, by rw [e2]; simp⟩
      rw [cramer h1 (T.vec u (u + w) i), dt_comb_left, h, dt_add_right, h, e1, e2]
      linarith [fN]

/-- **The largest minor over all triangulations of an `n`-gon is `F(n − 1)`**, and the largest sum of the two end minors is
`F(n)`: attained, at the base `(1, 0), (0, 1)`. -/
theorem fib_attained (N : ℕ) (hN : 1 ≤ N) : ∃ T : Tri, T.sides = N ∧
    (∃ i j, i ≤ j ∧ j ≤ N ∧ dt (T.vec (1, 0) (0, 1) i) (T.vec (1, 0) (0, 1) j) = Nat.fib N) ∧
    ∃ i, i ≤ N ∧ dt (T.vec (1, 0) (0, 1) i) (0, 1) + dt (1, 0) (T.vec (1, 0) (0, 1) i) = Nat.fib (N + 1) := by
  obtain ⟨T, hT, i, hi, hc⟩ := Tri.fib_sharp N hN
  have h1 : dt (1, 0) (0, 1) = 1 := by simp [dt]
  obtain ⟨M', hM'⟩ : ∃ M', N = M' + 1 := ⟨N - 1, by omega⟩
  have fN : (Nat.fib (N + 1) : ℤ) = Nat.fib N + Nat.fib (N - 1) := by
    rw [hM', Nat.add_sub_cancel, Nat.fib_add_two]; push_cast; ring
  refine ⟨T, hT, ?_, i, hi, ?_⟩
  · rcases hc with hA | hB
    · refine ⟨i, N, hi, le_rfl, ?_⟩
      rw [← hT, T.vec_sides, hT]; exact (hA _ _ h1).1
    · refine ⟨0, i, Nat.zero_le _, hi, ?_⟩
      rw [T.vec_zero]; exact (hB _ _ h1).2
  · rcases hc with hA | hB
    · rw [(hA _ _ h1).1, (hA _ _ h1).2, fN]
    · rw [(hB _ _ h1).1, (hB _ _ h1).2, fN]; ring

/-! ## 2. The row of lenses -/

/-- The height of the ray that enters at `(1, 1)`: the sum of the two coordinates of the frieze vector. -/
def ground (T : Tri) (j : ℕ) : ℝ := (((T.vec (1, 0) (0, 1) j).1 + (T.vec (1, 0) (0, 1) j).2 : ℤ) : ℝ)

/-- The first coordinate of the frieze vector. -/
def firstCoord (T : Tri) (j : ℕ) : ℝ := (((T.vec (1, 0) (0, 1) j).1 : ℤ) : ℝ)

/-- **The form of the row of lenses**: `Σ c_j x_j² − 2 Σ x_j x_{j+1}`. -/
def rowForm (T : Tri) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (T.sides + 1), (T.count j : ℝ) * x j ^ 2 - 2 * ∑ j ∈ range T.sides, x j * x (j + 1)

theorem rowForm_congr (T : Tri) {x y : ℕ → ℝ} (h : ∀ j ≤ T.sides, x j = y j) : rowForm T x = rowForm T y := by
  unfold rowForm
  congr 1
  · exact sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  · congr 1
    exact sum_congr rfl fun j hj => by
      have := mem_range.1 hj
      rw [h j (by omega), h (j + 1) (by omega)]

theorem ground_pos (T : Tri) {j : ℕ} (hj : j ≤ T.sides) : 0 < ground T j := by
  obtain ⟨p, q, hp, hq, he, h1, h2⟩ := T.vec_comb (1, 0) (0, 1) j hj
  have hpq : 0 < p + q := by
    rcases hj.lt_or_eq with h | h
    · have := h1 h; omega
    · have := h2 (by rw [h]; exact T.sides_pos); omega
  unfold ground
  rw [he]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  exact_mod_cast hpq

theorem ground_zero (T : Tri) : ground T 0 = 1 := by simp [ground, T.vec_zero]

theorem ground_sides (T : Tri) : ground T T.sides = 1 := by simp [ground, T.vec_sides]

theorem ground_one (T : Tri) : ground T 1 = T.count 0 + 1 := by simp [ground, T.vec_one]

theorem ground_last (T : Tri) {m : ℕ} (hm : T.sides = m + 1) : ground T m = T.count (m + 1) + 1 := by
  simp [ground, T.vec_last _ _ m hm]; ring

theorem ground_rec (T : Tri) {j : ℕ} (hj : j + 1 < T.sides) :
    ground T j + ground T (j + 2) = T.count (j + 1) * ground T (j + 1) := by
  have h := T.vec_rec (1, 0) (0, 1) j hj
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  unfold ground
  push_cast
  have : ((T.vec (1, 0) (0, 1) j).1 + (T.vec (1, 0) (0, 1) (j + 2)).1 : ℝ) +
      ((T.vec (1, 0) (0, 1) j).2 + (T.vec (1, 0) (0, 1) (j + 2)).2) =
      (T.count (j + 1) : ℝ) * ((T.vec (1, 0) (0, 1) (j + 1)).1 + (T.vec (1, 0) (0, 1) (j + 1)).2) := by
    have h1' : ((T.vec (1, 0) (0, 1) j).1 + (T.vec (1, 0) (0, 1) (j + 2)).1 : ℝ) =
        (T.count (j + 1) : ℝ) * (T.vec (1, 0) (0, 1) (j + 1)).1 := by exact_mod_cast h1
    have h2' : ((T.vec (1, 0) (0, 1) j).2 + (T.vec (1, 0) (0, 1) (j + 2)).2 : ℝ) =
        (T.count (j + 1) : ℝ) * (T.vec (1, 0) (0, 1) (j + 1)).2 := by exact_mod_cast h2
    rw [h1', h2']; ring
  linarith

/-- **The weights telescope**: `1/(g_k g_{k+1}) = D_k/g_k − D_{k+1}/g_{k+1}`, because neighbouring minors are `1`. -/
theorem weight_eq (T : Tri) {k : ℕ} (hk : k < T.sides) :
    1 / (ground T k * ground T (k + 1)) = firstCoord T k / ground T k - firstCoord T (k + 1) / ground T (k + 1) := by
  have g0 := ground_pos T hk.le
  have g1 := ground_pos T (Nat.succ_le_of_lt hk)
  have hd := T.dt_succ (1, 0) (0, 1) k hk
  simp only [dt] at hd
  rw [div_sub_div _ _ g0.ne' g1.ne', eq_div_iff (mul_ne_zero g0.ne' g1.ne'), one_div, inv_mul_cancel₀ (mul_ne_zero g0.ne' g1.ne')]
  unfold ground firstCoord
  push_cast
  have hd' : ((T.vec (1, 0) (0, 1) k).1 : ℝ) * (T.vec (1, 0) (0, 1) (k + 1)).2 -
      ((T.vec (1, 0) (0, 1) k).2 : ℝ) * (T.vec (1, 0) (0, 1) (k + 1)).1 = 1 := by
    have : (1 : ℤ) * 1 - 0 * 0 = 1 := by norm_num
    rw [this] at hd
    exact_mod_cast hd
  linear_combination -hd'

theorem weights_sum (T : Tri) : ∑ k ∈ range T.sides, 1 / (ground T k * ground T (k + 1)) = 1 := by
  rw [sum_congr rfl fun k hk => weight_eq T (mem_range.1 hk), sum_range_sub' (fun k => firstCoord T k / ground T k)]
  simp [firstCoord, ground, T.vec_zero, T.vec_sides]

/-- **The discrete ground-state identity.** -/
theorem picone (T : Tri) (x : ℕ → ℝ) :
    ∑ k ∈ range T.sides, ground T k * ground T (k + 1) * (x k / ground T k - x (k + 1) / ground T (k + 1)) ^ 2 =
      rowForm T x + x 0 ^ 2 + x T.sides ^ 2 := by
  have hpart : ∀ m, m + 1 ≤ T.sides →
      ∑ k ∈ range (m + 1), ground T k * ground T (k + 1) * (x k / ground T k - x (k + 1) / ground T (k + 1)) ^ 2 =
        ∑ j ∈ range (m + 1), (T.count j : ℝ) * x j ^ 2 + x 0 ^ 2 - 2 * ∑ j ∈ range (m + 1), x j * x (j + 1) +
          x (m + 1) ^ 2 * ground T m / ground T (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro h
      have g1 := ground_pos T h
      simp only [zero_add, sum_range_one, ground_zero, ground_one] at g1 ⊢
      field_simp
      ring
    | succ m ih =>
      intro h
      have g0 := ground_pos T (show m + 1 ≤ T.sides by omega)
      have g1 := ground_pos T (show m + 2 ≤ T.sides by omega)
      have hrec := ground_rec T (show m + 1 < T.sides by omega)
      have gm := ground_pos T (show m ≤ T.sides by omega)
      rw [sum_range_succ _ (m + 1), ih (by omega), sum_range_succ _ (m + 1), sum_range_succ _ (m + 1)]
      have key : x (m + 1) ^ 2 * ground T m / ground T (m + 1) + x (m + 1) ^ 2 * ground T (m + 2) / ground T (m + 1) =
          (T.count (m + 1) : ℝ) * x (m + 1) ^ 2 := by
        rw [← add_div, ← mul_add, hrec]
        field_simp
      have ht : ground T (m + 1) * ground T (m + 1 + 1) * (x (m + 1) / ground T (m + 1) - x (m + 1 + 1) / ground T (m + 1 + 1)) ^ 2 =
          x (m + 1) ^ 2 * ground T (m + 2) / ground T (m + 1) - 2 * (x (m + 1) * x (m + 1 + 1)) +
            x (m + 1 + 1) ^ 2 * ground T (m + 1) / ground T (m + 1 + 1) := by
        field_simp
        ring
      rw [ht]
      linear_combination key
  obtain ⟨m, hm⟩ : ∃ m, T.sides = m + 1 := ⟨T.sides - 1, by have := T.sides_pos; omega⟩
  rw [hm, hpart m (by omega), ← hm, ground_last T hm, ground_sides]
  unfold rowForm
  rw [hm, sum_range_succ (fun j => (T.count j : ℝ) * x j ^ 2) (m + 1)]
  ring

/-- **The row's form is at least `−2 x_0 x_N`.** Closed into a ring by the sign of the whole bench, it is positive
semidefinite. -/
theorem row_form_ge (T : Tri) (x : ℕ → ℝ) : -2 * x 0 * x T.sides ≤ rowForm T x := by
  have hpos : ∀ k ∈ range T.sides, 0 < 1 / (ground T k * ground T (k + 1)) := fun k hk => by
    have := mem_range.1 hk
    exact one_div_pos.2 (mul_pos (ground_pos T this.le) (ground_pos T (Nat.succ_le_of_lt this)))
  have titu := sq_sum_div_le_sum_sq_div (range T.sides) (fun k => x k / ground T k - x (k + 1) / ground T (k + 1)) hpos
  rw [weights_sum, div_one, sum_range_sub' (fun k => x k / ground T k), ground_zero, ground_sides, div_one, div_one] at titu
  have e : ∑ k ∈ range T.sides, (x k / ground T k - x (k + 1) / ground T (k + 1)) ^ 2 / (1 / (ground T k * ground T (k + 1))) =
      ∑ k ∈ range T.sides, ground T k * ground T (k + 1) * (x k / ground T k - x (k + 1) / ground T (k + 1)) ^ 2 :=
    sum_congr rfl fun k _ => by rw [one_div, div_inv_eq_mul, mul_comm]
  rw [e, picone] at titu
  nlinarith [titu]

/-- **The ground ray**: `rowForm T g = −2`, and it is the null vector of the ring (`row_form_ge` is an equality there). -/
theorem row_form_ground (T : Tri) : rowForm T (ground T) = -2 := by
  have h := picone T (ground T)
  have hz : ∑ k ∈ range T.sides, ground T k * ground T (k + 1) * (ground T k / ground T k - ground T (k + 1) / ground T (k + 1)) ^ 2 = 0 :=
    sum_eq_zero fun k hk => by
      have := mem_range.1 hk
      rw [div_self (ground_pos T this.le).ne', div_self (ground_pos T (Nat.succ_le_of_lt this)).ne']
      ring
  rw [hz, ground_zero, ground_sides] at h
  linarith

/-- **On the hyperplane `x_0 + x_N = 0` the row's form is positive definite.** -/
theorem row_form_pos (T : Tri) (x : ℕ → ℝ) (h0 : x 0 + x T.sides = 0) (hx : ∃ j ≤ T.sides, x j ≠ 0) :
    0 < rowForm T x := by
  have hge := row_form_ge T x
  have hN : x T.sides = -x 0 := by linarith
  by_cases hx0 : x 0 = 0
  · by_contra hle
    push_neg at hle
    have hN0 : x T.sides = 0 := by rw [hN, hx0, neg_zero]
    have hp := picone T x
    rw [hx0, hN0] at hp
    have hnn : ∀ k ∈ range T.sides,
        0 ≤ ground T k * ground T (k + 1) * (x k / ground T k - x (k + 1) / ground T (k + 1)) ^ 2 := fun k hk => by
      have := mem_range.1 hk
      exact mul_nonneg (mul_pos (ground_pos T this.le) (ground_pos T (Nat.succ_le_of_lt this))).le (sq_nonneg _)
    have hsum : ∑ k ∈ range T.sides, ground T k * ground T (k + 1) * (x k / ground T k - x (k + 1) / ground T (k + 1)) ^ 2 = 0 :=
      le_antisymm (by rw [hp]; nlinarith) (sum_nonneg hnn)
    have hall := (sum_eq_zero_iff_of_nonneg hnn).1 hsum
    have step : ∀ k < T.sides, x k / ground T k = x (k + 1) / ground T (k + 1) := fun k hk => by
      have := hall k (mem_range.2 hk)
      have hg := mul_pos (ground_pos T hk.le) (ground_pos T (Nat.succ_le_of_lt hk))
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hg.ne'
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    have hall0 : ∀ j ≤ T.sides, x j / ground T j = 0 := by
      intro j
      induction j with
      | zero => intro _; rw [hx0, zero_div]
      | succ j ih => intro hj; rw [← step j (by omega)]; exact ih (by omega)
    obtain ⟨j, hj, hxj⟩ := hx
    have := hall0 j hj
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact hxj h
    · exact (ground_pos T hj).ne' h
  · have : 0 < x 0 ^ 2 := by positivity
    rw [hN] at hge
    nlinarith

/-! ## 3. One negative square, in `InertiaFlow`'s words -/

/-- Extension by zero of a vector of `ℝⁿ`. -/
def extZ {N : ℕ} (x : Fin (N + 1) → ℝ) (j : ℕ) : ℝ := if h : j < N + 1 then x ⟨j, h⟩ else 0

theorem extZ_fin {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : extZ x i = x i := by
  simp [extZ, i.isLt]

/-- The Jacobi operator of the row: `(J x)_i = c_i x_i − x_{i−1} − x_{i+1}`. -/
def jacFun (T : Tri) (x : Fin (T.sides + 1) → ℝ) : Fin (T.sides + 1) → ℝ := fun i =>
  (T.count i : ℝ) * x i - extZ x (i + 1) - (if 0 < (i : ℕ) then extZ x (i - 1) else 0)

def jacLin (T : Tri) : (Fin (T.sides + 1) → ℝ) →ₗ[ℝ] (Fin (T.sides + 1) → ℝ) where
  toFun := jacFun T
  map_add' x y := by
    funext i
    simp only [jacFun, extZ, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    funext i
    simp only [jacFun, extZ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The row's operator on `ℝⁿ`, `n = N + 1`. -/
def rowOp (T : Tri) : EuclideanSpace ℝ (Fin (T.sides + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (T.sides + 1)) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin (T.sides + 1) → ℝ)).symm.toLinearMap ∘ₗ jacLin T ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (T.sides + 1) → ℝ)).toLinearMap)

theorem rowOp_apply (T : Tri) (u : EuclideanSpace ℝ (Fin (T.sides + 1))) : (rowOp T u).ofLp = jacFun T u.ofLp := rfl

/-- **The form of the operator is the row's form.** -/
theorem form_rowOp (T : Tri) (u : EuclideanSpace ℝ (Fin (T.sides + 1))) :
    form (rowOp T) u = rowForm T (extZ u.ofLp) := by
  set x := u.ofLp with hx
  have hin : form (rowOp T) u = ∑ i : Fin (T.sides + 1), x i * jacFun T x i := by
    unfold form
    rw [EuclideanSpace.inner_eq_star_dotProduct, rowOp_apply]
    simp [dotProduct, mul_comm, hx, star_trivial]
  rw [hin]
  have hsum : ∑ i : Fin (T.sides + 1), x i * jacFun T x i = ∑ i ∈ range (T.sides + 1),
      extZ x i * ((T.count i : ℝ) * extZ x i - extZ x (i + 1) - (if 0 < i then extZ x (i - 1) else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => extZ x i * ((T.count i : ℝ) * extZ x i - extZ x (i + 1) -
      (if 0 < i then extZ x (i - 1) else 0)))]
    refine sum_congr rfl fun i _ => ?_
    simp only [jacFun, extZ_fin]
  rw [hsum]
  have hlast : extZ x (T.sides + 1) = 0 := by simp [extZ]
  have s1 : ∑ i ∈ range (T.sides + 1), extZ x i * extZ x (i + 1) = ∑ i ∈ range T.sides, extZ x i * extZ x (i + 1) := by
    rw [sum_range_succ, hlast, mul_zero, add_zero]
  have s2 : ∑ i ∈ range (T.sides + 1), extZ x i * (if 0 < i then extZ x (i - 1) else 0) =
      ∑ i ∈ range T.sides, extZ x i * extZ x (i + 1) := by
    rw [sum_range_succ']
    simp only [lt_irrefl, if_false, mul_zero, add_zero, Nat.succ_pos, if_true, Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have e : ∑ i ∈ range (T.sides + 1),
      extZ x i * ((T.count i : ℝ) * extZ x i - extZ x (i + 1) - (if 0 < i then extZ x (i - 1) else 0)) =
      ∑ i ∈ range (T.sides + 1), (T.count i : ℝ) * extZ x i ^ 2 -
        ∑ i ∈ range (T.sides + 1), extZ x i * extZ x (i + 1) -
        ∑ i ∈ range (T.sides + 1), extZ x i * (if 0 < i then extZ x (i - 1) else 0) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, s1, s2]
  unfold rowForm
  ring

/-- The ground ray as a vector of `ℝⁿ`. -/
def groundVec (T : Tri) : EuclideanSpace ℝ (Fin (T.sides + 1)) := WithLp.toLp 2 fun i => ground T i

/-- **At least one negative square**: the ground ray. -/
theorem hasNeg_one (T : Tri) : HasNeg (rowOp T) 1 := by
  have hG : groundVec T ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (T.sides + 1)) => v.ofLp 0) h
    simp only [groundVec] at this
    have h0 : ground T ((0 : Fin (T.sides + 1)) : ℕ) = 1 := by simpa using ground_zero T
    rw [WithLp.ofLp_toLp] at this
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at this
    rw [h0] at this
    exact one_ne_zero this
  have hform : form (rowOp T) (groundVec T) = -2 := by
    rw [form_rowOp, ← row_form_ground T]
    exact rowForm_congr T fun j hj => by
      simp [extZ, groundVec, Nat.lt_succ_of_le hj]
  refine ⟨Submodule.span ℝ {groundVec T}, by rw [finrank_span_singleton hG], fun v hv hv0 => ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have ht : t ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
  have := form_smul (rowOp T) t (groundVec T)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at this
  rw [this, hform]
  have : 0 < t ^ 2 := by positivity
  linarith

/-- The functional `x_0 + x_N`. -/
def endSum (T : Tri) : EuclideanSpace ℝ (Fin (T.sides + 1)) →ₗ[ℝ] ℝ where
  toFun u := u.ofLp 0 + u.ofLp (Fin.last T.sides)
  map_add' u v := by simp; ring
  map_smul' a u := by simp; ring

/-- **`N` positive squares**: the hyperplane `x_0 + x_N = 0`. -/
theorem hasPos_sides (T : Tri) : HasPos (rowOp T) T.sides := by
  have hne : (Fin.last T.sides) ≠ (0 : Fin (T.sides + 1)) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    have := T.sides_pos
    omega
  have hsurj : LinearMap.range (endSum T) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨WithLp.toLp 2 (Pi.single 0 r), ?_⟩
    simp [endSum, Pi.single_apply, hne]
  have hrk := LinearMap.finrank_range_add_finrank_ker (endSum T)
  rw [hsurj, finrank_top, finrank_self, finrank_euclideanSpace_fin] at hrk
  refine ⟨LinearMap.ker (endSum T), by omega, fun v hv hv0 => ?_⟩
  rw [LinearMap.mem_ker] at hv
  rw [form_rowOp]
  refine row_form_pos T _ ?_ ?_
  · have h0 : extZ v.ofLp 0 = v.ofLp 0 := by simp [extZ]
    have hN : extZ v.ofLp T.sides = v.ofLp (Fin.last T.sides) := by simp [extZ, Fin.last]
    rw [h0, hN]
    exact hv
  · by_contra hall
    push_neg at hall
    apply hv0
    ext i
    have := hall i (Nat.lt_succ_iff.1 i.isLt)
    rw [extZ_fin] at this
    simpa using this

/-- **Exactly one negative square.** The row of lenses of every triangulation has one negative direction, the ground
ray, and no negative-definite plane (`not_hasNeg_and_hasPos`). -/
theorem tri_index_one (T : Tri) : HasNeg (rowOp T) 1 ∧ ¬ HasNeg (rowOp T) 2 := by
  refine ⟨hasNeg_one T, fun h => not_hasNeg_and_hasPos (rowOp T) 1 ⟨h, ?_⟩⟩
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  exact hasPos_sides T

end RH.LensIndex

#print axioms RH.LensIndex.Tri.fib_bound
#print axioms RH.LensIndex.tri_plucker_le_fib
#print axioms RH.LensIndex.Tri.fib_sharp
#print axioms RH.LensIndex.fib_attained
#print axioms RH.LensIndex.picone
#print axioms RH.LensIndex.weights_sum
#print axioms RH.LensIndex.row_form_ge
#print axioms RH.LensIndex.row_form_ground
#print axioms RH.LensIndex.row_form_pos
#print axioms RH.LensIndex.form_rowOp
#print axioms RH.LensIndex.hasNeg_one
#print axioms RH.LensIndex.hasPos_sides
#print axioms RH.LensIndex.tri_index_one
