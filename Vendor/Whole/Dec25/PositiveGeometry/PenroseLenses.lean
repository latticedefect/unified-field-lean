import Vendor.Whole.Dec25.PenroseFocusing.Lens
import Vendor.Whole.Dec25.PenroseTiles.PenroseTiles
import Vendor.Whole.Nov17.YmGapNewer.LadderGap
import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron

/-!
# Every triangulation is a bench of Penrose's lenses

Tom, 2026-12-25: "can you connect with penrose and other things".

A triangulation of a polygon is a cubic tree diagram of `Tr φ³`, a vertex of the associahedron (`Tri`, in `Amplituhedron.lean`). Penrose compared a curved region of space-time
with a lens, and the tree has his benches of lenses as elements of `SL(2)`: `flight s`, a length of empty space, and `lens P`, a thin lens
(`RH.PenroseFocusing`).

* `Tri.count T j`: the number of triangles at the vertex `j`. **`tri_bench`**: put a lens of power `2 − count` at every vertex, with unit gaps. For every triangulation of every
  polygon the bench is `−1`: every ray comes back upside down. A vertex with one triangle is the tree's unit lens, one with two is empty space, one with more spreads the light.
* **`tri_focus`**: a ray that leaves the axis at the first vertex is off the axis, on one side, at every other vertex and back on it after one turn. Penrose's focus, exactly once around.
* `Tri.vec`: the heights of two rays at the vertices, whole numbers: the vector of a new vertex is the sum of the two it is put between (Farey's mediant).
  **`tri_minor_pos`**: they are the columns of a `2 × n` matrix whose ordered minors are all positive: a point of the positive Grassmannian `Gr(2, n)`; `tri_mem_amplituhedron`.
  `dt_succ`: neighbouring minors are `1`.
* **`exists_unique_tri`**: conversely every point of the positive Grassmannian `Gr(2, n)` with whole coordinates and the `n` boundary minors equal to `1` is one triangulation.
  So the cubic tree diagrams are the whole points of that space. (J. Conway and H. Coxeter's friezes, 1973, in this language.)
* `total_power`: the powers of the bench of an `n`-gon add up to `6 − n`; `total_power_eq_excess`: the sign and the size are those of the tree's angle excess of the triangle `(2, 3, n)`,
  zero at the hexagon. Both are Gauss and Bonnet's count.
* **`regular_bench`**: `n` equal lenses with `2 − P = 2 cos(π/n)` also make `−1`; `(2 − P)²` is the tree's ladder number `4 cos²(π/n)`.
  **`golden_bench`**: at `n = 5` the power is `1/φ²`, so Penrose's tiles inflate by the focal length of this lens (`inflate_focal`).

**Triviality check.** `tri_bench` and `exists_unique_tri` are Conway and Coxeter's theorem, not new; the reading of the frieze as Penrose's bench and as the whole points of the
positive Grassmannian is what is joined here. `golden_bench` rests on `2 − φ = φ⁻²`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.PositiveGeometry

open Matrix RH.PenroseFocusing
open scoped MatrixGroups

/-! ## 1. The vectors of a triangulation -/

/-- `det (p, q)`. -/
def dt (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- The vector at the vertex `j`: `u` and `w` at the ends of the base, and at a new vertex the sum of the two it is put between. -/
def Tri.vec : Tri → ℤ × ℤ → ℤ × ℤ → ℕ → ℤ × ℤ
  | .side, u, w, j => if j = 0 then u else w
  | .tri l r, u, w, j => if j ≤ l.sides then l.vec u (u + w) j else r.vec (u + w) w (j - l.sides)

/-- The number of triangles at the vertex `j`. -/
def Tri.count : Tri → ℕ → ℕ
  | .side, _ => 0
  | .tri l r, j => (if j ≤ l.sides then l.count j else 0) + (if l.sides ≤ j then r.count (j - l.sides) else 0) +
      (if j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides then 1 else 0)

theorem Tri.vec_zero : ∀ (T : Tri) (u w : ℤ × ℤ), T.vec u w 0 = u
  | .side, _, _ => rfl
  | .tri l _, u, w => by rw [Tri.vec, if_pos (Nat.zero_le _), l.vec_zero]

theorem Tri.vec_sides : ∀ (T : Tri) (u w : ℤ × ℤ), T.vec u w T.sides = w
  | .side, _, _ => rfl
  | .tri l r, u, w => by
    have := r.sides_pos
    rw [Tri.vec, Tri.sides, if_neg (by omega), Nat.add_sub_cancel_left, r.vec_sides]

theorem Tri.vec_left {l r : Tri} {u w : ℤ × ℤ} {j : ℕ} (h : j ≤ l.sides) : (Tri.tri l r).vec u w j = l.vec u (u + w) j := by
  rw [Tri.vec, if_pos h]

theorem Tri.vec_right {l r : Tri} {u w : ℤ × ℤ} {j : ℕ} (h : l.sides ≤ j) :
    (Tri.tri l r).vec u w j = r.vec (u + w) w (j - l.sides) := by
  rcases h.eq_or_lt with rfl | h
  · rw [Tri.vec_left le_rfl, l.vec_sides, Nat.sub_self, r.vec_zero]
  · rw [Tri.vec, if_neg (by omega)]

/-- Every vector is a nonnegative combination of the two ends. -/
theorem Tri.vec_comb : ∀ (T : Tri) (u w : ℤ × ℤ) (j : ℕ), j ≤ T.sides → ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ T.vec u w j = p • u + q • w ∧
    (j < T.sides → 0 < p) ∧ (0 < j → 0 < q)
  | .side, u, w, j, h => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact ⟨1, 0, by simp [Tri.vec]⟩
    · refine ⟨0, 1, le_rfl, zero_le_one, by simp [Tri.vec, h0.ne'], fun h1 => ?_, fun _ => one_pos⟩
      simp only [Tri.sides] at h1
      omega
  | .tri l r, u, w, j, h => by
    simp only [Tri.sides] at h
    have hl := l.sides_pos
    have hr := r.sides_pos
    by_cases h1 : j < l.sides
    · obtain ⟨p, q, hp, hq, he, h2, h3⟩ := l.vec_comb u (u + w) j h1.le
      refine ⟨p + q, q, by omega, hq, ?_, fun _ => by have := h2 h1; omega, h3⟩
      rw [Tri.vec_left h1.le, he, smul_add, add_smul, add_assoc]
    · have h1 : l.sides ≤ j := not_lt.1 h1
      obtain ⟨p, q, hp, hq, he, h2, h3⟩ := r.vec_comb (u + w) w (j - l.sides) (by omega)
      refine ⟨p, p + q, hp, by omega, ?_, fun h4 => h2 (by simp only [Tri.sides] at h4; omega), fun _ => ?_⟩
      · rw [Tri.vec_right h1, he, smul_add, add_smul, add_assoc]
      · rcases h1.eq_or_lt with h4 | h4
        · have := h2 (by omega); omega
        · have := h3 (by omega); omega

theorem dt_comb (u w : ℤ × ℤ) (p q p' q' : ℤ) : dt (p • u + q • (u + w)) (p' • (u + w) + q' • w) = (p * p' + p * q' + q * q') * dt u w := by
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dt_add_left (u w : ℤ × ℤ) : dt u (u + w) = dt u w := by simp only [dt, Prod.fst_add, Prod.snd_add]; ring

theorem dt_add_right (u w : ℤ × ℤ) : dt (u + w) w = dt u w := by simp only [dt, Prod.fst_add, Prod.snd_add]; ring

/-- **The ordered minors are positive.** -/
theorem Tri.dt_pos : ∀ (T : Tri) (u w : ℤ × ℤ), 0 < dt u w → ∀ i j, i < j → j ≤ T.sides → 0 < dt (T.vec u w i) (T.vec u w j)
  | .side, u, w, h, i, j, hij, hj => by
    simp only [Tri.sides] at hj
    obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    simpa [Tri.vec] using h
  | .tri l r, u, w, h, i, j, hij, hj => by
    simp only [Tri.sides] at hj
    by_cases h1 : j ≤ l.sides
    · rw [Tri.vec_left h1, Tri.vec_left (by omega)]
      exact l.dt_pos u (u + w) (by rwa [dt_add_left]) i j hij h1
    · by_cases h2 : l.sides ≤ i
      · rw [Tri.vec_right h2, Tri.vec_right (by omega)]
        exact r.dt_pos (u + w) w (by rwa [dt_add_right]) _ _ (by omega) (by omega)
      · obtain ⟨p, q, hp, hq, he, h3, _⟩ := l.vec_comb u (u + w) i (by omega)
        obtain ⟨p', q', hp', hq', he', _, h4⟩ := r.vec_comb (u + w) w (j - l.sides) (by omega)
        rw [Tri.vec_left (by omega), Tri.vec_right (by omega), he, he', dt_comb]
        have h5 := h3 (by omega)
        have h6 := h4 (by omega)
        have h7 := mul_pos h5 h6
        exact mul_pos (by nlinarith [mul_nonneg hp hp', mul_nonneg hq hq']) h

/-- **Neighbouring minors are all equal to that of the base.** -/
theorem Tri.dt_succ : ∀ (T : Tri) (u w : ℤ × ℤ) (j : ℕ), j < T.sides → dt (T.vec u w j) (T.vec u w (j + 1)) = dt u w
  | .side, u, w, j, hj => by
    simp only [Tri.sides] at hj
    obtain rfl : j = 0 := by omega
    simp [Tri.vec]
  | .tri l r, u, w, j, hj => by
    simp only [Tri.sides] at hj
    by_cases h1 : j < l.sides
    · rw [Tri.vec_left h1.le, Tri.vec_left h1, l.dt_succ u (u + w) j h1, dt_add_left]
    · rw [Tri.vec_right (by omega), Tri.vec_right (by omega), show j + 1 - l.sides = (j - l.sides) + 1 by omega,
        r.dt_succ (u + w) w _ (by omega), dt_add_right]

/-- At the first vertex. -/
theorem Tri.vec_one : ∀ (T : Tri) (u w : ℤ × ℤ), T.vec u w 1 = (T.count 0 : ℤ) • u + w
  | .side, u, w => by simp [Tri.vec, Tri.count]
  | .tri l r, u, w => by
    have hl := l.sides_pos
    rw [Tri.vec_left hl, l.vec_one, Tri.count, if_pos (Nat.zero_le _), if_neg (by omega), if_pos (Or.inl rfl)]
    push_cast
    rw [add_zero, add_smul, one_smul, add_assoc]

/-- At the last vertex. -/
theorem Tri.vec_last : ∀ (T : Tri) (u w : ℤ × ℤ) (m : ℕ), T.sides = m + 1 → T.vec u w m = (T.count (m + 1) : ℤ) • w + u
  | .side, u, w, m, h => by
    simp only [Tri.sides] at h
    obtain rfl : m = 0 := by omega
    simp [Tri.vec, Tri.count]
  | .tri l r, u, w, m, h => by
    simp only [Tri.sides] at h
    have hr := r.sides_pos
    obtain ⟨m', hm'⟩ : ∃ m', r.sides = m' + 1 := ⟨r.sides - 1, by omega⟩
    rw [Tri.vec_right (by omega), show m - l.sides = m' by omega, r.vec_last _ _ m' hm', Tri.count, if_neg (by omega), if_pos (by omega),
      show m + 1 - l.sides = m' + 1 by omega, if_pos (Or.inr (Or.inr h.symm))]
    push_cast
    rw [zero_add, add_smul, one_smul]
    abel

/-- **At every other vertex the two neighbours add up to the number of triangles times the vector.** -/
theorem Tri.vec_rec : ∀ (T : Tri) (u w : ℤ × ℤ) (j : ℕ), j + 1 < T.sides →
    T.vec u w j + T.vec u w (j + 2) = (T.count (j + 1) : ℤ) • T.vec u w (j + 1)
  | .side, _, _, j, h => by simp only [Tri.sides] at h; omega
  | .tri l r, u, w, j, h => by
    simp only [Tri.sides] at h
    have hl := l.sides_pos
    have hr := r.sides_pos
    rcases lt_trichotomy (j + 1) l.sides with h1 | h1 | h1
    · rw [Tri.vec_left (by omega), Tri.vec_left (by omega), Tri.vec_left (by omega), l.vec_rec u (u + w) j h1, Tri.count, if_pos h1.le,
        if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [Tri.vec_left (by omega), Tri.vec_right (by omega), Tri.vec_left (by omega), l.vec_last u (u + w) j h1.symm,
        show j + 2 - l.sides = 1 by omega, r.vec_one, Tri.count, if_pos (by omega), if_pos (by omega), if_pos (Or.inr (Or.inl h1)),
        show j + 1 - l.sides = 0 by omega, h1, l.vec_sides]
      push_cast
      rw [add_smul, add_smul, one_smul]
      abel
    · obtain ⟨i, rfl⟩ : ∃ i, j = l.sides + i := ⟨j - l.sides, by omega⟩
      have h2 := r.vec_rec (u + w) w i (by omega)
      rw [Tri.vec_right (by omega), Tri.vec_right (by omega), Tri.vec_right (by omega), Tri.count, if_neg (by omega), if_pos (by omega),
        if_neg (by omega), show l.sides + i - l.sides = i by omega, show l.sides + i + 2 - l.sides = i + 2 by omega,
        show l.sides + i + 1 - l.sides = i + 1 by omega, h2, zero_add, add_zero]

/-! ## 2. The bench -/

/-- The bench with a lens of power `2 − a k` at the place `k` and unit gaps, up to the place `k`. -/
def bench (a : ℕ → ℝ) : ℕ → SL(2, ℝ)
  | 0 => 1
  | k + 1 => flight 1 * lens (2 - a k) * bench a k

/-- The bench carries a solution of `H (k + 2) = a k · H (k + 1) − H k`: height `H (k + 1)`, slope `H (k + 1) − H k`. -/
theorem bench_carries {a H : ℕ → ℝ} {K : ℕ} (h : ∀ k < K, H (k + 2) = a k * H (k + 1) - H k) :
    ∀ k ≤ K, (bench a k).1 *ᵥ ![H 1, H 1 - H 0] = ![H (k + 1), H (k + 1) - H k] := by
  intro k
  induction k with
  | zero => intro _; simp [bench]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h k (by omega)
    show ((flight 1).1 * (lens (2 - a k)).1 * (bench a k).1) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, lens_ray, flight_ray]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [h2]; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [h2]; ring_nf

/-- A matrix that turns two independent vectors upside down is `−1`. -/
theorem eq_neg_one_of {g : SL(2, ℝ)} {x y : Fin 2 → ℝ} (hx : g.1 *ᵥ x = -x) (hy : g.1 *ᵥ y = -y) (h : x 0 * y 1 - x 1 * y 0 ≠ 0) : g = -1 := by
  have x0 := congrFun hx 0
  have x1 := congrFun hx 1
  have y0 := congrFun hy 0
  have y1 := congrFun hy 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply] at x0 x1 y0 y1
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  have e00 : g.1 0 0 = -1 := mul_right_cancel₀ h (by linear_combination y 1 * x0 - x 1 * y0)
  have e01 : g.1 0 1 = 0 := mul_right_cancel₀ h (by linear_combination x 0 * y0 - y 0 * x0)
  have e10 : g.1 1 0 = 0 := mul_right_cancel₀ h (by linear_combination y 1 * x1 - x 1 * y1)
  have e11 : g.1 1 1 = -1 := mul_right_cancel₀ h (by linear_combination x 0 * y1 - y 0 * x1)
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using e00
  · simpa using e01
  · simpa using e10
  · simpa using e11

/-- The heights of the two rays of a triangulation, with the place before the first vertex and the place after the last. -/
theorem tri_carries (T : Tri) (u w : ℤ × ℤ) (c : ℤ × ℤ →ₗ[ℤ] ℤ) : ∃ H : ℕ → ℝ, H 0 = -(c w : ℝ) ∧
    (∀ j ≤ T.sides, H (j + 1) = (c (T.vec u w j) : ℝ)) ∧ H (T.sides + 2) = -(c u : ℝ) ∧
    ∀ k < T.sides + 1, H (k + 2) = (T.count k : ℝ) * H (k + 1) - H k := by
  let H : ℕ → ℝ := fun k => if k = 0 then -(c w : ℝ) else if k ≤ T.sides + 1 then (c (T.vec u w (k - 1)) : ℝ) else -(c u : ℝ)
  have hN := T.sides_pos
  have h0 : H 0 = -(c w : ℝ) := by simp [H]
  have h1 : ∀ j ≤ T.sides, H (j + 1) = (c (T.vec u w j) : ℝ) := fun j hj => by simp [H, hj]
  have h2 : H (T.sides + 2) = -(c u : ℝ) := by simp [H]
  refine ⟨H, h0, h1, h2, fun k hk => ?_⟩
  rcases k with _ | k
  · rw [h0, h1 1 hN, h1 0 (Nat.zero_le _), T.vec_one, T.vec_zero, map_add, map_smul, smul_eq_mul]
    push_cast
    ring
  · by_cases h3 : k + 1 < T.sides
    · have h4 := congrArg c (T.vec_rec u w k h3)
      rw [map_add, map_smul, smul_eq_mul] at h4
      have h5 : (c (T.vec u w k) : ℝ) + c (T.vec u w (k + 2)) = T.count (k + 1) * c (T.vec u w (k + 1)) := by exact_mod_cast h4
      rw [h1 (k + 2) (by omega), h1 (k + 1) (by omega), h1 k (by omega)]
      linear_combination h5
    · have h4 : T.sides = k + 1 := by omega
      have h5 := congrArg c (T.vec_last u w k h4)
      rw [map_add, map_smul, smul_eq_mul] at h5
      have h6 : (c (T.vec u w k) : ℝ) = T.count (k + 1) * c w + c u := by exact_mod_cast h5
      have h7 : T.vec u w (k + 1) = w := by rw [← h4]; exact T.vec_sides u w
      rw [show k + 1 + 2 = T.sides + 2 by omega, h2, h1 (k + 1) (by omega), h1 k (by omega), h7, h6]
      ring

/-- The bench of a triangulation. -/
def Tri.bench (T : Tri) : ℕ → SL(2, ℝ) := RH.PositiveGeometry.bench fun j => (T.count j : ℝ)

/-- **Every triangulation is a bench that turns every ray upside down.** A lens of power `2 − (number of triangles)` at each vertex, unit gaps, once around: `−1`. -/
theorem tri_bench (T : Tri) : T.bench (T.sides + 1) = -1 := by
  have key : ∀ c : ℤ × ℤ →ₗ[ℤ] ℤ, (T.bench (T.sides + 1)).1 *ᵥ ![(c (1, 0) : ℝ), (c (1, 0) : ℝ) + c (0, 1)] =
      -![(c (1, 0) : ℝ), (c (1, 0) : ℝ) + c (0, 1)] := by
    intro c
    obtain ⟨H, h0, h1, h2, h3⟩ := tri_carries T (1, 0) (0, 1) c
    have h4 := bench_carries h3 (T.sides + 1) le_rfl
    have h5 : H 1 = (c (1, 0) : ℝ) := by rw [h1 0 (Nat.zero_le _), T.vec_zero]
    have h6 : H (T.sides + 1) = (c (0, 1) : ℝ) := by rw [h1 _ le_rfl, T.vec_sides]
    rw [h5, h0, sub_neg_eq_add, show T.sides + 1 + 1 = T.sides + 2 from rfl, h2, h6] at h4
    rw [Tri.bench, h4]
    ext i
    fin_cases i
    · simp
    · simp; ring
  have k1 := key (LinearMap.fst ℤ ℤ ℤ)
  have k2 := key (LinearMap.snd ℤ ℤ ℤ)
  exact eq_neg_one_of k1 k2 (by simp)

/-- **The light comes back to the axis exactly once around.** A ray that leaves the axis at the first vertex with slope `1` is off it, on one side, at every other vertex, and on it
again after the last. -/
theorem tri_focus (T : Tri) : (∀ j, 0 < j → j ≤ T.sides → 0 < ((T.bench j).1 *ᵥ ![0, 1]) 0) ∧ ((T.bench (T.sides + 1)).1 *ᵥ ![0, 1]) 0 = 0 := by
  obtain ⟨H, h0, h1, h2, h3⟩ := tri_carries T (1, 0) (0, 1) (LinearMap.snd ℤ ℤ ℤ)
  have h5 : H 1 = 0 := by rw [h1 0 (Nat.zero_le _), T.vec_zero]; simp
  have h4 : ∀ k ≤ T.sides + 1, (T.bench k).1 *ᵥ ![0, 1] = ![H (k + 1), H (k + 1) - H k] := by
    intro k hk
    have := bench_carries h3 k hk
    rw [h5, h0] at this
    simpa [Tri.bench] using this
  refine ⟨fun j hj hjs => ?_, ?_⟩
  · rw [h4 j (by omega)]
    have h6 := T.dt_pos (1, 0) (0, 1) (by simp [dt]) 0 j hj hjs
    rw [T.vec_zero] at h6
    simp only [dt, one_mul, zero_mul, sub_zero] at h6
    show 0 < H (j + 1)
    rw [h1 j hjs]
    exact_mod_cast h6
  · rw [h4 _ le_rfl]
    show H (T.sides + 2) = 0
    rw [h2]
    simp

/-! ## 3. A point of the positive Grassmannian -/

/-- The vectors of a triangulation as the columns of a `2 × n` matrix. -/
def Tri.mat (T : Tri) : Matrix (Fin 2) (Fin (T.sides + 1)) ℝ :=
  Matrix.of ![fun j => ((T.vec (1, 0) (0, 1) j).1 : ℝ), fun j => ((T.vec (1, 0) (0, 1) j).2 : ℝ)]

/-- **A triangulation is a point of the positive Grassmannian**: every ordered `2 × 2` minor is positive. -/
theorem tri_minor_pos (T : Tri) (g : Fin 2 → Fin (T.sides + 1)) (hg : StrictMono g) : 0 < RH.GrassmannJoin.minor T.mat g := by
  have h := T.dt_pos (1, 0) (0, 1) (by simp [dt]) (g 0) (g 1) (hg (by decide)) (by have := (g 1).2; omega)
  have e : RH.GrassmannJoin.minor T.mat g = ((dt (T.vec (1, 0) (0, 1) (g 0)) (T.vec (1, 0) (0, 1) (g 1)) : ℤ) : ℝ) := by
    rw [RH.GrassmannJoin.minor, Matrix.det_fin_two]
    simp [Tri.mat, dt]
    ring
  rw [e]
  exact_mod_cast h

/-- So it gives a point of the amplituhedron with `k = 2`, for any external data. -/
theorem tri_mem_amplituhedron (T : Tri) {m : ℕ} (Z : Matrix (Fin (T.sides + 1)) (Fin (2 + m)) ℝ) :
    Submodule.span ℝ (Set.range fun i => (T.mat * Z) i) ∈ amplituhedron 2 m Z := by
  have h : 2 ≤ T.sides + 1 := by have := T.sides_pos; omega
  exact ⟨T.mat, fun g hg => (tri_minor_pos T g hg).le, ⟨Fin.castLE h, Fin.strictMono_castLE h, tri_minor_pos T _ (Fin.strictMono_castLE h)⟩, rfl⟩

/-- Cramer's rule in the plane. -/
theorem cramer {u w : ℤ × ℤ} (h : dt u w = 1) (x : ℤ × ℤ) : x = dt x w • u + dt u x • w := by
  unfold dt at h ⊢
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-x.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-x.2) * h

/-- **Every whole point of the positive Grassmannian with unit boundary minors is a triangulation.** -/
theorem exists_tri : ∀ (N : ℕ) (v : ℕ → ℤ × ℤ), 1 ≤ N → (∀ j < N, dt (v j) (v (j + 1)) = 1) → dt (v 0) (v N) = 1 →
    (∀ i j, i < j → j ≤ N → 0 < dt (v i) (v j)) → ∃ T : Tri, T.sides = N ∧ ∀ j ≤ N, v j = T.vec (v 0) (v N) j := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v hN h1 h0 hpos
    rcases hN.eq_or_lt with rfl | hN2
    · refine ⟨.side, rfl, fun j hj => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rfl
      · obtain rfl : j = 1 := by omega
        rfl
    -- the first vertex at which the two coordinates cross
    have hex : ∃ j, 1 ≤ j ∧ j < N ∧ dt (v j) (v N) ≤ dt (v 0) (v j) := by
      refine ⟨N - 1, by omega, by omega, ?_⟩
      have h2 := h1 (N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega] at h2
      rw [h2]
      exact hpos 0 (N - 1) (by omega) (by omega)
    classical
    obtain ⟨hm1, hmN, hm⟩ := Nat.find_spec hex
    have hmin := fun j => Nat.find_min hex (m := j)
    generalize Nat.find hex = m at hm1 hmN hm hmin
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    -- the coordinates before and at the crossing
    have hq : 0 ≤ dt (v 0) (v i) := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp only [dt]; linarith [mul_comm (v 0).1 (v 0).2]
      · exact (hpos 0 i h (by omega)).le
    have hpq : dt (v 0) (v i) + 1 ≤ dt (v i) (v N) := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [h0]; simp only [dt]; linarith [mul_comm (v 0).1 (v 0).2]
      · by_contra h2
        exact hmin i (Nat.lt_succ_self i) ⟨h, by omega, by omega⟩
    have hP : 0 < dt (v (i + 1)) (v N) := hpos (i + 1) N hmN le_rfl
    have hstep : dt (v i) (v N) * dt (v 0) (v (i + 1)) - dt (v 0) (v i) * dt (v (i + 1)) (v N) = 1 := by
      have h2 := h1 i (by omega)
      have e : dt (v i) (v N) * dt (v 0) (v (i + 1)) - dt (v 0) (v i) * dt (v (i + 1)) (v N) = dt (v 0) (v N) * dt (v i) (v (i + 1)) := by
        simp only [dt]; ring
      rw [e, h0, h2, one_mul]
    have hQ1 : dt (v 0) (v (i + 1)) = 1 := by nlinarith
    have hP1 : dt (v (i + 1)) (v N) = 1 := by omega
    have hmid : v (i + 1) = v 0 + v N := by
      have := cramer h0 (v (i + 1))
      rwa [hP1, hQ1, one_smul, one_smul] at this
    obtain ⟨l, hl, hl'⟩ := ih (i + 1) hmN v (by omega) (fun j hj => h1 j (by omega)) hQ1 fun a b hab hb => hpos a b hab (by omega)
    obtain ⟨r, hr, hr'⟩ := ih (N - (i + 1)) (by omega) (fun j => v (i + 1 + j)) (by omega)
      (fun j hj => h1 (i + 1 + j) (by omega)) (by simp only [add_zero]; rw [show i + 1 + (N - (i + 1)) = N by omega]; exact hP1)
      fun a b hab hb => hpos _ _ (by omega) (by omega)
    refine ⟨.tri l r, by simp only [Tri.sides, hl, hr]; omega, fun j hj => ?_⟩
    by_cases h2 : j ≤ i + 1
    · rw [Tri.vec_left (by omega), ← hmid]
      exact hl' j h2
    · have h3 := hr' (j - (i + 1)) (by omega)
      simp only [add_zero] at h3
      rw [show i + 1 + (j - (i + 1)) = j by omega, show i + 1 + (N - (i + 1)) = N by omega] at h3
      rw [Tri.vec_right (by omega), hl, ← hmid]
      exact h3

/-- The vectors determine the triangulation. -/
theorem Tri.vec_injective : ∀ (T T' : Tri) (u w : ℤ × ℤ), 0 < dt u w → T.sides = T'.sides → (∀ j ≤ T.sides, T.vec u w j = T'.vec u w j) → T = T'
  | .side, .side, _, _, _, _, _ => rfl
  | .side, .tri l r, _, _, _, hs, _ => by
    have := l.sides_pos; have := r.sides_pos; simp only [Tri.sides] at hs; omega
  | .tri l r, .side, _, _, _, hs, _ => by
    have := l.sides_pos; have := r.sides_pos; simp only [Tri.sides] at hs; omega
  | .tri l r, .tri l' r', u, w, h, hs, hv => by
    have hl := l.sides_pos; have hr := r.sides_pos; have hl' := l'.sides_pos; have hr' := r'.sides_pos
    have hs' := hs
    simp only [Tri.sides] at hs' hv
    have hself : ∀ x : ℤ × ℤ, dt x x = 0 := fun x => by simp only [dt]; ring
    have e : (Tri.tri l r).vec u w l.sides = (Tri.tri l r).vec u w l'.sides := by
      rw [Tri.vec_left le_rfl, l.vec_sides, hv l'.sides (by omega), Tri.vec_left le_rfl, l'.vec_sides]
    have hls : l.sides = l'.sides := by
      rcases lt_trichotomy l.sides l'.sides with h1 | h1 | h1
      · have := (Tri.tri l r).dt_pos u w h _ _ h1 (by simp only [Tri.sides]; omega)
        rw [e, hself] at this
        exact absurd this (lt_irrefl _)
      · exact h1
      · have := (Tri.tri l r).dt_pos u w h _ _ h1 (by simp only [Tri.sides]; omega)
        rw [← e, hself] at this
        exact absurd this (lt_irrefl _)
    have h1 : l = l' := l.vec_injective l' u (u + w) (by rwa [dt_add_left]) hls fun j hj => by
      have := hv j (by omega)
      rwa [Tri.vec_left hj, Tri.vec_left (by omega)] at this
    have h2 : r = r' := r.vec_injective r' (u + w) w (by rwa [dt_add_right]) (by omega) fun j hj => by
      have := hv (l.sides + j) (by omega)
      rwa [Tri.vec_right (by omega), Tri.vec_right (by omega), hls, Nat.add_sub_cancel_left] at this
    rw [h1, h2]

/-- **The cubic tree diagrams are the whole points of the positive Grassmannian `Gr(2, n)` with unit boundary minors**, each point one triangulation. -/
theorem exists_unique_tri {N : ℕ} (hN : 1 ≤ N) (v : ℕ → ℤ × ℤ) (h1 : ∀ j < N, dt (v j) (v (j + 1)) = 1) (h0 : dt (v 0) (v N) = 1)
    (hpos : ∀ i j, i < j → j ≤ N → 0 < dt (v i) (v j)) : ∃! T : Tri, T.sides = N ∧ ∀ j ≤ N, v j = T.vec (v 0) (v N) j := by
  obtain ⟨T, hT, hv⟩ := exists_tri N v hN h1 h0 hpos
  refine ⟨T, ⟨hT, hv⟩, fun T' ⟨hT', hv'⟩ => ?_⟩
  exact T'.vec_injective T _ _ (by rw [h0]; exact one_pos) (hT'.trans hT.symm) fun j hj => by
    rw [← hv' j (by omega), ← hv j (by omega)]

/-! ## 4. The total power -/

theorem Tri.sum_count : ∀ T : Tri, ∑ j ∈ Finset.range (T.sides + 1), (T.count j : ℤ) = 3 * (T.sides : ℤ) - 3
  | .side => by simp [Tri.count, Tri.sides]
  | .tri l r => by
    have hl := l.sides_pos
    have hr := r.sides_pos
    have h1 := l.sum_count
    have h2 := r.sum_count
    have e : ∀ j, (((Tri.tri l r).count j : ℕ) : ℤ) = (if j ≤ l.sides then (l.count j : ℤ) else 0) +
        (if l.sides ≤ j then (r.count (j - l.sides) : ℤ) else 0) + (if j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides then 1 else 0) := by
      intro j; rw [Tri.count]; push_cast; rfl
    have s1 : ∑ j ∈ Finset.range (l.sides + r.sides + 1), (if j ≤ l.sides then (l.count j : ℤ) else 0) = 3 * (l.sides : ℤ) - 3 := by
      rw [← h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have s2 : ∑ j ∈ Finset.range (l.sides + r.sides + 1), (if l.sides ≤ j then (r.count (j - l.sides) : ℤ) else 0) = 3 * (r.sides : ℤ) - 3 := by
      rw [← h2, add_assoc, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range l.sides), zero_add]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · intro j hj
        exact if_neg (not_le.2 (Finset.mem_range.1 hj))
    have s3 : ∑ j ∈ Finset.range (l.sides + r.sides + 1), (if j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides then (1 : ℤ) else 0) = 3 := by
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.range (l.sides + r.sides + 1)).filter
        (fun j => j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides) = {0, l.sides, l.sides + r.sides} from ?_]
      · rw [Finset.card_eq_three.2 ⟨0, l.sides, l.sides + r.sides, by omega, by omega, by omega, rfl⟩]
        rfl
      · ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [Tri.sides]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2, s3]
    push_cast
    ring

/-- **The powers of the bench of an `n`-gon add up to `6 − n`**, whatever the triangulation. -/
theorem total_power (T : Tri) : ∑ j ∈ Finset.range (T.sides + 1), (2 - (T.count j : ℝ)) = 6 - ((T.sides + 1 : ℕ) : ℝ) := by
  have h : ∑ j ∈ Finset.range (T.sides + 1), (T.count j : ℝ) = 3 * (T.sides : ℝ) - 3 := by exact_mod_cast T.sum_count
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The total power is the tree's angle excess of the triangle `(2, 3, n)`, in the unit `π/(6n)`: positive below the hexagon, zero there, negative beyond. -/
theorem total_power_eq_excess (T : Tri) : LadderGap.excess (T.sides + 1) =
    Real.pi / (6 * ((T.sides + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (T.sides + 1), (2 - (T.count j : ℝ)) := by
  rw [total_power, LadderGap.excess_eq (Nat.succ_ne_zero _)]
  ring

/-! ## 5. Equal lenses, and Penrose's tiles -/

/-- **`n` equal lenses with `2 − P = 2 cos(π/n)` turn every ray upside down.** -/
theorem regular_bench {n : ℕ} (hn : 2 ≤ n) : bench (fun _ => 2 * Real.cos (Real.pi / n)) n = -1 := by
  set θ := Real.pi / n with hθ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnθ : (n : ℝ) * θ = Real.pi := by rw [hθ]; field_simp
  have hsin : 0 < Real.sin θ := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn0) (div_lt_self Real.pi_pos ?_)
    exact_mod_cast (by omega : 1 < n)
  have e1 : ∀ k < n, Real.sin (((k + 2 : ℕ) : ℝ) * θ) = 2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
    intro k _
    push_cast
    have h1 : ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ := by ring
    have h2 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have e2 : ∀ k < n, Real.cos (((k + 2 : ℕ) : ℝ) * θ) = 2 * Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) - Real.cos ((k : ℝ) * θ) := by
    intro k _
    push_cast
    have h1 : ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ := by ring
    have h2 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  have b1 := bench_carries (H := fun k => Real.sin ((k : ℝ) * θ)) e1 n le_rfl
  have b2 := bench_carries (H := fun k => Real.cos ((k : ℝ) * θ)) e2 n le_rfl
  have h3 : (((n + 1 : ℕ) : ℝ)) * θ = θ + Real.pi := by push_cast; linear_combination hnθ
  simp only [h3, hnθ, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi, Real.sin_add_pi,
    Real.cos_add_pi, sub_zero] at b1 b2
  refine eq_neg_one_of (x := ![Real.sin θ, Real.sin θ]) (y := ![Real.cos θ, Real.cos θ - 1]) ?_ ?_ ?_
  · rw [b1]; ext i; fin_cases i <;> simp
  · rw [b2]; ext i; fin_cases i
    · simp
    · simp; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : Real.sin θ * (Real.cos θ - 1) - Real.sin θ * Real.cos θ = -Real.sin θ := by ring
    rw [this]
    exact neg_ne_zero.2 hsin.ne'

/-- The square of `2 − P` is the ladder number `4 cos²(π/n)`. -/
theorem regular_sq (n : ℕ) : (2 * Real.cos (Real.pi / n)) ^ 2 = RH.HornWick.Cusp.ladderS n := by
  rw [RH.HornWick.Cusp.ladderS]; ring

theorem two_cos_fifth : 2 * Real.cos (Real.pi / (5 : ℕ)) = Real.goldenRatio := by
  push_cast
  rw [Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- `2 − φ = 1/φ²`. -/
theorem golden_power : 2 - Real.goldenRatio = (Real.goldenRatio ^ 2)⁻¹ := by
  have h := Real.goldenRatio_sq
  refine eq_inv_of_mul_eq_one_left ?_
  rw [h]
  linear_combination -h

/-- **Five lenses of power `1/φ²`** at unit distances turn every ray upside down. -/
theorem golden_bench : bench (fun _ => Real.goldenRatio) 5 = -1 := by
  have h := regular_bench (n := 5) (by norm_num)
  rwa [two_cos_fifth] at h

/-- **Penrose's tiles inflate by the focal length of that lens.** -/
theorem inflate_focal : (RH.PenroseTiles.inflate : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![Real.goldenRatio, 1] =
    (2 - Real.goldenRatio)⁻¹ • ![Real.goldenRatio, 1] := by
  rw [golden_power, inv_inv]
  exact RH.PenroseTiles.inflate_eigen

end RH.PositiveGeometry

#print axioms RH.PositiveGeometry.tri_bench
#print axioms RH.PositiveGeometry.tri_focus
#print axioms RH.PositiveGeometry.tri_minor_pos
#print axioms RH.PositiveGeometry.exists_unique_tri
#print axioms RH.PositiveGeometry.total_power_eq_excess
#print axioms RH.PositiveGeometry.regular_bench
#print axioms RH.PositiveGeometry.golden_bench
#print axioms RH.PositiveGeometry.inflate_focal
