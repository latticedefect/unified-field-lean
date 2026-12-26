import Vendor.Whole.Dec26.GrassmannCluster.Seam

/-!
# The `Gr(3, n)` ladder: one gluing rule, period 6

Tom 2026-12-26: "can you go deeper or higher as well you might get your transformation", "Prove it".

The rectangle seed of `Gr(3, b + 4)` is the `2 × b` grid (`grid 2 b`): `b` copies of the `Gr(3, 5)` seed (`A₂`) joined by one
seam. Its all-plus quasi-Cartan form `allPlus (grid 2 b) = 2I + |B|` (for `Gr(3, 8)` it is the `E₈` form `A38` of
`Seam.lean`, `allPlus_grid_2_4`) is, in snake order, the pentadiagonal Toeplitz matrix `penta (2b)` (`grid_snake`), whose
symbol factors: `z⁻² + z⁻¹ + 2 + z + z² = (1 + z + z²)(1 + z⁻²)`. Proved for every size:

* **`penta_eq`**: `penta N = lowG N · upH N + corner N`, the lower triangular Toeplitz matrix of `1 + z + z²` times the upper
  one of `1 + z⁻²` (both of determinant 1, `det_lowG`, `det_upH`) plus the `2 × 2` corner `[[1, 1], [0, 1]]`.
* `lowG_mul_Y2`, `upH_mul_upInv`: their inverses are the power series `1/(1 + z + z²)` (coefficients `αs`, period 3) and
  `1/(1 + z²)` (`βs`, period 4).
* **`det_penta`**: `det (penta N) = det (1 + vtop N · Ccor)`, a `2 × 2` determinant of the sums `sfun` (Sylvester).
* **`det_penta_periodic`**: `det (penta (N + 12)) = det (penta N)` for `N ≥ 2`: over twelve terms the period-3 and period-4
  coefficients cancel (`twelve_terms`). Twelve vertices are six columns, one full turn of the hexagonal factor.
* **`ladder_periodic`**: `det (allPlus (grid 2 (b + 6))) = det (allPlus (grid 2 b))` for every `b ≥ 1`: six more particles
  leave the determinant unchanged. **`ladder_det_mod6`**: for every `b ≥ 1` it is `1, 3, 4, 3, 1, 0` by `b mod 6`
  (`ladder_values`: `Gr(3,5) … Gr(3,10)` give `3, 4, 3, 1, 0, 1`: `A₂, D₄, E₆, E₈`, the elliptic `E₈^(1,1)`, then `1`).
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix Finset

/-- The pentadiagonal Toeplitz matrix of symbol `z⁻² + z⁻¹ + 2 + z + z²`. -/
def penta (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j =>
    if (i : ℕ) = j then 2
    else if (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 2 ∨ (j : ℕ) = i + 2 then 1 else 0

/-- The lower triangular Toeplitz matrix of `1 + z + z²`. -/
def lowG (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => if (j : ℕ) ≤ i ∧ (i : ℕ) ≤ j + 2 then 1 else 0

/-- The upper triangular Toeplitz matrix of `1 + z⁻²`. -/
def upH (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => if (j : ℕ) = i ∨ (j : ℕ) = i + 2 then 1 else 0

/-- The corner `[[1, 1], [0, 1]]` in the top left. -/
def corner (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => if ((i : ℕ) = 0 ∧ (j : ℕ) ≤ 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 1) then 1 else 0

theorem sum_fin_ite_eq (N j : ℕ) (f : ℕ → ℤ) :
    ∑ k : Fin N, (if (k : ℕ) = j then f k else 0) = if j < N then f j else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = j then f k else 0)]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem sum_fin_ite_add_two (N j : ℕ) (f : ℕ → ℤ) :
    ∑ k : Fin N, (if (k : ℕ) + 2 = j then f k else 0) = if 2 ≤ j ∧ j - 2 < N then f (j - 2) else 0 := by
  have h : ∀ k : Fin N, (if (k : ℕ) + 2 = j then f k else 0) =
      if 2 ≤ j then (if (k : ℕ) = j - 2 then f k else 0) else 0 := by
    intro k
    by_cases hj : 2 ≤ j
    · simp only [hj, if_true]
      by_cases hk : (k : ℕ) + 2 = j
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]
    · simp only [hj, if_false]
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  by_cases hj : 2 ≤ j
  · simp only [hj, if_true, true_and]
    exact sum_fin_ite_eq N (j - 2) f
  · simp [hj]

/-- **The factorization**: `penta N = lowG N · upH N + corner N`. -/
theorem penta_eq (N : ℕ) : penta N = lowG N * upH N + corner N := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp only [penta, lowG, upH, corner, of_apply]
  have hk : ∀ k : Fin N,
      (if (k : ℕ) ≤ i ∧ (i : ℕ) ≤ k + 2 then (1 : ℤ) else 0) * (if (j : ℕ) = k ∨ (j : ℕ) = k + 2 then 1 else 0) =
        (if (k : ℕ) = j then (if (k : ℕ) ≤ i ∧ (i : ℕ) ≤ k + 2 then (1 : ℤ) else 0) else 0) +
        (if (k : ℕ) + 2 = j then (if (k : ℕ) ≤ i ∧ (i : ℕ) ≤ k + 2 then (1 : ℤ) else 0) else 0) := by
    intro k
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib,
    sum_fin_ite_eq N j (fun k => if k ≤ i ∧ (i : ℕ) ≤ k + 2 then (1 : ℤ) else 0),
    sum_fin_ite_add_two N j (fun k => if k ≤ i ∧ (i : ℕ) ≤ k + 2 then (1 : ℤ) else 0)]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> omega

/-! ## The inverses: the power series of `1/(1 + z + z²)` (period 3) and `1/(1 + z²)` (period 4) -/

/-- The coefficients of `1/(1 + z + z²) = (1 − z)/(1 − z³)`: `1, −1, 0`, repeating. -/
def αs (m : ℕ) : ℤ := if m % 3 = 0 then 1 else if m % 3 = 1 then -1 else 0

/-- The coefficients of `1/(1 + z²)`: `1, 0, −1, 0`, repeating. -/
def βs (m : ℕ) : ℤ := if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0

/-- The unit columns `e₀, e₁`. -/
def E2 (N : ℕ) : Matrix (Fin N) (Fin 2) ℤ := Matrix.of fun k c => if (k : ℕ) = c then 1 else 0

/-- The first two columns of `lowG⁻¹`. -/
def Y2 (N : ℕ) : Matrix (Fin N) (Fin 2) ℤ := Matrix.of fun k c => if (c : ℕ) ≤ k then αs (k - c) else 0

/-- `upH⁻¹`. -/
def upInv (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i k => if (i : ℕ) ≤ k then βs (k - i) else 0

theorem sum_fin_ite_add (N j d : ℕ) (f : ℕ → ℤ) :
    ∑ k : Fin N, (if (k : ℕ) + d = j then f k else 0) = if d ≤ j ∧ j - d < N then f (j - d) else 0 := by
  have h : ∀ k : Fin N, (if (k : ℕ) + d = j then f k else 0) =
      if d ≤ j then (if (k : ℕ) = j - d then f k else 0) else 0 := by
    intro k
    by_cases hj : d ≤ j
    · simp only [hj, if_true]
      by_cases hk : (k : ℕ) + d = j
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]
    · simp only [hj, if_false]
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  by_cases hj : d ≤ j
  · simp only [hj, if_true, true_and]
    exact sum_fin_ite_eq N (j - d) f
  · simp [hj]

/-- `lowG · Y2 = E2`: `Y2` is the first two columns of `lowG⁻¹`. -/
theorem lowG_mul_Y2 (N : ℕ) : lowG N * Y2 N = E2 N := by
  ext i c
  rw [Matrix.mul_apply]
  simp only [lowG, Y2, E2, of_apply]
  have hk : ∀ k : Fin N,
      (if (k : ℕ) ≤ i ∧ (i : ℕ) ≤ k + 2 then (1 : ℤ) else 0) * (if (c : ℕ) ≤ k then αs (k - c) else 0) =
        (if (k : ℕ) + 0 = i then (if (c : ℕ) ≤ k then αs (k - c) else 0) else 0) +
        (if (k : ℕ) + 1 = i then (if (c : ℕ) ≤ k then αs (k - c) else 0) else 0) +
        (if (k : ℕ) + 2 = i then (if (c : ℕ) ≤ k then αs (k - c) else 0) else 0) := by
    intro k
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fin_ite_add N i 0 (fun k => if (c : ℕ) ≤ k then αs (k - c) else 0),
    sum_fin_ite_add N i 1 (fun k => if (c : ℕ) ≤ k then αs (k - c) else 0),
    sum_fin_ite_add N i 2 (fun k => if (c : ℕ) ≤ k then αs (k - c) else 0)]
  have hi := i.isLt
  have hc := c.isLt
  simp only [αs]
  split_ifs <;> omega

/-- `upH · upInv = 1`. -/
theorem upH_mul_upInv (N : ℕ) : upH N * upInv N = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [upH, upInv, of_apply]
  have hk : ∀ k : Fin N,
      (if (k : ℕ) = i ∨ (k : ℕ) = i + 2 then (1 : ℤ) else 0) * (if (k : ℕ) ≤ j then βs (j - k) else 0) =
        (if (k : ℕ) = i then (if (k : ℕ) ≤ j then βs (j - k) else 0) else 0) +
        (if (k : ℕ) = i + 2 then (if (k : ℕ) ≤ j then βs (j - k) else 0) else 0) := by
    intro k
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib,
    sum_fin_ite_eq N i (fun k => if k ≤ (j : ℕ) then βs (j - k) else 0),
    sum_fin_ite_eq N (i + 2) (fun k => if k ≤ (j : ℕ) then βs (j - k) else 0)]
  rw [Matrix.one_apply]
  have hi := i.isLt
  have hj := j.isLt
  simp only [βs, Fin.ext_iff]
  split_ifs <;> omega

theorem det_lowG (N : ℕ) : (lowG N).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [lowG]
  · intro i j hij
    simp only [lowG, of_apply]
    rw [if_neg]
    simp only [OrderDual.toDual_lt_toDual] at hij
    omega

theorem det_upH (N : ℕ) : (upH N).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [upH]
  · intro i j hij
    simp only [upH, of_apply]
    rw [if_neg]
    simp only [id] at hij
    omega

/-! ## The determinant is a `2 × 2` determinant of periodic sums -/

/-- The corner block `[[1, 1], [0, 1]]`. -/
def Ccor : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem corner_eq (N : ℕ) : corner N = E2 N * Ccor * (E2 N)ᵀ := by
  ext i j
  simp only [corner, E2, Ccor, of_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one]
  split_ifs <;> omega

/-- `V2 = upH⁻¹ lowG⁻¹ E2`: the first two columns of `(lowG · upH)⁻¹`. -/
def V2 (N : ℕ) : Matrix (Fin N) (Fin 2) ℤ := upInv N * Y2 N

theorem LU_mul_V2 (N : ℕ) : lowG N * upH N * V2 N = E2 N := by
  rw [V2, Matrix.mul_assoc, ← Matrix.mul_assoc (upH N), upH_mul_upInv, Matrix.one_mul, lowG_mul_Y2]

/-- The top `2 × 2` block of `V2`. -/
def vtop (N : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := (E2 N)ᵀ * V2 N

/-- **The determinant formula**: `det (penta N) = det (1 + vtop N · Ccor)`. -/
theorem det_penta (N : ℕ) : (penta N).det = (1 + vtop N * Ccor).det := by
  have h : penta N = lowG N * upH N * (1 + V2 N * Ccor * (E2 N)ᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, LU_mul_V2, penta_eq, corner_eq]
  rw [h, Matrix.det_mul, Matrix.det_mul, det_lowG, det_upH, one_mul, one_mul,
    Matrix.det_one_add_mul_comm, vtop, Matrix.mul_assoc]

/-- The sums: `s N a c = Σ_{k < N} [a ≤ k] β(k − a) · [c ≤ k] α(k − c)`. -/
def sfun (N a c : ℕ) : ℤ :=
  ∑ k ∈ Finset.range N, (if a ≤ k then βs (k - a) else 0) * (if c ≤ k then αs (k - c) else 0)

theorem V2_apply (N : ℕ) (k : Fin N) (c : Fin 2) :
    V2 N k c = ∑ x : Fin N, (if (k : ℕ) ≤ x then βs (x - k) else 0) * (if (c : ℕ) ≤ x then αs (x - c) else 0) := by
  simp only [V2, Matrix.mul_apply, upInv, Y2, of_apply]

theorem vtop_apply (N : ℕ) (a c : Fin 2) : vtop N a c = if (a : ℕ) < N then sfun N a c else 0 := by
  simp only [vtop, Matrix.mul_apply, Matrix.transpose_apply, E2, of_apply, V2_apply]
  have h : ∀ k : Fin N, (if (k : ℕ) = a then (1 : ℤ) else 0) *
      (∑ x : Fin N, (if (k : ℕ) ≤ x then βs (x - k) else 0) * (if (c : ℕ) ≤ x then αs (x - c) else 0)) =
      if (k : ℕ) = a then
        (∑ x : Fin N, (if (k : ℕ) ≤ x then βs (x - k) else 0) * (if (c : ℕ) ≤ x then αs (x - c) else 0)) else 0 := by
    intro k
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  rw [sum_fin_ite_eq N a (fun m =>
    ∑ x : Fin N, (if m ≤ x then βs (x - m) else 0) * (if (c : ℕ) ≤ x then αs (x - c) else 0))]
  congr 1
  rw [sfun, Fin.sum_univ_eq_sum_range (fun x =>
    (if (a : ℕ) ≤ x then βs (x - a) else 0) * (if (c : ℕ) ≤ x then αs (x - c) else 0))]

/-- The twelve terms past `N` sum to zero: `β` has period 4, `α` period 3, and over a period of 12 they cancel. -/
theorem twelve_terms (N a c : ℕ) (hN : 2 ≤ N) (ha : a ≤ 1) (hc : c ≤ 1) :
    ∑ t ∈ Finset.range 12, (if a ≤ N + t then βs (N + t - a) else 0) * (if c ≤ N + t then αs (N + t - c) else 0)
      = 0 := by
  have key : ∀ r < 12, ∀ a ≤ 1, ∀ c ≤ 1,
      ∑ t ∈ Finset.range 12, βs (r + t + 2 - a) * αs (r + t + 2 - c) = 0 := by decide
  have hβ : ∀ x, βs (N - 2 + x) = βs ((N - 2) % 12 + x) := by
    intro x; simp only [βs]; split_ifs <;> omega
  have hα : ∀ x, αs (N - 2 + x) = αs ((N - 2) % 12 + x) := by
    intro x; simp only [αs]; split_ifs <;> omega
  rw [← key ((N - 2) % 12) (Nat.mod_lt _ (by norm_num)) a ha c hc]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [if_pos (by omega), if_pos (by omega)]
  have e1 : N + t - a = N - 2 + (t + 2 - a) := by omega
  have e2 : N + t - c = N - 2 + (t + 2 - c) := by omega
  have e3 : (N - 2) % 12 + t + 2 - a = (N - 2) % 12 + (t + 2 - a) := by omega
  have e4 : (N - 2) % 12 + t + 2 - c = (N - 2) % 12 + (t + 2 - c) := by omega
  rw [e1, e2, e3, e4, hβ, hα]

theorem sfun_periodic (N a c : ℕ) (hN : 2 ≤ N) (ha : a ≤ 1) (hc : c ≤ 1) :
    sfun (N + 12) a c = sfun N a c := by
  rw [sfun, Finset.sum_range_add, twelve_terms N a c hN ha hc, add_zero, sfun]

/-- **Period 12**: `det (penta (N + 12)) = det (penta N)` for every `N ≥ 2`. -/
theorem det_penta_periodic (N : ℕ) (hN : 2 ≤ N) : (penta (N + 12)).det = (penta N).det := by
  have h : vtop (N + 12) = vtop N := by
    ext a c
    rw [vtop_apply, vtop_apply, if_pos (by omega), if_pos (by omega)]
    exact sfun_periodic N a c hN (by omega) (by omega)
  rw [det_penta, det_penta, h]

/-- The determinants over one period, on even sizes: `3, 4, 3, 1, 0, 1`. -/
theorem det_penta_values :
    (penta 2).det = 3 ∧ (penta 4).det = 4 ∧ (penta 6).det = 3 ∧ (penta 8).det = 1 ∧ (penta 10).det = 0 ∧
      (penta 12).det = 1 := by
  simp only [det_penta, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, vtop_apply, Ccor,
    Matrix.one_apply]
  decide

/-! ## Every `Gr(3, n)` grid is `penta`, in snake order -/

/-- The all-plus companion `2I + |B|` of an exchange matrix. -/
def allPlus {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 2 else |B i j|

/-- The `Gr(3, 8)` companion of `Seam.lean` is the all-plus one. -/
theorem allPlus_grid_2_4 : allPlus (grid 2 4) = A38 := by decide

/-- Snake order on the `2 × b` grid: position `p` is the vertex `(1, p / 2)` for even `p` and `(0, p / 2)` for odd `p`. -/
def snake (b p : ℕ) : ℕ := if p % 2 = 0 then b + p / 2 else p / 2

/-- Its inverse. -/
def snakeInv (b u : ℕ) : ℕ := if u < b then 2 * u + 1 else 2 * (u - b)

def snakeEquiv (b : ℕ) : Fin (2 * b) ≃ Fin (2 * b) where
  toFun p := ⟨snake b p, by have := p.isLt; simp only [snake]; split_ifs <;> omega⟩
  invFun u := ⟨snakeInv b u, by have := u.isLt; simp only [snakeInv]; split_ifs <;> omega⟩
  left_inv p := by
    have := p.isLt
    ext; simp only [snake, snakeInv]; split_ifs <;> omega
  right_inv u := by
    have := u.isLt
    ext; simp only [snake, snakeInv]; split_ifs <;> omega

theorem snake_div {b p : ℕ} (hp : p < 2 * b) : snake b p / b = if p % 2 = 0 then 1 else 0 := by
  have hb : 0 < b := by omega
  unfold snake
  split_ifs with h
  · rw [Nat.add_comm, Nat.add_div_right _ hb, Nat.div_eq_of_lt (by omega)]
  · exact Nat.div_eq_of_lt (by omega)

theorem snake_mod {b p : ℕ} (hp : p < 2 * b) : snake b p % b = p / 2 := by
  unfold snake
  split_ifs with h
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- **Every `Gr(3, b + 4)` seed is `penta`**: in snake order the all-plus companion of the `2 × b` grid is `penta (2b)`. -/
theorem grid_snake (b : ℕ) : (allPlus (grid 2 b)).submatrix (snakeEquiv b) (snakeEquiv b) = penta (2 * b) := by
  ext p q
  have hp := p.isLt
  have hq := q.isLt
  simp only [submatrix_apply, allPlus, grid, arrow, penta, of_apply, snakeEquiv, Equiv.coe_fn_mk, Fin.ext_iff,
    snake_div hp, snake_div hq, snake_mod hp, snake_mod hq]
  simp only [snake]
  split_ifs <;>
    (try simp only [sub_zero, zero_sub, sub_self, abs_neg, abs_one, abs_zero, false_and, false_or, or_false,
      true_and, zero_add] at *) <;> omega

theorem ladder_det (b : ℕ) : (allPlus (grid 2 b)).det = (penta (2 * b)).det := by
  rw [← grid_snake, Matrix.det_submatrix_equiv_self]

/-! ## The ladder -/

/-- **The period-6 rule**: six more columns (six more particles, `Gr(3, n) → Gr(3, n + 6)`) leave the determinant of the
seed's all-plus form unchanged, for every `b ≥ 1`. -/
theorem ladder_periodic (b : ℕ) (hb : 1 ≤ b) : (allPlus (grid 2 (b + 6))).det = (allPlus (grid 2 b)).det := by
  rw [ladder_det, ladder_det, show 2 * (b + 6) = 2 * b + 12 by ring]
  exact det_penta_periodic (2 * b) (by omega)

/-- One period: `Gr(3, 5), …, Gr(3, 10)` give `3, 4, 3, 1, 0, 1` (`A₂, D₄, E₆, E₈`, the elliptic `E₈^(1,1)`, det 1). -/
theorem ladder_values :
    (allPlus (grid 2 1)).det = 3 ∧ (allPlus (grid 2 2)).det = 4 ∧ (allPlus (grid 2 3)).det = 3 ∧
      (allPlus (grid 2 4)).det = 1 ∧ (allPlus (grid 2 5)).det = 0 ∧ (allPlus (grid 2 6)).det = 1 := by
  simp only [ladder_det]
  exact det_penta_values

/-- The table over one period, by `b mod 6`. -/
def ladderTable (r : ℕ) : ℤ :=
  if r = 0 then 1 else if r = 1 then 3 else if r = 2 then 4 else if r = 3 then 3 else if r = 4 then 1 else 0

/-- **The whole ladder**: for every `b ≥ 1` the determinant is `1, 3, 4, 3, 1, 0` by `b mod 6`. -/
theorem ladder_det_mod6 (b : ℕ) (hb : 1 ≤ b) : (allPlus (grid 2 b)).det = ladderTable (b % 6) := by
  have step : ∀ q r, 1 ≤ r → (allPlus (grid 2 (r + 6 * q))).det = (allPlus (grid 2 r)).det := by
    intro q r hr
    induction q with
    | zero => simp
    | succ q ih => rw [show r + 6 * (q + 1) = (r + 6 * q) + 6 by ring, ladder_periodic _ (by omega), ih]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ladder_values
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ b = (r + 1) + 6 * q :=
    ⟨(b - 1) / 6, (b - 1) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [step q (r + 1) (by omega), show (r + 1 + 6 * q) % 6 = (r + 1) % 6 by omega]
  interval_cases r
  · rw [h1]; norm_num [ladderTable]
  · rw [h2]; norm_num [ladderTable]
  · rw [h3]; norm_num [ladderTable]
  · rw [h4]; norm_num [ladderTable]
  · rw [h5]; norm_num [ladderTable]
  · rw [h6]; norm_num [ladderTable]

end RH.GrassmannCluster
