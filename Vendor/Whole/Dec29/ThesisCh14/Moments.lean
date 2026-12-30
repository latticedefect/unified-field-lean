import Mathlib

/-!
# The walk side of the Hecke gap: moments bound the cusp norm from below

Tom, 2026-12-29: "that is the whole fucking reason I asked you to read the chapter to get ideas for us to close gaps". Thesis
chapter 14, §14.4 (addendum of 2026-11-16): the Hecke gap is pinned between Deligne's bound from below and the positivity of
walk counts from above, "the number of closed walks on the graph is at least the number on the tree" (Alon–Boppana); the
chapter computed the crudest form, one moment. This file proves that side for any matrix that is self-adjoint for a mass
vector and has constant row sums, at every moment.

* `CuspBound m A c`: `‖A u‖²_m ≤ c ‖u‖²_m` for every `u` of mass zero (`Σ mᵢ uᵢ = 0`). For a half-step family with
  `c = 4q` this is its Ramanujan form.
* **`hs_identity`**: with `M = Σ m`, summing `‖A (eᵢ − (mᵢ/M)·1)‖²_m / mᵢ` over the basis gives `tr(A²) − r²`;
  **`proj_identity`**: the same sum of `‖eᵢ − (mᵢ/M)·1‖²_m / mᵢ` is `n − 1`.
* **`moment_le`**: `CuspBound m A c` forces `tr(A²) − r² ≤ c (n − 1)`.
* `pow_balance`, `pow_row`, `mass_zero_mulVec`, **`cuspBound_pow`**: `A^k` is again balanced with row sums `r^k`, keeps mass zero,
  and `CuspBound m A c → CuspBound m (A^k) (c^k)`. **`moment_le_pow`**: `tr(A^{2k}) − r^{2k} ≤ c^k (n − 1)`.
* **`trace_sq_ge`**: if the entries are natural numbers, `tr(A²) ≥ n r`, because an edge `i → j` forces an edge `j → i` (the
  masses are positive). **`walk_bound`**: so every `c` with `CuspBound m A c` has `r (n − r) ≤ c (n − 1)`.

**Triviality.** `moment_le` is the Hilbert–Schmidt norm of `A` on the mass-zero space written in the standard basis; nothing
beyond `m`-self-adjointness and the row sum is used. `walk_bound` is the one-moment Alon–Boppana bound: it pins the cusp norm
to `[r(n − r)/(n − 1), 4q]`, whose lower end tends to `r = q + 1`, not to `4q`. Reaching `4q` as `n` grows needs the closed-walk
count of the tree at every length (`moment_le_pow` takes any such count), which is not proved here.
-/

set_option autoImplicit false

namespace RH.ThesisCh14

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖A u‖²_m ≤ c ‖u‖²_m` on every vector of mass zero. -/
def CuspBound (m : ι → ℝ) (A : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ u : ι → ℝ, ∑ i, m i * u i = 0 → ∑ i, m i * (A *ᵥ u) i ^ 2 ≤ c * ∑ i, m i * u i ^ 2

section Identities

variable (m : ι → ℝ) (A : Matrix ι ι ℝ) (r : ℝ)

/-- The projected basis vector `eᵢ − (mᵢ/M)·1` has mass zero. -/
theorem proj_mass_zero (hM : (∑ l, m l) ≠ 0) (i : ι) :
    ∑ k, m k * ((if k = i then (1 : ℝ) else 0) - m i / ∑ l, m l) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.sum_mul]
  field_simp
  ring

/-- `A` on the projected basis vector. -/
theorem mulVec_proj (hrow : ∀ i, ∑ j, A i j = r) (i k : ι) :
    (A *ᵥ fun j => (if j = i then (1 : ℝ) else 0) - m i / ∑ l, m l) k = A k i - m i / (∑ l, m l) * r := by
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.sum_mul, hrow k]
  ring

/-- **The Hilbert–Schmidt identity**: `Σᵢ ‖A (eᵢ − (mᵢ/M)·1)‖²_m / mᵢ = tr(A²) − r²`. -/
theorem hs_identity [Nonempty ι] (hm : ∀ i, 0 < m i) (hbal : ∀ i j, m i * A i j = m j * A j i)
    (hrow : ∀ i, ∑ j, A i j = r) :
    ∑ i, (m i)⁻¹ * ∑ k, m k * (A k i - m i / (∑ l, m l) * r) ^ 2 = (A * A).trace - r ^ 2 := by
  have hM : 0 < ∑ l, m l := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  set M := ∑ l, m l with hMdef
  have key : ∀ i, (m i)⁻¹ * ∑ k, m k * (A k i - m i / M * r) ^ 2 = ∑ k, A i k * A k i - m i / M * r ^ 2 := by
    intro i
    have hmi := (hm i).ne'
    have h1 : ∑ k, m k * A k i = m i * r := by
      rw [← hrow i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hbal k i
    have h2 : ∀ k, m k * A k i ^ 2 = m i * (A i k * A k i) := fun k => by
      calc m k * A k i ^ 2 = (m k * A k i) * A k i := by ring
        _ = (m i * A i k) * A k i := by rw [hbal k i]
        _ = m i * (A i k * A k i) := by ring
    have expand : ∑ k, m k * (A k i - m i / M * r) ^ 2
        = ∑ k, m k * A k i ^ 2 - 2 * (m i / M * r) * ∑ k, m k * A k i + (m i / M * r) ^ 2 * M := by
      rw [hMdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [expand, h1, Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum]
    field_simp
    ring
  have htr : (A * A).trace = ∑ i, ∑ k, A i k * A k i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hr : ∑ i, m i / M * r ^ 2 = r ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← hMdef, div_self hM.ne', one_mul]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, hr, htr]

/-- **The projected basis has total weighted norm `n − 1`.** -/
theorem proj_identity [Nonempty ι] (hm : ∀ i, 0 < m i) :
    ∑ i, (m i)⁻¹ * ∑ k, m k * ((if k = i then (1 : ℝ) else 0) - m i / ∑ l, m l) ^ 2 = (Fintype.card ι : ℝ) - 1 := by
  have hM : 0 < ∑ l, m l := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  set M := ∑ l, m l with hMdef
  have key : ∀ i, (m i)⁻¹ * ∑ k, m k * ((if k = i then (1 : ℝ) else 0) - m i / M) ^ 2 = 1 - m i / M := by
    intro i
    have hmi := (hm i).ne'
    have e : ∀ k, m k * ((if k = i then (1 : ℝ) else 0) - m i / M) ^ 2
        = (if k = i then m k else 0) * (1 - 2 * (m i / M)) + m k * (m i / M) ^ 2 := by
      intro k
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, ← hMdef]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, ← Finset.sum_div, ← hMdef, div_self hM.ne']
  simp

end Identities

variable {m : ι → ℝ} {A : Matrix ι ι ℝ} {r : ℝ}

/-- **One moment**: a cusp bound `c` forces `tr(A²) − r² ≤ c (n − 1)`. -/
theorem moment_le [Nonempty ι] (hm : ∀ i, 0 < m i) (hbal : ∀ i j, m i * A i j = m j * A j i)
    (hrow : ∀ i, ∑ j, A i j = r) {c : ℝ} (hc : CuspBound m A c) :
    (A * A).trace - r ^ 2 ≤ c * ((Fintype.card ι : ℝ) - 1) := by
  have hM : 0 < ∑ l, m l := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  rw [← hs_identity m A r hm hbal hrow, ← proj_identity m hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hc _ (proj_mass_zero m hM.ne' i)
  simp only [mulVec_proj m A r hrow i] at h
  calc (m i)⁻¹ * ∑ k, m k * (A k i - m i / (∑ l, m l) * r) ^ 2
      ≤ (m i)⁻¹ * (c * ∑ k, m k * ((if k = i then (1 : ℝ) else 0) - m i / ∑ l, m l) ^ 2) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hm i).le)
    _ = c * ((m i)⁻¹ * ∑ k, m k * ((if k = i then (1 : ℝ) else 0) - m i / ∑ l, m l) ^ 2) := by ring

/-- `A` keeps mass zero. -/
theorem mass_zero_mulVec (hbal : ∀ i j, m i * A i j = m j * A j i) (hrow : ∀ i, ∑ j, A i j = r) {u : ι → ℝ}
    (hu : ∑ i, m i * u i = 0) : ∑ i, m i * (A *ᵥ u) i = 0 := by
  have : ∑ i, m i * (A *ᵥ u) i = ∑ j, r * (m j * u j) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i, m i * (A i j * u j) = ∑ i, (m i * A i j) * u j := Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (m j * A j i) * u j := Finset.sum_congr rfl fun i _ => by rw [hbal i j]
      _ = (∑ i, A j i) * (m j * u j) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = r * (m j * u j) := by rw [hrow j]
  rw [this, ← Finset.mul_sum, hu, mul_zero]

/-- Powers stay balanced. -/
theorem pow_balance (hbal : ∀ i j, m i * A i j = m j * A j i) (k : ℕ) :
    ∀ i j, m i * (A ^ k) i j = m j * (A ^ k) j i := by
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [pow_zero, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  | succ k ih =>
    intro i j
    have L : (A ^ (k + 1)) i j = ∑ l, (A ^ k) i l * A l j := by rw [pow_succ, Matrix.mul_apply]
    have R : (A ^ (k + 1)) j i = ∑ l, A j l * (A ^ k) l i := by rw [pow_succ', Matrix.mul_apply]
    rw [L, R, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc m i * ((A ^ k) i l * A l j) = (m i * (A ^ k) i l) * A l j := by ring
      _ = (m l * (A ^ k) l i) * A l j := by rw [ih i l]
      _ = (A ^ k) l i * (m l * A l j) := by ring
      _ = (A ^ k) l i * (m j * A j l) := by rw [hbal l j]
      _ = m j * (A j l * (A ^ k) l i) := by ring

/-- Powers have row sums `r^k`. -/
theorem pow_row (hrow : ∀ i, ∑ j, A i j = r) (k : ℕ) : ∀ i, ∑ j, (A ^ k) i j = r ^ k := by
  induction k with
  | zero => intro i; simp [Matrix.one_apply]
  | succ k ih =>
    intro i
    have e : ∀ j, (A ^ (k + 1)) i j = ∑ l, A i l * (A ^ k) l j := fun j => by rw [pow_succ', Matrix.mul_apply]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, ← Finset.sum_mul, hrow i, pow_succ']

/-- **The cusp bound passes to powers**: `CuspBound m A c → CuspBound m (A^k) (c^k)`. -/
theorem cuspBound_pow (hbal : ∀ i j, m i * A i j = m j * A j i) (hrow : ∀ i, ∑ j, A i j = r) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : CuspBound m A c) (k : ℕ) : CuspBound m (A ^ k) (c ^ k) := by
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    have hk : ∑ i, m i * ((A ^ k) *ᵥ u) i = 0 := mass_zero_mulVec (pow_balance hbal k) (pow_row hrow k) hu
    have h1 := hc _ hk
    have h2 := ih u hu
    rw [show A ^ (k + 1) = A * A ^ k from pow_succ' A k, ← Matrix.mulVec_mulVec]
    calc ∑ i, m i * (A *ᵥ ((A ^ k) *ᵥ u)) i ^ 2 ≤ c * ∑ i, m i * ((A ^ k) *ᵥ u) i ^ 2 := h1
      _ ≤ c * (c ^ k * ∑ i, m i * u i ^ 2) := mul_le_mul_of_nonneg_left h2 hc0
      _ = c ^ (k + 1) * ∑ i, m i * u i ^ 2 := by ring

/-- **Every moment**: a cusp bound `c ≥ 0` forces `tr(A^{2k}) − r^{2k} ≤ c^k (n − 1)`. -/
theorem moment_le_pow [Nonempty ι] (hm : ∀ i, 0 < m i) (hbal : ∀ i j, m i * A i j = m j * A j i)
    (hrow : ∀ i, ∑ j, A i j = r) {c : ℝ} (hc0 : 0 ≤ c) (hc : CuspBound m A c) (k : ℕ) :
    (A ^ (2 * k)).trace - r ^ (2 * k) ≤ c ^ k * ((Fintype.card ι : ℝ) - 1) := by
  have h := moment_le (A := A ^ k) (r := r ^ k) hm (pow_balance hbal k) (pow_row hrow k)
    (cuspBound_pow hbal hrow hc0 hc k)
  rwa [← pow_add, ← two_mul, ← pow_mul, mul_comm k 2] at h

/-- A matrix of natural numbers, as a real matrix. -/
def natMat (a : ι → ι → ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (a i j : ℝ)

/-- **Closed walks of length 2**: with natural-number entries, `tr(A²) ≥ n r`, since an edge `i → j` forces `j → i`. -/
theorem trace_sq_ge [Nonempty ι] (hm : ∀ i, 0 < m i) (a : ι → ι → ℕ)
    (hbal : ∀ i j, m i * (a i j : ℝ) = m j * (a j i : ℝ)) (hrow : ∀ i, ∑ j, (a i j : ℝ) = r) :
    (Fintype.card ι : ℝ) * r ≤ (natMat a * natMat a).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, natMat, Matrix.of_apply]
  have hi : ∀ i, r ≤ ∑ j, (a i j : ℝ) * (a j i : ℝ) := by
    intro i
    rw [← hrow i]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases Nat.eq_zero_or_pos (a i j) with h | h
    · simp [h]
    · have hji : 1 ≤ a j i := by
        by_contra hc
        have h0 : a j i = 0 := by omega
        have hb := hbal i j
        rw [h0, Nat.cast_zero, mul_zero] at hb
        have hp : 0 < m i * (a i j : ℝ) := mul_pos (hm i) (by exact_mod_cast h)
        linarith
      have h1 : (1 : ℝ) ≤ a j i := by exact_mod_cast hji
      have h2 : (0 : ℝ) ≤ a i j := Nat.cast_nonneg _
      nlinarith
  calc (Fintype.card ι : ℝ) * r = ∑ _i : ι, r := by simp
    _ ≤ ∑ i, ∑ j, (a i j : ℝ) * (a j i : ℝ) := Finset.sum_le_sum fun i _ => hi i

/-- **The walk side of the gap (one moment, Alon–Boppana's crudest form)**: for a balanced matrix of natural numbers with row
sums `r`, every cusp bound `c` has `r (n − r) ≤ c (n − 1)`. -/
theorem walk_bound [Nonempty ι] (hm : ∀ i, 0 < m i) (a : ι → ι → ℕ)
    (hbal : ∀ i j, m i * (a i j : ℝ) = m j * (a j i : ℝ)) (hrow : ∀ i, ∑ j, (a i j : ℝ) = r) {c : ℝ}
    (hc : CuspBound m (natMat a) c) :
    r * ((Fintype.card ι : ℝ) - r) ≤ c * ((Fintype.card ι : ℝ) - 1) := by
  have h1 := moment_le (A := natMat a) hm hbal hrow hc
  have h2 := trace_sq_ge hm a hbal hrow
  nlinarith

end RH.ThesisCh14
