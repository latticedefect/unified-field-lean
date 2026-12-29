import Vendor.Whole.Dec29.JacobiThroat.ThroatN
import Vendor.Whole.Dec28.ArkaniHamed.BlockFlips

/-!
# ThroatNodes: the cut tower's eigenvalues are the Gauss nodes of the throat, and the throat is a point of the amplituhedron

Tom 2026-12-29: "so we totally blew the whole nima stuff", "you could prove those two joins it will work". The second join. The
throat tower of rank `n` (`RH.JacobiThroat.bR n m = √(m(m − 1 + n/2))`) is the three-term recurrence of the throat measure
`|Γ(n/4 + it/2)|²`; `RadauNodes.lean` and `BlockFlips.lean` are about nodes and weights of a measure. This file joins them.

1. **The moments are the throat's derivatives.** `mv n j m` is `J^j e₀` of the infinite tower, `moment n j = ⟨e₀, J^j e₀⟩`. The coherent
   state `FR` solves `F' = iJF` level by level (`RH.JacobiThroat.hasDerivAt_FR`), so its `j`-th derivative is `(iJ)^j F` (`iteratedDeriv_Φ`);
   at `u = 0` it is `e₀`, and its bottom level is the throat. **`iteratedDeriv_throat`**:
   `dʲ/duʲ (1/√cosh u)ⁿ |₀ = iʲ ⟨e₀, Jʲ e₀⟩`.
2. **The cut tower keeps the first `2N + 1` moments.** `towerMat n N` is the tower cut at level `N`, a symmetric matrix;
   `towerMat_pow_apply`: its powers on `e₀` are `mvN`, and `mvN_eq_mv`: they agree with the infinite tower's for `j + m ≤ 2N + 1`.
3. **Its eigenvalues are distinct and its weights positive.** By the spectral theorem `(Aʲ)ₘ₀ = ∑ᵢ Uₘᵢ U₀ᵢ λᵢʲ`, so the Krylov matrix
   `Kₘⱼ = (Aʲ)ₘ₀` is `U · diag(U₀·) · V(λ)`; it is triangular with diagonal `b₁ ⋯ bₘ > 0` (`mv_diag`), so `U₀ᵢ ≠ 0` and the Vandermonde
   of the eigenvalues is invertible (`krylov_det`, `eig_injective`, `weight_ne_zero`).
4. **Gauss.** **`throat_gauss`**: for every `n ≥ 1` and `N` there are `N + 1` strictly increasing nodes and positive weights with
   `∑ᵢ wᵢ xᵢʲ = ⟨e₀, Jʲ e₀⟩ = (−i)ʲ dʲ/duʲ (1/√cosh u)ⁿ |₀` for every `j ≤ 2N + 1`: the cut tower's eigenvalues are an `(N + 1)`-point Gauss
   rule for the throat.
5. **The amplituhedron.** **`throat_point`**: those nodes and weights make the point `momentRows x w k · nodeCurve x d` whose entries are
   the throat's moments `⟨e₀, J^{a+I} e₀⟩`, the same for every cut that is deep enough. **`throat_flips`**: for `k ≤ K`, the point of
   the throat in `G(k, k + 2)` reads exactly `k` sign flips along the moment curve through its nodes (`nodes_flips_two`).

**What is classical.** Gauss quadrature from a Jacobi matrix (Golub–Welsch), the simple spectrum of a Jacobi matrix, and the moments as
derivatives of the Fourier transform. The join is new: the throat's moments are read off the coherent state, not from the integral.

**What it does not say.** `throat_spectral_gammaR` makes `(1/√cosh u)ⁿ` the Fourier transform of `|Γ(n/4 + it/2)|²`; that the moments
here are that measure's moments (differentiating under the integral) is not proved in this file. The nodes are Gauss nodes of the
moment functional of the throat, defined by its derivatives at `0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Matrix Finset RH.PositiveGeometry RH.SyntheticRR.BlockAmplituhedron RH.ArkaniHamedJoin

local notation "bR" => RH.JacobiThroat.bR

/-! ## 1. The moments are the throat's derivatives at zero -/

/-- `J^j e₀` for the infinite tower of rank `n`, as a sequence over the levels. -/
def mv (n : ℕ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | j + 1, m => bR n m * mv n j (m - 1) + bR n (m + 1) * mv n j (m + 1)

/-- The tower's moment `⟨e₀, J^j e₀⟩`. -/
def moment (n j : ℕ) : ℝ := mv n j 0

/-- `(iJ)^j F` at level `m`, as a function of the time. -/
def Φ (n : ℕ) : ℕ → ℕ → ℝ → ℂ
  | 0, m => RH.JacobiThroat.FR n m
  | j + 1, m => fun u => Complex.I * ((bR n m : ℂ) * Φ n j (m - 1) u + (bR n (m + 1) : ℂ) * Φ n j (m + 1) u)

theorem hasDerivAt_Φ (n j : ℕ) : ∀ m u, HasDerivAt (Φ n j m) (Φ n (j + 1) m u) u := by
  induction j with
  | zero => intro m u; exact RH.JacobiThroat.hasDerivAt_FR n m u
  | succ j ih =>
    intro m u
    have h1 := (ih (m - 1) u).const_mul (bR n m : ℂ)
    have h2 := (ih (m + 1) u).const_mul (bR n (m + 1) : ℂ)
    exact (h1.add h2).const_mul Complex.I

theorem iteratedDeriv_Φ (n : ℕ) : ∀ j m, iteratedDeriv j (Φ n 0 m) = Φ n j m := by
  intro j
  induction j with
  | zero => intro m; rw [iteratedDeriv_zero]
  | succ j ih =>
    intro m
    rw [iteratedDeriv_succ, ih]
    exact funext fun u => (hasDerivAt_Φ n j m u).deriv

theorem FR_at_zero (n m : ℕ) : RH.JacobiThroat.FR n m 0 = if m = 0 then 1 else 0 := by
  unfold RH.JacobiThroat.FR RH.JacobiThroat.gR
  rcases m with _ | m
  · simp [RH.JacobiThroat.cR]
  · simp

theorem Φ_at_zero (n : ℕ) : ∀ j m, Φ n j m 0 = Complex.I ^ j * (mv n j m : ℂ) := by
  intro j
  induction j with
  | zero => intro m; simp only [Φ, mv, FR_at_zero, pow_zero, one_mul]; split_ifs <;> simp
  | succ j ih => intro m; simp only [Φ, mv, ih]; push_cast; ring

theorem FR_zero_eq (n : ℕ) (u : ℝ) : RH.JacobiThroat.FR n 0 u = (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ) := by
  simp [RH.JacobiThroat.FR, RH.JacobiThroat.gR, RH.JacobiThroat.cR]

/-- **The tower's moments are the throat's derivatives at zero**: `dʲ/duʲ (1/√cosh u)ⁿ |₀ = iʲ ⟨e₀, Jʲ e₀⟩`. -/
theorem iteratedDeriv_throat (n j : ℕ) :
    iteratedDeriv j (fun u : ℝ => (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ)) 0 = Complex.I ^ j * (moment n j : ℂ) := by
  have h : (fun u : ℝ => (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ)) = Φ n 0 0 := funext fun u => (FR_zero_eq n u).symm
  rw [h, iteratedDeriv_Φ, Φ_at_zero]
  rfl

theorem mv_eq_zero (n : ℕ) : ∀ j m, j < m → mv n j m = 0 := by
  intro j
  induction j with
  | zero => intro m hm; simp only [mv]; rw [if_neg (by omega)]
  | succ j ih => intro m hm; simp only [mv]; rw [ih (m - 1) (by omega), ih (m + 1) (by omega)]; ring

theorem mv_diag (n : ℕ) : ∀ m, mv n m m = ∏ l ∈ range m, bR n (l + 1) := by
  intro m
  induction m with
  | zero => simp [mv]
  | succ m ih =>
    simp only [mv, Nat.add_sub_cancel, ih, mv_eq_zero n m (m + 1 + 1) (by omega), mul_zero, add_zero]
    rw [prod_range_succ, mul_comm]

theorem bR_succ_pos {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 < bR n (l + 1) := by
  unfold RH.JacobiThroat.bR
  apply Real.sqrt_pos.mpr
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

/-! ## 2. The cut tower keeps the first `2N + 1` moments -/

/-- `J_N^j e₀` for the tower cut at level `N`. -/
def mvN (n N : ℕ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | j + 1, m => if m ≤ N then bR n m * mvN n N j (m - 1) + (if m + 1 ≤ N then bR n (m + 1) * mvN n N j (m + 1) else 0) else 0

theorem mvN_eq_mv (n N : ℕ) : ∀ j m, m ≤ N → j + m ≤ 2 * N + 1 → mvN n N j m = mv n j m := by
  intro j
  induction j with
  | zero => intro m _ _; rfl
  | succ j ih =>
    intro m hm hj
    simp only [mvN, mv, if_pos hm]
    rw [ih (m - 1) (by omega) (by omega)]
    by_cases h : m + 1 ≤ N
    · rw [if_pos h, ih (m + 1) h (by omega)]
    · rw [if_neg h, mv_eq_zero n j (m + 1) (by omega), mul_zero]

/-- The tower's entries on the levels: `b_k` between `k − 1` and `k`. -/
def tw (n m k : ℕ) : ℝ := if k = m + 1 then bR n k else if m = k + 1 then bR n m else 0

theorem tw_symm (n m k : ℕ) : tw n m k = tw n k m := by
  unfold tw
  by_cases h1 : k = m + 1
  · rw [if_pos h1, if_neg (by omega), if_pos h1]
  · by_cases h2 : m = k + 1
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

/-- The tower cut at level `N`, a symmetric `(N + 1) × (N + 1)` matrix. -/
def towerMat (n N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i k => tw n i k

theorem towerMat_isHermitian (n N : ℕ) : (towerMat n N).IsHermitian := by
  ext i k
  simp only [conjTranspose_apply, star_trivial, towerMat]
  exact tw_symm n k i

theorem tw_sum (n N : ℕ) (w : ℕ → ℝ) {m : ℕ} (hm : m ≤ N) :
    ∑ k ∈ range (N + 1), tw n m k * w k = bR n m * w (m - 1) + (if m + 1 ≤ N then bR n (m + 1) * w (m + 1) else 0) := by
  have split : ∀ k, tw n m k * w k = (if k = m + 1 then bR n k * w k else 0) + (if m = k + 1 then bR n m * w k else 0) := by
    intro k
    unfold tw
    by_cases h1 : k = m + 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : m = k + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, zero_mul, add_zero]
  rw [sum_congr rfl fun k _ => split k, sum_add_distrib, sum_ite_eq', add_comm]
  congr 1
  · rcases m with _ | m
    · simp [RH.JacobiThroat.bR_zero]
    · have : ∀ k ∈ range (N + 1), (if m + 1 = k + 1 then bR n (m + 1) * w k else 0) = if k = m then bR n (m + 1) * w k else 0 :=
        fun k _ => by
          by_cases h : k = m
          · rw [if_pos (by omega), if_pos h]
          · rw [if_neg (by omega), if_neg h]
      rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_range.mpr (by omega)), Nat.add_sub_cancel]
  · by_cases h : m + 1 ≤ N
    · rw [if_pos (mem_range.mpr (by omega)), if_pos h]
    · rw [if_neg (by rw [mem_range]; omega), if_neg h]

theorem towerMat_pow_apply (n N : ℕ) : ∀ j (m : Fin (N + 1)), (towerMat n N ^ j) m 0 = mvN n N j m := by
  intro j
  induction j with
  | zero =>
    intro m
    rw [pow_zero, one_apply]
    simp only [mvN, Fin.ext_iff, Fin.val_zero]
  | succ j ih =>
    intro m
    rw [pow_succ', mul_apply]
    simp only [ih, towerMat]
    rw [Fin.sum_univ_eq_sum_range (fun k => tw n m k * mvN n N j k), tw_sum n N _ (Nat.lt_succ_iff.mp m.isLt)]
    simp only [mvN, if_pos (Nat.lt_succ_iff.mp m.isLt)]

/-! ## 3. Distinct eigenvalues and positive weights -/

section Spectral

variable {n N : ℕ}

/-- The eigenvector matrix of the cut tower. -/
def U (n N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := ((towerMat_isHermitian n N).eigenvectorUnitary : Matrix _ _ ℝ)

/-- The cut tower's eigenvalues. -/
def eig (n N : ℕ) : Fin (N + 1) → ℝ := (towerMat_isHermitian n N).eigenvalues

theorem towerMat_eq (n N : ℕ) : towerMat n N = U n N * diagonal (eig n N) * star (U n N) := by
  have h := (towerMat_isHermitian n N).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem star_U_mul_U (n N : ℕ) : star (U n N) * U n N = 1 := Unitary.coe_star_mul_self _

theorem towerMat_pow_eq (n N : ℕ) : ∀ j, towerMat n N ^ j = U n N * diagonal (eig n N ^ j) * star (U n N) := by
  intro j
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, show diagonal (1 : Fin (N + 1) → ℝ) = 1 from diagonal_one, Matrix.mul_one]
    exact (Unitary.coe_mul_star_self _).symm
  | succ j ih =>
    rw [pow_succ, ih, towerMat_eq]
    calc U n N * diagonal (eig n N ^ j) * star (U n N) * (U n N * diagonal (eig n N) * star (U n N))
        = U n N * diagonal (eig n N ^ j) * (star (U n N) * U n N) * diagonal (eig n N) * star (U n N) := by
          simp only [Matrix.mul_assoc]
      _ = U n N * diagonal (eig n N ^ (j + 1)) * star (U n N) := by
          rw [star_U_mul_U, Matrix.mul_one, Matrix.mul_assoc (U n N), diagonal_mul_diagonal, pow_succ]
          rfl

-- From here on `U` and `eig` are used only through `towerMat_pow_eq`; kept opaque so that rewriting does not unfold the spectral theorem.
attribute [irreducible] U eig

theorem towerMat_pow_entry (n N j : ℕ) (m : Fin (N + 1)) :
    (towerMat n N ^ j) m 0 = ∑ i, U n N m i * U n N 0 i * eig n N i ^ j := by
  rw [towerMat_pow_eq, mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, star_trivial, Pi.pow_apply]
  ring

/-- The Krylov matrix `K m j = (Aʲ)ₘ₀`. -/
def krylov (n N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun m j => (towerMat n N ^ (j : ℕ)) m 0

theorem krylov_eq (n N : ℕ) : krylov n N = U n N * diagonal (fun i => U n N 0 i) * vandermonde (eig n N) := by
  ext m j
  rw [krylov, towerMat_pow_entry, mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, vandermonde_apply]

theorem krylov_triangular (n N : ℕ) : (krylov n N).BlockTriangular id := by
  intro m j hjm
  simp only [id] at hjm
  rw [krylov, towerMat_pow_apply, mvN_eq_mv n N _ _ (Nat.lt_succ_iff.mp m.isLt) (by have := m.isLt; have := j.isLt; omega)]
  exact mv_eq_zero n _ _ hjm

theorem krylov_diag (n N : ℕ) (m : Fin (N + 1)) : krylov n N m m = ∏ l ∈ range m, bR n (l + 1) := by
  rw [krylov, towerMat_pow_apply, mvN_eq_mv n N _ _ (Nat.lt_succ_iff.mp m.isLt) (by have := m.isLt; omega), mv_diag]

theorem krylov_det (hn : 0 < n) (N : ℕ) : (krylov n N).det ≠ 0 := by
  rw [det_of_isUpperTriangular (krylov_triangular n N)]
  refine prod_ne_zero_iff.mpr fun m _ => ?_
  rw [krylov_diag]
  exact (prod_pos fun l _ => bR_succ_pos hn l).ne'

theorem weight_ne_zero (hn : 0 < n) (N : ℕ) (i : Fin (N + 1)) : U n N 0 i ≠ 0 := by
  have h := krylov_det hn N
  rw [krylov_eq, det_mul, det_mul, det_diagonal] at h
  have h2 : ∏ i, U n N 0 i ≠ 0 := fun h0 => h (by rw [h0, mul_zero, zero_mul])
  exact prod_ne_zero_iff.mp h2 i (mem_univ i)

theorem eig_injective (hn : 0 < n) (N : ℕ) : Function.Injective (eig n N) := by
  have h := krylov_det hn N
  rw [krylov_eq, det_mul, det_mul, det_diagonal] at h
  refine (Matrix.det_vandermonde_ne_zero_iff (R := ℝ) (n := N + 1) (v := eig n N)).mp ?_
  convert right_ne_zero_of_mul h

end Spectral

/-! ## 4. Gauss -/

/-- **Gauss, on the cut tower itself**: the eigenvalues `eig n N` of the tower cut at `N` are distinct, the weights `(U₀ᵢ)²` (first
components of its unit eigenvectors) are positive, and `∑ᵢ (U₀ᵢ)² λᵢʲ = ⟨e₀, Jʲ e₀⟩` for every `j ≤ 2N + 1`. -/
theorem cut_tower_gauss {n : ℕ} (hn : 0 < n) (N : ℕ) :
    Function.Injective (eig n N) ∧ (∀ i, 0 < U n N 0 i ^ 2) ∧
      ∀ j ≤ 2 * N + 1, ∑ i, U n N 0 i ^ 2 * eig n N i ^ j = moment n j := by
  refine ⟨eig_injective hn N, fun i => lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (weight_ne_zero hn N i))), fun j hj => ?_⟩
  have h1 := towerMat_pow_entry n N j 0
  rw [towerMat_pow_apply, Fin.val_zero, mvN_eq_mv n N j 0 (Nat.zero_le _) (by omega)] at h1
  unfold moment
  rw [h1]
  exact sum_congr rfl fun i _ => by ring

/-- **The cut tower's eigenvalues are the Gauss nodes of the throat**: `N + 1` strictly increasing nodes with positive weights
reproduce the tower's moments `⟨e₀, Jʲ e₀⟩` for every `j ≤ 2N + 1`. -/
theorem throat_gauss {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ x w : Fin (N + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧ ∀ j ≤ 2 * N + 1, ∑ i, w i * x i ^ j = moment n j := by
  set σ := Tuple.sort (eig n N)
  refine ⟨eig n N ∘ σ, fun i => U n N 0 (σ i) ^ 2, ?_, fun i => ?_, ?_⟩
  · exact (Tuple.monotone_sort (eig n N)).strictMono_of_injective ((eig_injective hn N).comp σ.injective)
  · exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (weight_ne_zero hn N (σ i))))
  · intro j hj
    have h1 := towerMat_pow_entry n N j 0
    rw [towerMat_pow_apply, Fin.val_zero, mvN_eq_mv n N j 0 (Nat.zero_le _) (by omega)] at h1
    unfold moment
    calc ∑ i, U n N 0 (σ i) ^ 2 * (eig n N ∘ σ) i ^ j
        = ∑ i, (fun i => U n N 0 i * U n N 0 i * eig n N i ^ j) (σ i) :=
          sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring
      _ = ∑ i, U n N 0 i * U n N 0 i * eig n N i ^ j := Equiv.sum_comp σ (fun i => U n N 0 i * U n N 0 i * eig n N i ^ j)
      _ = mv n j 0 := h1.symm

/-- The same rule read on the throat: `∑ᵢ wᵢ xᵢʲ · iʲ = dʲ/duʲ (1/√cosh u)ⁿ |₀` for `j ≤ 2N + 1`. -/
theorem throat_gauss_deriv {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ x w : Fin (N + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧ ∀ j ≤ 2 * N + 1,
      Complex.I ^ j * ((∑ i, w i * x i ^ j : ℝ) : ℂ) = iteratedDeriv j (fun u : ℝ => (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ)) 0 := by
  obtain ⟨x, w, hx, hw, h⟩ := throat_gauss hn N
  exact ⟨x, w, hx, hw, fun j hj => by rw [h j hj, iteratedDeriv_throat]⟩

/-! ## 5. The throat as a point of the amplituhedron -/

/-- **The throat is a point of the amplituhedron**: the Gauss nodes and weights give the point whose entries are the throat's moments. -/
theorem throat_point {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ x w : Fin (N + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧ ∀ k d, k + d ≤ 2 * N + 3 →
      momentRows x w k * nodeCurve x d = Matrix.of fun (a : Fin k) (I : Fin d) => moment n ((a : ℕ) + (I : ℕ)) := by
  obtain ⟨x, w, hx, hw, h⟩ := throat_gauss hn N
  refine ⟨x, w, hx, hw, fun k d hkd => ?_⟩
  rw [momentRows_mul]
  ext a I
  simp only [of_apply]
  exact h _ (by have := a.isLt; have := I.isLt; omega)

/-- **The throat's point reads exactly `k` flips**: for `k ≤ K`, with the `K + 2` Gauss nodes of the throat, the point
`momentRows x w k · nodeCurve x (k + 2)`, whose entries are the throat's moments, has `k` sign flips along the moment curve through the
nodes, whenever none of the brackets vanishes. -/
theorem throat_flips {n : ℕ} (hn : 0 < n) {k K : ℕ} (hk : k ≤ K) :
    ∃ x w : Fin (K + 2) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧
      point x w k 2 = (Matrix.of fun (a : Fin k) (I : Fin (k + 2)) => moment n ((a : ℕ) + (I : ℕ))) ∧
      ((∀ j ≤ K, bracketTwo (point x w k 2) (nodeCurve x (k + 2) 0) (rowN (nodeCurve x (k + 2)) (j + 1)) ≠ 0) →
        nflips (fun j => bracketTwo (point x w k 2) (nodeCurve x (k + 2) 0) (rowN (nodeCurve x (k + 2)) (j + 1))) K = k) := by
  obtain ⟨x, w, hx, hw, h⟩ := throat_point hn (K + 1)
  refine ⟨x, w, hx, hw, h k (k + 2) (by omega), fun hnz => ?_⟩
  refine nodes_flips_two hk hx (fun j => (hw j).le) ⟨fun i => ⟨i, by omega⟩, fun a b hab => hab, fun i => hw _⟩ hnz

end RH.ThroatNodes
