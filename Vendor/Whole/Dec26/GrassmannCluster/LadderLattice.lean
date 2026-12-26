import Vendor.Whole.Dec26.GrassmannCluster.Ladder

/-!
# The ladder's lattices: signatures and frame lattices

Tom 2026-12-26: "prove the signatures and frame lattices too".

`IsoZ A B`: `B` is the form `A` in another `ℤ`-basis (an integral congruence `Pᵀ A P`, `P` invertible over `ℤ`), basis
vectors renamed. It is reflexive, transitive (`IsoZ.trans`) and respects orthogonal sums (`IsoZ.blocks`).

* **`penta_split`**: for every `N`, `penta (N + 12) ≅ penta N ⊕ penta 12`. Twelve more vertices glue on `penta 12`
  orthogonally: the coupling is two entries at the seam, and the correction `Bc · penta(12)⁻¹ · Bcᵀ` vanishes because the
  top left `2 × 2` block of `penta(12)⁻¹` is zero (`Dinv_corner`).
* The base lattices, explicit congruences: `penta 2 ≅ A₂`, `penta 4 ≅ D₄`, `penta 6 ≅ E₆`, `penta 8 ≅ E₈`,
  `penta 10 ≅ E₈ ⊕ 0 ⊕ 0`, **`penta 12 ≅ E₈ ⊕ U ⊕ U`** (`W12`, `U = [[0, 1], [1, 0]]`, the hyperbolic plane).
* **`ladder_step`**: for every `b`, `Gr(3, b + 10)`'s seed form is `Gr(3, b + 4)`'s plus `E₈ ⊕ U ⊕ U`, orthogonally: six more
  particles add 10 positive and 2 negative directions (`U` has the orthogonal vectors `(1, 1)`, `(1, −1)` of norms `2, −2`,
  `U_split`; `E₈` is positive definite, `RH.E8Hodge.e8_posDef_vendored`).
* **`frame_base`**, **`frame_step`**: the rungs `Gr(3, 6χ + 2)` are `E₈` for `χ = 1` and the previous rung plus `E₈ ⊕ U ⊕ U`
  after: `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(χ−1) = E₈^χ ⊕ U^(2χ−2)`, the even unimodular lattice of signature `(10χ − 2, 2χ − 2)`, Shioda's
  frame lattice `⟨O, F⟩^⊥` of an elliptic surface of Euler characteristic `χ` (up to sign); `frame_chi2` is `χ = 2`,
  `E₈ ⊕ E₈ ⊕ U ⊕ U`, the period lattice of elliptic K3 surfaces.
* `ladder_base`: one period of rungs, `Gr(3, 5) … Gr(3, 10)`: `A₂, D₄, E₆, E₈, E₈ ⊕ 0², E₈ ⊕ U²`.

All matrix facts by kernel `decide`; standard axioms.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-! ## Integral congruence -/

/-- **Integral congruence**: `B` is `Pᵀ A P` for `P` invertible over `ℤ` (inverse `Q`), its basis renamed by `e`. -/
def IsoZ {ι κ : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : Prop :=
  ∃ (e : κ ≃ ι) (P Q : Matrix ι ι ℤ), P * Q = 1 ∧ (Pᵀ * A * P).submatrix e e = B

theorem IsoZ.of_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (e : κ ≃ ι) (h : A.submatrix e e = B) : IsoZ A B :=
  ⟨e, 1, 1, by simp, by simpa using h⟩

theorem IsoZ.refl {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : IsoZ A A :=
  IsoZ.of_submatrix (Equiv.refl ι) (by simp)

theorem IsoZ.trans {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ} (h1 : IsoZ A B) (h2 : IsoZ B C) : IsoZ A C := by
  obtain ⟨e, P, Q, hPQ, hB⟩ := h1
  obtain ⟨f, R, S, hRS, hC⟩ := h2
  refine ⟨f.trans e, P * R.submatrix e.symm e.symm, S.submatrix e.symm e.symm * Q, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.submatrix e.symm e.symm), Matrix.submatrix_mul_equiv, hRS,
      Matrix.submatrix_one_equiv, Matrix.one_mul, hPQ]
  · have hR' : (R.submatrix e.symm e.symm).submatrix e e = R := by ext; simp
    have key : ((P * R.submatrix e.symm e.symm)ᵀ * A * (P * R.submatrix e.symm e.symm)).submatrix e e =
        Rᵀ * B * R := by
      rw [Matrix.transpose_mul, ← hB, ← hR']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.submatrix_mul_equiv _ _ _ e _, ← Matrix.submatrix_mul_equiv _ _ _ e _,
        ← Matrix.submatrix_mul_equiv _ _ _ e _, ← Matrix.submatrix_mul_equiv _ _ _ e _,
        ← Matrix.transpose_submatrix]
      simp only [Matrix.submatrix_submatrix, Matrix.mul_assoc]
      rw [← Matrix.submatrix_mul_equiv _ _ _ e _, ← Matrix.submatrix_mul_equiv _ _ _ e _]
      simp only [Matrix.mul_assoc, Equiv.symm_comp_self, Equiv.self_comp_symm, Function.comp_id, Function.id_comp,
        Matrix.submatrix_id_id]
    rw [← hC, ← key, Matrix.submatrix_submatrix]
    rfl

theorem IsoZ.blocks {ι κ ι' κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℤ} {A' : Matrix ι' ι' ℤ} {B : Matrix κ κ ℤ} {B' : Matrix κ' κ' ℤ}
    (h1 : IsoZ A A') (h2 : IsoZ B B') : IsoZ (fromBlocks A 0 0 B) (fromBlocks A' 0 0 B') := by
  obtain ⟨e, P, Q, hPQ, hA⟩ := h1
  obtain ⟨f, R, S, hRS, hB⟩ := h2
  refine ⟨Equiv.sumCongr e f, fromBlocks P 0 0 R, fromBlocks Q 0 0 S, ?_, ?_⟩
  · rw [fromBlocks_multiply]
    simp [hPQ, hRS, fromBlocks_one]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, ← hA, ← hB]
    ext (i | i) (j | j) <;> simp

/-! ## Twelve more vertices glue on `penta 12` orthogonally -/

/-- The inverse of `penta 12` (integral: `det (penta 12) = 1`). -/
def Dinv : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 1, -1, -1, 2, 0, -2, 1, 1, -1, 0; 0, 0, 0, 1, -1, -1, 2, 0, -2, 1, 1, -1;
      1, 0, -2, 1, 3, -3, -2, 4, 0, -3, 1, 1; -1, 1, 1, -2, 0, 3, -2, -2, 3, 0, -2, 1;
      -1, -1, 3, 0, -4, 2, 4, -4, -2, 4, 0, -2; 2, -1, -3, 3, 2, -4, 0, 4, -2, -2, 2, 0;
      0, 2, -2, -2, 4, 0, -4, 2, 3, -3, -1, 2; -2, 0, 4, -2, -4, 4, 2, -4, 0, 3, -1, -1;
      1, -2, 0, 3, -2, -2, 3, 0, -2, 1, 1, -1; 1, 1, -3, 0, 4, -2, -3, 3, 1, -2, 0, 1;
      -1, 1, 1, -2, 0, 2, -1, -1, 1, 0, 0, 0; 0, -1, 1, 1, -2, 0, 2, -1, -1, 1, 0, 0]

theorem penta12_mul_Dinv : penta 12 * Dinv = 1 := by decide
theorem Dinv_mul_penta12 : Dinv * penta 12 = 1 := by decide
theorem Dinv_symm : Dinvᵀ = Dinv := by decide

/-- **The top left `2 × 2` block of `penta(12)⁻¹` is zero**: why the seam leaves `penta N` unchanged. -/
theorem Dinv_corner2 : Dinv 0 0 = 0 ∧ Dinv 0 1 = 0 ∧ Dinv 1 0 = 0 ∧ Dinv 1 1 = 0 := by decide

theorem Dinv_corner : ∀ s t : Fin 12, (s : ℕ) ≤ 1 → (t : ℕ) ≤ 1 → Dinv s t = 0 := by
  intro s t hs ht
  obtain ⟨h00, h01, h10, h11⟩ := Dinv_corner2
  obtain ⟨s, hs'⟩ := s
  obtain ⟨t, ht'⟩ := t
  simp only at hs ht
  interval_cases s <;> interval_cases t
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- The coupling between `penta N` and the next twelve vertices: head `i`, tail `t` at distance `1` or `2`. -/
def Bc (N : ℕ) : Matrix (Fin N) (Fin 12) ℤ :=
  Matrix.of fun i t => if N + (t : ℕ) = i + 1 ∨ N + (t : ℕ) = i + 2 then 1 else 0

theorem penta_blocks (N : ℕ) :
    (penta (N + 12)).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (penta N) (Bc N) (Bc N)ᵀ (penta 12) := by
  ext (i | i) (j | j) <;>
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, penta, Bc, of_apply, transpose_apply,
      Fin.coe_castAdd, Fin.coe_natAdd]
    all_goals (have := i.isLt; have := j.isLt; split_ifs <;> omega)

theorem Bc_Dinv_Bc (N : ℕ) : Bc N * Dinv * (Bc N)ᵀ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero (fun s _ => ?_))
  have hi := i.isLt
  have hj := j.isLt
  by_cases hs : (s : ℕ) ≤ 1
  · by_cases ht : (t : ℕ) ≤ 1
    · rw [Dinv_corner s t hs ht]; ring
    · have h0 : Bc N j t = 0 := by simp only [Bc, of_apply]; rw [if_neg (by omega)]
      rw [h0]; ring
  · have h0 : Bc N i s = 0 := by simp only [Bc, of_apply]; rw [if_neg (by omega)]
    rw [h0]; ring

/-- The basis change: `X = −penta(12)⁻¹ Bcᵀ` moves the two seam vectors off the new block. -/
def Xs (N : ℕ) : Matrix (Fin 12) (Fin N) ℤ := -(Dinv * (Bc N)ᵀ)

theorem split_blocks (N : ℕ) :
    (fromBlocks 1 0 (Xs N) 1)ᵀ * fromBlocks (penta N) (Bc N) (Bc N)ᵀ (penta 12) * fromBlocks 1 0 (Xs N) 1 =
      fromBlocks (penta N) 0 0 (penta 12) := by
  have hDX : penta 12 * Xs N = -(Bc N)ᵀ := by
    rw [Xs, Matrix.mul_neg, ← Matrix.mul_assoc, penta12_mul_Dinv, Matrix.one_mul]
  have hXD : (Xs N)ᵀ * penta 12 = -(Bc N) := by
    rw [Xs, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, Dinv_symm, Matrix.neg_mul,
      Matrix.mul_assoc, Dinv_mul_penta12, Matrix.mul_one]
  have hBX : Bc N * Xs N = 0 := by
    rw [Xs, Matrix.mul_neg, ← Matrix.mul_assoc, Bc_Dinv_Bc, neg_zero]
  have hXB : (Xs N)ᵀ * (Bc N)ᵀ = 0 := by rw [← Matrix.transpose_mul, hBX, Matrix.transpose_zero]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, hDX, hXD, hBX]
  simp [Matrix.mul_add, Matrix.mul_neg, hXB]

/-- **Twelve more vertices are an orthogonal sum**: `penta (N + 12) ≅ penta N ⊕ penta 12`, for every `N`. -/
theorem penta_split (N : ℕ) : IsoZ (penta (N + 12)) (fromBlocks (penta N) 0 0 (penta 12)) := by
  refine (IsoZ.of_submatrix finSumFinEquiv (penta_blocks N)).trans ?_
  refine ⟨Equiv.refl _, fromBlocks 1 0 (Xs N) 1, fromBlocks 1 0 (-Xs N) 1, ?_, ?_⟩
  · rw [fromBlocks_multiply]
    simp [fromBlocks_one]
  · rw [Equiv.coe_refl, Matrix.submatrix_id_id, split_blocks]

/-! ## The base lattices -/

/-- The `A₂` Cartan matrix. -/
def A2c : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The hyperbolic plane `U`. -/
def Uh : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- `U` has orthogonal vectors of norms `2` and `−2`: signature `(1, 1)`. -/
theorem U_split : (![1, 1] : Fin 2 → ℤ) ⬝ᵥ (Uh *ᵥ ![1, 1]) = 2 ∧ (![1, -1] : Fin 2 → ℤ) ⬝ᵥ (Uh *ᵥ ![1, -1]) = -2 ∧
    (![1, 1] : Fin 2 → ℤ) ⬝ᵥ (Uh *ᵥ ![1, -1]) = 0 := by decide

/-- `E₈ ⊕ 0 ⊕ 0`. -/
def T10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
      0, -1, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
      0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- `E₈ ⊕ U ⊕ U`. -/
def W12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
      -1, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

theorem T10_blocks : T10.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks CartanMatrix.E₈ 0 0 (0 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

theorem W12_blocks : W12.submatrix finSumFinEquiv finSumFinEquiv =
    fromBlocks CartanMatrix.E₈ 0 0 ((fromBlocks Uh 0 0 Uh).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

def Pp2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, -1]
def Qp2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 1, 0]
/-- `penta 2 ≅ A₂` (`Gr(3, 5)`). -/
theorem penta2_A2 : IsoZ (penta 2) A2c :=
  ⟨Equiv.refl _, Pp2, Qp2, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; decide⟩

def Pp4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 1; 0, 0, 1, -1; 0, 1, -1, -1; 1, -1, 0, 1]
def Qp4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 2, 1, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0]
/-- `penta 4 ≅ D₄` (`Gr(3, 6)`). -/
theorem penta4_D4 : IsoZ (penta 4) (CartanMatrix.D 4) :=
  ⟨Equiv.refl _, Pp4, Qp4, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; decide⟩

def Pp6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 1; 0, 1, 0, 0, -1, 0; 0, -1, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0; 0, 1, 1, -1, 0, 0;
      1, 0, -1, 0, 0, 0]
def Qp6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 1, 1; 0, 0, -1, 0, 0, 0; 0, 0, 0, 1, 1, 0; 0, 0, -1, 1, 0, 0; 0, -1, -1, 0, 0, 0;
      1, 0, 0, 0, 0, 0]
/-- `penta 6 ≅ E₆` (`Gr(3, 7)`). -/
theorem penta6_E6 : IsoZ (penta 6) CartanMatrix.E₆ :=
  ⟨Equiv.refl _, Pp6, Qp6, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; decide⟩

def Pp8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, -2; 0, 0, 0, 0, 0, 1, -2, 0; 0, 1, 0, 0, -1, 0, 0, 2;
      0, -1, 0, 0, 0, 0, 2, -1; 0, -1, 0, 1, 0, 0, -1, -1; 0, 1, 1, -1, 0, 0, -1, 1; 1, 0, -1, 0, 0, 0, 1, 0]
def Qp8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 1, 0, 0, 0, 1, 1, 1; 3, 2, 0, 0, -1, 0, 0, 0; 4, 2, 0, 0, 0, 1, 1, 0; 6, 3, 0, 0, -1, 1, 0, 0;
      5, 2, 0, -1, -1, 0, 0, 0; 4, 2, 1, 0, 0, 0, 0, 0; 2, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
/-- `penta 8 ≅ E₈` (`Gr(3, 8)`). -/
theorem penta8_E8 : IsoZ (penta 8) CartanMatrix.E₈ :=
  ⟨Equiv.refl _, Pp8, Qp8, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; decide⟩

def Pp10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, -1, -1; 0, 0, 0, 0, 0, 0, 1, -2, 1, 0; 0, 0, 0, 0, 0, 1, -2, 0, 1, 2;
      0, 1, 0, 0, -1, 0, 0, 2, -2, -1; 0, -1, 0, 0, 0, 0, 2, -1, 0, -2; 0, -1, 0, 1, 0, 0, -1, -1, 2, 2;
      0, 1, 1, -1, 0, 0, -1, 1, -1, 1; 1, 0, -1, 0, 0, 0, 1, 0, -1, -2; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def Qp10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 1, 0, 0, 0, 1, 1, 1, 1, 1; 3, 2, 0, 0, -1, 0, 0, 0, 1, 1; 4, 2, 0, 0, 0, 1, 1, 0, 1, 1;
      6, 3, 0, 0, -1, 1, 0, 0, 1, 2; 5, 2, 0, -1, -1, 0, 0, 0, 1, 2; 4, 2, 1, 0, 0, 0, 0, 0, 1, 2;
      2, 1, 0, 0, 0, 0, 0, 0, 1, 2; 1, 0, 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
/-- `penta 10 ≅ E₈ ⊕ 0 ⊕ 0` (`Gr(3, 9)`, elliptic). -/
theorem penta10_E8_00 : IsoZ (penta 10) T10 :=
  ⟨Equiv.refl _, Pp10, Qp10, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; decide⟩

def Pp12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 1, -1; 0, 0, 0, 0, 0, 0, 1, -2, -3, -1, -2, 2;
      0, 0, 0, 0, 0, 1, -2, 0, -3, 1, 0, 0; 0, 1, 0, 0, -1, 0, 0, 2, 6, 1, 3, -3;
      0, -1, 0, 0, 0, 0, 2, -1, 0, -2, -2, 2; 0, -1, 0, 1, 0, 0, -1, -1, -6, 0, -2, 2;
      0, 1, 1, -1, 0, 0, -1, 1, 3, 2, 3, -3; 1, 0, -1, 0, 0, 0, 1, 0, 3, -1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -3, -1, -2, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1;
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, -1, 2]
def Qp12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0; 3, 2, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0; 4, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0;
      6, 3, 0, 0, -1, 1, 0, 0, 1, 2, 0, 0; 5, 2, 0, -1, -1, 0, 0, 0, 1, 2, 0, 0;
      4, 2, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0; 2, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -3, -3;
      0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -1]
/-- **`penta 12 ≅ E₈ ⊕ U ⊕ U`** (`Gr(3, 10)`). -/
theorem penta12_E8UU : IsoZ (penta 12) W12 :=
  ⟨Equiv.refl _, Pp12, Qp12, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; decide⟩

/-! ## The ladder -/

theorem penta_cast {m n : ℕ} (h : m = n) : IsoZ (penta m) (penta n) :=
  IsoZ.of_submatrix (finCongr h.symm) (by subst h; simp)

theorem grid_to_penta (b : ℕ) : IsoZ (allPlus (grid 2 b)) (penta (2 * b)) :=
  IsoZ.of_submatrix (snakeEquiv b) (grid_snake b)

theorem penta_to_grid (b : ℕ) : IsoZ (penta (2 * b)) (allPlus (grid 2 b)) := by
  refine IsoZ.of_submatrix (snakeEquiv b).symm ?_
  rw [← grid_snake b, Matrix.submatrix_submatrix]
  simp

/-- **The transformation**: six more particles (`Gr(3, b + 4) → Gr(3, b + 10)`) add `E₈ ⊕ U ⊕ U` orthogonally, for every
`b`: ten more positive and two more negative directions. -/
theorem ladder_step (b : ℕ) : IsoZ (allPlus (grid 2 (b + 6))) (fromBlocks (allPlus (grid 2 b)) 0 0 W12) :=
  (grid_to_penta (b + 6)).trans <| (penta_cast (by ring : 2 * (b + 6) = 2 * b + 12)).trans <|
    (penta_split (2 * b)).trans (IsoZ.blocks (penta_to_grid b) penta12_E8UU)

/-- One period of rungs, `Gr(3, 5) … Gr(3, 10)`: `A₂, D₄, E₆, E₈, E₈ ⊕ 0², E₈ ⊕ U²`. -/
theorem ladder_base :
    IsoZ (allPlus (grid 2 1)) A2c ∧ IsoZ (allPlus (grid 2 2)) (CartanMatrix.D 4) ∧
    IsoZ (allPlus (grid 2 3)) CartanMatrix.E₆ ∧ IsoZ (allPlus (grid 2 4)) CartanMatrix.E₈ ∧
    IsoZ (allPlus (grid 2 5)) T10 ∧ IsoZ (allPlus (grid 2 6)) W12 :=
  ⟨(grid_to_penta 1).trans penta2_A2, (grid_to_penta 2).trans penta4_D4, (grid_to_penta 3).trans penta6_E6,
    (grid_to_penta 4).trans penta8_E8, (grid_to_penta 5).trans penta10_E8_00, (grid_to_penta 6).trans penta12_E8UU⟩

/-- **The frame lattice, χ = 1**: the `Gr(3, 8)` rung is `E₈`, the rational elliptic surface. -/
theorem frame_base : IsoZ (allPlus (grid 2 4)) CartanMatrix.E₈ := ladder_base.2.2.2.1

/-- **The frame lattices, every χ**: the rung `Gr(3, 6χ + 8)` is the rung `Gr(3, 6χ + 2)` plus `E₈ ⊕ U ⊕ U`. With
`frame_base`, the rung for `χ` is `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(χ−1) = E₈^χ ⊕ U^(2χ−2)`: even, unimodular, signature
`(10χ − 2, 2χ − 2)`, Shioda's frame lattice of an elliptic surface with Euler characteristic `χ` (up to sign). -/
theorem frame_step (k : ℕ) :
    IsoZ (allPlus (grid 2 (4 + 6 * k + 6))) (fromBlocks (allPlus (grid 2 (4 + 6 * k))) 0 0 W12) :=
  ladder_step (4 + 6 * k)

/-- **χ = 2**: the `Gr(3, 14)` rung is `E₈ ⊕ (E₈ ⊕ U ⊕ U)`, the lattice `II₁₈,₂` of elliptic K3 periods (up to sign). -/
theorem frame_chi2 : IsoZ (allPlus (grid 2 10)) (fromBlocks CartanMatrix.E₈ 0 0 W12) :=
  (frame_step 0).trans (IsoZ.blocks frame_base (IsoZ.refl W12))

end RH.GrassmannCluster
