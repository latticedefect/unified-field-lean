import Vendor.Whole.Dec29.AmplituhedronCodes.NullGrassmannian

/-!
# The null symplectic Grassmannian: the gauge `(1 | S)` with `S` symmetric, and six-dimensional data

Arkani-Hamed, Bourjaily, Cachazo, Goncharov, Postnikov and Trnka (arXiv:1212.5605) put ABJM's data and diagrams on the null
orthogonal Grassmannian (§13.2: `C Cᵀ = 0`, gauge `(1 | R)` with `R` orthogonal, (13.30)), and at the end (§17, (17.2)-(17.4))
observe that six-dimensional massless data is a `4 × 2n` matrix `Λ` with `Λ J Λᵀ = 0`, `J` block diagonal with one `2 × 2`
symplectic block per particle: a point of the null **symplectic** Grassmannian. They ask whether this has a role. The tree has
the orthogonal side at `q = 2` (`RH.AmplituhedronCodes.gauge_null_iff`: `(1 | R)` is null over `F₂` exactly when `R Rᵀ = 1`, so
the points are the self-dual codes). This file is the symplectic side, over every commutative ring.

* `sympForm`: `ω((x, z), (x', z')) = x · z' − z · x'` on `R^ι × R^ι`, a bilinear form; `sympForm_swap`, `sympForm_self`
  (antisymmetric, alternating), **`sympForm_nondegenerate`**, `sympForm_zmod2` (over `F₂`: `x · z' + z · x'`, the signs vanish).
* `Isotropic`, `Lagrangian` (isotropic of dimension `n`). Over a field: **`isotropic_finrank_le`** (an isotropic subspace has
  dimension at most `n`, from Mathlib's `LinearMap.BilinForm.finrank_orthogonal`), **`lagrangian_iff_orthogonal_eq`**
  (`W` is Lagrangian exactly when `W^ω = W`), `lagrangian_maximal`.
* `rowSpace X Z`: the row space of `(X | Z)`. **`rowSpace_isotropic_iff`**: isotropic exactly when `X Zᵀ = Z Xᵀ` (`gram_apply`:
  the entries of `X Zᵀ − Z Xᵀ` are the values of `ω` on the rows).
* **The symplectic gauge.** **`graph_isotropic_iff`**: the row space of `(1 | S)` is isotropic exactly when `Sᵀ = S`, over every
  commutative ring; **`graph_lagrangian_iff`**: over a field it is then Lagrangian (`finrank_graph`). That `(1 | S)` reaches
  every Lagrangian transverse to `{0} × K^n`, with `S` unique, is `BigCell.lean`.
* Mathlib's form: `fromCols_J` (`(X | Z) J (X | Z)ᵀ = Z Xᵀ − X Zᵀ` for `Matrix.J = (0, −1; 1, 0)`), `rowSpace_isotropic_iff_J`,
  `fromCols_one_J`; `null_mul_symplectic`: `Matrix.symplecticGroup` acts on the null planes.
* **On the tree's `gauge`.** `gauge_eq_fromCols`, **`gauge_Jfin`**: `gauge S · J · gauge Sᵀ = S − Sᵀ`, with `Jfin` Mathlib's
  `J` in the column order of `gauge`; **`gauge_symp_null_iff`**: null exactly when `S` is symmetric.
  **`orthogonal_vs_symplectic`**: over `F₂`, side by side with `gauge_null_iff`: ABJM's chart has `M Mᵀ = 1`, the symplectic
  chart `Mᵀ = M`.
* **Six dimensions, (17.2)-(17.4).** `Λ : Matrix (Fin k) (Fin 2 × l) R`, columns `(α, a)`; `J6 = blockDiagonal ε`,
  `ε = (0, 1; −1, 0)`; `mom Λ a` is `p_a^{IJ} = ε^{αβ} λ^I_{aα} λ^J_{aβ}`. **`mul_J6_mul`**: `Λ J Λᵀ = Σ_a p_a`.
  **`momentum_conservation_iff_isotropic`**: `Σ_a p_a = 0` exactly when the rows of `Λ`, read as pairs `(λ_{·1}, λ_{·2})`,
  span an isotropic subspace for `ω`. `mom_transpose`, **`mom_det`**: for `k = 4` each `p_a` is antisymmetric of
  determinant `0`, the paper's description of a null six-momentum.

**What it says.** At `q = 2` the two Grassmannians of the paper are the two kinds of binary quantum-code data: ABJM's chart is
`R` orthogonal (self-dual classical codes, the tree's Hamming and Golay), the six-dimensional chart is `S` symmetric. The
symplectic form is the commutator form of Pauli operators `X^x Z^z` (reading, not formalised: the Pauli group is not built here),
so isotropic means commuting and a Lagrangian is a stabilizer state; `CSS.lean`, `Steane.lean`, `Toric.lean` carry this to the
codes of the tree. In six dimensions, momentum conservation is the isotropy of the row space of `Λ` for `ω`.

**What is not here.** The six-dimensional amplitudes themselves, or any role of the symplectic Grassmannian in them (the paper's
open question is not answered); the Pauli group and the Calderbank–Rains–Shor–Sloane dictionary (stated as a reading); the
count of all Lagrangians.

**Triviality check.** `graph_isotropic_iff`, `gauge_Jfin`, `fromCols_J` are the one-line matrix identity
`(1 | S) J (1 | S)ᵀ = ±(S − Sᵀ)`, as `gauge_null_iff` is `(1 | R)(1 | R)ᵀ = 1 + R Rᵀ`; they are the statement of the gauge, not a
deep theorem. `mul_J6_mul` is (17.4) by expanding the block-diagonal product. `null_mul_symplectic` is associativity and
`orthogonal_vs_symplectic` puts two theorems side by side. The content is `sympForm_nondegenerate` with `isotropic_finrank_le`
and `lagrangian_iff_orthogonal_eq` (Lagrangian = maximal isotropic = its own complement), and `mom_det`. None is vacuous: the
graphs of symmetric matrices are Lagrangians, and the bound `n` is attained.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymplecticCodes

open Matrix Module

/-! ## 1. Phase space and the symplectic form -/

section Form

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- **The symplectic form** on pairs `(x, z)`: `ω((x, z), (x', z')) = x · z' − z · x'`. -/
def sympForm : LinearMap.BilinForm R ((ι → R) × (ι → R)) :=
  LinearMap.mk₂ R (fun u v => u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1)
    (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
    (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)

@[simp] theorem sympForm_apply (u v : (ι → R) × (ι → R)) : sympForm u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1 := rfl

/-- `ω` is antisymmetric. -/
theorem sympForm_swap (u v : (ι → R) × (ι → R)) : sympForm v u = -sympForm u v := by
  simp only [sympForm_apply, dotProduct_comm v.1, dotProduct_comm v.2]
  ring

/-- `ω` is alternating. -/
theorem sympForm_self (u : (ι → R) × (ι → R)) : sympForm u u = 0 := by
  simp [dotProduct_comm u.2]

theorem sympForm_isRefl : (sympForm : LinearMap.BilinForm R ((ι → R) × (ι → R))).IsRefl := fun u v h => by
  rw [sympForm_swap, h, neg_zero]

/-- **`ω` is nondegenerate**: `ω((x, z), (0, eᵢ)) = xᵢ` and `ω((x, z), (eᵢ, 0)) = −zᵢ`. -/
theorem sympForm_nondegenerate : (sympForm : LinearMap.BilinForm R ((ι → R) × (ι → R))).Nondegenerate := by
  classical
  have hl : LinearMap.SeparatingLeft (sympForm : LinearMap.BilinForm R ((ι → R) × (ι → R))) := by
    intro u hu
    ext i
    · simpa using hu (0, Pi.single i 1)
    · simpa using hu (Pi.single i 1, 0)
  exact ⟨hl, fun v hv => hl v fun u => by rw [sympForm_swap, hv u, neg_zero]⟩

/-- **Over `F₂` the signs vanish**: `ω((x, z), (x', z')) = x · z' + z · x'`. -/
theorem sympForm_zmod2 (u v : (ι → ZMod 2) × (ι → ZMod 2)) : sympForm u v = u.1 ⬝ᵥ v.2 + u.2 ⬝ᵥ v.1 := by
  rw [sympForm_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- **Isotropic**: `ω` vanishes on every two vectors of `W`. -/
def Isotropic (W : Submodule R ((ι → R) × (ι → R))) : Prop := ∀ u ∈ W, ∀ v ∈ W, sympForm u v = 0

theorem isotropic_iff_le (W : Submodule R ((ι → R) × (ι → R))) : Isotropic W ↔ W ≤ sympForm.orthogonal W :=
  ⟨fun h u hu => LinearMap.BilinForm.mem_orthogonal_iff.2 fun v hv => h v hv u hu,
    fun h u hu _ hv => LinearMap.BilinForm.mem_orthogonal_iff.1 (h hv) u hu⟩

end Form

/-! ## 2. Over a field: an isotropic subspace has at most half the dimension; Lagrangian = maximal isotropic -/

section Field

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- **Lagrangian**: isotropic of half the dimension of `K^ι × K^ι`. -/
def Lagrangian (W : Submodule K ((ι → K) × (ι → K))) : Prop := Isotropic W ∧ finrank K W = Fintype.card ι

theorem finrank_phase : finrank K ((ι → K) × (ι → K)) = 2 * Fintype.card ι := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  ring

/-- **`dim W + dim W^ω = 2n`**, from the nondegeneracy of `ω` (Mathlib's `finrank_orthogonal`). -/
theorem finrank_orthogonal_symp (W : Submodule K ((ι → K) × (ι → K))) :
    finrank K (sympForm.orthogonal W) = 2 * Fintype.card ι - finrank K W := by
  rw [LinearMap.BilinForm.finrank_orthogonal sympForm_nondegenerate, finrank_phase]

/-- **An isotropic subspace has dimension at most `n`.** -/
theorem isotropic_finrank_le {W : Submodule K ((ι → K) × (ι → K))} (h : Isotropic W) :
    finrank K W ≤ Fintype.card ι := by
  have h1 := Submodule.finrank_mono ((isotropic_iff_le W).1 h)
  rw [finrank_orthogonal_symp] at h1
  omega

/-- **A Lagrangian is its own symplectic complement**, and conversely. -/
theorem lagrangian_iff_orthogonal_eq {W : Submodule K ((ι → K) × (ι → K))} :
    Lagrangian W ↔ sympForm.orthogonal W = W := by
  constructor
  · rintro ⟨hiso, hdim⟩
    refine (Submodule.eq_of_le_of_finrank_eq ((isotropic_iff_le W).1 hiso) ?_).symm
    rw [finrank_orthogonal_symp]
    omega
  · intro h
    have h1 := finrank_orthogonal_symp W
    rw [h] at h1
    have h2 := Submodule.finrank_le W
    rw [finrank_phase] at h2
    exact ⟨(isotropic_iff_le W).2 h.ge, by omega⟩

/-- **A Lagrangian is a maximal isotropic subspace.** -/
theorem lagrangian_maximal {W W' : Submodule K ((ι → K) × (ι → K))} (hW : Lagrangian W) (hW' : Isotropic W')
    (hle : W ≤ W') : W = W' :=
  Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle)
    (hW.2 ▸ isotropic_finrank_le hW'))

end Field

/-! ## 3. Row spaces of `(X | Z)`, and the gauge `(1 | S)` -/

section RowSpace

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- The row space of the matrix `(X | Z)`: the pairs `(v X, v Z)`. -/
def rowSpace (X Z : Matrix κ ι R) : Submodule R ((ι → R) × (ι → R)) :=
  LinearMap.range ((Matrix.vecMulLinear X).prod (Matrix.vecMulLinear Z))

omit [Fintype ι] in
theorem mem_rowSpace (X Z : Matrix κ ι R) (v : κ → R) : (v ᵥ* X, v ᵥ* Z) ∈ rowSpace X Z := ⟨v, rfl⟩

/-- **`ω` on the row space is the matrix `X Zᵀ − Z Xᵀ`.** -/
theorem sympForm_vecMul (X Z : Matrix κ ι R) (v w : κ → R) :
    sympForm (v ᵥ* X, v ᵥ* Z) (w ᵥ* X, w ᵥ* Z) = v ⬝ᵥ ((X * Zᵀ - Z * Xᵀ) *ᵥ w) := by
  simp only [sympForm_apply, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

omit [Fintype κ] in
/-- The entries of `X Zᵀ − Z Xᵀ` are the values of `ω` on the rows. -/
theorem gram_apply (X Z : Matrix κ ι R) (i j : κ) : (X * Zᵀ - Z * Xᵀ) i j = sympForm (X i, Z i) (X j, Z j) := by
  simp [mul_apply, dotProduct, mul_comm]

/-- **The row space of `(X | Z)` is isotropic exactly when `X Zᵀ = Z Xᵀ`.** -/
theorem rowSpace_isotropic_iff (X Z : Matrix κ ι R) : Isotropic (rowSpace X Z) ↔ X * Zᵀ = Z * Xᵀ := by
  classical
  constructor
  · intro h
    rw [← sub_eq_zero]
    ext i j
    rw [gram_apply, Matrix.zero_apply]
    have := h _ (mem_rowSpace X Z (Pi.single i 1)) _ (mem_rowSpace X Z (Pi.single j 1))
    simp only [single_one_vecMul] at this
    exact this
  · rintro h _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    show sympForm (v ᵥ* X, v ᵥ* Z) (w ᵥ* X, w ᵥ* Z) = 0
    rw [sympForm_vecMul, h, sub_self, zero_mulVec, dotProduct_zero]

/-- **The symplectic gauge.** The row space of `(1 | S)` is isotropic exactly when `S` is symmetric. -/
theorem graph_isotropic_iff [DecidableEq ι] (S : Matrix ι ι R) : Isotropic (rowSpace (1 : Matrix ι ι R) S) ↔ Sᵀ = S := by
  rw [rowSpace_isotropic_iff, Matrix.one_mul, transpose_one, Matrix.mul_one]

end RowSpace

section Graph

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row space of `(1 | S)` has dimension `n`. -/
theorem finrank_graph (S : Matrix ι ι K) : finrank K (rowSpace (1 : Matrix ι ι K) S) = Fintype.card ι := by
  rw [rowSpace, LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
  intro v w h
  have := congrArg Prod.fst h
  simpa using this

/-- **The row space of `(1 | S)` is Lagrangian exactly when `S` is symmetric**: the gauge-fixed chart of the null
symplectic Grassmannian is the space of symmetric matrices. -/
theorem graph_lagrangian_iff (S : Matrix ι ι K) : Lagrangian (rowSpace (1 : Matrix ι ι K) S) ↔ Sᵀ = S :=
  ⟨fun h => (graph_isotropic_iff S).1 h.1, fun h => ⟨(graph_isotropic_iff S).2 h, finrank_graph S⟩⟩

end Graph

/-! ## 4. Mathlib's `J`, the symplectic group, and the tree's gauge -/

section MatrixJ

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- **`(X | Z) J (X | Z)ᵀ = Z Xᵀ − X Zᵀ`** for Mathlib's `J = (0, −1; 1, 0)`. -/
theorem fromCols_J (X Z : Matrix κ ι R) :
    fromCols X Z * Matrix.J ι R * (fromCols X Z)ᵀ = Z * Xᵀ - X * Zᵀ := by
  rw [Matrix.J, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

/-- **Null for Mathlib's `J` is isotropic for `ω`.** -/
theorem rowSpace_isotropic_iff_J (X Z : Matrix κ ι R) :
    Isotropic (rowSpace X Z) ↔ fromCols X Z * Matrix.J ι R * (fromCols X Z)ᵀ = 0 := by
  rw [rowSpace_isotropic_iff, fromCols_J, sub_eq_zero, eq_comm]

/-- **`(1 | S) J (1 | S)ᵀ = S − Sᵀ`.** -/
theorem fromCols_one_J (S : Matrix ι ι R) :
    fromCols (1 : Matrix ι ι R) S * Matrix.J ι R * (fromCols (1 : Matrix ι ι R) S)ᵀ = S - Sᵀ := by
  rw [fromCols_J, transpose_one, Matrix.mul_one, Matrix.one_mul]

/-- **The symplectic group acts on the null planes**: if `G J Gᵀ = 0` and `A J Aᵀ = J` then `(G A) J (G A)ᵀ = 0`. -/
theorem null_mul_symplectic {m : Type*} [Fintype m] {G : Matrix m (ι ⊕ ι) R} (hG : G * Matrix.J ι R * Gᵀ = 0)
    {A : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hA : A ∈ Matrix.symplecticGroup ι R) :
    (G * A) * Matrix.J ι R * (G * A)ᵀ = 0 := by
  rw [SymplecticGroup.mem_iff] at hA
  rw [transpose_mul, show G * A * Matrix.J ι R * (Aᵀ * Gᵀ) = G * (A * Matrix.J ι R * Aᵀ) * Gᵀ by
    simp only [Matrix.mul_assoc], hA, hG]

end MatrixJ

section Gauge

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Mathlib's `J` with its columns in the order of the tree's `gauge`: the first `k`, then the last `k`. -/
def Jfin (R : Type*) [CommRing R] (k : ℕ) : Matrix (Fin (k + k)) (Fin (k + k)) R :=
  (Matrix.J (Fin k) R).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The tree's `gauge S` is `fromCols 1 S` with its columns in the order of `Fin (k + k)`. -/
theorem gauge_eq_fromCols (S : Matrix (Fin k) (Fin k) R) :
    RH.AmplituhedronCodes.gauge S = (fromCols (1 : Matrix (Fin k) (Fin k) R) S).submatrix id finSumFinEquiv.symm := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp only [RH.AmplituhedronCodes.gauge, of_apply, Fin.addCases_left, submatrix_apply, id,
      finSumFinEquiv_symm_apply_castAdd, fromCols_apply_inl]
  · simp only [RH.AmplituhedronCodes.gauge, of_apply, Fin.addCases_right, submatrix_apply, id,
      finSumFinEquiv_symm_apply_natAdd, fromCols_apply_inr]

/-- **`(1 | S) J (1 | S)ᵀ = S − Sᵀ`**, on the tree's `gauge`. -/
theorem gauge_Jfin (S : Matrix (Fin k) (Fin k) R) :
    RH.AmplituhedronCodes.gauge S * Jfin R k * (RH.AmplituhedronCodes.gauge S)ᵀ = S - Sᵀ := by
  rw [gauge_eq_fromCols, Jfin, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, fromCols_one_J,
    submatrix_id_id]

/-- **The symplectic gauge, next to `gauge_null_iff`.** The plane `(1 | S)` is null for the symplectic form exactly when
`S` is symmetric, over every commutative ring. -/
theorem gauge_symp_null_iff (S : Matrix (Fin k) (Fin k) R) :
    RH.AmplituhedronCodes.gauge S * Jfin R k * (RH.AmplituhedronCodes.gauge S)ᵀ = 0 ↔ Sᵀ = S := by
  rw [gauge_Jfin, sub_eq_zero, eq_comm]

/-- **ABJM against six dimensions, at `q = 2`.** In the gauge `(1 | M)` the null orthogonal Grassmannian of ABJM
(`RH.AmplituhedronCodes.gauge_null_iff`) has `M Mᵀ = 1`; the null symplectic Grassmannian has `Mᵀ = M`. -/
theorem orthogonal_vs_symplectic (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (RH.AmplituhedronCodes.gauge M * (RH.AmplituhedronCodes.gauge M)ᵀ = 0 ↔ M * Mᵀ = 1) ∧
      (RH.AmplituhedronCodes.gauge M * Jfin (ZMod 2) k * (RH.AmplituhedronCodes.gauge M)ᵀ = 0 ↔ Mᵀ = M) :=
  ⟨RH.AmplituhedronCodes.gauge_null_iff M, gauge_symp_null_iff M⟩

end Gauge

/-! ## 5. Six-dimensional data: arXiv:1212.5605, (17.2)-(17.4) -/

section SixD

variable {R : Type*} [CommRing R] {l : Type*} [Fintype l] [DecidableEq l] {k : ℕ}

/-- The `2 × 2` symplectic block of one particle, `ε = (0, 1; −1, 0)`. -/
def eps (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

/-- **The paper's `J`** (17.4): block diagonal, one `ε` for each particle. Columns are indexed by `(α, a)`, the
little-group index `α` and the particle `a`. -/
def J6 (R : Type*) [CommRing R] (l : Type*) [DecidableEq l] : Matrix (Fin 2 × l) (Fin 2 × l) R :=
  blockDiagonal fun _ => eps R

/-- **The momentum of particle `a`** (17.2): `p_a^{IJ} = ε^{αβ} λ^I_{aα} λ^J_{aβ} = λ^I_{a1} λ^J_{a2} − λ^I_{a2} λ^J_{a1}`. -/
def mom (Λ : Matrix (Fin k) (Fin 2 × l) R) (a : l) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun I J => Λ I (0, a) * Λ J (1, a) - Λ I (1, a) * Λ J (0, a)

/-- The `λ_{a1}` columns of `Λ`. -/
def lamX (Λ : Matrix (Fin k) (Fin 2 × l) R) : Matrix (Fin k) l R := Matrix.of fun I a => Λ I (0, a)

/-- The `λ_{a2}` columns of `Λ`. -/
def lamZ (Λ : Matrix (Fin k) (Fin 2 × l) R) : Matrix (Fin k) l R := Matrix.of fun I a => Λ I (1, a)

/-- **`Λ J Λᵀ` is the total momentum** (17.4): `Λ J Λᵀ = Σ_a p_a`. -/
theorem mul_J6_mul (Λ : Matrix (Fin k) (Fin 2 × l) R) : Λ * J6 R l * Λᵀ = ∑ a, mom Λ a := by
  ext I J
  simp [J6, eps, mom, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sum_apply]
  ring

/-- `Λ J Λᵀ = X Zᵀ − Z Xᵀ` with `X`, `Z` the `λ_{a1}`, `λ_{a2}` columns. -/
theorem mul_J6_mul_eq (Λ : Matrix (Fin k) (Fin 2 × l) R) :
    Λ * J6 R l * Λᵀ = lamX Λ * (lamZ Λ)ᵀ - lamZ Λ * (lamX Λ)ᵀ := by
  ext I J
  simp [J6, eps, lamX, lamZ, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- **Momentum conservation is isotropy** (17.4): `Σ_a p_a = 0` exactly when the rows of `Λ`, read as pairs
`(λ_{·1}, λ_{·2})`, span an isotropic subspace for `ω`. -/
theorem momentum_conservation_iff_isotropic (Λ : Matrix (Fin k) (Fin 2 × l) R) :
    ∑ a, mom Λ a = 0 ↔ Isotropic (rowSpace (lamX Λ) (lamZ Λ)) := by
  rw [rowSpace_isotropic_iff, ← mul_J6_mul, mul_J6_mul_eq, sub_eq_zero]

omit [Fintype l] [DecidableEq l] in
/-- Each momentum is antisymmetric. -/
theorem mom_transpose (Λ : Matrix (Fin k) (Fin 2 × l) R) (a : l) : (mom Λ a)ᵀ = -mom Λ a := by
  ext I J
  simp [mom]
  ring

omit [Fintype l] [DecidableEq l] in
/-- **Each momentum is null** (17.2): in six dimensions `p_a` is an antisymmetric `4 × 4` matrix of determinant `0`. -/
theorem mom_det (Λ : Matrix (Fin 4) (Fin 2 × l) R) (a : l) : (mom Λ a).det = 0 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, mom]
  ring

end SixD

end RH.SymplecticCodes

end
