import Vendor.Whole.Dec29.AmplituhedronCodes.FlipTiling

/-!
# The codes are the points of ABJM's Grassmannian over `F₂`

Tom, 2026-12-29: "connect it to our lean hamming, golay and the codes from e8 geometry", "also we proved the gluing the amplitudrehdron".

Arkani-Hamed, Bourjaily, Cachazo, Goncharov, Postnikov and Trnka (arXiv:1212.5605, §13.2) build the on-shell diagrams of the ABJM theory from one
four-point vertex, a null 2-plane in `G(2, 4)`, `C · Cᵀ = 0` ((13.9)-(13.10)); gluing keeps a plane null ((13.23)-(13.24)), so every diagram is a
point of the null Grassmannian of `k`-planes in `2k` dimensions, and in the gauge where the first `k` columns are the identity it is
`C = −i(i 1 | R)` with `R ∈ SO(k)` (13.30), a product of rotations in 2-planes. Huang and Wen (arXiv:1309.3252, (2.14)-(2.15)) write the same as
`1 + c cᵀ = 0` and find that a maximal minor and its complement agree up to `±iᵏ`.

Over `F₂` a null `k`-plane in `F₂^{2k}` is a self-dual binary code, and `i = 1` because `−1 = 1`:

* **`gauge_mul_transpose`**, **`gauge_null_iff`**: over any commutative ring `(1 | R)(1 | R)ᵀ = 1 + R Rᵀ`; over `F₂` the plane `(1 | R)` is null exactly
  when `R Rᵀ = 1`, `R` orthogonal.
* **`golay_gauge`**, **`golayA_orth`**: the tree's Golay generator `golayGen` is literally `(1₁₂ | A)`, and `A Aᵀ = 1` follows from the tree's
  `golay_orth`. **`ham_gauge`**, **`hamB_orth`**: the tree's `E₈` code `hamGen`, with coordinates 3 and 4 exchanged, is the row space of `(1₄ | B)`,
  `B Bᵀ = 1`, and `B = J + rev` (`hamB_eq`): the transvection `x ↦ x + (Σ x)·1` followed by reversing the order.
* **`det_ne_zero_compl`**: over any field, for a null plane `G Gᵀ = 0`, if the columns `σ` are a basis then so are any `k` columns `τ` covering the
  rest. Over `F₂`, **`det_eq_compl`**: a maximal minor equals the complementary one, Huang and Wen's `±iᵏ` at `q = 2`; for codes, the complement of an
  information set is an information set. **`golayA_det`**: `det A = 1`, read off from the identity block without computing a `12 × 12`
  determinant.
* **`abjm_vertex_null`**: the vertex `(1 0 −is ic; 0 1 ic is)` is null for every angle (the signs as needed for `C Cᵀ = 0`; the arXiv text prints
  the matrix without them). **`vertex_null_iff`**, **`vertex_angles`**: over `F₂` the vertex `(1 0 s c; 0 1 c s)` is null exactly when `c² + s² = 1`,
  and then `(c, s)` is `(1, 0)` or `(0, 1)`: the 2-plane rotation is the identity or the swap.

**What it says.** ABJM's Grassmannian, read at the prime 2, is the space of self-dual codes, and its gauge-fixed matrix `R` is an orthogonal matrix
over `F₂`. The Hamming code is one transvection, the Golay code the matrix `A` of the tree's generator. The vertex over `F₂` can only turn by a
quarter turn, so the products of 2-plane rotations that the on-shell gluing builds are permutations, `R = P`, the codes `{(x, Px)}`: the `E₈` code,
whose `B` has rows of weight 3 (`hamB_rows`), is not among them. The tree's own gluing of the amplituhedron is cluster amalgamation, §15.3 of the
same paper: `RH.GrassmannCluster.left_half`, `right_half`, `seam` (the seed of `Gr(3, 8)` is two seeds of `Gr(3, 6)` and a seam) and `halves_D4`,
`glue_root_counts` (`E₈` is two `D₄` and a glue, `240 = 48 + 3 · 64`).

**The gluing** of two legs (ABJM's projection at `q = 2`: keep `x_A = x_B`, delete both) is `Glue.lean`: it takes a self-dual code of length
`n + 2` to one of length `n` and lowers the dimension by one (`glue_selfDual`, `finrank_glue`).

**What is not here.** The count of null planes over `F₂`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronCodes

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. The gauge `(1 | R)` -/

/-- The plane `(1 | R)`: the identity on the first `k` columns, `R` on the last `k`. -/
def gauge {S : Type*} [CommRing S] {k : ℕ} (R : Matrix (Fin k) (Fin k) S) : Matrix (Fin k) (Fin (k + k)) S :=
  Matrix.of fun i j => Fin.addCases (fun a => (1 : Matrix (Fin k) (Fin k) S) i a) (fun b => R i b) j

/-- **`(1 | R)(1 | R)ᵀ = 1 + R Rᵀ`.** -/
theorem gauge_mul_transpose {S : Type*} [CommRing S] {k : ℕ} (R : Matrix (Fin k) (Fin k) S) :
    gauge R * (gauge R)ᵀ = 1 + R * Rᵀ := by
  ext i j
  simp only [mul_apply, transpose_apply, Fin.sum_univ_add, gauge, of_apply, Fin.addCases_left, Fin.addCases_right,
    Matrix.add_apply]
  congr 1
  simp [one_apply]

theorem mat_add_self {m n : Type*} (X : Matrix m n (ZMod 2)) : X + X = 0 := by
  ext i j
  exact z2_add_self _

/-- **Over `F₂` the plane `(1 | R)` is null exactly when `R` is orthogonal** (arXiv:1212.5605, (13.30), at `i = 1`). -/
theorem gauge_null_iff {k : ℕ} (R : Matrix (Fin k) (Fin k) (ZMod 2)) : gauge R * (gauge R)ᵀ = 0 ↔ R * Rᵀ = 1 := by
  rw [gauge_mul_transpose]
  constructor
  · intro h
    calc R * Rᵀ = (1 + R * Rᵀ) + 1 := by rw [add_comm (1 : Matrix _ _ _), add_assoc, mat_add_self, add_zero]
      _ = 1 := by rw [h, zero_add]
  · intro h
    rw [h, mat_add_self]

/-! ## 2. The Golay and Hamming codes in the gauge -/

theorem golay_left : golayGen.submatrix id (Fin.castAdd 12) = 1 := by decide +kernel

/-- The right half of the tree's Golay generator. -/
def golayA : Matrix (Fin 12) (Fin 12) (ZMod 2) := golayGen.submatrix id (Fin.natAdd 12)

/-- **The tree's Golay generator is `(1 | A)`.** -/
theorem golay_gauge : golayGen = gauge golayA := by decide +kernel

/-- **`A` is orthogonal over `F₂`**, from the self-duality of the Golay code. -/
theorem golayA_orth : golayA * golayAᵀ = 1 := (gauge_null_iff golayA).1 (golay_gauge ▸ golay_orth)

/-- Exchanging coordinates 3 and 4. -/
def hamPerm : Fin 8 → Fin 8 := ![0, 1, 2, 4, 3, 5, 6, 7]

/-- The row operation taking the permuted Hamming generator to its gauge; it is its own inverse. -/
def hamP : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The orthogonal matrix of the Hamming code. -/
def hamB : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 1, 1, 0; 1, 1, 0, 1; 1, 0, 1, 1; 0, 1, 1, 1]

theorem hamP_sq : hamP * hamP = 1 := by decide +kernel

/-- **The `E₈` code in the gauge**: `hamP · hamGen` (coordinates 3 and 4 exchanged) is `(1 | B)`. -/
theorem ham_gauge : hamP * hamGen.submatrix id hamPerm = gauge hamB := by decide +kernel

theorem hamB_orth : hamB * hamBᵀ = 1 := by decide +kernel

/-- `B = J + rev`: the all-ones transvection composed with the reversal. -/
theorem hamB_eq : hamB = (Matrix.of (fun _ _ => (1 : ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2)) +
    Matrix.of (fun (i j : Fin 4) => if (i : ℕ) + j = 3 then (1 : ZMod 2) else 0) := by decide +kernel

/-- The rows of `B` have weight 3, so `B` is not a permutation matrix. -/
theorem hamB_rows : ∀ i, wt (hamB i) = 3 := by decide +kernel

/-- Invertible row operations keep the code. -/
theorem rowCode_mul_of_inv {k n : ℕ} (P Q : Matrix (Fin k) (Fin k) (ZMod 2)) (hQP : Q * P = 1)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) : rowCode (P * G) = rowCode G := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    exact ⟨v ᵥ* P, by simp [vecMul_vecMul]⟩
  · rintro w ⟨v, rfl⟩
    exact ⟨v ᵥ* Q, by simp [vecMul_vecMul, ← Matrix.mul_assoc, hQP]⟩

/-- **The permuted `E₈` code is the row space of `(1 | B)`.** -/
theorem ham_rowCode_gauge : rowCode (hamGen.submatrix id hamPerm) = rowCode (gauge hamB) := by
  rw [← ham_gauge, rowCode_mul_of_inv hamP hamP hamP_sq]

/-! ## 3. Complementary minors -/

theorem vecMul_submatrix {F : Type*} [CommRing F] {k n m : ℕ} (v : Fin k → F) (G : Matrix (Fin k) (Fin n) F) (e : Fin m → Fin n) :
    v ᵥ* G.submatrix id e = (v ᵥ* G) ∘ e := by
  funext j
  simp [vecMul, dotProduct, submatrix_apply]

/-- **For a null plane, the complement of a basis spans.** Over any field, if `G Gᵀ = 0` and the columns `σ` are independent, then any `k` columns `τ`
that cover the other columns are independent. -/
theorem det_ne_zero_compl {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (hG : G * Gᵀ = 0)
    {σ τ : Fin k → Fin n} (hσ : Function.Injective σ) (hcov : ∀ j, (∃ i, σ i = j) ∨ ∃ i, τ i = j)
    (h : (G.submatrix id σ).det ≠ 0) : (G.submatrix id τ).det ≠ 0 := by
  intro hτ
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hτ
  set w := x ᵥ* G with hw
  have hwτ : ∀ i, w (τ i) = 0 := fun i => by
    have := congrFun hx i
    rwa [vecMul_submatrix] at this
  have horth : ∀ z : Fin k → F, w ⬝ᵥ (z ᵥ* G) = 0 := by
    intro z
    rw [← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, hw, Matrix.vecMul_vecMul, hG, Matrix.vecMul_zero,
      zero_dotProduct]
  have hsum : ∀ u : Fin n → F, w ⬝ᵥ u = ∑ i, w (σ i) * u (σ i) := by
    intro u
    unfold dotProduct
    rw [← Finset.sum_image (f := fun j => w j * u j) (fun a _ b _ hab => hσ hab)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    simp only [Finset.mem_image, mem_univ, true_and, not_exists] at hj
    rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd hi (hj i)
    · rw [← hi, hwτ, zero_mul]
  have hu : IsUnit (G.submatrix id σ).det := isUnit_iff_ne_zero.2 h
  have hwσ : ∀ i, w (σ i) = 0 := by
    intro i
    set z := (Pi.single i 1 : Fin k → F) ᵥ* (G.submatrix id σ)⁻¹ with hzdef
    have hz : z ᵥ* G.submatrix id σ = Pi.single i 1 := by
      rw [hzdef, vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, vecMul_one]
    have e2 : ∀ i', (z ᵥ* G) (σ i') = (Pi.single i 1 : Fin k → F) i' := fun i' => by
      rw [← hz, vecMul_submatrix]
      rfl
    have := horth z
    rw [hsum] at this
    simp only [e2, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true] at this
    exact this
  have hzero : x ᵥ* G.submatrix id σ = 0 := by
    rw [vecMul_submatrix]
    funext i
    exact hwσ i
  exact h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨x, hx0, hzero⟩)

/-- **Over `F₂` a maximal minor of a null plane equals the complementary one**: Huang and Wen's `M_σ / M_σ̄ = ±iᵏ` at `q = 2`. For a self-dual code:
the complement of an information set is an information set. -/
theorem det_eq_compl {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hG : G * Gᵀ = 0) {σ τ : Fin k → Fin n}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) (hcov : ∀ j, (∃ i, σ i = j) ∨ ∃ i, τ i = j) :
    (G.submatrix id σ).det = (G.submatrix id τ).det := by
  have h1 := det_ne_zero_compl G hG hσ hcov
  have h2 := det_ne_zero_compl G hG hτ (fun j => (hcov j).symm)
  by_cases ha : (G.submatrix id σ).det = 0
  · by_cases hb : (G.submatrix id τ).det = 0
    · rw [ha, hb]
    · exact absurd ha (h2 hb)
  · rw [(z2_ne_zero_iff _).1 ha, (z2_ne_zero_iff _).1 (h1 ha)]

/-- **`det A = 1`**, from the identity block of the Golay generator and self-duality. -/
theorem golayA_det : golayA.det = 1 := by
  have h := det_eq_compl golayGen golay_orth (σ := Fin.castAdd 12) (τ := Fin.natAdd 12) (Fin.castAdd_injective _ _)
    (Fin.natAdd_injective _ _) (fun j => by
      by_cases hj : (j : ℕ) < 12
      · exact Or.inl ⟨⟨j, hj⟩, Fin.ext (by simp)⟩
      · exact Or.inr ⟨⟨j - 12, by omega⟩, Fin.ext (by simp; omega)⟩)
  rw [golay_left, det_one] at h
  exact h.symm

/-! ## 4. The four-point vertex -/

open Complex in
/-- **ABJM's four-point vertex is null** for every angle (arXiv:1212.5605, (13.10), with the signs `C Cᵀ = 0` needs). -/
theorem abjm_vertex_null (θ : ℂ) :
    let C : Matrix (Fin 2) (Fin 4) ℂ := !![1, 0, -I * sin θ, I * cos θ; 0, 1, I * cos θ, I * sin θ]
    C * Cᵀ = 0 := by
  intro C
  have hsc := sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C, mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp only [I_sq] <;>
    linear_combination (-1 : ℂ) * hsc

/-- The vertex over `F₂`, where `i = 1`. -/
def vertex (c s : ZMod 2) : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, s, c; 0, 1, c, s]

/-- **Over `F₂` the vertex is null exactly when `c² + s² = 1`.** -/
theorem vertex_null_iff (c s : ZMod 2) : vertex c s * (vertex c s)ᵀ = 0 ↔ c ^ 2 + s ^ 2 = 1 := by
  revert c s
  decide +kernel

/-- **The vertex over `F₂` turns by a quarter turn or not at all**: `(c, s) = (1, 0)` or `(0, 1)`. -/
theorem vertex_angles (c s : ZMod 2) (h : c ^ 2 + s ^ 2 = 1) : (c = 1 ∧ s = 0) ∨ (c = 0 ∧ s = 1) := by
  revert c s
  decide

end RH.AmplituhedronCodes

end
