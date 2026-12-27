import Mathlib
import Vendor.Whole.Dec27.EichlerProof.QuadricCount

/-!
# The isotropic vectors orthogonal to a nondegenerate subspace

**The count** (`card_isotropic_perp_span`). Let `F` be a finite field with `q` elements, `ringChar F ≠ 2`, `χ` its quadratic
character, `G` a symmetric invertible `n × n` matrix and `x₁, …, x_g` vectors of `Fⁿ` whose Gram matrix
`T = (xᵢ · G xⱼ)` is invertible. Then the `y` with `y · Gy = 0` and `xᵢ · Gy = 0` for every `i` number

* `q^{n−g−1}` when `n − g` is odd;
* `q^{n−g−1} + χ((−1)^{(n−g)/2} det G det T)(q^{(n−g)/2} − q^{(n−g)/2−1})` when `n − g` is even (`1` at `n = g`).

**Why.** `W = span(x)` is nondegenerate (its Gram matrix in the basis `x` is `T`, `nondegenerate_iff_det_ne_zero`), so
`Fⁿ = W ⊕ W^⊥` and `W^⊥` is nondegenerate of dimension `n − g` (Mathlib's `isCompl_orthogonal_of_restrict_nondegenerate`,
`restrict_nondegenerate_iff_isCompl_orthogonal`, `orthogonal_orthogonal`, `finrank_orthogonal`). An orthogonal basis
`v` of `W^⊥` (`exists_orthogonal_basis`) turns the count into the diagonal count of `w = (B(vⱼ, vⱼ))`
(`count_eq_diagCount`), which is `diagCount_odd` in odd rank and `RH.PlaneJoins.diagCount_mul` in even rank
(`diagCount_zero_parity`). The discriminant: in the basis `x ⊔ v` of `Fⁿ` the Gram matrix is `T ⊕ diag(w)`, so
`det(Q)² det G = det T · Π wⱼ` (`Q` the matrix of the basis); hence `Π wⱼ ≡ det G · det T` modulo nonzero squares.

**Corollaries.** Over `𝔽_p`, `p` odd (`card_isotropic_perp_span_zmod`, and `card_isotropic_perp_span_ne_zero` for the
nonzero vectors: one less). One vector `x` with `x · Gx ≠ 0`, every `n` (`card_isotropic_perp_vec`): for `n` even it is
`card_isotropic_perp_field`'s `q^{n−2}`; for `n` odd it is `q^{n−2} + χ((−1)^{(n−1)/2} det G · x·Gx)(q^{(n−1)/2} − q^{(n−3)/2})`.
Two instances where the hypotheses hold (`perp_span_example_three`, `perp_span_example_five`): over `𝔽₃` the
`y ∈ 𝔽₃²` with `y · y = 0`, `y₀ = 0` are `1`; over `𝔽₅` the `y ∈ 𝔽₅³` with `y · y = 0`, `y₀ = 0` are `9`.

What it says: cutting a quadric by the orthogonal complement of a nondegenerate `g`-frame gives a quadric of rank `n − g`
whose discriminant is `det G · det T`. The frame enters the count only through `χ(det T)`, and only when `n − g` is even.
This is `λ(x̄)` of `RH.EichlerProof.LatModP.perpCount` in the frame sum.
-/

set_option autoImplicit false

namespace RH.EichlerProof

open Finset Matrix

section PerpSpan

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)

include hF in
/-- **The zeros of a nondegenerate diagonal form, both parities.** For `w : Fin m → F` with every `wᵢ ≠ 0`,
`#{Σ wᵢ yᵢ² = 0} = q^{m−1} + χ((−1)^{m/2} Π wᵢ)(q^{m/2} − q^{m/2−1})` for `m` even (`1` at `m = 0`), `q^{m−1}` for `m`
odd. -/
theorem diagCount_zero_parity (m : ℕ) (w : Fin m → F) (hw : ∀ i, w i ≠ 0) :
    RH.PlaneJoins.diagCount w 0 =
      if Even m then
        (Fintype.card F : ℤ) ^ (m - 1) + quadraticChar F ((-1) ^ (m / 2) * ∏ i, w i) *
          ((Fintype.card F : ℤ) ^ (m / 2) - (Fintype.card F : ℤ) ^ (m / 2 - 1))
      else (Fintype.card F : ℤ) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [RH.PlaneJoins.diagCount]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := RH.PlaneJoins.diagCount_mul hF (j + 1) rfl w hw 0
    rw [RH.PlaneJoins.nuQ, if_pos rfl] at h
    rw [if_pos (even_two_mul (j + 1)), show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show 2 * (j + 1) / 2 = j + 1 by omega, show j + 1 - 1 = j by omega]
    have hq0 : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine mul_left_cancel₀ hq0 ?_
    rw [h]
    ring
  · rw [if_neg (Nat.not_even_two_mul_add_one k), diagCount_odd hF k w hw 0,
      show 2 * k + 1 - 1 = 2 * k by omega]
    simp only [mul_zero, zero_mul, quadraticChar_zero, add_zero]

include hF in
/-- **The isotropic vectors orthogonal to a nondegenerate `g`-frame.** For `G` symmetric invertible of size `n` and
`x₁, …, x_g` with invertible Gram matrix `T = (xᵢ · G xⱼ)`, the `y` with `y · Gy = 0` and `xᵢ · Gy = 0` for all `i`
number `q^{n−g−1}` if `n − g` is odd, and `q^{n−g−1} + χ((−1)^{(n−g)/2} det G det T)(q^{(n−g)/2} − q^{(n−g)/2−1})` if
`n − g` is even. -/
theorem card_isotropic_perp_span {n g : ℕ} (G : Matrix (Fin n) (Fin n) F) (hsymm : Gᵀ = G) (hdet : G.det ≠ 0)
    (x : Fin g → Fin n → F) (hT : (Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j)).det ≠ 0) :
    ((Finset.univ.filter fun y : Fin n → F => y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0).card : ℤ) =
      if Even (n - g) then
        (Fintype.card F : ℤ) ^ (n - g - 1) +
          quadraticChar F ((-1) ^ ((n - g) / 2) * G.det * (Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j)).det) *
            ((Fintype.card F : ℤ) ^ ((n - g) / 2) - (Fintype.card F : ℤ) ^ ((n - g) / 2 - 1))
      else (Fintype.card F : ℤ) ^ (n - g - 1) := by
  classical
  set T : Matrix (Fin g) (Fin g) F := Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j) with hTdef
  set B := Matrix.toBilin' G with hBdef
  have hBapp : ∀ u v, B u v = u ⬝ᵥ (G *ᵥ v) := Matrix.toBilin'_apply' G
  have hBsym : ∀ u v, B u v = B v u := fun u v => by
    rw [hBapp, hBapp, RH.PlaneJoins.dot_transpose G u v, hsymm]
  have hRefl : LinearMap.BilinForm.IsRefl B := fun u v h => by rw [hBsym]; exact h
  have hnd : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hdet
  -- the frame is independent: `T c = 0` for every relation `Σ cⱼ xⱼ = 0`
  have hli : LinearIndependent F x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : T *ᵥ c = 0 := by
      funext i
      have h1 : B (x i) (∑ j, c j • x j) = 0 := by rw [hc, map_zero]
      rw [map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      have h2 : ∀ j, T i j * c j = c j * B (x i) (x j) := fun j => by
        show x i ⬝ᵥ (G *ᵥ x j) * c j = c j * B (x i) (x j)
        rw [hBapp, mul_comm]
      show ∑ j, T i j * c j = 0
      rw [Finset.sum_congr rfl fun j _ => h2 j]
      exact h1
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hT h0)
  have hgn : g ≤ n := by
    have h := Submodule.finrank_le (Submodule.span F (Set.range x))
    rwa [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun] at h
  -- `W = span x` is nondegenerate: its Gram matrix in the basis `x` is `T`
  have hndW : (B.restrict (Submodule.span F (Set.range x))).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.Basis.span hli)]
    have hTW : LinearMap.BilinForm.toMatrix (Module.Basis.span hli) (B.restrict (Submodule.span F (Set.range x))) = T := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      show B (Module.Basis.span hli i : Fin n → F) (Module.Basis.span hli j : Fin n → F) = T i j
      rw [Module.Basis.coe_span_apply, Module.Basis.coe_span_apply, hBapp]
      rfl
    rw [hTW]
    exact hT
  -- so `Fⁿ = W ⊕ W^⊥`, and `W^⊥` is nondegenerate of dimension `n − g`
  have hcompl : IsCompl (Submodule.span F (Set.range x)) (B.orthogonal (Submodule.span F (Set.range x))) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hRefl hndW
  have hndP : (B.restrict (B.orthogonal (Submodule.span F (Set.range x)))).Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hRefl,
      LinearMap.BilinForm.orthogonal_orthogonal hnd hRefl]
    exact hcompl.symm
  have hrank : Module.finrank F (B.orthogonal (Submodule.span F (Set.range x))) = n - g := by
    rw [LinearMap.BilinForm.finrank_orthogonal hnd, Module.finrank_fin_fun, finrank_span_eq_card hli,
      Fintype.card_fin]
  have hmem : ∀ y : Fin n → F,
      y ∈ B.orthogonal (Submodule.span F (Set.range x)) ↔ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0 := by
    intro y
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h i
      rw [← hBapp]
      exact h (x i) (Submodule.subset_span (Set.mem_range_self i))
    · intro h u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [hBapp, h i, mul_zero]
  set Wp := B.orthogonal (Submodule.span F (Set.range x)) with hWp
  -- an orthogonal basis of `W^⊥`
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  have hBPs : LinearMap.IsSymm (B.restrict Wp) :=
    LinearMap.BilinForm.isSymm_iff.1 ⟨fun u v => hBsym u v⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBPs
  set v := v0.reindex (finCongr hrank) with hvdef
  have hv : ∀ i j, i ≠ j → B.restrict Wp (v i) (v j) = 0 := by
    intro i j hij
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv0 fun h => hij ((finCongr _).symm.injective h)
  set w : Fin (n - g) → F := fun i => B.restrict Wp (v i) (v i) with hwdef
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    show B.restrict Wp (v i) (v i) ≠ 0
    rw [Module.Basis.reindex_apply]
    exact LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv0 hndP _
  -- the count is the diagonal count of `w`
  have hcount : ((Finset.univ.filter fun y : Fin n → F => y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0).card : ℤ) =
      RH.PlaneJoins.diagCount w 0 := by
    rw [← count_eq_diagCount (B.restrict Wp) v w (fun _ => rfl) hv 0, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun y hy => (⟨y, (hmem y).2 (Finset.mem_filter.1 hy).2.2⟩ : Wp)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      show B y y = 0
      rw [hBapp]
      exact hy.1
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨u.1, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, (hmem u.1).1 u.2⟩
      rw [← hBapp]
      exact hu
  -- the discriminant: in the basis `x ⊔ v` the Gram matrix is `T ⊕ diag w`
  have hgm : g + (n - g) = n := by omega
  set e : Fin g ⊕ Fin (n - g) ≃ Fin n := finSumFinEquiv.trans (finCongr hgm) with hedef
  set f : Fin g ⊕ Fin (n - g) → Fin n → F := Sum.elim x fun j => (v j : Fin n → F) with hfdef
  have hblock : ∀ a b, f a ⬝ᵥ (G *ᵥ f b) = Matrix.fromBlocks T 0 0 (Matrix.diagonal w) a b := by
    rintro (i | i) (j | j)
    · rfl
    · show x i ⬝ᵥ (G *ᵥ (v j : Fin n → F)) = 0
      exact (hmem _).1 (v j).2 i
    · show (v i : Fin n → F) ⬝ᵥ (G *ᵥ x j) = 0
      rw [← hBapp, hBsym, hBapp]
      exact (hmem _).1 (v i).2 j
    · show (v i : Fin n → F) ⬝ᵥ (G *ᵥ (v j : Fin n → F)) = Matrix.diagonal w i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq]
        exact (hBapp _ _).symm
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact (hBapp _ _).symm.trans (hv i j hij)
  set Q : Matrix (Fin n) (Fin n) F := Matrix.of fun r a => f (e.symm a) r with hQdef
  have hQ : Qᵀ * G * Q = (Matrix.fromBlocks T 0 0 (Matrix.diagonal w)).submatrix e.symm e.symm := by
    ext a b
    rw [Matrix.mul_mul_apply, Matrix.submatrix_apply, ← hblock]
    rfl
  have hdetQ : Q.det ^ 2 * G.det = T.det * ∏ i, w i := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal] at h
    rw [← h]
    ring
  have hwprod : ∏ i, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw i
  have hQ0 : Q.det ≠ 0 := by
    intro h0
    have h1 : T.det * ∏ i, w i ≠ 0 := mul_ne_zero hT hwprod
    rw [← hdetQ, h0] at h1
    exact h1 (by ring)
  have hchi : ∀ k : ℕ, quadraticChar F ((-1) ^ k * ∏ i, w i) = quadraticChar F ((-1) ^ k * G.det * T.det) := by
    intro k
    have key : (-1) ^ k * (∏ i, w i) * T.det ^ 2 = Q.det ^ 2 * ((-1) ^ k * G.det * T.det) := by
      linear_combination (-((-1 : F) ^ k * T.det)) * hdetQ
    have h := congrArg (quadraticChar F) key
    rw [map_mul (quadraticChar F) ((-1) ^ k * ∏ i, w i) (T.det ^ 2),
      map_mul (quadraticChar F) (Q.det ^ 2) ((-1) ^ k * G.det * T.det),
      quadraticChar_sq_one' hT, quadraticChar_sq_one' hQ0, mul_one, one_mul] at h
    exact h
  rw [hcount, diagCount_zero_parity hF (n - g) w hw, hchi]

include hF in
/-- **One anisotropic vector, every `n`**: for `x · Gx ≠ 0`, the isotropic `y ⊥ x` number `q^{n−2}` for `n` even (as in
`card_isotropic_perp_field`) and `q^{n−2} + χ((−1)^{(n−1)/2} det G · x·Gx)(q^{(n−1)/2} − q^{(n−3)/2})` for `n` odd. -/
theorem card_isotropic_perp_vec {n : ℕ} (G : Matrix (Fin n) (Fin n) F) (hsymm : Gᵀ = G) (hdet : G.det ≠ 0)
    (x : Fin n → F) (hx : x ⬝ᵥ (G *ᵥ x) ≠ 0) :
    ((Finset.univ.filter fun y : Fin n → F => y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0).card : ℤ) =
      if Even (n - 1) then
        (Fintype.card F : ℤ) ^ (n - 2) + quadraticChar F ((-1) ^ ((n - 1) / 2) * G.det * (x ⬝ᵥ (G *ᵥ x))) *
          ((Fintype.card F : ℤ) ^ ((n - 1) / 2) - (Fintype.card F : ℤ) ^ ((n - 1) / 2 - 1))
      else (Fintype.card F : ℤ) ^ (n - 2) := by
  have hT1 : (Matrix.of fun _ _ : Fin 1 => x ⬝ᵥ (G *ᵥ x)).det = x ⬝ᵥ (G *ᵥ x) := Matrix.det_unique _
  have h := card_isotropic_perp_span hF G hsymm hdet (fun _ : Fin 1 => x) (by rw [hT1]; exact hx)
  rw [show n - 1 - 1 = n - 2 by omega] at h
  have hset : (Finset.univ.filter fun y : Fin n → F => y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0) =
      Finset.univ.filter fun y : Fin n → F =>
        y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i : Fin 1, (fun _ : Fin 1 => x) i ⬝ᵥ (G *ᵥ y) = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  rw [hset]
  refine h.trans ?_
  simp only [hT1]

end PerpSpan

/-- **Over `𝔽_p`, `p` odd: the isotropic vectors orthogonal to a nondegenerate `g`-frame.** -/
theorem card_isotropic_perp_span_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n g : ℕ}
    (G : Matrix (Fin n) (Fin n) (ZMod p)) (hsymm : Gᵀ = G) (hdet : IsUnit G.det)
    (x : Fin g → Fin n → ZMod p) (hT : IsUnit (Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j)).det) :
    ((Finset.univ.filter fun y : Fin n → ZMod p => y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0).card : ℤ) =
      if Even (n - g) then
        (p : ℤ) ^ (n - g - 1) +
          quadraticChar (ZMod p) ((-1) ^ ((n - g) / 2) * G.det * (Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j)).det) *
            ((p : ℤ) ^ ((n - g) / 2) - (p : ℤ) ^ ((n - g) / 2 - 1))
      else (p : ℤ) ^ (n - g - 1) := by
  rw [card_isotropic_perp_span (by rw [ZMod.ringChar_zmod_n]; exact hp2) G hsymm hdet.ne_zero x hT.ne_zero,
    ZMod.card]

/-- **The nonzero ones**: one less, `0` being the only vector removed. This is `λ(x̄)` of the frame sum. -/
theorem card_isotropic_perp_span_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n g : ℕ}
    (G : Matrix (Fin n) (Fin n) (ZMod p)) (hsymm : Gᵀ = G) (hdet : IsUnit G.det)
    (x : Fin g → Fin n → ZMod p) (hT : IsUnit (Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j)).det) :
    ((Finset.univ.filter fun y : Fin n → ZMod p =>
        y ≠ 0 ∧ y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0).card : ℤ) =
      (if Even (n - g) then
        (p : ℤ) ^ (n - g - 1) +
          quadraticChar (ZMod p) ((-1) ^ ((n - g) / 2) * G.det * (Matrix.of fun i j => x i ⬝ᵥ (G *ᵥ x j)).det) *
            ((p : ℤ) ^ ((n - g) / 2) - (p : ℤ) ^ ((n - g) / 2 - 1))
      else (p : ℤ) ^ (n - g - 1)) - 1 := by
  have hset : (Finset.univ.filter fun y : Fin n → ZMod p =>
        y ≠ 0 ∧ y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0) =
      (Finset.univ.filter fun y : Fin n → ZMod p =>
        y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0).erase 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have h0 : (0 : Fin n → ZMod p) ∈
      (Finset.univ.filter fun y : Fin n → ZMod p => y ⬝ᵥ (G *ᵥ y) = 0 ∧ ∀ i, x i ⬝ᵥ (G *ᵥ y) = 0) := by
    simp
  rw [hset, Finset.card_erase_of_mem h0, Nat.cast_sub (Finset.one_le_card.2 ⟨0, h0⟩), Nat.cast_one,
    card_isotropic_perp_span_zmod hp2 G hsymm hdet x hT]

/-- **The hypotheses hold, odd corank**: over `𝔽₃`, `G = 1` on `𝔽₃²`, the frame `e₀` (Gram `1`): `n − g = 1`, and the
count is `3⁰ = 1` (only `y = 0` has `y₀ = 0` and `y₁² = 0`). -/
theorem perp_span_example_three :
    ((Finset.univ.filter fun y : Fin 2 → ZMod 3 => y ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ y) = 0 ∧
      ∀ i : Fin 1, (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ZMod 3)) i ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ y) = 0).card : ℤ) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hgram : (Matrix.of fun i j : Fin 1 => (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ZMod 3)) i ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ZMod 3)) j)).det = 1 := by
    rw [Matrix.det_unique]
    simp
  rw [card_isotropic_perp_span_zmod (by norm_num) _ Matrix.transpose_one (by rw [Matrix.det_one]; exact isUnit_one) _
    (by rw [hgram]; exact isUnit_one)]
  norm_num

/-- **The hypotheses hold, even corank, the character seen**: over `𝔽₅`, `G = 1` on `𝔽₅³`, the frame `e₀`: `n − g = 2`
and `χ₅(−1) = 1`, so the count is `5 + (5 − 1) = 9` (`y₀ = 0`, `y₂ = ±2y₁`). -/
theorem perp_span_example_five :
    ((Finset.univ.filter fun y : Fin 3 → ZMod 5 => y ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) *ᵥ y) = 0 ∧
      ∀ i : Fin 1, (fun _ : Fin 1 => (Pi.single 0 1 : Fin 3 → ZMod 5)) i ⬝ᵥ
        ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) *ᵥ y) = 0).card : ℤ) = 9 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hgram : (Matrix.of fun i j : Fin 1 => (fun _ : Fin 1 => (Pi.single 0 1 : Fin 3 → ZMod 5)) i ⬝ᵥ
      ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) *ᵥ (fun _ : Fin 1 => (Pi.single 0 1 : Fin 3 → ZMod 5)) j)).det = 1 := by
    rw [Matrix.det_unique]
    simp
  have hchi : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; norm_num), ZMod.card]
    exact ZMod.χ₄_nat_one_mod_four (by norm_num)
  rw [card_isotropic_perp_span_zmod (by norm_num) _ Matrix.transpose_one (by rw [Matrix.det_one]; exact isUnit_one) _
    (by rw [hgram]; exact isUnit_one)]
  simp only [hgram, Matrix.det_one]
  norm_num [hchi]

end RH.EichlerProof

#print axioms RH.EichlerProof.diagCount_zero_parity
#print axioms RH.EichlerProof.card_isotropic_perp_span
#print axioms RH.EichlerProof.card_isotropic_perp_vec
#print axioms RH.EichlerProof.card_isotropic_perp_span_zmod
#print axioms RH.EichlerProof.card_isotropic_perp_span_ne_zero
#print axioms RH.EichlerProof.perp_span_example_three
#print axioms RH.EichlerProof.perp_span_example_five
