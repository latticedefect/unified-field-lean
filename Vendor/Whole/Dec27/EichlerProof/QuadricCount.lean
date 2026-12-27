import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.QuadricLines

/-!
# The isotropic vectors of a quadric of odd rank, and of the orthogonal complement of an anisotropic vector

The tree counts the zeros of every nondegenerate quadric of *even* rank in odd characteristic
(`RH.PlaneJoins.quadric_count`, `RH.PlaneJoins.diagCount_mul`: `q · #{Σ wᵢ yᵢ² = c} = q^{2k} + ν(c) q^k χ((−1)^k Π wᵢ)`,
two coordinates at a time through the binary count `RH.PlaneJoins.binCount`). This file adds the odd rank and the
hyperplane `x^⊥` of an anisotropic vector, which is what a Kneser step at `p` sees: the lines of `L/pL` orthogonal to a
vector of nonzero norm mod `p`.

* **Odd diagonal rank** (`diagCount_odd`): on `F^{2k+1}`, `#{Σ wᵢ yᵢ² = c} = q^{2k} + q^k χ((−1)^k c Π wᵢ)`. One more
  coordinate on top of `diagCount_mul`: the sum over it of `ν(c − w₀ a²)` is `q χ(w₀ c)` (`RH.PlaneJoins.card_sq_eq`).
* **Every nondegenerate symmetric bilinear form of odd rank** (`count_eq_diagCount`, `card_bilin_odd_basis`,
  `card_bilin_odd`, `card_isotropic_odd`): an orthogonal basis (Mathlib's `exists_orthogonal_basis`) turns the count into
  the diagonal one; there is `δ ≠ 0` with `#{x : B x x = c} = q^{2k} + q^k χ((−1)^k c δ)` for every `c`, and in particular
  `q^{2k}` isotropic vectors, `0` included, on a space of dimension `2k + 1`.
* **Matrices** (`quadric_count_odd`, `card_isotropic_odd_matrix`): for `G` symmetric invertible of size `2k + 1`,
  `#{x : x · Gx = c} = q^{2k} + q^k χ((−1)^k c det G)`, so `q^{n−1}` zeros in odd size `n`.
* **The hyperplane of an anisotropic vector** (`card_isotropic_perp_bilin`, `card_isotropic_perp_field`,
  `card_isotropic_perp`, `card_isotropic_perp_ne_zero`): if `B` is nondegenerate on a space of even dimension `n` and
  `B(x, x) ≠ 0`, then `x^⊥` is nondegenerate of odd dimension `n − 1` (Mathlib's `isCompl_span_singleton_orthogonal`,
  `restrict_nondegenerate_orthogonal_spanSingleton`), so `#{y : B(y, y) = 0, B(x, y) = 0} = q^{n−2}`; over `𝔽_p`,
  `p^{n−2} − 1` of them nonzero, `(p^{n−2} − 1)/(p − 1)` isotropic lines orthogonal to `x`.

What it says: the even rank carries the sign `χ((−1)^k det G)` (split or non-split) in its zero count, the odd rank does
not. The `c`-dependence of an odd quadric is the character `χ(c)` times `q^k`, and at `c = 0` it vanishes; so a
hyperplane cut out by an anisotropic vector always has the same number of isotropic vectors, `q^{n−2}`, whatever the
type of the ambient even quadric.
-/

set_option autoImplicit false

namespace RH.EichlerProof

open Finset Matrix RH.PlaneJoins

section OddRank

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- Sums over `F^{n+1}` split off the first coordinate. -/
theorem sum_fun_one {n : ℕ} (f : (Fin (n + 1) → F) → ℤ) :
    ∑ y, f y = ∑ a : F, ∑ y' : Fin n → F, f (Fin.cons a y') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => F).sum_comp, Fintype.sum_prod_type]
  rfl

variable (hF : ringChar F ≠ 2)

include hF in
/-- **The diagonal count in odd rank**: on `F^{2k+1}`, `#{Σ wᵢ yᵢ² = c} = q^{2k} + q^k χ((−1)^k c Π wᵢ)`. -/
theorem diagCount_odd (k : ℕ) (w : Fin (2 * k + 1) → F) (hw : ∀ i, w i ≠ 0) (c : F) :
    diagCount w c = (Fintype.card F : ℤ) ^ (2 * k) +
      (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * c * ∏ i, w i) := by
  set w' : Fin (2 * k) → F := fun i => w i.succ
  have hw' : ∀ i, w' i ≠ 0 := fun i => hw _
  have hsum : ∀ (a : F) (y' : Fin (2 * k) → F),
      ∑ i, w i * (Fin.cons a y' : Fin (2 * k + 1) → F) i ^ 2 = w 0 * a ^ 2 + ∑ i, w' i * y' i ^ 2 := by
    intro a y'
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, w']
  have hstep : diagCount w c = ∑ a : F, diagCount w' (c - w 0 * a ^ 2) := by
    rw [diagCount, sum_fun_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diagCount]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [hsum]
    by_cases h : w 0 * a ^ 2 + ∑ i, w' i * y' i ^ 2 = c
    · rw [if_pos h, if_pos (by rw [← h]; ring)]
    · rw [if_neg h, if_neg fun h' => h (by rw [h']; ring)]
  have hnu : ∑ a : F, nuQ (c - w 0 * a ^ 2) = (Fintype.card F : ℤ) * quadraticChar F (w 0 * c) := by
    have h1 : ∀ a : F, (if c - w 0 * a ^ 2 = 0 then (1 : ℤ) else 0) = if w 0 * a ^ 2 = c then 1 else 0 := by
      intro a
      by_cases h : w 0 * a ^ 2 = c
      · rw [if_pos h, if_pos (sub_eq_zero.2 h.symm)]
      · rw [if_neg h, if_neg fun h' => h (sub_eq_zero.1 h').symm]
    simp_rw [nuQ_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun a _ => h1 a, card_sq_eq hF (hw 0) c,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hmain : (Fintype.card F : ℤ) * diagCount w c = ∑ a : F, ((Fintype.card F : ℤ) ^ (2 * k) +
      nuQ (c - w 0 * a ^ 2) * (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * ∏ i, w' i)) := by
    rw [hstep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => diagCount_mul hF k rfl w' hw' _
  have hsplit : ∑ a : F, ((Fintype.card F : ℤ) ^ (2 * k) +
      nuQ (c - w 0 * a ^ 2) * (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * ∏ i, w' i)) =
      (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * k) + (∑ a : F, nuQ (c - w 0 * a ^ 2)) *
        (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * ∏ i, w' i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul, Finset.sum_mul]
  have hprod : quadraticChar F ((-1) ^ k * ∏ i, w' i) * quadraticChar F (w 0 * c) =
      quadraticChar F ((-1) ^ k * c * ∏ i, w i) := by
    rw [← map_mul, Fin.prod_univ_succ]
    congr 1
    simp only [w']
    ring
  rw [hsplit, hnu] at hmain
  have hq0 : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine mul_left_cancel₀ hq0 ?_
  linear_combination hmain + (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ k * hprod

/-- **An orthogonal basis turns the count into the diagonal count**: if `v` is a basis with `B(vᵢ, vⱼ) = 0` for
`i ≠ j` and `B(vᵢ, vᵢ) = wᵢ`, then `#{x : B x x = c} = #{y : Σ wᵢ yᵢ² = c}`. -/
theorem count_eq_diagCount {V : Type} [AddCommGroup V] [Module F V] [Fintype V] {m : ℕ}
    (B : LinearMap.BilinForm F V) (v : Module.Basis (Fin m) F V) (w : Fin m → F)
    (hw : ∀ i, B (v i) (v i) = w i) (hv : ∀ i j, i ≠ j → B (v i) (v j) = 0) (c : F) :
    (∑ x : V, if B x x = c then (1 : ℤ) else 0) = diagCount w c := by
  have hdiag : LinearMap.BilinForm.toMatrix v B = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq, hw]
    · rw [Matrix.diagonal_apply_ne _ h, hv i j h]
  have hval : ∀ y : Fin m → F, B (v.equivFun.symm y) (v.equivFun.symm y) = ∑ i, w i * y i ^ 2 := by
    intro y
    rw [← LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hdiag]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Fintype.sum_equiv v.equivFun.symm.toEquiv (fun y => if ∑ i, w i * y i ^ 2 = c then (1 : ℤ) else 0)
    (fun x => if B x x = c then (1 : ℤ) else 0) fun y => by
      rw [show v.equivFun.symm.toEquiv y = v.equivFun.symm y from rfl, hval]]
  rfl

include hF in
/-- **The count in odd rank on an orthogonal basis**: for a basis `v` of `V` indexed by `Fin (2k + 1)`, orthogonal for
`B` with `B(vᵢ, vᵢ) ≠ 0`, `#{x : B x x = c} = q^{2k} + q^k χ((−1)^k c Π B(vᵢ, vᵢ))`. -/
theorem card_bilin_odd_basis {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (B : LinearMap.BilinForm F V) (k : ℕ) (v : Module.Basis (Fin (2 * k + 1)) F V)
    (hv : ∀ i j, i ≠ j → B (v i) (v j) = 0) (hw : ∀ i, B (v i) (v i) ≠ 0) (c : F) :
    (∑ x : V, if B x x = c then (1 : ℤ) else 0) = (Fintype.card F : ℤ) ^ (2 * k) +
      (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * c * ∏ i, B (v i) (v i)) := by
  rw [count_eq_diagCount B v (fun i => B (v i) (v i)) (fun _ => rfl) hv c, diagCount_odd hF k _ hw c]

include hF in
/-- **Every nondegenerate symmetric bilinear form of odd rank `2k + 1` over a finite field of odd characteristic**:
there is `δ ≠ 0` (the discriminant on an orthogonal basis) with `#{x : B x x = c} = q^{2k} + q^k χ((−1)^k c δ)` for
every `c`. -/
theorem card_bilin_odd {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    (B : LinearMap.BilinForm F V) (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) (k : ℕ)
    (hd : Module.finrank F V = 2 * k + 1) :
    ∃ δ : F, δ ≠ 0 ∧ ∀ c : F, ((((univ : Finset V).filter fun x => B x x = c).card : ℕ) : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * k) + (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * c * δ) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  have hBs : LinearMap.IsSymm B := LinearMap.BilinForm.isSymm_iff.1 ⟨hB⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBs
  set v := v0.reindex (finCongr hd) with hvdef
  have hv : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv0 fun h => hij ((finCongr _).symm.injective h)
  have hw : ∀ i, B (v i) (v i) ≠ 0 := by
    intro i
    rw [Module.Basis.reindex_apply]
    exact LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv0 hnd _
  refine ⟨∏ i, B (v i) (v i), Finset.prod_ne_zero_iff.2 fun i _ => hw i, fun c => ?_⟩
  rw [← card_bilin_odd_basis hF B k v hv hw c, Finset.sum_boole]

include hF in
/-- **A nondegenerate quadratic space of odd dimension `2k + 1` over `𝔽_q`, `q` odd, has `q^{2k}` isotropic vectors**,
`0` included. -/
theorem card_isotropic_odd {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    (B : LinearMap.BilinForm F V) (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) (k : ℕ)
    (hd : Module.finrank F V = 2 * k + 1) :
    ((univ : Finset V).filter fun x => B x x = 0).card = Fintype.card F ^ (2 * k) := by
  obtain ⟨δ, -, h⟩ := card_bilin_odd hF B hB hnd k hd
  have h0 := h 0
  simp only [mul_zero, zero_mul, quadraticChar_zero, add_zero] at h0
  exact_mod_cast h0

include hF in
/-- **Every nondegenerate quadric of odd rank in odd characteristic**: for `G` symmetric and invertible of size
`2k + 1`, `#{x : x · Gx = c} = q^{2k} + q^k χ((−1)^k c det G)`. The odd companion of `RH.PlaneJoins.quadric_count`. -/
theorem quadric_count_odd (k : ℕ) {n : ℕ} (hn : n = 2 * k + 1) (G : Matrix (Fin n) (Fin n) F) (hG : Gᵀ = G)
    (hdet : G.det ≠ 0) (c : F) :
    (∑ x : Fin n → F, if x ⬝ᵥ (G *ᵥ x) = c then (1 : ℤ) else 0) =
      (Fintype.card F : ℤ) ^ (2 * k) + (Fintype.card F : ℤ) ^ k * quadraticChar F ((-1) ^ k * c * G.det) := by
  subst hn
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  set B := Matrix.toBilin' G with hBdef
  have hBapp : ∀ x y, B x y = x ⬝ᵥ (G *ᵥ y) := Matrix.toBilin'_apply' G
  have hB : LinearMap.IsSymm B :=
    LinearMap.BilinForm.isSymm_iff.1 ⟨fun x y => by rw [hBapp, hBapp, dot_transpose G x y, hG]⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  set v := v0.reindex (finCongr (Module.finrank_fin_fun F)) with hvdef
  have hv : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv0 fun h => hij ((finCongr _).symm.injective h)
  set w : Fin (2 * k + 1) → F := fun i => B (v i) (v i) with hwdef
  have hdiag : LinearMap.BilinForm.toMatrix v B = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases h : i = j
    · subst h
      simp [w]
    · rw [Matrix.diagonal_apply_ne _ h, hv i j h]
  have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun F (Fin (2 * k + 1))) v B
  rw [LinearMap.BilinForm.toMatrix_basisFun, hBdef, LinearMap.BilinForm.toMatrix'_toBilin', ← hBdef, hdiag] at hchange
  set P := (Pi.basisFun F (Fin (2 * k + 1))).toMatrix v
  have hPdet : P.det ≠ 0 := by
    have h1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun F (Fin (2 * k + 1))) v
    intro h0
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  have hdetw : ∏ i, w i = P.det ^ 2 * G.det := by
    have h1 := congrArg Matrix.det hchange
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h1
    rw [← h1]
    ring
  have hw : ∀ i, w i ≠ 0 := by
    have h1 : ∏ i, w i ≠ 0 := by
      rw [hdetw]
      exact mul_ne_zero (pow_ne_zero _ hPdet) hdet
    exact fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
  have hchi : quadraticChar F ((-1) ^ k * c * ∏ i, w i) = quadraticChar F ((-1) ^ k * c * G.det) := by
    rw [hdetw, show (-1) ^ k * c * (P.det ^ 2 * G.det) = P.det ^ 2 * ((-1) ^ k * c * G.det) by ring, map_mul,
      quadraticChar_sq_one' hPdet, one_mul]
  have hcount : (∑ x : Fin (2 * k + 1) → F, if x ⬝ᵥ (G *ᵥ x) = c then (1 : ℤ) else 0) = diagCount w c := by
    rw [← count_eq_diagCount B v w (fun i => by rw [hwdef]) hv c]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hBapp]
  rw [hcount, diagCount_odd hF k w hw c, hchi]

include hF in
/-- **A nondegenerate quadric of odd size `n` has `q^{n−1}` zeros**, `0` included. -/
theorem card_isotropic_odd_matrix {n : ℕ} (hn : Odd n) (G : Matrix (Fin n) (Fin n) F) (hG : Gᵀ = G)
    (hdet : G.det ≠ 0) :
    ((univ : Finset (Fin n → F)).filter fun x => x ⬝ᵥ (G *ᵥ x) = 0).card = Fintype.card F ^ (n - 1) := by
  obtain ⟨k, hk⟩ := hn
  have h := quadric_count_odd hF k hk G hG hdet 0
  rw [Finset.sum_boole] at h
  simp only [mul_zero, zero_mul, quadraticChar_zero, add_zero] at h
  rw [show n - 1 = 2 * k by omega]
  exact_mod_cast h

include hF in
/-- **The isotropic vectors orthogonal to an anisotropic vector**: if `B` is symmetric and nondegenerate on a space of
dimension `2k + 2` and `B(x, x) ≠ 0`, then `x^⊥` is nondegenerate of dimension `2k + 1`, and
`#{y : B(y, y) = 0, B(x, y) = 0} = q^{2k}`. -/
theorem card_isotropic_perp_bilin {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    (B : LinearMap.BilinForm F V) (hB : ∀ u v, B u v = B v u) (hnd : B.Nondegenerate) (k : ℕ)
    (hd : Module.finrank F V = 2 * k + 2) (x : V) (hx : B x x ≠ 0) :
    ((univ : Finset V).filter fun y => B y y = 0 ∧ B x y = 0).card = Fintype.card F ^ (2 * k) := by
  classical
  have hmem : ∀ y, y ∈ B.orthogonal (Submodule.span F {x}) ↔ B x y = 0 := by
    intro y
    rw [LinearMap.BilinForm.orthogonal_span_singleton_eq_toLin_ker, LinearMap.mem_ker]
    exact Iff.rfl
  have hx0 : x ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self x hx
  have hrank : Module.finrank F (B.orthogonal (Submodule.span F {x})) = 2 * k + 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl (LinearMap.BilinForm.isCompl_span_singleton_orthogonal hx)
    rw [finrank_span_singleton hx0, hd] at h
    omega
  have hndW := LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hnd
    (fun u v h => by rw [hB]; exact h) hx
  have hcount := card_isotropic_odd hF (B.restrict (B.orthogonal (Submodule.span F {x})))
    (fun u v => hB u v) hndW k hrank
  rw [← hcount]
  refine Finset.card_bij (fun y hy => (⟨y, (hmem y).2 (Finset.mem_filter.1 hy).2.2⟩ :
    B.orthogonal (Submodule.span F {x}))) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  · intro y₁ _ y₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨w.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hw, (hmem w.1).1 w.2⟩

include hF in
/-- **The same for a matrix, over every finite field of odd characteristic**: for `G` symmetric invertible of even size
`n` and `x · Gx ≠ 0`, `#{y : y · Gy = 0, x · Gy = 0} = q^{n−2}`. -/
theorem card_isotropic_perp_field {n : ℕ} (hn : Even n) (G : Matrix (Fin n) (Fin n) F) (hG : Gᵀ = G)
    (hdet : G.det ≠ 0) (x : Fin n → F) (hx : x ⬝ᵥ (G *ᵥ x) ≠ 0) :
    ((univ : Finset (Fin n → F)).filter fun y => y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0).card =
      Fintype.card F ^ (n - 2) := by
  have hBapp : ∀ u v, Matrix.toBilin' G u v = u ⬝ᵥ (G *ᵥ v) := Matrix.toBilin'_apply' G
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  obtain ⟨m, hm⟩ := hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hx0
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hm
  have hset : ((univ : Finset (Fin (k + 1 + (k + 1)) → F)).filter fun y =>
      y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0) =
      (univ.filter fun y => Matrix.toBilin' G y y = 0 ∧ Matrix.toBilin' G x y = 0) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBapp]
  rw [hset, show k + 1 + (k + 1) - 2 = 2 * k by omega]
  exact card_isotropic_perp_bilin hF (Matrix.toBilin' G)
    (fun u v => by rw [hBapp, hBapp, dot_transpose G u v, hG])
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hdet) k (by rw [Module.finrank_fin_fun]; omega) x
    (by rw [hBapp]; exact hx)

end OddRank

/-- **Over `𝔽_p`, `p` odd: the isotropic vectors orthogonal to an anisotropic vector.** For `G` symmetric with unit
determinant of even size `n` and `x · Gx ≠ 0`, the `y` with `y · Gy = 0` and `x · Gy = 0` number `p^{n−2}`. -/
theorem card_isotropic_perp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ} (hn : Even n)
    (G : Matrix (Fin n) (Fin n) (ZMod p)) (hsymm : Gᵀ = G) (hdet : IsUnit G.det)
    (x : Fin n → ZMod p) (hx : x ⬝ᵥ (G *ᵥ x) ≠ 0) :
    (Finset.univ.filter fun y : Fin n → ZMod p => y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0).card = p ^ (n - 2) := by
  rw [card_isotropic_perp_field (by rw [ZMod.ringChar_zmod_n]; exact hp2) hn G hsymm hdet.ne_zero x hx, ZMod.card]

/-- **The nonzero ones**: `p^{n−2} − 1` nonzero isotropic vectors orthogonal to `x`, so `(p^{n−2} − 1)/(p − 1)`
isotropic lines of `𝔽_p^n` orthogonal to an anisotropic vector. -/
theorem card_isotropic_perp_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ} (hn : Even n)
    (G : Matrix (Fin n) (Fin n) (ZMod p)) (hsymm : Gᵀ = G) (hdet : IsUnit G.det)
    (x : Fin n → ZMod p) (hx : x ⬝ᵥ (G *ᵥ x) ≠ 0) :
    (Finset.univ.filter fun y : Fin n → ZMod p => y ≠ 0 ∧ y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0).card =
      p ^ (n - 2) - 1 := by
  have hset : (Finset.univ.filter fun y : Fin n → ZMod p => y ≠ 0 ∧ y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0) =
      (Finset.univ.filter fun y : Fin n → ZMod p => y ⬝ᵥ (G *ᵥ y) = 0 ∧ x ⬝ᵥ (G *ᵥ y) = 0).erase 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [hset, Finset.card_erase_of_mem (by simp), card_isotropic_perp hp2 hn G hsymm hdet x hx]

end RH.EichlerProof

#print axioms RH.EichlerProof.sum_fun_one
#print axioms RH.EichlerProof.diagCount_odd
#print axioms RH.EichlerProof.count_eq_diagCount
#print axioms RH.EichlerProof.card_bilin_odd_basis
#print axioms RH.EichlerProof.card_bilin_odd
#print axioms RH.EichlerProof.card_isotropic_odd
#print axioms RH.EichlerProof.quadric_count_odd
#print axioms RH.EichlerProof.card_isotropic_odd_matrix
#print axioms RH.EichlerProof.card_isotropic_perp_bilin
#print axioms RH.EichlerProof.card_isotropic_perp_field
#print axioms RH.EichlerProof.card_isotropic_perp
#print axioms RH.EichlerProof.card_isotropic_perp_ne_zero
