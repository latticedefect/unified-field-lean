import Vendor.Whole.Dec24.WittRoots.WittReal
import Vendor.Whole.Dec24.WittSixteen.RootData8

/-!
# Rank 8, the root side: 240 roots give a frame of type `E₈`

"`E8` is the only even unimodular lattice of rank 8" (`Mordell.lean`), its root half. Used by name, from the rank-16 root
side (`Vendor/Whole/Dec24/WittRoots/`): `simpleRootsExist` and `WittReal.simpleRootsR` (simple roots of a lattice of
`ℚ¹⁶`, `ℝ¹⁶`), `SimpleSystem.posDef`, `SimpleSystem.ncard_le` (and over `ℝ`), `Diagram.main` on `classifyConnected` (at most
`30 n` roots, with the equality case).

* **`pad`**: `K⁸ → K¹⁶`, zero on the last eight coordinates; it keeps the dot product. A lattice of `K⁸` is read in `K¹⁶`, so
  the simple roots at 16 serve at 8 with no second copy: they are linearly independent and lie in `K⁸`, so at most 8.
* **`diagram_e8`**: a positive-definite diagram on at most 8 nodes with at least 240 roots is `E₈`.
* **`frame8`, `frameR8`**: a lattice with `x · y ∈ 2ℤ` and 240 roots contains eight roots with Gram matrix `2 C`, `C` the
  Cartan matrix of `E₈`.
* **`mem_iff_frame`**: `C` is unimodular, so such a lattice is the `ℤ`-span of the eight roots (self-duality is not needed).
* **`exists_frame_equiv`, `isom_of_frames`**: two lattices with such frames are carried one onto the other by a linear
  isometry, over any field of characteristic 0.
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.WittRoots RH.WittSixteen

/-! ## 1. Frames over a field of characteristic 0 -/

section Frame

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- An integer matrix, in `K`. -/
abbrev kM (K : Type*) [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) K :=
  M.map (Int.cast : ℤ → K)

omit [CharZero K] in
theorem kM_mul_one {C Ci : Matrix (Fin n) (Fin n) ℤ} (h : C * Ci = 1) : kM K C * kM K Ci = 1 := by
  show C.map (Int.castRingHom K) * Ci.map (Int.castRingHom K) = 1
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The dual frame, for a Gram matrix `2 G` with `G` invertible over `K`. -/
theorem frame_invK {G Gi : Matrix (Fin n) (Fin n) K} (hG : G * Gi = 1) {α : Fin n → Fin n → K}
    (hα : ∀ i j, α i ⬝ᵥ α j = 2 * G i j) : Matrix.of α * ((Matrix.of α)ᵀ * ((1 / 2 : K) • Gi)) = 1 := by
  have hP : Matrix.of α * (Matrix.of α)ᵀ = (2 : K) • G := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [dotProduct] using hα i j
  rw [← Matrix.mul_assoc, hP, Matrix.mul_smul, Matrix.smul_mul, hG, smul_smul]
  norm_num

theorem frame_inv {C Ci : Matrix (Fin n) (Fin n) ℤ} (hC : C * Ci = 1) {α : Fin n → Fin n → K}
    (hα : ∀ i j, α i ⬝ᵥ α j = 2 * (C i j : K)) :
    Matrix.of α * ((Matrix.of α)ᵀ * ((1 / 2 : K) • kM K Ci)) = 1 :=
  frame_invK (kM_mul_one hC) hα

/-- **Two frames with the same invertible Gram matrix** are carried one onto the other by a linear isometry. -/
theorem exists_frame_equivK {G Gi : Matrix (Fin n) (Fin n) K} (hG : G * Gi = 1) {α β : Fin n → Fin n → K}
    (hα : ∀ i j, α i ⬝ᵥ α j = 2 * G i j) (hβ : ∀ i j, β i ⬝ᵥ β j = 2 * G i j) :
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ ∀ i, g (α i) = β i := by
  set P := Matrix.of α with hPdef
  set Q := Matrix.of β with hQdef
  set R := Pᵀ * ((1 / 2 : K) • Gi) with hR
  set S := Qᵀ * ((1 / 2 : K) • Gi) with hS
  have hPR : P * R = 1 := frame_invK hG hα
  have hQS : Q * S = 1 := frame_invK hG hβ
  have hRP : R * P = 1 := mul_eq_one_comm.1 hPR
  have hSQ : S * Q = 1 := mul_eq_one_comm.1 hQS
  have hPQ : Q * Qᵀ = P * Pᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (hβ i j).trans (hα i j).symm
  let g : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap (Matrix.vecMulLinear (R * Q)) (Matrix.vecMulLinear (S * P))
      (LinearMap.ext fun x => by
        show (x ᵥ* (S * P)) ᵥ* (R * Q) = x
        rw [vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPR, Matrix.one_mul, hSQ, vecMul_one])
      (LinearMap.ext fun x => by
        show (x ᵥ* (R * Q)) ᵥ* (S * P) = x
        rw [vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQS, Matrix.one_mul, hRP, vecMul_one])
  have hg : ∀ x, g x = x ᵥ* (R * Q) := fun _ => rfl
  refine ⟨g, fun x y => ?_, fun i => ?_⟩
  · rw [hg, hg, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    have h1 : (R * Q) * (R * Q)ᵀ = (R * P) * (R * P)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ Rᵀ, hPQ, Matrix.mul_assoc P Pᵀ Rᵀ]
    rw [h1, hRP, Matrix.transpose_one, Matrix.one_mul, one_mulVec]
  · have hi : α i = Pi.single i 1 ᵥ* P := by rw [single_one_vecMul]; rfl
    rw [hg, hi, vecMul_vecMul, ← Matrix.mul_assoc, hPR, Matrix.one_mul, single_one_vecMul]
    rfl

/-- The same for an integer unimodular Gram matrix. -/
theorem exists_frame_equiv {C Ci : Matrix (Fin n) (Fin n) ℤ} (hC : C * Ci = 1) {α β : Fin n → Fin n → K}
    (hα : ∀ i j, α i ⬝ᵥ α j = 2 * (C i j : K)) (hβ : ∀ i j, β i ⬝ᵥ β j = 2 * (C i j : K)) :
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ ∀ i, g (α i) = β i :=
  exists_frame_equivK (kM_mul_one hC) hα hβ

/-- **A lattice with `x · y ∈ 2ℤ` that contains a frame with unimodular Gram matrix is the `ℤ`-span of the frame.** -/
theorem mem_iff_frame {C Ci : Matrix (Fin n) (Fin n) ℤ} (hC : C * Ci = 1) {L : AddSubgroup (Fin n → K)}
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) {α : Fin n → Fin n → K} (hmem : ∀ i, α i ∈ L)
    (hα : ∀ i j, α i ⬝ᵥ α j = 2 * (C i j : K)) {x : Fin n → K} : x ∈ L ↔ ∃ c : Fin n → ℤ, x = ∑ i, c i • α i := by
  constructor
  · intro hx
    choose z hz using fun j => hint x hx (α j) (hmem j)
    have hCi : Ci * C = 1 := mul_eq_one_comm.1 hC
    refine ⟨z ᵥ* Ci, ?_⟩
    have horth : ∀ j, (x - ∑ i, (z ᵥ* Ci) i • α i) ⬝ᵥ α j = 0 := by
      intro j
      have h1 : (∑ i, (z ᵥ* Ci) i • α i) ⬝ᵥ α j = 2 * (((z ᵥ* Ci) ᵥ* C) j : K) := by
        rw [sum_dotProduct, vecMul, dotProduct, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul K, smul_dotProduct, hα, smul_eq_mul]
        push_cast
        ring
      rw [sub_dotProduct, h1, vecMul_vecMul, hCi, vecMul_one, hz, sub_self]
    have hker : ∀ w : Fin n → K, (∀ j, w ⬝ᵥ α j = 0) → w = 0 := by
      intro w hw
      have h0 : Matrix.of α *ᵥ w = 0 := funext fun j => by
        show α j ⬝ᵥ w = 0
        rw [dotProduct_comm, hw]
      rw [← one_mulVec w, ← mul_eq_one_comm.1 (frame_inv hC hα), ← mulVec_mulVec, h0, mulVec_zero]
    exact sub_eq_zero.1 (hker _ horth)
  · rintro ⟨c, rfl⟩
    exact sum_mem fun i _ => L.zsmul_mem (hmem i) (c i)

/-- **Two lattices with frames of the same unimodular Gram matrix are isometric.** -/
theorem isom_of_frames {C Ci : Matrix (Fin n) (Fin n) ℤ} (hC : C * Ci = 1) {L L' : AddSubgroup (Fin n → K)}
    (hL : ∀ x ∈ L, ∀ y ∈ L, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) (hL' : ∀ x ∈ L', ∀ y ∈ L', ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    {α β : Fin n → Fin n → K} (hαL : ∀ i, α i ∈ L) (hβL : ∀ i, β i ∈ L')
    (hα : ∀ i j, α i ⬝ᵥ α j = 2 * (C i j : K)) (hβ : ∀ i j, β i ⬝ᵥ β j = 2 * (C i j : K)) :
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      L' = L.map (g : (Fin n → K) →+ (Fin n → K)) := by
  obtain ⟨g, hg, hgα⟩ := exists_frame_equiv hC hα hβ
  have hsum : ∀ c : Fin n → ℤ, g (∑ i, c i • α i) = ∑ i, c i • β i := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hgα]
  refine ⟨g, hg, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := (mem_iff_frame hC hL' hβL hβ).1 hx
    exact ⟨∑ i, c i • α i, (mem_iff_frame hC hL hαL hα).2 ⟨c, rfl⟩, hsum c⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_iff_frame hC hL hαL hα).1 hy
    exact (mem_iff_frame hC hL' hβL hβ).2 ⟨c, hsum c⟩

end Frame

/-! ## 2. `K⁸` in `K¹⁶` -/

section Pad

variable {K : Type*} [Field K]

/-- `K⁸ → K¹⁶`, zero on the last eight coordinates. -/
def pad : (Fin 8 → K) →ₗ[K] (Fin 16 → K) where
  toFun x := Fin.append (m := 8) (n := 8) x 0
  map_add' x y := by
    funext i
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left _ _ _).trans
        (congrArg₂ (· + ·) (Fin.append_left x 0 j).symm (Fin.append_left y 0 j).symm)
    · refine (Fin.append_right _ _ _).trans ((add_zero (0 : K)).symm.trans
        (congrArg₂ (· + ·) (Fin.append_right x 0 j).symm (Fin.append_right y 0 j).symm))
  map_smul' c x := by
    funext i
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left _ _ _).trans (congrArg (c * ·) (Fin.append_left x 0 j).symm)
    · exact (Fin.append_right _ _ _).trans
        ((mul_zero c).symm.trans (congrArg (c * ·) (Fin.append_right x 0 j).symm))

theorem pad_left (x : Fin 8 → K) (j : Fin 8) : pad x (Fin.castAdd 8 j) = x j := Fin.append_left x 0 j

theorem pad_right (x : Fin 8 → K) (j : Fin 8) : pad x (Fin.natAdd 8 j) = 0 := Fin.append_right x 0 j

/-- `pad` keeps the dot product. -/
theorem pad_dot (x y : Fin 8 → K) : pad x ⬝ᵥ pad y = x ⬝ᵥ y := by
  have h := Fin.sum_univ_add (a := 8) (b := 8) fun i : Fin (8 + 8) => pad x i * pad y i
  simp only [pad_left, pad_right, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

theorem pad_injective : Function.Injective (pad : (Fin 8 → K) →ₗ[K] (Fin 16 → K)) := fun x y h =>
  funext fun j => by rw [← pad_left x j, ← pad_left y j, h]

/-- Independent vectors of `K¹⁶` that come from `K⁸` are at most 8. -/
theorem card_le_eight {n : ℕ} {α : Fin n → Fin 16 → K} (hα : LinearIndependent K α) {β : Fin n → Fin 8 → K}
    (h : ∀ i, pad (β i) = α i) : n ≤ 8 := by
  have hβ : LinearIndependent K β := by
    refine LinearIndependent.of_comp pad ?_
    rwa [show (pad : (Fin 8 → K) →ₗ[K] (Fin 16 → K)) ∘ β = α from funext h]
  simpa using hβ.fintype_card_le_finrank

end Pad

/-! ## 3. The diagram -/

/-- The inverse of the Cartan matrix of `eDiag 8` (one block of `RH.WittRoots.Identify.CiE`). -/
def Ci8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 7, 10, 8, 6, 4, 2, 5;
    7, 14, 20, 16, 12, 8, 4, 10;
    10, 20, 30, 24, 18, 12, 6, 15;
    8, 16, 24, 20, 15, 10, 5, 12;
    6, 12, 18, 15, 12, 8, 4, 9;
    4, 8, 12, 10, 8, 6, 3, 6;
    2, 4, 6, 5, 4, 3, 2, 3;
    5, 10, 15, 12, 9, 6, 3, 8]

theorem cartan_Ci8 : (eDiag 8).cartan * Ci8 = 1 := by decide +kernel

/-- **A positive-definite diagram on at most 8 nodes with at least 240 roots is `E₈`**: the tight case of `Diagram.main`. -/
theorem diagram_e8 {n : ℕ} (D : Diagram n) (hD : D.PosDef) (hn : n ≤ 8)
    (h240 : D.roots.Finite → 240 ≤ D.roots.ncard) :
    ∃ e : Fin 8 ≃ Fin n, ∀ i j, D.cartan (e i) (e j) = (eDiag 8).cartan i j := by
  obtain ⟨hfin, hle, ht⟩ := Diagram.main classifyConnected n (by omega) D hD
  have h := h240 hfin
  rcases ht (by omega) with h0 | ⟨e, he⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · omega
  · exact ⟨e, fun i j => he.cartan i j⟩
  · have := Diagram.card_eq_of_equiv e; omega
  · have := Diagram.card_eq_of_equiv e; omega

/-! ## 4. The frame in a lattice with 240 roots -/

/-- **The frame over `ℚ`.** -/
theorem frame8 {A : AddSubgroup (Fin 8 → ℚ)} (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hfin : (rootsOf8 A).Finite) (hcard : (rootsOf8 A).ncard = 240) :
    ∃ β : Fin 8 → Fin 8 → ℚ, (∀ i, β i ∈ A) ∧ ∀ i j, β i ⬝ᵥ β j = 2 * ((eDiag 8).cartan i j : ℚ) := by
  have himg : rootsOf (A.map (pad : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 16 → ℚ)).toAddMonoidHom) = pad '' rootsOf8 A := by
    ext r
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hr⟩
      exact ⟨x, ⟨hx, (pad_dot x x).symm.trans hr⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (pad_dot x x).trans hr⟩
  obtain ⟨S⟩ := simpleRootsExist (A.map (pad : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 16 → ℚ)).toAddMonoidHom)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨t, ht⟩ := hint x hx y hy
      exact ⟨t, (pad_dot x y).trans ht⟩)
    (himg ▸ hfin.image _)
  have hmem : ∀ i, ∃ x ∈ A, pad x = S.α i := fun i => (S.mem i).1
  choose β hβA hβ using hmem
  obtain ⟨e, he⟩ := diagram_e8 S.D S.posDef (card_le_eight S.indep hβ) fun hf => by
    have h := S.ncard_le hf
    rwa [himg, Set.ncard_image_of_injective _ pad_injective, hcard] at h
  exact ⟨fun i => β (e i), fun i => hβA _, fun i j => by rw [← pad_dot, hβ, hβ, S.gram, he]⟩

/-- **The frame over `ℝ`.** -/
theorem frameR8 {L : AddSubgroup (Fin 8 → ℝ)} (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hfin : (rootsOfR8 L).Finite) (hcard : (rootsOfR8 L).ncard = 240) :
    ∃ β : Fin 8 → Fin 8 → ℝ, (∀ i, β i ∈ L) ∧ ∀ i j, β i ⬝ᵥ β j = 2 * ((eDiag 8).cartan i j : ℝ) := by
  have himg : rootsR (L.map (pad : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ)).toAddMonoidHom) = pad '' rootsOfR8 L := by
    ext r
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hr⟩
      exact ⟨x, ⟨hx, (pad_dot x x).symm.trans hr⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (pad_dot x x).trans hr⟩
  obtain ⟨S⟩ := WittReal.simpleRootsR (L := L.map (pad : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ)).toAddMonoidHom)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨t, ht⟩ := hint x hx y hy
      exact ⟨t, (pad_dot x y).trans ht⟩)
    (himg ▸ hfin.image _)
  have hmem : ∀ i, ∃ x ∈ L, pad x = S.α i := fun i => (S.mem i).1
  choose β hβL hβ using hmem
  obtain ⟨e, he⟩ := diagram_e8 S.D S.posDef (card_le_eight S.indep hβ) fun hf => by
    have h := S.ncard_le hf
    rwa [himg, Set.ncard_image_of_injective _ pad_injective, hcard] at h
  exact ⟨fun i => β (e i), fun i => hβL _, fun i j => by rw [← pad_dot, hβ, hβ, S.gram, he]⟩

end RH.WittEight

#print axioms RH.WittEight.kM_mul_one
#print axioms RH.WittEight.frame_invK
#print axioms RH.WittEight.frame_inv
#print axioms RH.WittEight.exists_frame_equivK
#print axioms RH.WittEight.exists_frame_equiv
#print axioms RH.WittEight.mem_iff_frame
#print axioms RH.WittEight.isom_of_frames
#print axioms RH.WittEight.pad_left
#print axioms RH.WittEight.pad_right
#print axioms RH.WittEight.pad_dot
#print axioms RH.WittEight.pad_injective
#print axioms RH.WittEight.card_le_eight
#print axioms RH.WittEight.cartan_Ci8
#print axioms RH.WittEight.diagram_e8
#print axioms RH.WittEight.frame8
#print axioms RH.WittEight.frameR8
