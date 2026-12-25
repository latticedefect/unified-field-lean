import Mathlib
import Vendor.Whole.Dec24.WittRoots.Interface
import Vendor.Whole.Dec24.D16Rung.Reciprocity
import Vendor.Nov01.E8Arithmetic

/-!
# WittRoots: an even unimodular lattice with simple roots of type `E₈ + E₈` or `D₁₆` is `E8 ⊕ E8` or `D16⁺`

The identification step of the root side of `RH.D16Rung.WittRank16` (`Interface.lean`, file `Identify.lean`; the join is
`RootSide.lean`, whose `IdentifyE8E8`, `IdentifyD16` are the two theorems here).

Found in the tree and used by name: `RH.D16Rung.GoodLat`, `IsIsom`, `isIsom_iff_act`, `goodLat_actL`, `goodLat_E`,
`goodLat_D` (`D16Rung/Reciprocity.lean`); the certified bases `certH`, `certD` of `latA H2` and `latA d16Gen` with Gram
matrices `GH`, `GD`, `Cert.surj` (every vector of Construction A is an integer combination of the basis), `Cert.hgram`
(`D16Rung/TwoNeighbours.lean`); `mem_latA`, `toQ` (`D16Rung/Neighbours.lean`); the `E₈` Cartan matrix `cartanE8` and its
inverse `cartanE8Inv` (`Vendor/Nov01/E8Arithmetic.lean`), which are the blocks of `CE`, `CiE` below after relabelling the
nodes (`CE_block`, `CiE_block`).

* **Frames** (`frame_mul`, `frame_dot`, `frame_expand`, `exists_isom`): rows `P` with `P Pᵀ = 2 G`, `G` invertible, are a
  basis of `ℚ¹⁶`; two such frames with the same Gram matrix give a linear isometry of `ℚ¹⁶` carrying one to the other.
* **The identification** (`identify_of`): if `A` is even unimodular and contains a frame with the Gram matrix of a basis
  `M B` of `latA gen`, and `A` contains integer combinations `E P` of the frame whose images are a basis `M₂ B` of
  `latA gen`, then `A ≅ latA gen`: the isometry carries `A` onto an even unimodular lattice containing `latA gen`, and an
  even unimodular lattice contains no other even unimodular lattice.
* **`E₈ + E₈`** (`identify_e8e8`): `E₈` simple roots in Construction A of the Hamming code, `ME` their coordinates in the
  basis `BH` of `certH`, unimodular (`NE_ME`).
* **`D₁₆`** (`identify_d16`): with `ωₖ` the fundamental weights (`omg`, coordinates `½ K2ₖ`, `K2 = 2 C⁻¹`), every vector of
  `A` is `q + m ω₁₄ + n ω₁₅` with `q` in the root lattice (`decomp`); evenness rules out `m`, `n` both odd, and if neither
  spinor weight `ω₁₄`, `ω₁₅` is in `A` then `m`, `n` are even, the vector weight `ω₀` (norm `2`, `½`-norm `1`) is in the
  dual of `A`, so in `A`, which is not even (`spinor_mem`). The swap of nodes `14 ↔ 15` keeps the Cartan matrix
  (`CD_swap`) and exchanges the spinors (`omg_swap`), so `ω₁₅ ∈ A` may be assumed; then `{ω₁₅, α₁, …, α₁₅}` goes to the
  basis `{s, β₁, …, β₁₅}` of `latA d16Gen`, `s = (1,0,1,0,…)` the second row of `BD` (`identify_d16_of`).

Every matrix identity is an integer kernel check (`decide +kernel`) on `16 × 16` tables.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.WittRoots

open Matrix RH.D16Rung RH.CodeLadder

namespace Identify

/-! ## 1. Frames -/

/-- An integer matrix, in `ℚ`. -/
abbrev qM (M : Matrix (Fin 16) (Fin 16) ℤ) : Matrix (Fin 16) (Fin 16) ℚ := M.map (Int.cast : ℤ → ℚ)

theorem qM_mul (M N : Matrix (Fin 16) (Fin 16) ℤ) : qM (M * N) = qM M * qM N := by
  ext i j
  simp [Matrix.mul_apply]

theorem qM_transpose (M : Matrix (Fin 16) (Fin 16) ℤ) : qM Mᵀ = (qM M)ᵀ := rfl

theorem qM_smul (c : ℤ) (M : Matrix (Fin 16) (Fin 16) ℤ) : qM (c • M) = (c : ℚ) • qM M := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem qM_one : qM 1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

section Frame

variable {P G Gi : Matrix (Fin 16) (Fin 16) ℚ}

theorem frame_mul (hP : P * Pᵀ = (2 : ℚ) • G) (hG : G * Gi = 1) : P * (Pᵀ * ((1 / 2 : ℚ) • Gi)) = 1 := by
  rw [← Matrix.mul_assoc, hP, Matrix.mul_smul, Matrix.smul_mul, hG, smul_smul]
  norm_num

/-- The dot product in the coordinates of a frame. -/
theorem frame_dot (hP : P * Pᵀ = (2 : ℚ) • G) (a b : Fin 16 → ℚ) :
    (a ᵥ* P) ⬝ᵥ (b ᵥ* P) = 2 * (a ⬝ᵥ (G *ᵥ b)) := by
  rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hP, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Every vector in the coordinates of a frame: `y = (½ P y) G⁻¹ P`. -/
theorem frame_expand (hP : P * Pᵀ = (2 : ℚ) • G) (hG : G * Gi = 1) (y : Fin 16 → ℚ) :
    y = ((1 / 2 : ℚ) • (P *ᵥ y)) ᵥ* Gi ᵥ* P := by
  have h : (Pᵀ * ((1 / 2 : ℚ) • Gi)) * P = 1 := mul_eq_one_comm.1 (frame_mul hP hG)
  calc y = y ᵥ* ((Pᵀ * ((1 / 2 : ℚ) • Gi)) * P) := by rw [h, vecMul_one]
    _ = ((1 / 2 : ℚ) • (P *ᵥ y)) ᵥ* Gi ᵥ* P := by
      rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose]
      simp only [vecMul_smul, smul_vecMul]

/-- **Two frames with the same Gram matrix**: a linear isometry of `ℚ¹⁶` carries the one onto the other. -/
theorem exists_isom (hP : P * Pᵀ = (2 : ℚ) • G) (hG : G * Gi = 1) {Q : Matrix (Fin 16) (Fin 16) ℚ}
    (hQ : Q * Qᵀ = (2 : ℚ) • G) :
    ∃ f : V16 →ₗ[ℚ] V16, (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧ ∀ t, f (t ᵥ* P) = t ᵥ* Q := by
  set R := Pᵀ * ((1 / 2 : ℚ) • Gi) with hR
  have hPR : P * R = 1 := frame_mul hP hG
  have hRP : R * P = 1 := mul_eq_one_comm.1 hPR
  refine ⟨Matrix.vecMulLinear (R * Q), fun x y => ?_, fun t => ?_⟩
  · simp only [Matrix.vecMulLinear_apply]
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    have h1 : (R * Q) * (R * Q)ᵀ = (R * P) * (R * P)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ Rᵀ, hQ, ← hP, Matrix.mul_assoc P Pᵀ Rᵀ]
    rw [h1, hRP, Matrix.transpose_one, Matrix.one_mul, one_mulVec]
  · simp only [Matrix.vecMulLinear_apply]
    rw [vecMul_vecMul, ← Matrix.mul_assoc, hPR, Matrix.one_mul]

/-- The Gram matrix of a family is the matrix of its frame. -/
theorem gram_of {α : Fin 16 → V16} {K : Matrix (Fin 16) (Fin 16) ℤ}
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (K i j : ℚ)) : Matrix.of α * (Matrix.of α)ᵀ = (2 : ℚ) • qM K := by
  ext i j
  rw [Matrix.mul_apply]
  simpa [dotProduct] using hg i j

end Frame

/-! ## 2. Even unimodular lattices -/

/-- The image of an even unimodular lattice under an isometry is even unimodular. -/
theorem goodLat_map {A : AddSubgroup V16} (hA : GoodLat A) {f : V16 →ₗ[ℚ] V16}
    (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) : GoodLat (A.map f.toAddMonoidHom) := by
  obtain ⟨g, hg⟩ := isIsom_iff_act.1 (⟨f, hf, rfl⟩ : IsIsom A (A.map f.toAddMonoidHom))
  rw [← hg]
  exact goodLat_actL g hA

/-- **An even unimodular lattice contains no other even unimodular lattice**: `L₁ ⊆ L₂ ⊆ L₂* ⊆ L₁* = L₁`. -/
theorem eq_of_le {L₁ L₂ : AddSubgroup V16} (h₁ : GoodLat L₁) (h₂ : GoodLat L₂) (h : L₁ ≤ L₂) : L₁ = L₂ :=
  le_antisymm h fun x hx => h₁.dual x fun y hy => h₂.integral x hx y (h hy)

/-- Integer combinations of vectors of `A` are in `A`. -/
theorem vecMul_mem {A : AddSubgroup V16} {P : Matrix (Fin 16) (Fin 16) ℚ} (hP : ∀ i, P i ∈ A)
    (z : Fin 16 → ℤ) : (fun i => (z i : ℚ)) ᵥ* P ∈ A := by
  rw [vecMul_eq_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  show (z i : ℚ) • P i ∈ A
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (hP i) _

theorem qsmul_mem {A : AddSubgroup V16} {x : V16} (hx : x ∈ A) (c : ℤ) : (c : ℚ) • x ∈ A := by
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ hx c

/-- If `f` carries vectors `γ i` of `A` onto a basis `M B` of `latA gen` (`M` unimodular), then `latA gen ⊆ f A`. -/
theorem latA_le_map {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) {A : AddSubgroup V16}
    (f : V16 →ₗ[ℚ] V16) (γ : Fin 16 → V16) (hγ : ∀ i, γ i ∈ A) (M N : Matrix (Fin 16) (Fin 16) ℤ)
    (hNM : N * M = 1) (hf : ∀ i, f (γ i) = toQ 16 ((M * C.B) i)) : latA gen ≤ A.map f.toAddMonoidHom := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_latA.1 hz
  obtain ⟨c, rfl⟩ := C.surj hy
  have h1 : toQ 16 (c ᵥ* C.B) = (fun i => ((c ᵥ* N) i : ℚ)) ᵥ* qM (M * C.B) := by
    have : c ᵥ* C.B = (c ᵥ* N) ᵥ* (M * C.B) := by rw [vecMul_vecMul, ← Matrix.mul_assoc, hNM, Matrix.one_mul]
    rw [this]
    ext j
    simp only [toQ_apply, vecMul, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  have h2 : qM (M * C.B) = Matrix.of fun i => f (γ i) := by
    ext i j
    rw [Matrix.of_apply, hf]
    rfl
  have h3 : ∀ d : Fin 16 → ℚ, f (d ᵥ* Matrix.of γ) = d ᵥ* Matrix.of (fun i => f (γ i)) := fun d => by
    rw [vecMul_eq_sum, vecMul_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f (d i) (Matrix.of γ i)
  refine AddSubgroup.mem_map.2 ⟨(fun i => ((c ᵥ* N) i : ℚ)) ᵥ* Matrix.of γ, vecMul_mem hγ _, ?_⟩
  rw [LinearMap.toAddMonoidHom_coe, h1, h2]
  exact h3 _

/-- **The identification.** `A` even unimodular, `α` a frame in `A` with Gram matrix `2 K` (`K` invertible), `M B` a
basis of `latA gen` with the same Gram matrix, and integer combinations `E α` in `A` going to a basis `M₂ B` of
`latA gen`: then `A ≅ latA gen`. -/
theorem identify_of {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (hgen : GoodLat (latA gen))
    {A : AddSubgroup V16} (hA : GoodLat A) (α : Fin 16 → V16) (K : Matrix (Fin 16) (Fin 16) ℤ)
    (Ki : Matrix (Fin 16) (Fin 16) ℚ) (hK : qM K * Ki = 1) (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (K i j : ℚ))
    (M : Matrix (Fin 16) (Fin 16) ℤ) (hM : M * C.G * Mᵀ = K)
    (E : Matrix (Fin 16) (Fin 16) ℚ) (hE : ∀ i, E i ᵥ* Matrix.of α ∈ A)
    (M₂ N₂ : Matrix (Fin 16) (Fin 16) ℤ) (hN : N₂ * M₂ = 1) (hEM : E * qM M = qM M₂) :
    IsIsom A (latA gen) := by
  have hP : Matrix.of α * (Matrix.of α)ᵀ = (2 : ℚ) • qM K := gram_of hg
  have hQ : qM (M * C.B) * (qM (M * C.B))ᵀ = (2 : ℚ) • qM K := by
    have hZ : (M * C.B) * (M * C.B)ᵀ = (2 : ℤ) • K := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C.B, C.hgram, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, hM]
    rw [← qM_transpose, ← qM_mul, hZ, qM_smul]
    norm_num
  obtain ⟨f, hf, hfP⟩ := exists_isom hP hK hQ
  refine ⟨f, hf, (eq_of_le hgen (goodLat_map hA hf)
    (latA_le_map C f (fun i => E i ᵥ* Matrix.of α) hE M₂ N₂ hN fun i => ?_)).symm⟩
  rw [hfP]
  have h : E * qM (M * C.B) = qM (M₂ * C.B) := by rw [qM_mul, qM_mul, ← Matrix.mul_assoc, hEM]
  funext j
  exact congrFun (congrFun h i) j

/-! ## 3. `E₈ + E₈` -/

/-- The Cartan matrix of `e8e8`. -/
def CE : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2]

/-- Its inverse: two copies of `cartanE8Inv` with the nodes relabelled (`CiE_block`). -/
def CiE : Matrix (Fin 16) (Fin 16) ℤ :=
  !![4, 7, 10, 8, 6, 4, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0;
    7, 14, 20, 16, 12, 8, 4, 10, 0, 0, 0, 0, 0, 0, 0, 0;
    10, 20, 30, 24, 18, 12, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0;
    8, 16, 24, 20, 15, 10, 5, 12, 0, 0, 0, 0, 0, 0, 0, 0;
    6, 12, 18, 15, 12, 8, 4, 9, 0, 0, 0, 0, 0, 0, 0, 0;
    4, 8, 12, 10, 8, 6, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 4, 6, 5, 4, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0;
    5, 10, 15, 12, 9, 6, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 10, 8, 6, 4, 2, 5;
    0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 20, 16, 12, 8, 4, 10;
    0, 0, 0, 0, 0, 0, 0, 0, 10, 20, 30, 24, 18, 12, 6, 15;
    0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 24, 20, 15, 10, 5, 12;
    0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 18, 15, 12, 8, 4, 9;
    0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 10, 8, 6, 3, 6;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 5, 4, 3, 2, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 15, 12, 9, 6, 3, 8]

/-- The simple roots of `E₈ + E₈` in Construction A of Hamming ⊕ Hamming, in the basis `BH`: the rows of `ME * BH` are
`(0,1,−1,0,−1,0,0,−1)`, `(0,0,0,0,1,−1,−1,1)`, `(0,0,0,0,−1,1,1,1)`, `(0,0,1,−1,0,0,−1,−1)`, `(0,0,−1,1,1,1,0,0)`,
`(1,−1,0,0,−1,−1,0,0)`, `(−1,1,1,1,0,0,0,0)`, `(0,0,0,0,1,−1,1,−1)` on each block of eight coordinates. -/
def ME : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 1, -2, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, -1, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, 1, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, -1, -1, 2, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, -1, -1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 2, 1, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, -1]

/-- The inverse of `ME`. -/
def NE : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, 2, 4, 3, 3, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 3, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 3, 3, 2, 1, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 2, 2, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1]

theorem cartan_e8e8 : e8e8.cartan = CE := by decide +kernel
theorem CE_CiE : CE * CiE = 1 := by decide +kernel
theorem ME_gram : ME * certH.G * MEᵀ = CE := by decide +kernel
theorem NE_ME : NE * ME = 1 := by decide +kernel

/-- The nodes of `e8Rel` (path `0 − ⋯ − 6`, `7` on `2`) as nodes of `cartanE8` (Bourbaki: path `0 − 2 − 3 − ⋯ − 7`,
`1` on `3`). -/
def e8Bourbaki : Fin 8 → Fin 8 := ![0, 2, 3, 4, 5, 6, 7, 1]

/-- `CE` is two copies of the build's `cartanE8`. -/
theorem CE_block : ∀ i j : Fin 8, CE (Fin.castAdd 8 i) (Fin.castAdd 8 j) =
    RH.Connect.E8Arithmetic.cartanE8 (e8Bourbaki i) (e8Bourbaki j) ∧
    CE (Fin.natAdd 8 i) (Fin.natAdd 8 j) = RH.Connect.E8Arithmetic.cartanE8 (e8Bourbaki i) (e8Bourbaki j) := by
  decide +kernel

/-- `CiE` is two copies of the build's `cartanE8Inv`. -/
theorem CiE_block : ∀ i j : Fin 8, CiE (Fin.castAdd 8 i) (Fin.castAdd 8 j) =
    RH.Connect.E8Arithmetic.cartanE8Inv (e8Bourbaki i) (e8Bourbaki j) ∧
    CiE (Fin.natAdd 8 i) (Fin.natAdd 8 j) = RH.Connect.E8Arithmetic.cartanE8Inv (e8Bourbaki i) (e8Bourbaki j) := by
  decide +kernel

theorem identify_e8e8_of {A : AddSubgroup V16} (hA : GoodLat A) (α : Fin 16 → V16) (hα : ∀ i, α i ∈ A)
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (CE i j : ℚ)) : IsIsom A (latA H2) :=
  identify_of certH goodLat_E hA α CE (qM CiE) (by rw [← qM_mul, CE_CiE, qM_one]) hg ME ME_gram 1
    (fun i => by
      show ((1 : Matrix (Fin 16) (Fin 16) ℚ) * Matrix.of α) i ∈ A
      rw [Matrix.one_mul]
      exact hα i)
    ME NE NE_ME (Matrix.one_mul _)

/-! ## 4. `D₁₆` -/

/-- The Cartan matrix of `dDiag 16`. -/
def CD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2]

/-- `K2 = 2 CD⁻¹`; its rows are twice the fundamental weights in the root basis. -/
def K2 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1;
    2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2;
    2, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3;
    2, 4, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4;
    2, 4, 6, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5;
    2, 4, 6, 8, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 6, 6;
    2, 4, 6, 8, 10, 12, 14, 14, 14, 14, 14, 14, 14, 14, 7, 7;
    2, 4, 6, 8, 10, 12, 14, 16, 16, 16, 16, 16, 16, 16, 8, 8;
    2, 4, 6, 8, 10, 12, 14, 16, 18, 18, 18, 18, 18, 18, 9, 9;
    2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 20, 20, 20, 20, 10, 10;
    2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 22, 22, 22, 11, 11;
    2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 24, 24, 12, 12;
    2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 26, 13, 13;
    2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 14, 14;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 8, 7;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7, 8]

/-- The simple roots `fᵢ − fᵢ₊₁` (`i ≤ 14`) and `f₁₄ + f₁₅` of `D₁₆` in Construction A of `d₁₆⁺`
(`f₂ₐ = e₂ₐ + e₂ₐ₊₁`, `f₂ₐ₊₁ = e₂ₐ − e₂ₐ₊₁`), in the basis `BD`. -/
def MD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-6, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    7, 2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1;
    0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- The basis `{s, β₁, …, β₁₅}` of `latA d16Gen` in the basis `BD`: `s = (1,0,1,0,…)` is the row `1` of `BD`. -/
def M2 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    7, 2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1;
    0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- The inverse of `M2`. -/
def N2 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![4, -2, -4, -6, -8, -10, -12, -14, -16, -18, -20, -22, -24, -26, -13, -15;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, -1, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -4, -5, -6, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -5, -6, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -6, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -7, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -8, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -9, -9, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -10, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -11, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -12, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -13, -6, -7;
    2, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -13, -7, -7]

/-- Twice the coordinates of `ω₁₅, α₁, …, α₁₅` in the root basis. -/
def E2 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7, 8;
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The fundamental weights modulo the root lattice: `ωⱼ = Zⱼ + aⱼ ω₁₄ + bⱼ ω₁₅` (`K2_dec`). -/
def ZD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -13, -7, -7;
    1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1;
    0, 0, 0, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -11, -6, -6;
    1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2;
    0, 0, 0, 0, 0, -1, -2, -3, -4, -5, -6, -7, -8, -9, -5, -5;
    1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3;
    0, 0, 0, 0, 0, 0, 0, -1, -2, -3, -4, -5, -6, -7, -4, -4;
    1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 4, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -3, -4, -5, -3, -3;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 10, 10, 10, 5, 5;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -3, -2, -2;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 6, 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7, 7;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def aD : Fin 16 → ℤ := ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
def bD : Fin 16 → ℤ := ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1]

theorem cartan_d16 : (dDiag 16).cartan = CD := by decide +kernel
theorem CD_K2 : CD * K2 = (2 : ℤ) • 1 := by decide +kernel
theorem K2_CD_apply : ∀ k j : Fin 16, ∑ x, K2 k x * CD x j = if k = j then 2 else 0 := by decide +kernel
theorem MD_gram : MD * certD.G * MDᵀ = CD := by decide +kernel
theorem N2_M2 : N2 * M2 = 1 := by decide +kernel
theorem E2_MD : E2 * MD = (2 : ℤ) • M2 := by decide +kernel
theorem E2_eq : E2 = Matrix.of fun i j => if i = 0 then K2 15 j else if i = j then 2 else 0 := by decide +kernel
theorem K2_dec : K2 = (2 : ℤ) • ZD + Matrix.of fun j l => aD j * K2 14 l + bD j * K2 15 l := by decide +kernel
theorem CD_swap : CD.submatrix (Equiv.swap 14 15) (Equiv.swap 14 15) = CD := by decide +kernel
theorem K2_swap : ∀ j : Fin 16, K2 14 (Equiv.swap 14 15 j) = K2 15 j := by decide +kernel
theorem K2_entries : K2 0 0 = 2 ∧ K2 14 0 = 1 ∧ K2 15 0 = 1 ∧ K2 14 14 = 8 ∧ K2 15 14 = 7 ∧ K2 14 15 = 7 ∧
    K2 15 15 = 8 := by decide +kernel

theorem qCD_K2 : qM CD * ((1 / 2 : ℚ) • qM K2) = 1 := by
  rw [Matrix.mul_smul, ← qM_mul, CD_K2, qM_smul, qM_one, smul_smul]
  norm_num

/-- The fundamental weight `ωₖ` of a frame `α` with the Gram matrix of `D₁₆`: coordinates `½ K2ₖ`. -/
def omg (α : Fin 16 → V16) (k : Fin 16) : V16 := ((1 / 2 : ℚ) • fun j => (K2 k j : ℚ)) ᵥ* Matrix.of α

section Weights

variable {α : Fin 16 → V16} (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (CD i j : ℚ))
include hg

/-- `ωₖ · (b α) = 2 bₖ`. -/
theorem omg_dot (k : Fin 16) (b : Fin 16 → ℚ) : omg α k ⬝ᵥ (b ᵥ* Matrix.of α) = 2 * b k := by
  rw [omg, frame_dot (gram_of hg), smul_dotProduct, dotProduct_mulVec]
  have hrow : (fun j => (K2 k j : ℚ)) ᵥ* qM CD = fun j => if k = j then 2 else 0 := by
    funext j
    have h := K2_CD_apply k j
    simp only [vecMul, dotProduct, Matrix.map_apply]
    split_ifs at h ⊢ <;> exact_mod_cast h
  rw [hrow]
  simp only [dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_eq_mul]
  ring

/-- `ωₖ · ωₗ = K2ₗₖ`. -/
theorem omg_omg (k l : Fin 16) : omg α k ⬝ᵥ omg α l = (K2 l k : ℚ) := by
  calc omg α k ⬝ᵥ omg α l = 2 * ((1 / 2 : ℚ) • fun j => (K2 l j : ℚ)) k :=
        omg_dot hg k ((1 / 2 : ℚ) • fun j => (K2 l j : ℚ))
    _ = (K2 l k : ℚ) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring

/-- **The weights modulo the root lattice**: a vector `y` with `y · αⱼ = 2 uⱼ` is `q + m ω₁₄ + n ω₁₅`, `q` an integer
combination of the roots. -/
theorem decomp (y : V16) (u : Fin 16 → ℤ) (hu : ∀ j, y ⬝ᵥ α j = 2 * u j) :
    y = (fun i => ((u ᵥ* ZD) i : ℚ)) ᵥ* Matrix.of α + ((u ⬝ᵥ aD : ℤ) : ℚ) • omg α 14 +
      ((u ⬝ᵥ bD : ℤ) : ℚ) • omg α 15 := by
  have hy := frame_expand (gram_of hg) qCD_K2 y
  have hu' : (1 / 2 : ℚ) • (Matrix.of α *ᵥ y) = fun j => (u j : ℚ) := by
    funext j
    have h1 : (Matrix.of α *ᵥ y) j = α j ⬝ᵥ y := rfl
    rw [Pi.smul_apply, h1, dotProduct_comm, hu, smul_eq_mul]
    ring
  rw [hu'] at hy
  have hcoef : (fun j => (u j : ℚ)) ᵥ* ((1 / 2 : ℚ) • qM K2) = (fun i => ((u ᵥ* ZD) i : ℚ)) +
      ((u ⬝ᵥ aD : ℤ) : ℚ) • ((1 / 2 : ℚ) • fun j => (K2 14 j : ℚ)) +
      ((u ⬝ᵥ bD : ℤ) : ℚ) • ((1 / 2 : ℚ) • fun j => (K2 15 j : ℚ)) := by
    funext l
    have hl : ∀ j, (K2 j l : ℚ) = 2 * ZD j l + aD j * K2 14 l + bD j * K2 15 l := fun j => by
      have h := congrFun (congrFun K2_dec j) l
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
      rw [h]
      push_cast
      ring
    have e1 : ((fun j => (u j : ℚ)) ᵥ* ((1 / 2 : ℚ) • qM K2)) l =
        ∑ j, (u j : ℚ) * ((1 / 2 : ℚ) * (K2 j l : ℚ)) := rfl
    rw [e1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hl j]
    ring
  rw [hcoef, add_vecMul, add_vecMul, smul_vecMul ((u ⬝ᵥ aD : ℤ) : ℚ), smul_vecMul ((u ⬝ᵥ bD : ℤ) : ℚ)] at hy
  exact hy

end Weights

/-- **A spinor weight is in `A`.** -/
theorem spinor_mem {A : AddSubgroup V16} (hA : GoodLat A) (α : Fin 16 → V16) (hα : ∀ i, α i ∈ A)
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (CD i j : ℚ)) : omg α 14 ∈ A ∨ omg α 15 ∈ A := by
  obtain ⟨k00, k140, k150, k1414, k1514, k1415, k1515⟩ := K2_entries
  have hint : ∀ z : Fin 16 → ℤ, (fun i => (z i : ℚ)) ᵥ* Matrix.of α ∈ A := vecMul_mem (P := Matrix.of α) hα
  have h2 : ∀ k, (2 : ℚ) • omg α k ∈ A := fun k => by
    have : (2 : ℚ) • omg α k = (fun j => (K2 k j : ℚ)) ᵥ* Matrix.of α := by
      rw [omg, ← smul_vecMul, smul_smul]
      norm_num
    rw [this]
    exact hint (K2 k)
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h14, h15⟩ := hcon
  have hω0 : omg α 0 ∈ A := by
    refine hA.dual _ fun y hy => ?_
    choose u hu using fun j => hA.integral y hy (α j) (hα j)
    have hdec := decomp hg y u hu
    generalize u ⬝ᵥ aD = m at hdec
    generalize u ⬝ᵥ bD = n at hdec
    have hq := hint (u ᵥ* ZD)
    have hzA : (m : ℚ) • omg α 14 + (n : ℚ) • omg α 15 ∈ A := by
      have := sub_mem hy hq
      rwa [hdec, add_assoc, add_sub_cancel_left] at this
    have hnorm : ((m : ℚ) • omg α 14 + (n : ℚ) • omg α 15) ⬝ᵥ ((m : ℚ) • omg α 14 + (n : ℚ) • omg α 15) =
        ((8 * m ^ 2 + 14 * m * n + 8 * n ^ 2 : ℤ) : ℚ) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, omg_omg hg,
        k1414, k1514, k1415, k1515]
      push_cast
      ring
    obtain ⟨t, ht⟩ := hA.even _ hzA
    rw [hnorm] at ht
    have hz : 8 * m ^ 2 + 14 * m * n + 8 * n ^ 2 = 4 * t := by exact_mod_cast ht
    -- `m` and `n` odd together contradict evenness
    have hodd : ¬ (Odd m ∧ Odd n) := by
      rintro ⟨hm, hn⟩
      have he : Even (7 * m * n) := by
        refine ⟨t - 2 * m ^ 2 - 2 * n ^ 2, mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_⟩
        linear_combination hz
      have h7 : Odd (7 : ℤ) := ⟨3, by norm_num⟩
      exact (Int.not_even_iff_odd.2 (Int.odd_mul.2 ⟨Int.odd_mul.2 ⟨h7, hm⟩, hn⟩)) he
    have hm : Even m := by
      by_contra hm
      rw [Int.not_even_iff_odd] at hm
      have hn : Even n := by
        by_contra hn
        exact hodd ⟨hm, Int.not_even_iff_odd.1 hn⟩
      apply h14
      obtain ⟨m', hm'⟩ := hm
      obtain ⟨n', hn'⟩ := hn
      have : omg α 14 = ((m : ℚ) • omg α 14 + (n : ℚ) • omg α 15) - (m' : ℚ) • ((2 : ℚ) • omg α 14) -
          (n' : ℚ) • ((2 : ℚ) • omg α 15) := by
        rw [hm', hn']
        push_cast
        module
      rw [this]
      exact sub_mem (sub_mem hzA (qsmul_mem (h2 14) m')) (qsmul_mem (h2 15) n')
    have hn : Even n := by
      by_contra hn
      rw [Int.not_even_iff_odd] at hn
      have hm' : Even m := hm
      apply h15
      obtain ⟨m', hm'⟩ := hm'
      obtain ⟨n', hn'⟩ := hn
      have : omg α 15 = ((m : ℚ) • omg α 14 + (n : ℚ) • omg α 15) - (m' : ℚ) • ((2 : ℚ) • omg α 14) -
          (n' : ℚ) • ((2 : ℚ) • omg α 15) := by
        rw [hm', hn']
        push_cast
        module
      rw [this]
      exact sub_mem (sub_mem hzA (qsmul_mem (h2 14) m')) (qsmul_mem (h2 15) n')
    obtain ⟨m', hm'⟩ := hm
    obtain ⟨n', hn'⟩ := hn
    refine ⟨(u ᵥ* ZD) 0 + m' + n', ?_⟩
    rw [hdec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, omg_dot hg, omg_omg hg,
      omg_omg hg, k140, k150, hm', hn', smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  obtain ⟨t, ht⟩ := hA.even _ hω0
  rw [omg_omg hg, k00] at ht
  have : (2 : ℤ) = 4 * t := by exact_mod_cast ht
  omega

/-- The swap of the spinor nodes `14 ↔ 15` exchanges the spinor weights. -/
theorem omg_swap (α : Fin 16 → V16) : omg (α ∘ Equiv.swap 14 15) 15 = omg α 14 := by
  simp only [omg, vecMul_eq_sum]
  exact Fintype.sum_equiv (Equiv.swap (14 : Fin 16) 15) _ _ fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, K2_swap]
    rfl

theorem identify_d16_of {A : AddSubgroup V16} (hA : GoodLat A) (α : Fin 16 → V16) (hα : ∀ i, α i ∈ A)
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (CD i j : ℚ)) (hω : omg α 15 ∈ A) : IsIsom A (latA d16Gen) := by
  refine identify_of certD goodLat_D hA α CD ((1 / 2 : ℚ) • qM K2) qCD_K2 hg MD MD_gram
    ((1 / 2 : ℚ) • qM E2) (fun i => ?_) M2 N2 N2_M2 ?_
  · by_cases hi : i = 0
    · subst hi
      have : ((1 / 2 : ℚ) • qM E2) 0 = (1 / 2 : ℚ) • fun j => (K2 15 j : ℚ) := by
        funext j
        simp only [Matrix.smul_apply, Matrix.map_apply, Pi.smul_apply, E2_eq, Matrix.of_apply, ↓reduceIte]
      rw [this]
      exact hω
    · have : ((1 / 2 : ℚ) • qM E2) i = (1 : Matrix (Fin 16) (Fin 16) ℚ) i := by
        funext j
        simp only [Matrix.smul_apply, Matrix.map_apply, E2_eq, Matrix.of_apply, if_neg hi, Matrix.one_apply,
          smul_eq_mul]
        split_ifs <;> norm_num
      rw [this]
      show ((1 : Matrix (Fin 16) (Fin 16) ℚ) * Matrix.of α) i ∈ A
      rw [Matrix.one_mul]
      exact hα i
  · rw [Matrix.smul_mul, ← qM_mul, E2_MD, qM_smul, smul_smul]
    norm_num

end Identify

open Identify

/-- **`E₈ + E₈` identified**: an even unimodular lattice of `ℚ¹⁶` containing vectors with the Gram matrix `2 (2I − A)` of
`E₈ + E₈` is isometric to `E8 ⊕ E8 = latA H2`. -/
theorem identify_e8e8 {A : AddSubgroup (Fin 16 → ℚ)} (hA : RH.D16Rung.GoodLat A) (α : Fin 16 → Fin 16 → ℚ)
    (hα : ∀ i, α i ∈ A) (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (e8e8.cartan i j : ℚ)) :
    RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.D16Rung.H2) :=
  identify_e8e8_of hA α hα fun i j => by rw [hg, cartan_e8e8]

/-- **`D₁₆⁺` identified**: an even unimodular lattice of `ℚ¹⁶` containing vectors with the Gram matrix `2 (2I − A)` of
`D₁₆` is isometric to `D16⁺ = latA d16Gen`. -/
theorem identify_d16 {A : AddSubgroup (Fin 16 → ℚ)} (hA : RH.D16Rung.GoodLat A) (α : Fin 16 → Fin 16 → ℚ)
    (hα : ∀ i, α i ∈ A) (hg : ∀ i j, α i ⬝ᵥ α j = 2 * ((dDiag 16).cartan i j : ℚ)) :
    RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.CodeLadder.d16Gen) := by
  have hg' : ∀ i j, α i ⬝ᵥ α j = 2 * (CD i j : ℚ) := fun i j => by rw [hg, cartan_d16]
  rcases spinor_mem hA α hα hg' with h14 | h15
  · refine identify_d16_of hA (α ∘ Equiv.swap 14 15) (fun i => hα _) (fun i j => ?_) (by rw [omg_swap]; exact h14)
    simp only [Function.comp_apply]
    rw [hg', ← congrFun (congrFun CD_swap i) j]
    rfl
  · exact identify_d16_of hA α hα hg' h15

end RH.WittRoots

#print axioms RH.WittRoots.identify_e8e8
#print axioms RH.WittRoots.identify_d16
