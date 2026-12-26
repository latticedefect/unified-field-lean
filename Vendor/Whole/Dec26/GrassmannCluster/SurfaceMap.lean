import Vendor.Whole.Dec26.GrassmannCluster.LadderLattice

/-!
# The map to the elliptic surface, χ = 1: a point of `Gr(3, 8)` is eight points of the plane

Tom 2026-12-26: "prove the map to elliptic surfaces too".

A point of `Gr(3, 8)` (a `3 × 8` matrix up to the torus) is eight points of `ℙ²`, its columns. The cubics through them form a
pencil with a ninth base point; blowing up the nine base points gives the rational elliptic surface `X = Bl₉ ℙ²`, fibred by
the cubics. This file proves the lattice side of that map, which is all of it that lives in the Néron–Severi lattice:

* `I19`, `nsF`: `NS(X) = I_{1,9}`, the line class `H` (`H² = 1`) and the nine exceptional curves `Eᵢ` (`Eᵢ² = −1`).
* `fibre_section`: the fibre `F = 3H − ΣEᵢ = −K` (a cubic through the nine points) and the section `O = E₉` satisfy
  `F² = 0`, `O² = −1`, `F · O = 1`: `X → ℙ¹` is an elliptic fibration with a section.
* **`frame_E8`**: the eight classes `E₁ − E₂, …, E₇ − E₈, H − E₁ − E₂ − E₃` (`frameB`) lie in `⟨O, F⟩^⊥` (`frameB_perp`)
  with Gram matrix `−E₈`; with `O` and `F` they are a `ℤ`-basis of `NS(X)` (`ns_basis`), so `NS(X) = ⟨O, F⟩ ⊕ E₈(−1)` and
  `⟨O, F⟩^⊥` is exactly their span (`perp_mem_span`): the frame lattice of `X` is `E₈(−1)`.
* **`gr38_is_frame`**: the lattice of the `Gr(3, 8)` cluster seed (`gr38_typeE8`) is that frame lattice with the sign
  flipped. **`frame_roots`**: the frame has exactly 240 roots (the tree's `RH.E8Hodge.e8_roots_card_vendored`).
* **`frame_height_pos`**: the Mordell–Weil height `−⟨ , ⟩` on the frame is positive definite (Shioda), from the tree's
  `RH.E8Hodge.e8_form_pos`.
* **`plucker_roots`**: each Plücker coordinate `Δᵢⱼₖ` of the eight points (it vanishes when points `i, j, k` are on a line)
  goes to the frame root `H − Eᵢ − Eⱼ − Eₖ`, the class of the line through them; the 56 are distinct roots of the frame.

What is not here: the surface itself as a variety (Mathlib has no algebraic surfaces), and for χ ≥ 2 there is no plane
model: `Gr(3, 6χ + 2)` gives the frame lattice `E₈^χ ⊕ U^(2χ−2)` (`frame_step`), with no map to a surface proved.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-- `I_{1,9}`: `H² = 1`, `Eᵢ² = −1`; coordinate `0` is `H`, coordinate `i` is `Eᵢ`. -/
def I19 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

/-- The intersection form of `NS(Bl₉ ℙ²)`. -/
def nsF (u v : Fin 10 → ℤ) : ℤ := u ⬝ᵥ (I19 *ᵥ v)

/-- The fibre: a cubic through the nine points, `F = 3H − ΣEᵢ = −K`. -/
def Fcl : Fin 10 → ℤ := ![3, -1, -1, -1, -1, -1, -1, -1, -1, -1]

/-- The section: the exceptional curve of the ninth base point, `O = E₉`. -/
def Ocl : Fin 10 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- **An elliptic fibration with a section**: `F² = 0`, `O² = −1`, `F · O = 1`. -/
theorem fibre_section : nsF Fcl Fcl = 0 ∧ nsF Ocl Ocl = -1 ∧ nsF Fcl Ocl = 1 := by decide

/-- The frame basis `E₁ − E₂, …, E₇ − E₈, H − E₁ − E₂ − E₃`. -/
def frameB : Fin 8 → Fin 10 → ℤ :=
  ![![0, 1, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0], ![1, -1, -1, -1, 0, 0, 0, 0, 0, 0]]

theorem frameB_perp : ∀ i, nsF (frameB i) Fcl = 0 ∧ nsF (frameB i) Ocl = 0 := by decide

/-- The Gram matrix of the frame basis. -/
def frameGram : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => nsF (frameB i) (frameB j)

/-- The nodes of Mathlib's `E₈` as frame basis vectors. -/
def σE : Fin 8 ≃ Fin 8 where
  toFun := ![0, 7, 1, 2, 3, 4, 5, 6]
  invFun := ![0, 2, 3, 4, 5, 6, 7, 1]
  left_inv := by decide
  right_inv := by decide

/-- **The frame lattice of the rational elliptic surface is `E₈(−1)`.** -/
theorem frame_E8 : frameGram.submatrix σE σE = -CartanMatrix.E₈ := by decide

/-- The basis `frameB, O, F` of `NS(X)`, as columns. -/
def Mb : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, 0, 3; 1, 0, 0, 0, 0, 0, 0, -1, 0, -1; -1, 1, 0, 0, 0, 0, 0, -1, 0, -1;
     0, -1, 1, 0, 0, 0, 0, -1, 0, -1; 0, 0, -1, 1, 0, 0, 0, 0, 0, -1; 0, 0, 0, -1, 1, 0, 0, 0, 0, -1;
     0, 0, 0, 0, -1, 1, 0, 0, 0, -1; 0, 0, 0, 0, 0, -1, 1, 0, 0, -1; 0, 0, 0, 0, 0, 0, -1, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1]
def Mbinv : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-5, -1, -2, -2, -2, -2, -2, -2, -2, 0; -10, -3, -3, -4, -4, -4, -4, -4, -4, 0;
     -15, -5, -5, -5, -6, -6, -6, -6, -6, 0; -12, -4, -4, -4, -4, -5, -5, -5, -5, 0;
     -9, -3, -3, -3, -3, -3, -4, -4, -4, 0; -6, -2, -2, -2, -2, -2, -2, -3, -3, 0;
     -3, -1, -1, -1, -1, -1, -1, -1, -2, 0; -8, -3, -3, -3, -3, -3, -3, -3, -3, 0;
     3, 1, 1, 1, 1, 1, 1, 1, 1, 1; 3, 1, 1, 1, 1, 1, 1, 1, 1, 0]

theorem Mb_cols : (∀ i : Fin 8, ∀ r, Mb r (Fin.castLE (by norm_num) i) = frameB i r) ∧ (∀ r, Mb r 8 = Ocl r) ∧
    (∀ r, Mb r 9 = Fcl r) := by decide

/-- **`frameB, O, F` is a `ℤ`-basis of `NS(X)`**: `NS(X) = E₈(−1) ⊕ ⟨O, F⟩`. -/
theorem ns_basis : Mb * Mbinv = 1 ∧ Mbinv * Mb = 1 := by decide

theorem Mbinv_row8 : (fun j => Mbinv 8 j) = I19 *ᵥ Fcl := by decide
theorem Mbinv_row9 : (fun j => Mbinv 9 j) = I19 *ᵥ Ocl + I19 *ᵥ Fcl := by decide

/-- The last two coordinates in that basis are intersection numbers with `F` and `O`. -/
theorem coord_O_F (v : Fin 10 → ℤ) : (Mbinv *ᵥ v) 8 = nsF v Fcl ∧ (Mbinv *ᵥ v) 9 = nsF v Ocl + nsF v Fcl := by
  constructor
  · change (fun j => Mbinv 8 j) ⬝ᵥ v = _
    rw [Mbinv_row8, nsF, dotProduct_comm]
  · change (fun j => Mbinv 9 j) ⬝ᵥ v = _
    rw [Mbinv_row9, nsF, nsF, add_dotProduct, dotProduct_comm (I19 *ᵥ Ocl), dotProduct_comm (I19 *ᵥ Fcl)]

/-- **`⟨O, F⟩^⊥` is the span of the frame basis.** -/
theorem perp_mem_span (v : Fin 10 → ℤ) (hO : nsF v Ocl = 0) (hF : nsF v Fcl = 0) :
    v = Mb *ᵥ (fun c => if (c : ℕ) < 8 then (Mbinv *ᵥ v) c else 0) := by
  have h1 : v = Mb *ᵥ (Mbinv *ᵥ v) := by rw [Matrix.mulVec_mulVec, ns_basis.1, Matrix.one_mulVec]
  have h8 : (Mbinv *ᵥ v) 8 = 0 := by rw [(coord_O_F v).1, hF]
  have h9 : (Mbinv *ᵥ v) 9 = 0 := by rw [(coord_O_F v).2, hO, hF]; rfl
  conv_lhs => rw [h1]
  congr 1
  funext c
  by_cases hc : (c : ℕ) < 8
  · rw [if_pos hc]
  · rw [if_neg hc]
    have h89 : c = 8 ∨ c = 9 := by
      rcases c with ⟨c, hc'⟩
      simp only [Fin.ext_iff] at hc ⊢
      omega
    rcases h89 with rfl | rfl
    · exact h8
    · exact h9

/-! ## The join with `Gr(3, 8)` -/

/-- **The `Gr(3, 8)` cluster lattice is the frame lattice of the rational elliptic surface, sign flipped.** -/
theorem gr38_is_frame :
    (companion (mutateList [0, 1, 6, 7, 2, 3] (grid 2 4))).submatrix (σE.symm.trans σ8) (σE.symm.trans σ8) =
      -frameGram := by
  rw [path38]
  decide

theorem frame_roots : {c : Fin 8 → ℤ | c ⬝ᵥ (frameGram *ᵥ c) = -2}.ncard = 240 := by
  have h : {c : Fin 8 → ℤ | c ⬝ᵥ (frameGram *ᵥ c) = -2} =
      (fun w => w ∘ σE.symm) '' {w : Fin 8 → ℤ | w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w) = 2} := by
    have key : ∀ w : Fin 8 → ℤ, (w ∘ σE.symm) ⬝ᵥ (frameGram *ᵥ (w ∘ σE.symm)) = -(w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w)) := by
      intro w
      have hE : CartanMatrix.E₈ = -(frameGram.submatrix σE σE) := by rw [frame_E8, neg_neg]
      rw [hE, Matrix.neg_mulVec, dotProduct_neg, neg_neg, Matrix.submatrix_mulVec_equiv,
        comp_equiv_symm_dotProduct]
    ext c
    constructor
    · intro hc
      refine ⟨c ∘ σE, ?_, by ext i; simp⟩
      simp only [Set.mem_ofPred_eq] at hc ⊢
      have := key (c ∘ σE)
      simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
      linarith
    · rintro ⟨w, hw, rfl⟩
      simp only [Set.mem_ofPred_eq] at hw ⊢
      rw [key, hw]
  rw [h, Set.ncard_image_of_injective _ (fun a b hab => by
    funext x; simpa using congrFun hab (σE x))]
  exact RH.E8Hodge.e8_roots_card_vendored.2

/-- The frame form, read through `σE`, is `−E₈`. -/
theorem frame_form (w : Fin 8 → ℤ) :
    (w ∘ σE.symm) ⬝ᵥ (frameGram *ᵥ (w ∘ σE.symm)) = -(w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w)) := by
  have hE : CartanMatrix.E₈ = -(frameGram.submatrix σE σE) := by rw [frame_E8, neg_neg]
  rw [hE, Matrix.neg_mulVec, dotProduct_neg, neg_neg, Matrix.submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]

/-- **Shioda's positivity, on the surface of eight points: the Mordell–Weil height `−⟨ , ⟩` on the frame is positive
definite**, from the tree's `RH.E8Hodge.e8_form_pos` (the rational `LDLᵀ` certificate of `E₈`). -/
theorem frame_height_pos (c : Fin 8 → ℤ) (hc : c ≠ 0) : 0 < -(c ⬝ᵥ (frameGram *ᵥ c)) := by
  have h := frame_form (c ∘ σE)
  have hcomp : (c ∘ σE) ∘ σE.symm = c := by ext i; simp
  rw [hcomp] at h
  rw [h, neg_neg]
  have hw : (fun i => ((c ∘ σE) i : ℝ)) ≠ 0 := by
    intro h0
    apply hc
    ext i
    have := congrFun h0 (σE.symm i)
    simpa using this
  have hpos := RH.E8Hodge.e8_form_pos _ hw
  have hcast : (((c ∘ σE) ⬝ᵥ (CartanMatrix.E₈ *ᵥ (c ∘ σE)) : ℤ) : ℝ) =
      (fun i => ((c ∘ σE) i : ℝ)) ⬝ᵥ (RH.E8Hodge.C8 *ᵥ fun i => ((c ∘ σE) i : ℝ)) := by
    simp [dotProduct, mulVec, RH.E8Hodge.C8, Matrix.map_apply]
  rw [← hcast] at hpos
  exact_mod_cast hpos

/-! ## Plücker coordinates go to roots: three points on a line -/

/-- The class `H − Eᵢ − Eⱼ − Eₖ` of the line through points `i, j, k` (points numbered `1, …, 8` as `0, …, 7`). -/
def pluckerRoot (i j k : Fin 8) : Fin 10 → ℤ :=
  fun r => if (r : ℕ) = 0 then 1 else if (r : ℕ) = i + 1 ∨ (r : ℕ) = j + 1 ∨ (r : ℕ) = k + 1 then -1 else 0

/-- The 56 Plücker roots, one per Plücker coordinate `Δᵢⱼₖ`. -/
def pluckerRoots : List (Fin 10 → ℤ) :=
  ((List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j => (List.finRange 8).filterMap fun k =>
    if i < j ∧ j < k then some (pluckerRoot i j k) else none)

/-- **Each Plücker coordinate is a root of the frame**: `H − Eᵢ − Eⱼ − Eₖ` has square `−2` and is orthogonal to `O`
and `F`; the 56 are distinct. -/
theorem plucker_roots :
    pluckerRoots.length = 56 ∧ pluckerRoots.Nodup ∧
      ∀ α ∈ pluckerRoots, nsF α α = -2 ∧ nsF α Fcl = 0 ∧ nsF α Ocl = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold nsF
  decide +kernel

end RH.GrassmannCluster
