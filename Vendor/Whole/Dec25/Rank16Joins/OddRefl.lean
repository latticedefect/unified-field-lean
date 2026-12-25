import Mathlib
import Vendor.Whole.Dec24.D16Rung.TwoTable
import Vendor.Whole.Dec24.D16Rung.Reciprocity

/-!
# Reflections and explicit isometries for the `p`-neighbours of rank 16, at an odd prime

The tools the `p = 3` count (`CountThree.lean`) needs, at every odd prime and for any binary code with a certified basis.

Used by name (`Vendor/Whole/Dec24/D16Rung/`): `rootRefl`, `rootRefl_mem`, `rootRefl_dot`, `rootRefl_dot_r`,
`rootRefl_rootRefl`, `toQ_rootRefl`, `toQ_dot_r_two` (`TwoTable.lean`, there for `p = 2`); `refl`, `refl_dot`, `refl_refl`
(`D16Neighbour.lean`); `nbrOf`, `Lv`, `IsLift`, `ClassE8E8`, `redModP`, `redModP_dot`, `toQ`, `mem_latA` (`Neighbours.lean`,
`KneserCount.lean`); `Cert`, `Cert.ev`, `Cert.surj` (`TwoNeighbours.lean`); `GoodLat`, `goodLat_nbV`, `goodLat_actL`,
`isIsom_iff_act`, `IsIsom.symm'`, `nbrOf_eq_nbV`, `admV_of_lift` (`Reciprocity.lean`).

New here:
* **`nbrOf_rootRefl`**: at any prime, the reflection in a root `r` of `L` carries the `p`-neighbour along `v` to the
  `p`-neighbour along `s_r v` (the odd-prime form of `nbr2_rootRefl`).
* **`Tp`, `redModP_rootRefl`, `Tp_Tp`, `isLift_rootRefl`**: on `L/pL` the reflection is the transvection
  `x ↦ x − ½ (x · r̄) r̄`, an involution, and it carries admissible lifts to admissible lifts.
* **`classE8E8_Tp`**: whether the neighbour of a line is `E8 ⊕ E8` does not change along reflections in roots.
* **`isIsom_of_cert`**: an explicit isometry certificate. If an integer matrix `G` with `Gᵀ G = d²` sends each basis vector
  of a lattice `X` into the neighbour `nbrOf gen p v` (each image written as `Y i + K i · v/p` with `Y i ∈ L_v`), then
  `nbrOf gen p v` is isometric to `X`. The inclusion is an equality because both lattices are even unimodular.
-/

set_option autoImplicit false

namespace RH.Rank16Joins

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.D16Rung

/-! ## 1. The reflection carries neighbours to neighbours -/

section Refl

variable {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}

/-- **The reflection in a root carries the `p`-neighbour along `v` to the one along `s_r v`.** -/
theorem nbrOf_rootRefl (C : Cert gen) (p : ℕ) {r v : Fin 16 → ℤ} (hr : r ∈ constrA gen) (hrr : r ⬝ᵥ r = 4)
    (hv : v ∈ constrA gen) :
    nbrOf gen p (rootRefl r v) = (nbrOf gen p v).map (refl (toQ 16 r) 2).toAddMonoidHom := by
  have hev : ∀ {x}, x ∈ constrA gen → (2 : ℤ) ∣ x ⬝ᵥ r := fun hx => C.ev hx hr
  have hrq := toQ_dot_r_two hrr
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [nbrOf, nbrOf, AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
  congr 1
  · ext x
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
      have hry : rootRefl r y ∈ Lv gen p v := by
        refine ⟨rootRefl_mem C hr hy, ?_⟩
        have hyr := hev hy
        have := rootRefl_dot hrr hyr (rootRefl_dot_r hrr (hev hv) ▸ dvd_neg.2 (hev hv))
        rw [rootRefl_rootRefl hrr (hev hv)] at this
        rw [this]
        exact hyv
      refine ⟨toQ 16 (rootRefl r y), ⟨rootRefl r y, hry, rfl⟩, ?_⟩
      show refl (toQ 16 r) 2 (toQ 16 (rootRefl r y)) = toQ 16 y
      rw [toQ_rootRefl (hev hy), refl_refl h2 hrq]
    · rintro ⟨_, ⟨y, ⟨hy, hyv⟩, rfl⟩, rfl⟩
      refine ⟨rootRefl r y, ⟨rootRefl_mem C hr hy, ?_⟩, toQ_rootRefl (hev hy)⟩
      rw [rootRefl_dot hrr (hev hy) (hev hv)]
      exact hyv
  · congr 1
    show (p : ℚ)⁻¹ • toQ 16 (rootRefl r v) = refl (toQ 16 r) 2 ((p : ℚ)⁻¹ • toQ 16 v)
    rw [map_smul, toQ_rootRefl (hev hv)]

/-- The isometry class of a lattice does not change under the reflection. -/
theorem isIsom_map_refl {r : Fin 16 → ℤ} (hrr : r ⬝ᵥ r = 4) {A X : AddSubgroup (Fin 16 → ℚ)} (h : IsIsom A X) :
    IsIsom (A.map (refl (toQ 16 r) 2).toAddMonoidHom) X := by
  have hrq := toQ_dot_r_two hrr
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨f, hf, hmap⟩ := h
  refine ⟨f ∘ₗ refl (toQ 16 r) 2, fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, refl_dot h2 hrq], ?_⟩
  rw [AddSubgroup.map_map, ← hmap]
  congr 1
  ext x
  simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply, LinearMap.coe_comp]
  rw [refl_refl h2 hrq]

end Refl

/-! ## 2. The reflection on `L/pL` -/

section Mod

variable {p : ℕ} [Fact p.Prime]

/-- The reflection in `r̄` on `𝔽_p¹⁶`: `x ↦ x − ½ (x · r̄) r̄`. -/
def Tp (rb : Fin 16 → ZMod p) (x : Fin 16 → ZMod p) : Fin 16 → ZMod p :=
  x - ((2 : ZMod p)⁻¹ * (x ⬝ᵥ rb)) • rb

theorem Tp_smul (rb : Fin 16 → ZMod p) (a : ZMod p) (x : Fin 16 → ZMod p) : Tp rb (a • x) = a • Tp rb x := by
  unfold Tp
  rw [smul_sub, smul_dotProduct, smul_eq_mul, smul_smul]
  congr 2
  ring

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := RH.HurwitzShtuka.two_ne_zero_zmod hp2

/-- `Tp` is an involution when `r̄ · r̄ = 4`. -/
theorem Tp_Tp (hp2 : p ≠ 2) {rb : Fin 16 → ZMod p} (hrb : rb ⬝ᵥ rb = 4) (x : Fin 16 → ZMod p) :
    Tp rb (Tp rb x) = x := by
  have h2 := two_ne_zero' hp2
  set c : ZMod p := (2 : ZMod p)⁻¹ * (x ⬝ᵥ rb) with hc
  have hT : Tp rb x = x - c • rb := rfl
  have key : (2 : ZMod p)⁻¹ * ((x - c • rb) ⬝ᵥ rb) = -c := by
    rw [sub_dotProduct, smul_dotProduct, hrb, smul_eq_mul, hc]
    field_simp
    ring
  rw [hT, Tp, key, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- **The reflection on `L/pL`**: reduction mod `p` carries `s_r` to `Tp r̄`. -/
theorem redModP_rootRefl (hp2 : p ≠ 2) {r v : Fin 16 → ℤ} (hv : (2 : ℤ) ∣ v ⬝ᵥ r) :
    redModP 16 p (rootRefl r v) = Tp (redModP 16 p r) (redModP 16 p v) := by
  obtain ⟨m, hm⟩ := hv
  have h2 := two_ne_zero' (p := p) hp2
  have hmz : ((v ⬝ᵥ r / 2 : ℤ) : ZMod p) = (2 : ZMod p)⁻¹ * (redModP 16 p v ⬝ᵥ redModP 16 p r) := by
    rw [← redModP_dot, hm, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    field_simp
  rw [rootRefl, map_sub, map_zsmul, Tp, ← hmz, ← Int.cast_smul_eq_zsmul (ZMod p)]

variable {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}

/-- **The reflection carries an admissible lift of `v̄` to one of `Tp r̄ v̄`.** -/
theorem isLift_rootRefl (C : Cert gen) (hp2 : p ≠ 2) {r : Fin 16 → ℤ} (hr : r ∈ constrA gen) (hrr : r ⬝ᵥ r = 4)
    {vb : Fin 16 → ZMod p} {v : Fin 16 → ℤ} (h : IsLift gen p vb v) :
    IsLift gen p (Tp (redModP 16 p r) vb) (rootRefl r v) := by
  obtain ⟨hv, ⟨a, ha, hav⟩, hvv⟩ := h
  have hvr := C.ev hv hr
  refine ⟨rootRefl_mem C hr hv, ⟨a, ha, ?_⟩, ?_⟩
  · rw [redModP_rootRefl hp2 hvr, hav, Tp_smul]
  · rw [rootRefl_dot hrr hvr hvr]
    exact hvv

/-- `r̄ · r̄ = 4` for a root. -/
theorem redModP_root_dot {r : Fin 16 → ℤ} (hrr : r ⬝ᵥ r = 4) : redModP 16 p r ⬝ᵥ redModP 16 p r = 4 := by
  rw [← redModP_dot, hrr]
  norm_num

/-- **Whether the neighbour of a line is `E8 ⊕ E8` does not change along a reflection in a root.** -/
theorem classE8E8_Tp (C : Cert gen) (hp2 : p ≠ 2) {r : Fin 16 → ℤ} (hr : r ∈ constrA gen) (hrr : r ⬝ᵥ r = 4)
    (vb : Fin 16 → ZMod p) : ClassE8E8 p gen (Tp (redModP 16 p r) vb) ↔ ClassE8E8 p gen vb := by
  have fwd : ∀ wb, ClassE8E8 p gen wb → ClassE8E8 p gen (Tp (redModP 16 p r) wb) := by
    rintro wb ⟨v, hv, hiso⟩
    refine ⟨rootRefl r v, isLift_rootRefl C hp2 hr hrr hv, ?_⟩
    rw [nbrOf_rootRefl C p hr hrr hv.1]
    exact isIsom_map_refl hrr hiso
  refine ⟨fun h => ?_, fwd vb⟩
  have := fwd _ h
  rwa [Tp_Tp hp2 (redModP_root_dot hrr)] at this

end Mod

/-! ## 3. Explicit isometry certificates -/

section Cert

/-- Two even unimodular lattices, one inside the other, are equal. -/
theorem eq_of_le_goodLat {A B : AddSubgroup V16} (hAB : A ≤ B) (hA : GoodLat A) (hB : GoodLat B) : A = B := by
  refine le_antisymm hAB fun x hx => hA.dual x fun y hy => hB.integral x hx y (hAB hy)

/-- The rational linear map `x ↦ (G x)/d` of an integer matrix. -/
noncomputable def matMap (G : Matrix (Fin 16) (Fin 16) ℤ) (d : ℕ) : V16 →ₗ[ℚ] V16 :=
  (d : ℚ)⁻¹ • Matrix.mulVecLin (G.map (Int.cast : ℤ → ℚ))

theorem matMap_apply (G : Matrix (Fin 16) (Fin 16) ℤ) (d : ℕ) (x : V16) :
    matMap G d x = (d : ℚ)⁻¹ • (G.map (Int.cast : ℤ → ℚ) *ᵥ x) := rfl

theorem matMap_toQ (G : Matrix (Fin 16) (Fin 16) ℤ) (d : ℕ) (y : Fin 16 → ℤ) :
    matMap G d (toQ 16 y) = (d : ℚ)⁻¹ • toQ 16 (G *ᵥ y) := by
  rw [matMap_apply]
  congr 1
  funext i
  simp [toQ_apply, Matrix.mulVec, dotProduct]

/-- `x ↦ (G x)/d` is an isometry when `Gᵀ G = d²`. -/
theorem matMap_dot (G : Matrix (Fin 16) (Fin 16) ℤ) (d : ℕ) (hd : d ≠ 0)
    (hGG : Gᵀ * G = ((d : ℤ) ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) (x y : V16) :
    matMap G d x ⬝ᵥ matMap G d y = x ⬝ᵥ y := by
  set Gq := G.map (Int.cast : ℤ → ℚ) with hGq
  have hGGq : Gqᵀ * Gq = ((d : ℚ) ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℚ) := by
    ext i j
    have h := congrFun (congrFun hGG i) j
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.transpose_apply, hGq, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [matMap_apply, matMap_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have e : (Gq *ᵥ x) ⬝ᵥ (Gq *ᵥ y) = (d : ℚ) ^ 2 * (x ⬝ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hGGq, Matrix.vecMul_smul,
      Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
  rw [e]
  field_simp

variable {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} {p : ℕ} [Fact p.Prime]

/-- **An explicit isometry certificate.** Let `G` be an integer matrix with `Gᵀ G = d²`, and suppose that for each basis
vector `Bᵢ` of `X = latA genX` (the rows of a certified basis) `p · G Bᵢ = d p Yᵢ + d Kᵢ v`, with `Yᵢ ∈ L` and
`p ∣ Yᵢ · v`: then `x ↦ (G x)/d` carries `X` into the neighbour `nbrOf gen p v`, hence onto it, and the neighbour is
isometric to `X`. -/
theorem isIsom_of_cert {genX : Matrix (Fin 8) (Fin 16) (ZMod 2)} (CX : Cert genX) (hX : GoodLat (latA genX))
    (C : Cert gen) (hL : GoodLat (latA gen)) (hp2 : p ≠ 2) {vb : Fin 16 → ZMod p} (hvb : vb ≠ 0)
    {v : Fin 16 → ℤ} (hlift : IsLift gen p vb v)
    (G : Matrix (Fin 16) (Fin 16) ℤ) (d : ℕ) (hd : d ≠ 0)
    (hGG : Gᵀ * G = ((d : ℤ) ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℤ))
    (Y : Fin 16 → Fin 16 → ℤ) (K : Fin 16 → ℤ) (hY : ∀ i, Y i ∈ constrA gen) (hYv : ∀ i, (p : ℤ) ∣ Y i ⬝ᵥ v)
    (heq : ∀ i, (p : ℤ) • (G *ᵥ CX.B i) = ((d : ℤ) * p) • Y i + ((d : ℤ) * K i) • v) :
    IsIsom (nbrOf gen p v) (latA genX) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  set f := matMap G d with hfdef
  have hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y := matMap_dot G d hd hGG
  -- the image of each basis vector lies in the neighbour
  have himg : ∀ i, f (toQ 16 (CX.B i)) ∈ nbrOf gen p v := by
    intro i
    have e : f (toQ 16 (CX.B i)) = toQ 16 (Y i) + ((K i : ℚ) * (p : ℚ)⁻¹) • toQ 16 v := by
      rw [hfdef, matMap_toQ]
      funext j
      have hj := congrFun (heq i) j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hj
      have hjq : ((p : ℤ) : ℚ) * ((G *ᵥ CX.B i) j : ℚ) = (d : ℚ) * p * (Y i j : ℚ) + (d : ℚ) * (K i : ℚ) * (v j : ℚ) := by
        exact_mod_cast hj
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, toQ_apply]
      push_cast at hjq
      rw [show ((G *ᵥ CX.B i) j : ℚ) = (d : ℚ) * (Y i j : ℚ) + (d : ℚ) * (K i : ℚ) * (v j : ℚ) / p by
        field_simp; linear_combination hjq]
      field_simp
    rw [e, mul_smul, Int.cast_smul_eq_zsmul]
    refine add_mem (AddSubgroup.mem_sup_left ⟨Y i, ⟨hY i, hYv i⟩, rfl⟩) ?_
    exact AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
  have hle : (latA genX).map f.toAddMonoidHom ≤ nbrOf gen p v := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    obtain ⟨c, rfl⟩ := CX.surj hy
    have hsum : c ᵥ* CX.B = ∑ i, c i • CX.B i := by
      funext x
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    show f (toQ 16 (c ᵥ* CX.B)) ∈ nbrOf gen p v
    rw [hsum, map_sum, map_sum]
    exact AddSubgroup.sum_mem _ fun i _ => by
      rw [map_zsmul, map_zsmul]
      exact AddSubgroup.zsmul_mem _ (himg i) _
  have hgood : GoodLat ((latA genX).map f.toAddMonoidHom) := by
    obtain ⟨g, hg⟩ := isIsom_iff_act.1 (⟨f, hf, rfl⟩ : IsIsom (latA genX) ((latA genX).map f.toAddMonoidHom))
    rw [← hg]
    exact goodLat_actL g hX
  have hgoodN : GoodLat (nbrOf gen p v) := by
    rw [nbrOf_eq_nbV hp2 C hlift.1]
    exact goodLat_nbV hL Fact.out (admV_of_lift hp2 C hvb hlift)
  exact RH.D16Rung.IsIsom.symm' ⟨f, hf, eq_of_le_goodLat hle hgood hgoodN⟩

end Cert

end RH.Rank16Joins

#print axioms RH.Rank16Joins.nbrOf_rootRefl
#print axioms RH.Rank16Joins.isIsom_map_refl
#print axioms RH.Rank16Joins.Tp_Tp
#print axioms RH.Rank16Joins.redModP_rootRefl
#print axioms RH.Rank16Joins.isLift_rootRefl
#print axioms RH.Rank16Joins.classE8E8_Tp
#print axioms RH.Rank16Joins.eq_of_le_goodLat
#print axioms RH.Rank16Joins.matMap_dot
#print axioms RH.Rank16Joins.isIsom_of_cert
