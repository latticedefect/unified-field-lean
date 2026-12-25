import Vendor.Whole.Dec24.WittEight.Frame
import Vendor.Whole.Dec24.WittSixteen.ThetaEight

/-!
# `E8` is the only even unimodular lattice of rank 8

Over `ℚ` (**`e8_of_rootData8`**, **`mordellRank8`**) and over `ℝ` (**`mordellR8_of_rootData`**, **`mordellR8`**), for the form
`½ x · y` and the tree's `E8`, `RH.AbsoluteShtuka.e8` (Construction A of the Hamming code). The theta half is
`RH.WittSixteen.rootData8_of_evenUnimodular` and `rootDataR8_of_evenUnimodular` (`ThetaEight.lean`): 240 roots. The root
half is `Frame.lean`: 240 roots give eight roots with the Gram matrix of `E₈`, which span the lattice over `ℤ`. `e8F` is
such a frame in `e8` (one block of the rows of `RH.WittRoots.Identify.ME * BH`).
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.WittRoots RH.WittSixteen RH.AbsoluteShtuka RH.CodeDescent RH.OpenAIERH.Tensor

/-! ## 1. `e8` -/

/-- Simple roots of `e8`, one per row, in the order of `eDiag 8`. -/
def e8F : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, -1, 0, -1, 0, 0, -1;
    0, 0, 0, 0, 1, -1, -1, 1;
    0, 0, 0, 0, -1, 1, 1, 1;
    0, 0, 1, -1, 0, 0, -1, -1;
    0, 0, -1, 1, 1, 1, 0, 0;
    1, -1, 0, 0, -1, -1, 0, 0;
    -1, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, -1, 1, -1]

theorem e8F_mem (i : Fin 8) : e8F i ∈ cA := by
  rw [← lam_three, mem_lam_iff]
  revert i
  decide +kernel

theorem e8F_gram : ∀ i j, e8F i ⬝ᵥ e8F j = 2 * (eDiag 8).cartan i j := by decide +kernel

theorem e8_dot_int : ∀ x ∈ e8, ∀ y ∈ e8, ∃ t : ℤ, x ⬝ᵥ y = 2 * t := by
  intro x hx y hy
  obtain ⟨z, hz⟩ := e8_integral x hx y hy
  rw [halfDot_apply] at hz
  exact ⟨z, by linarith⟩

theorem e8_dot_even : ∀ x ∈ e8, ∃ t : ℤ, x ⬝ᵥ x = 4 * t := by
  intro x hx
  obtain ⟨z, hz⟩ := e8_even x hx
  rw [halfDot_apply] at hz
  exact ⟨z, by linarith⟩

/-- `e8` is its own dual (`RH.CodeLadder.even_unimodular_of_code` for the Hamming code, as in `rootData8_e8`). -/
theorem e8_dual : ∀ x : Fin 8 → ℚ, (∀ y ∈ e8, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ e8 := by
  have hcode := RH.CodeLadder.even_unimodular_of_code RH.CodeLadder.hamGen RH.CodeLadder.hamR RH.CodeLadder.ham_orth
    RH.CodeLadder.ham_R (by norm_num) RH.CodeLadder.ham_rows
  rw [RH.CodeLadder.constrA_hamGen] at hcode
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (hcode.2.2.1 x).1 fun y hy => hx _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

theorem e8_frame : (∀ i, castVec 8 (e8F i) ∈ e8) ∧
    ∀ i j, castVec 8 (e8F i) ⬝ᵥ castVec 8 (e8F j) = 2 * ((eDiag 8).cartan i j : ℚ) :=
  ⟨fun i => ⟨_, e8F_mem i, rfl⟩, fun i j => by rw [castVec_dot, e8F_gram]; push_cast; ring⟩

/-! ## 2. Over `ℚ` -/

/-- **240 roots make `E8`**: a lattice of `ℚ⁸` with `x · y ∈ 2ℤ` and 240 roots is carried onto `e8` by an invertible
isometry. -/
theorem e8_equiv_of_roots {A : AddSubgroup (Fin 8 → ℚ)} (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hfin : (rootsOf8 A).Finite) (hcard : (rootsOf8 A).ncard = 240) :
    ∃ g : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      e8 = A.map (g : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) := by
  obtain ⟨β, hβA, hβ⟩ := frame8 hint hfin hcard
  exact isom_of_frames cartan_Ci8 hint e8_dot_int hβA e8_frame.1 hβ e8_frame.2

set_option linter.unusedVariables false in
/-- **The root half at rank 8**: an even unimodular lattice of `ℚ⁸` with the root data of the theta series is `E8`.
(`heven` and `hdual` are not used: 240 roots and `x · y ∈ 2ℤ` are enough, `e8_equiv_of_roots`.) -/
theorem e8_of_rootData8 {A : AddSubgroup (Fin 8 → ℚ)} (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (heven : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t)
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A)
    (h : RH.WittSixteen.RootData8 A) : RH.D16Rung.IsIsom A RH.AbsoluteShtuka.e8 := by
  obtain ⟨g, hg, hgA⟩ := e8_equiv_of_roots hint h.finite h.card
  exact ⟨g.toLinearMap, hg, hgA.symm⟩

/-- `mordellRank8` with the isometry invertible. -/
theorem mordell_equiv {A : AddSubgroup (Fin 8 → ℚ)} (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (heven : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t)
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) :
    ∃ g : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      e8 = A.map (g : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) :=
  let h := rootData8_of_evenUnimodular hint heven hdual
  e8_equiv_of_roots hint h.finite h.card

/-- **Mordell: `E8` is the only even unimodular lattice of rank 8**, over `ℚ`. -/
theorem mordellRank8 {A : AddSubgroup (Fin 8 → ℚ)} (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (heven : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t)
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) :
    RH.D16Rung.IsIsom A RH.AbsoluteShtuka.e8 :=
  e8_of_rootData8 hint heven hdual (rootData8_of_evenUnimodular hint heven hdual)

/-! ## 3. Over `ℝ` -/

/-- `E8` in `ℝ⁸`: the real points of `e8`. -/
noncomputable def e8R : AddSubgroup (Fin 8 → ℝ) := Eight.latQ e8

theorem e8R_even : ∀ x ∈ e8R, ∃ z : ℤ, x ⬝ᵥ x = 4 * z := Eight.latQ_even e8_dot_even

theorem e8R_dual : ∀ x : Fin 8 → ℝ, (∀ y ∈ e8R, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ e8R :=
  Eight.latQ_dual e8_dot_int e8_dual

/-- **240 roots make `E8`, over `ℝ`.** -/
theorem mordellR8_of_rootData {L : AddSubgroup (Fin 8 → ℝ)} (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (h : RootDataR8 L) :
    ∃ g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      L = e8R.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) := by
  obtain ⟨β, hβL, hβ⟩ := frameR8 hint h.finite h.card
  refine isom_of_frames (α := fun i => Eight.castQ (castVec 8 (e8F i))) cartan_Ci8
    (fun x hx => (e8R_dual x).2 hx) hint (fun i => ⟨_, e8_frame.1 i, rfl⟩) hβL (fun i j => ?_) hβ
  rw [Eight.castQ_dot, e8_frame.2]
  push_cast
  ring

/-- **Mordell over `ℝ`**: every even unimodular lattice of `ℝ⁸` for `½ x · y` (`RH.GlobalShtuka.IsEvenUnimodular`
unfolded) is the image of `E8` under a linear isometry of `ℝ⁸`. -/
theorem mordellR8 {L : AddSubgroup (Fin 8 → ℝ)} (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    ∃ g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      L = e8R.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) :=
  mordellR8_of_rootData (fun x hx => (hdual x).2 hx) (rootDataR8_of_evenUnimodular heven hdual)

end RH.WittEight

#print axioms RH.WittEight.e8F_mem
#print axioms RH.WittEight.e8F_gram
#print axioms RH.WittEight.e8_dot_int
#print axioms RH.WittEight.e8_dot_even
#print axioms RH.WittEight.e8_dual
#print axioms RH.WittEight.e8_frame
#print axioms RH.WittEight.e8_equiv_of_roots
#print axioms RH.WittEight.e8_of_rootData8
#print axioms RH.WittEight.mordell_equiv
#print axioms RH.WittEight.mordellRank8
#print axioms RH.WittEight.e8R_even
#print axioms RH.WittEight.e8R_dual
#print axioms RH.WittEight.mordellR8_of_rootData
#print axioms RH.WittEight.mordellR8
