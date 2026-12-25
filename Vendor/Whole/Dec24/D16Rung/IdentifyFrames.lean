import Mathlib
import Vendor.Whole.Dec24.D16Rung.Witt16
import Vendor.Whole.Dec24.WittRoots.RootSide

/-!
# The two identifications of the root side, from frames of roots

Tom, 2026-12-25: "Commit Witt16, then discharge IdentifyE8E8 and IdentifyD16 from frames", "okay go".

A second proof of the root side's `RH.WittRoots.IdentifyE8E8` and `IdentifyD16` (`WittRoots/RootSide.lean`), beside
`RH.WittRoots.identify_e8e8`, `identify_d16` (`WittRoots/Identify.lean`, by unimodularity and the spinor weights), through
`RH.D16Rung.inG_of_rootFrame` (`Witt16.lean`: a lattice with sixteen orthogonal roots is `E8 ⊕ E8` or `D16⁺`, by 2-neighbour
steps from `E8 ⊕ E8`).

* **Frames from simple roots** (`comb_dot`, `rootFrame_of_gram`, `FE_frame`, `FD_frame`): integer combinations `F` of
  simple roots with Gram `2C` have Gram `2 F C Fᵀ`; for `E₈ + E₈` and `D₁₆` the rows of `FE`, `FD` give `F C Fᵀ = 2`, sixteen
  orthogonal roots, so the lattice is `E8 ⊕ E8` or `D16⁺`. An orthogonal frame spans (`frame_expand`).
* **`E₈ + E₈` is not `D16⁺`** (`le_closure_of_e8e8`, `identifyE8E8_frames`): the Cartan matrix of `E₈ + E₈` has an integer
  inverse (`cartanE_inv`), so the simple roots generate the lattice; the roots of `D16⁺` generate only `latA gen7`
  (`RH.D16Rung.d16_roots_le`), which misses the glue vector.
* **`D₁₆` is not `E8 ⊕ E8`** (`H2_split`, `root_block`, `identifyD16_frames`): the code of `E8 ⊕ E8` splits on the
  coordinates `0, …, 7` and `8, …, 15`, so each root lies in one block; adjacent simple roots of `D₁₆` lie in the same block,
  so all do, and their frame would be orthogonal to `2e₈` or `2e₀`.

Witt's classification itself is `RH.WittSixteen.wittRank16` (`WittSixteen/Witt.lean`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.WittRoots

/-! ## 1. Frames from simple roots -/

/-- Integer combinations of 16 vectors with Gram `2C`, by the rows of `F`: Gram `2 F C Fᵀ`. -/
theorem comb_dot {α : Fin 16 → V16} {C F : Matrix (Fin 16) (Fin 16) ℤ}
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (C i j : ℚ)) (k l : Fin 16) :
    (∑ i, (F k i : ℚ) • α i) ⬝ᵥ (∑ j, (F l j : ℚ) • α j) = 2 * ((F * C * Fᵀ) k l : ℚ) := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hg, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem comb_mem {A : AddSubgroup V16} {α : Fin 16 → V16} (hα : ∀ i, α i ∈ A) (c : Fin 16 → ℤ) :
    ∑ i, (c i : ℚ) • α i ∈ A :=
  AddSubgroup.sum_mem _ fun i _ => by rw [Int.cast_smul_eq_zsmul]; exact AddSubgroup.zsmul_mem _ (hα i) _

/-- **A frame of roots from simple roots**: if `F C Fᵀ = 2`, the rows of `F` give sixteen orthogonal roots. -/
theorem rootFrame_of_gram {A : AddSubgroup V16} {α : Fin 16 → V16} (hα : ∀ i, α i ∈ A) {C F : Matrix (Fin 16) (Fin 16) ℤ}
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (C i j : ℚ)) (hF : F * C * Fᵀ = (2 : ℤ) • 1) : HasRootFrame A := by
  refine ⟨fun k => ∑ i, (F k i : ℚ) • α i, fun k => comb_mem hα _, fun k l => ?_⟩
  rw [comb_dot hg, hF]
  by_cases hkl : k = l
  · subst hkl
    simp
    norm_num
  · simp [hkl]

/-- **An orthogonal frame spans**: `z = Σ (z · rₖ / 4) rₖ`. -/
theorem frame_expand {r : Fin 16 → V16} (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 4 else 0) (z : V16) :
    z = ∑ k, (z ⬝ᵥ r k / 4) • r k := by
  have hdot := frameMap_dot hr
  let e : V16 ≃ₗ[ℚ] V16 := LinearEquiv.ofInjectiveEndo (frameMap r) (dot_injective hdot)
  have he : ∀ x, e x = frameMap r x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x
  set w := e.symm z with hw
  have hz : z = (2 : ℚ)⁻¹ • ∑ k, w k • r k := by
    have h0 : z = frameMap r w := by rw [← he, hw, LinearEquiv.apply_symm_apply]
    rw [h0]
    rfl
  have hzr : ∀ l, z ⬝ᵥ r l = 2 * w l := by
    intro l
    rw [hz, smul_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, hr, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  conv_lhs => rw [hz]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hzr, smul_smul]
  congr 1
  ring

theorem eq_zero_of_frame_orth {r : Fin 16 → V16} (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 4 else 0) {z : V16}
    (hz : ∀ k, z ⬝ᵥ r k = 0) : z = 0 := by
  rw [frame_expand hr z]
  simp [hz]

/-! ## 2. `E₈ + E₈`: the simple roots generate the lattice, which `D16⁺`'s roots do not -/

/-- An orthogonal frame in `E₈ + E₈`, in the simple roots. -/
def FE : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0,0,0,0,0,0,0,0,2,4,6,5,4,3,2,3; 0,0,0,0,0,0,0,0,1,2,3,3,2,1,0,1; 0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0;
    0,0,0,0,0,0,0,0,1,2,3,2,1,1,0,2; 0,0,0,0,0,0,0,0,1,2,2,1,1,0,0,1; 0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,1;
    0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0; 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0; 2,4,6,5,4,3,2,3,0,0,0,0,0,0,0,0;
    1,2,3,3,2,1,0,1,0,0,0,0,0,0,0,0; 0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0; 1,2,3,2,1,1,0,2,0,0,0,0,0,0,0,0;
    1,2,2,1,1,0,0,1,0,0,0,0,0,0,0,0; 0,0,1,1,1,0,0,1,0,0,0,0,0,0,0,0; 0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

/-- The inverse of the Cartan matrix of `E₈ + E₈`, an integer matrix. -/
def CiEf : Matrix (Fin 16) (Fin 16) ℤ :=
  !![4,7,10,8,6,4,2,5,0,0,0,0,0,0,0,0; 7,14,20,16,12,8,4,10,0,0,0,0,0,0,0,0;
    10,20,30,24,18,12,6,15,0,0,0,0,0,0,0,0; 8,16,24,20,15,10,5,12,0,0,0,0,0,0,0,0;
    6,12,18,15,12,8,4,9,0,0,0,0,0,0,0,0; 4,8,12,10,8,6,3,6,0,0,0,0,0,0,0,0; 2,4,6,5,4,3,2,3,0,0,0,0,0,0,0,0;
    5,10,15,12,9,6,3,8,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,4,7,10,8,6,4,2,5; 0,0,0,0,0,0,0,0,7,14,20,16,12,8,4,10;
    0,0,0,0,0,0,0,0,10,20,30,24,18,12,6,15; 0,0,0,0,0,0,0,0,8,16,24,20,15,10,5,12;
    0,0,0,0,0,0,0,0,6,12,18,15,12,8,4,9; 0,0,0,0,0,0,0,0,4,8,12,10,8,6,3,6; 0,0,0,0,0,0,0,0,2,4,6,5,4,3,2,3;
    0,0,0,0,0,0,0,0,5,10,15,12,9,6,3,8]

theorem FE_frame : FE * e8e8.cartan * FEᵀ = (2 : ℤ) • 1 := by decide +kernel
theorem cartanE_inv : CiEf * e8e8.cartan = 1 := by decide +kernel
theorem cartanE_symm : e8e8.cartanᵀ = e8e8.cartan := by decide +kernel
theorem cartanE_diag : ∀ i, e8e8.cartan i i = 2 := by decide +kernel

/-- **Simple roots of type `E₈ + E₈` generate the lattice**: `E₈ + E₈` is unimodular, so every vector of an even
unimodular `A` containing them is an integer combination of them. -/
theorem le_closure_of_e8e8 {A : AddSubgroup V16} (hA : GoodLat A) {α : Fin 16 → V16} (hα : ∀ i, α i ∈ A)
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (e8e8.cartan i j : ℚ)) : A ≤ AddSubgroup.closure (rootsOf A) := by
  intro x hx
  have hfr : ∀ k l, (∑ i, (FE k i : ℚ) • α i) ⬝ᵥ (∑ j, (FE l j : ℚ) • α j) = if k = l then 4 else 0 := by
    intro k l
    rw [comb_dot hg, FE_frame]
    by_cases hkl : k = l
    · subst hkl; simp; norm_num
    · simp [hkl]
  -- the half pairings with the simple roots are integers
  have hd : ∀ j, ∃ t : ℤ, x ⬝ᵥ α j = 2 * t := fun j => hA.integral x hx _ (hα j)
  choose d hdj using hd
  set c : Fin 16 → ℤ := CiEf *ᵥ d with hc
  -- `x − Σ cᵢ αᵢ` is orthogonal to every simple root, hence to the frame, hence zero
  have hy : x - ∑ i, (c i : ℚ) • α i = 0 := by
    refine eq_zero_of_frame_orth hfr fun k => ?_
    have horth : ∀ j, (x - ∑ i, (c i : ℚ) • α i) ⬝ᵥ α j = 0 := by
      intro j
      have hCc : ∀ j, ∑ i, (c i : ℚ) * (e8e8.cartan i j : ℚ) = d j := by
        intro j
        have h1 : e8e8.cartan *ᵥ c = d := by
          rw [hc, mulVec_mulVec, mul_eq_one_comm.1 cartanE_inv, one_mulVec]
        have h2 := congrFun h1 j
        simp only [mulVec, dotProduct] at h2
        rw [← h2]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, ← Matrix.transpose_apply e8e8.cartan j i, cartanE_symm]
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, hg, smul_eq_mul]
      rw [hdj j, show ∑ i, (c i : ℚ) * (2 * (e8e8.cartan i j : ℚ)) = 2 * ∑ i, (c i : ℚ) * (e8e8.cartan i j : ℚ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring, hCc j, sub_self]
    rw [dotProduct_sum]
    simp only [dotProduct_smul, horth, smul_zero, Finset.sum_const_zero]
  rw [sub_eq_zero] at hy
  rw [hy]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  refine AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (show α i ∈ rootsOf A from ⟨hα i, ?_⟩)) _
  rw [hg, cartanE_diag]
  norm_num

/-- **`IdentifyE8E8` from frames**: the frame of `FE` makes `A` one of the two classes (`inG_of_rootFrame`), and it is not
`D16⁺`, whose roots generate only `latA gen7` (`d16_roots_le`), which misses the glue vector. -/
theorem identifyE8E8_frames : IdentifyE8E8 := by
  intro A hA α hα hg
  rcases inG_of_rootFrame hA (rootFrame_of_gram hα hg FE_frame) with hE | hD
  · exact hE
  · exfalso
    obtain ⟨g, hgA⟩ := isIsom_iff_act.1 hD
    have hcl := le_closure_of_e8e8 hA hα hg
    have hglue : toQ 16 glue ∈ actL g A := by rw [hgA]; exact glue_mem
    obtain ⟨x, hx, hgx⟩ := mem_actL.1 hglue
    have hmap : g.1 x ∈ (AddSubgroup.closure (rootsOf A)).map (g.1 : V16 →ₗ[ℚ] V16).toAddMonoidHom :=
      AddSubgroup.mem_map_of_mem _ (hcl hx)
    rw [AddMonoidHom.map_closure] at hmap
    have hsub : (g.1 : V16 →ₗ[ℚ] V16).toAddMonoidHom '' rootsOf A ⊆ rootsOf (latA d16Gen) := by
      rintro _ ⟨r, ⟨hr, hrr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hgA]
        exact mem_actL.2 ⟨r, hr, rfl⟩
      · show g.1 r ⬝ᵥ g.1 r = 4
        rw [g.2]
        exact hrr
    have := d16_roots_le (AddSubgroup.closure_mono hsub hmap)
    rw [hgx] at this
    exact glue_not_mem this

/-! ## 3. `D₁₆`: the roots of `E8 ⊕ E8` lie in one of its two `E₈` blocks -/

/-- An orthogonal frame in `D₁₆`, in the simple roots. -/
def FD : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1; 0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0; 0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,1;
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0; 0,0,0,0,0,0,0,0,0,0,1,2,2,2,1,1; 0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,0,0,0,1,2,2,2,2,2,1,1; 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0; 0,0,0,0,0,0,1,2,2,2,2,2,2,2,1,1;
    0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0; 0,0,0,0,1,2,2,2,2,2,2,2,2,2,1,1; 0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
    1,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1; 0,0,1,2,2,2,2,2,2,2,2,2,2,2,1,1; 0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem FD_frame : FD * (dDiag 16).cartan * FDᵀ = (2 : ℤ) • 1 := by decide +kernel

/-- The two `E₈` blocks of `latA H2` are the coordinates `0, …, 7` and `8, …, 15`: the code splits. -/
theorem H2_split : ∀ a : Fin 8 → ZMod 2,
    (fun j : Fin 16 => if j.val < 8 then (a ᵥ* H2) j else 0) = (fun r : Fin 8 => if r.val < 4 then a r else 0) ᵥ* H2 := by
  decide +kernel

/-- The part of an integer vector on the first block. -/
def evenPart (y : Fin 16 → ℤ) : Fin 16 → ℤ := fun j => if j.val < 8 then y j else 0

theorem evenPart_mem {y : Fin 16 → ℤ} (hy : y ∈ constrA H2) : evenPart y ∈ constrA H2 := by
  show redN 16 (evenPart y) ∈ rowCode H2
  obtain ⟨a, ha⟩ := mem_rowCode.1 (show redN 16 y ∈ rowCode H2 from hy)
  refine mem_rowCode.2 ⟨fun r : Fin 8 => if r.val < 4 then a r else 0, ?_⟩
  rw [← H2_split a, ha]
  funext j
  simp only [redN_apply', evenPart]
  split_ifs <;> simp

/-- **Every root of `E8 ⊕ E8` lies in one block**: on the coordinates `0, …, 7` or on `8, …, 15`. -/
theorem root_block {x : V16} (hx : x ∈ latA H2) (hxx : x ⬝ᵥ x = 4) :
    (∀ j : Fin 16, 8 ≤ j.val → x j = 0) ∨ (∀ j : Fin 16, j.val < 8 → x j = 0) := by
  obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
  have hyy : y ⬝ᵥ y = 4 := by rw [toQ_dot] at hxx; exact_mod_cast hxx
  set e := evenPart y with he
  set o := y - e with ho
  have heo : e ⬝ᵥ o = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [he, ho, evenPart, Pi.sub_apply]
    split_ifs <;> ring
  have hsplit : y ⬝ᵥ y = e ⬝ᵥ e + o ⬝ᵥ o := by
    have : y = e + o := by rw [ho]; abel
    rw [this, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm o e, heo]
    ring
  have hem : e ∈ constrA H2 := evenPart_mem hy
  have hom : o ∈ constrA H2 := sub_mem hy hem
  obtain ⟨s, hs⟩ := certH.hdbl e hem
  obtain ⟨t, ht⟩ := certH.hdbl o hom
  have hs0 : 0 ≤ e ⬝ᵥ e := Finset.sum_nonneg fun j _ => mul_self_nonneg (e j)
  have ht0 : 0 ≤ o ⬝ᵥ o := Finset.sum_nonneg fun j _ => mul_self_nonneg (o j)
  rcases (by omega : s = 0 ∨ t = 0) with h0 | h0
  · -- the even part vanishes
    have : e = 0 := dotProduct_self_eq_zero.1 (by rw [hs, h0, mul_zero])
    right
    intro j hj
    have := congrFun this j
    simp only [he, evenPart, if_pos hj, Pi.zero_apply] at this
    simp [toQ_apply, this]
  · have : o = 0 := dotProduct_self_eq_zero.1 (by rw [ht, h0, mul_zero])
    left
    intro j hj
    have := congrFun this j
    simp only [ho, he, evenPart, Pi.sub_apply, Pi.zero_apply, show ¬ (j.val < 8) by omega, if_false,
      sub_zero] at this
    simp [toQ_apply, this]

theorem dot_eq_zero_of_blocks {x y : V16} (hx : ∀ j : Fin 16, 8 ≤ j.val → x j = 0)
    (hy : ∀ j : Fin 16, j.val < 8 → y j = 0) : x ⬝ᵥ y = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases lt_or_ge j.val 8 with h | h
  · rw [hy j h, mul_zero]
  · rw [hx j h, zero_mul]

/-- **`IdentifyD16` from frames**: the frame of `FD` makes `A` one of the two classes, and it is not `E8 ⊕ E8`: the
images of the simple roots would be roots of `E8 ⊕ E8`, each in one block, adjacent ones in the same block, so all in one
block, and the frame they make would be orthogonal to `2e₁` or `2e₀`. -/
theorem identifyD16_frames : IdentifyD16 := by
  intro A hA α hα hg
  rcases inG_of_rootFrame hA (rootFrame_of_gram hα hg FD_frame) with hE | hD
  · exfalso
    obtain ⟨g, hgA⟩ := isIsom_iff_act.1 hE
    set β : Fin 16 → V16 := fun i => g.1 (α i) with hβ
    have hβg : ∀ i j, β i ⬝ᵥ β j = 2 * ((dDiag 16).cartan i j : ℚ) := fun i j => by rw [hβ, g.2, hg]
    have hβm : ∀ i, β i ∈ latA H2 := fun i => by rw [← hgA]; exact mem_actL.2 ⟨α i, hα i, rfl⟩
    have hβ4 : ∀ i, β i ⬝ᵥ β i = 4 := fun i => by
      rw [hβg]
      have : (dDiag 16).cartan i i = 2 := by
        revert i
        decide +kernel
      rw [this]
      norm_num
    obtain ⟨P, hP⟩ : ∃ P : Fin 16 → Prop, ∀ i, P i ↔ ∀ j : Fin 16, 8 ≤ j.val → β i j = 0 :=
      ⟨_, fun _ => Iff.rfl⟩
    have hQ : ∀ i, ¬ P i → ∀ j : Fin 16, j.val < 8 → β i j = 0 := by
      intro i hi
      rcases root_block (hβm i) (hβ4 i) with h | h
      · exact absurd ((hP i).2 h) hi
      · exact h
    have hstep : ∀ i j, (dDiag 16).cartan i j = -1 → (P i ↔ P j) := by
      intro i j hij
      have hdot : β i ⬝ᵥ β j = -2 := by rw [hβg, hij]; norm_num
      constructor
      · intro hi
        by_contra hj
        have := dot_eq_zero_of_blocks ((hP i).1 hi) (hQ j hj)
        rw [hdot] at this
        norm_num at this
      · intro hj
        by_contra hi
        have := dot_eq_zero_of_blocks ((hP j).1 hj) (hQ i hi)
        rw [dotProduct_comm, hdot] at this
        norm_num at this
    have h1 := hstep 0 1 (by decide +kernel)
    have h2 := hstep 1 2 (by decide +kernel)
    have h3 := hstep 2 3 (by decide +kernel)
    have h4 := hstep 3 4 (by decide +kernel)
    have h5 := hstep 4 5 (by decide +kernel)
    have h6 := hstep 5 6 (by decide +kernel)
    have h7 := hstep 6 7 (by decide +kernel)
    have h8 := hstep 7 8 (by decide +kernel)
    have h9 := hstep 8 9 (by decide +kernel)
    have h10 := hstep 9 10 (by decide +kernel)
    have h11 := hstep 10 11 (by decide +kernel)
    have h12 := hstep 11 12 (by decide +kernel)
    have h13 := hstep 12 13 (by decide +kernel)
    have h14 := hstep 13 14 (by decide +kernel)
    have h15 := hstep 13 15 (by decide +kernel)
    have c1 := h1.symm
    have c2 := h2.symm.trans c1
    have c3 := h3.symm.trans c2
    have c4 := h4.symm.trans c3
    have c5 := h5.symm.trans c4
    have c6 := h6.symm.trans c5
    have c7 := h7.symm.trans c6
    have c8 := h8.symm.trans c7
    have c9 := h9.symm.trans c8
    have c10 := h10.symm.trans c9
    have c11 := h11.symm.trans c10
    have c12 := h12.symm.trans c11
    have c13 := h13.symm.trans c12
    have c14 := h14.symm.trans c13
    have c15 := h15.symm.trans c13
    have hall : ∀ i, P i ↔ P 0 := by
      intro i
      fin_cases i
      exacts [Iff.rfl, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
    -- the frame of the images
    have hfr : ∀ k l, (∑ i, (FD k i : ℚ) • β i) ⬝ᵥ (∑ j, (FD l j : ℚ) • β j) = if k = l then 4 else 0 := by
      intro k l
      rw [comb_dot hβg, FD_frame]
      by_cases hkl : k = l
      · subst hkl; simp; norm_num
      · simp [hkl]
    have hfr_orth : ∀ z : V16, (∀ i, z ⬝ᵥ β i = 0) → z = 0 := by
      intro z hz
      refine eq_zero_of_frame_orth hfr fun k => ?_
      rw [dotProduct_sum]
      simp only [dotProduct_smul, hz, smul_zero, Finset.sum_const_zero]
    by_cases h0 : P 0
    · have := hfr_orth (twoE16 8) fun i => by
        rw [twoE16, single_dotProduct, (hP i).1 ((hall i).2 h0) 8 (by decide)]
        ring
      have h' := congrFun this 8
      simp [twoE16] at h'
    · have := hfr_orth (twoE16 0) fun i => by
        rw [twoE16, single_dotProduct, hQ i (fun hi => h0 ((hall i).1 hi)) 0 (by decide)]
        ring
      have h' := congrFun this 0
      simp [twoE16] at h'
  · exact hD

/-- **The root side's identifications, from frames**, a second proof beside `RH.WittRoots.identify_e8e8`,
`identify_d16` (`WittRoots/Identify.lean`). -/
theorem identify_frames : IdentifyE8E8 ∧ IdentifyD16 := ⟨identifyE8E8_frames, identifyD16_frames⟩

end RH.D16Rung

#print axioms RH.D16Rung.comb_dot
#print axioms RH.D16Rung.comb_mem
#print axioms RH.D16Rung.rootFrame_of_gram
#print axioms RH.D16Rung.frame_expand
#print axioms RH.D16Rung.eq_zero_of_frame_orth
#print axioms RH.D16Rung.FE_frame
#print axioms RH.D16Rung.cartanE_inv
#print axioms RH.D16Rung.cartanE_symm
#print axioms RH.D16Rung.cartanE_diag
#print axioms RH.D16Rung.le_closure_of_e8e8
#print axioms RH.D16Rung.identifyE8E8_frames
#print axioms RH.D16Rung.FD_frame
#print axioms RH.D16Rung.H2_split
#print axioms RH.D16Rung.evenPart_mem
#print axioms RH.D16Rung.root_block
#print axioms RH.D16Rung.dot_eq_zero_of_blocks
#print axioms RH.D16Rung.identifyD16_frames
#print axioms RH.D16Rung.identify_frames
