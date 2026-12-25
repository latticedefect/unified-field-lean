import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.GolayCode
import Vendor.Whole.Dec24.PlaneJoins.LeechClasses
import Vendor.Whole.Dec24.WittEight.Neighbour

/-!
# The Leech row: every 2-neighbour of `Λ` along a norm-8 class is `N(A₁²⁴)`

Tom, 2026-12-25 (the Niemeier job, the Leech row finished). `RH.PlaneJoins.leech_row_count` counts the 2-neighbours of
`Λ = leechQ`: `98280` isometric to `Λ` and `8292375` along the norm-8 classes, each with exactly 48 roots, the halves of
the 48 vectors of the frame of the class (`nu_roots`, `nu_rL_one`). Here those are identified with `latA golayLeech`:

* `frame_iso` (any rank-24 lattice): 24 pairwise orthogonal roots `rᵢ` of an even unimodular `A` give the isometry
  `x ↦ ½ (rᵢ · x)ᵢ`, carrying `A` onto a lattice that contains the frame `2eᵢ` (`FrameLat`).
* `half_frame`: the frame of a norm-8 class has 24 pairwise orthogonal vectors, one of each pair `± e` (chosen by the
  lexicographic order), whose halves are roots of `nu c`.
* **`nu_isIsom_golay`**: `nu c ≅ latA golayLeech` for every norm-8 class `c`, by `frameLat_isIsom_golay` (`GolayCode.lean`,
  the Sphere-Packing corpus's uniqueness of the Golay code).
* **`leech_row_golay`**: the `8292375 = nbr24Two 23 22` neighbours of `Λ` along the norm-8 classes are all isometric to
  `N(A₁²⁴)`; with `leech_row_count`, the whole Leech row of the table is counted from the lattices.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

-- an imported port makes the classical instances global; the filters of `RH.PlaneJoins.two_classes` use the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

open Matrix RH.AbsoluteShtuka RH.PlaneJoins
open RH.D16Rung (toQ IsIsom latA)
open RH.LeechLattice (golayLeech)

theorem goodLatN_of {L : AddSubgroup (Fin 24 → ℚ)} (hint : IsIntegral (halfDot 24) L) (hev : IsEven (halfDot 24) L)
    (hd : ∀ x, (∀ y ∈ L, ∃ z : ℤ, halfDot 24 x y = z) → x ∈ L) : GoodLatN L := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_, fun x hx => hd x fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ := hint x hx y hy
    exact ⟨z, by rw [halfDot_apply] at hz; linarith⟩
  · obtain ⟨z, hz⟩ := hev x hx
    exact ⟨z, by rw [halfDot_apply] at hz; linarith⟩
  · obtain ⟨t, ht⟩ := hx y hy
    exact ⟨t, by rw [halfDot_apply, ht]; ring⟩

/-! ## 1. 24 orthogonal roots give frame coordinates -/

section Frame

variable {A : AddSubgroup (Fin 24 → ℚ)} (r : Fin 24 → Fin 24 → ℚ)

/-- `x ↦ ½ (rᵢ · x)ᵢ`. -/
noncomputable def frameMap : (Fin 24 → ℚ) →ₗ[ℚ] (Fin 24 → ℚ) :=
  (2 : ℚ)⁻¹ • Matrix.mulVecLin (Matrix.of r)

theorem frameMap_apply (x : Fin 24 → ℚ) : frameMap r x = (2 : ℚ)⁻¹ • (Matrix.of r *ᵥ x) := rfl

variable {r} (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 4 else 0)
include hr

theorem frame_RRt : Matrix.of r * (Matrix.of r)ᵀ = (4 : ℚ) • 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have := hr i j
  simp only [dotProduct, Matrix.of_apply] at this
  simp only [Matrix.transpose_apply, Matrix.of_apply, this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem frame_RtR : (Matrix.of r)ᵀ * Matrix.of r = (4 : ℚ) • 1 := by
  have h1 : Matrix.of r * ((4 : ℚ)⁻¹ • (Matrix.of r)ᵀ) = 1 := by
    rw [Matrix.mul_smul, frame_RRt hr, smul_smul]
    norm_num
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.smul_mul] at h2
  have : (Matrix.of r)ᵀ * Matrix.of r = (4 : ℚ) • ((4 : ℚ)⁻¹ • ((Matrix.of r)ᵀ * Matrix.of r)) := by
    rw [smul_smul]; norm_num
  rw [this, h2]

theorem frameMap_dot (x y : Fin 24 → ℚ) : frameMap r x ⬝ᵥ frameMap r y = x ⬝ᵥ y := by
  have key : (Matrix.of r *ᵥ x) ⬝ᵥ (Matrix.of r *ᵥ y) = 4 * (x ⬝ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, frame_RtR hr]
    rw [show x ᵥ* ((4 : ℚ) • (1 : Matrix (Fin 24) (Fin 24) ℚ)) = (4 : ℚ) • x by
      funext i; simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_comm]]
    rw [smul_dotProduct, smul_eq_mul]
  rw [frameMap_apply, frameMap_apply, smul_dotProduct, dotProduct_smul, key, smul_eq_mul, smul_eq_mul]
  ring

theorem frameMap_surj (x : Fin 24 → ℚ) : frameMap r ((2 : ℚ)⁻¹ • ((Matrix.of r)ᵀ *ᵥ x)) = x := by
  rw [frameMap_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, frame_RRt hr, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [smul_smul]
  norm_num

theorem frameMap_r (j : Fin 24) : frameMap r (r j) = twoE j := by
  funext i
  rw [frameMap_apply]
  simp only [Pi.smul_apply, Matrix.mulVec, Matrix.of_apply, twoE, Pi.single_apply, smul_eq_mul]
  rw [show (fun k => r i k) ⬝ᵥ r j = r i ⬝ᵥ r j from rfl, hr i j]
  by_cases h : i = j
  · subst h; simp; norm_num
  · simp [h]

/-- **Frame coordinates.** If `A` is even unimodular and contains 24 pairwise orthogonal roots, its image under
`frameMap` is a frame lattice, isometric to `A`. -/
theorem frame_iso (hA : GoodLatN A) (hrA : ∀ i, r i ∈ A) :
    FrameLat (A.map (frameMap r).toAddMonoidHom) ∧ IsIsom A (A.map (frameMap r).toAddMonoidHom) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun j => ⟨r j, hrA j, frameMap_r hr j⟩⟩, ⟨frameMap r, frameMap_dot hr, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show ∃ t : ℤ, frameMap r x ⬝ᵥ frameMap r y = 2 * t
    rw [frameMap_dot hr]
    exact hA.integral x hx y hy
  · rintro _ ⟨x, hx, rfl⟩
    show ∃ t : ℤ, frameMap r x ⬝ᵥ frameMap r x = 4 * t
    rw [frameMap_dot hr]
    exact hA.even x hx
  · intro x hx
    set x' := (2 : ℚ)⁻¹ • ((Matrix.of r)ᵀ *ᵥ x)
    have hx' : frameMap r x' = x := frameMap_surj hr x
    refine ⟨x', hA.dual x' fun y hy => ?_, hx'⟩
    have := hx _ ⟨y, hy, rfl⟩
    rwa [show (frameMap r).toAddMonoidHom y = frameMap r y from rfl, ← hx', frameMap_dot hr] at this

/-- **An even unimodular lattice of `ℚ²⁴` with 48 roots, 24 of them pairwise orthogonal, is `N(A₁²⁴)`.** -/
theorem isIsom_golay_of_frame (hA : GoodLatN A) (hrA : ∀ i, r i ∈ A) (h48 : rL A 1 = 48) :
    IsIsom A (latA golayLeech) := by
  obtain ⟨hF, hI⟩ := frame_iso hr hA hrA
  exact hI.trans (frameLat_isIsom_golay hF (by rw [← rL_eq_of_isIsom hI]; exact h48))

end Frame

/-! ## 2. The neighbours of `Λ` along the norm-8 classes -/

/-- `e` is lexicographically larger than `−e`. -/
def PosLex (e : Fin 24 → ℤ) : Prop := toLex (-e) < toLex e

noncomputable instance : DecidablePred PosLex := fun _ => Classical.dec _

/-- One vector of each pair `± e` of the frame of the class of `c`: the lexicographically larger. -/
noncomputable def halfF (c : Fin 24 → ℤ) : Finset (Fin 24 → ℤ) :=
  (F4.filter fun x => pi2 x = pi2 c).filter PosLex

theorem mem_halfF {c e : Fin 24 → ℤ} : e ∈ halfF c ↔ e ∈ F4.filter (fun x => pi2 x = pi2 c) ∧ PosLex e :=
  Finset.mem_filter

theorem ne_zero_of_Q {e : Fin 24 → ℤ} (h : Q e = 8) : e ≠ 0 := by
  rintro rfl; rw [Q_zero] at h; norm_num at h

theorem neg_lt_or {e : Fin 24 → ℤ} (h : e ≠ 0) : PosLex e ∨ PosLex (-e) := by
  unfold PosLex
  rw [neg_neg]
  rcases lt_trichotomy (toLex (-e)) (toLex e) with h1 | h1 | h1
  · exact Or.inl h1
  · exfalso
    have : -e = e := toLex.injective h1
    apply h
    funext i
    have := congrFun this i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    omega
  · exact Or.inr h1

theorem not_posLex_both {e : Fin 24 → ℤ} (h1 : PosLex e) (h2 : PosLex (-e)) : False := by
  unfold PosLex at h1 h2
  rw [neg_neg] at h2
  exact lt_asymm h1 h2

theorem card_halfF {c : Fin 24 → ℤ} (hc : Q c = 8) : (halfF c).card = 24 := by
  set F := F4.filter fun x => pi2 x = pi2 c with hF
  have hF48 : F.card = 48 := two_classes.2.2.2.2 _ (Finset.mem_image_of_mem _ (mem_F4.2 hc))
  have hnegF : ∀ e ∈ F, -e ∈ F := by
    intro e he
    rw [hF, Finset.mem_filter, mem_F4] at he ⊢
    exact ⟨by rw [Q_neg]; exact he.1, by rw [pi2_neg]; exact he.2⟩
  have hsplit : F = halfF c ∪ (halfF c).image Neg.neg := by
    ext e
    rw [Finset.mem_union, Finset.mem_image, mem_halfF, ← hF]
    constructor
    · intro he
      have hne : e ≠ 0 := ne_zero_of_Q (mem_F4.1 (Finset.mem_filter.1 he).1)
      rcases neg_lt_or hne with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨-e, mem_halfF.2 ⟨hnegF e he, h⟩, neg_neg e⟩
    · rintro (⟨he, -⟩ | ⟨x, hx, rfl⟩)
      · exact he
      · exact hnegF x (mem_halfF.1 hx).1
  have hdisj : Disjoint (halfF c) ((halfF c).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he'
    exact not_posLex_both (mem_halfF.1 hx).2 (mem_halfF.1 he).2
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective, hF48] at hcard
  omega

/-- The 24 chosen frame vectors, indexed. -/
noncomputable def halfE {c : Fin 24 → ℤ} (hc : Q c = 8) (i : Fin 24) : Fin 24 → ℤ :=
  ((halfF c).equivFinOfCardEq (card_halfF hc)).symm i

theorem halfE_mem {c : Fin 24 → ℤ} (hc : Q c = 8) (i : Fin 24) : halfE hc i ∈ halfF c :=
  (((halfF c).equivFinOfCardEq (card_halfF hc)).symm i).2

theorem halfE_inj {c : Fin 24 → ℤ} (hc : Q c = 8) : Function.Injective (halfE hc) := fun i j h =>
  ((halfF c).equivFinOfCardEq (card_halfF hc)).symm.injective (Subtype.ext h)

theorem halfE_spec {c : Fin 24 → ℤ} (hc : Q c = 8) (i : Fin 24) :
    Q (halfE hc i) = 8 ∧ pi2 (halfE hc i) = pi2 c ∧ PosLex (halfE hc i) := by
  have h := mem_halfF.1 (halfE_mem hc i)
  rw [Finset.mem_filter, mem_F4] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem halfE_bG {c : Fin 24 → ℤ} (hc : Q c = 8) (i j : Fin 24) :
    bG (halfE hc i) (halfE hc j) = if i = j then 8 else 0 := by
  split_ifs with h
  · subst h; exact (halfE_spec hc i).1
  · obtain ⟨hi, pi, li⟩ := halfE_spec hc i
    obtain ⟨hj, pj, lj⟩ := halfE_spec hc j
    obtain ⟨f, hf⟩ := pi2_eq_iff.1 (pi.trans pj.symm)
    rcases class_le_eight hf (le_of_eq hi) (le_of_eq hj) with h1 | h1 | h1
    · exact absurd (halfE_inj hc h1) h
    · exfalso
      rw [h1] at li
      exact not_posLex_both lj li
    · exact h1.2.2

/-- The 24 orthogonal roots of `nu c`. -/
noncomputable def nuRoot {c : Fin 24 → ℤ} (hc : Q c = 8) (i : Fin 24) : Fin 24 → ℚ := (2 : ℚ)⁻¹ • lv (halfE hc i)

theorem nuRoot_mem {c : Fin 24 → ℤ} (hc : Q c = 8) (i : Fin 24) : nuRoot hc i ∈ nu c := by
  have h : nuRoot hc i ∈ shellL (nu c) 1 := by
    rw [nu_roots hc]
    exact ⟨halfE hc i, ⟨(halfE_spec hc i).1, (halfE_spec hc i).2.1⟩, rfl⟩
  exact h.1

theorem nuRoot_dot {c : Fin 24 → ℤ} (hc : Q c = 8) (i j : Fin 24) :
    nuRoot hc i ⬝ᵥ nuRoot hc j = if i = j then 4 else 0 := by
  have h := halfDot_lv (halfE hc i) (halfE hc j)
  rw [halfDot_apply, halfE_bG] at h
  rw [nuRoot, nuRoot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  split_ifs at h ⊢ <;> push_cast at h <;> linarith

theorem nu_goodLat {c : Fin 24 → ℤ} (hc : Q c = 8) : GoodLatN (nu c) := by
  obtain ⟨K, hL, hp, -, hK⟩ := nu_spec c (Or.inr hc)
  rw [← hK]
  refine goodLatN_of K.integral_L' K.even_L' (RH.WittEight.kneser_dual K ?_)
  rw [hL]
  exact fun x hx => leechQ_dual' x fun y hy => by
    obtain ⟨z, hz⟩ := hx y hy
    exact ⟨z, (halfDot_symm 24 y x).trans hz⟩

/-- **Every 2-neighbour of `Λ` along a norm-8 class is `N(A₁²⁴)`.** -/
theorem nu_isIsom_golay {c : Fin 24 → ℤ} (hc : Q c = 8) : IsIsom (nu c) (latA golayLeech) :=
  isIsom_golay_of_frame (nuRoot_dot hc) (nu_goodLat hc) (nuRoot_mem hc) (nu_rL_one hc)

/-- **The Leech row of the table, from the lattices.** The `98280 = nbr24Two 23 23` neighbours along the norm-4 classes are
isometric to `Λ`, the `8292375 = nbr24Two 23 22` along the norm-8 classes to `N(A₁²⁴) = latA golayLeech`, and these are all
the 2-neighbours of `Λ`. -/
theorem leech_row_golay :
    leechNbrs = nu '' ↑F2 ∪ nu '' ↑F4 ∧ (nu '' ↑F2).ncard = RH.ShtukaThree.nbr24Two 23 23 ∧
      (nu '' ↑F4).ncard = RH.ShtukaThree.nbr24Two 23 22 ∧ (∀ A ∈ nu '' ↑F2, IsIsom leechQ A) ∧
      ∀ A ∈ nu '' ↑F4, IsIsom A (latA golayLeech) := by
  obtain ⟨h1, -, h3, h4, h5, -, -⟩ := leech_row_count
  refine ⟨h1, h3, h4, h5, ?_⟩
  rintro A ⟨c, hc, rfl⟩
  exact nu_isIsom_golay (mem_F4.1 hc)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.frameMap_dot
#print axioms RH.NiemeierClasses.frame_iso
#print axioms RH.NiemeierClasses.isIsom_golay_of_frame
#print axioms RH.NiemeierClasses.card_halfF
#print axioms RH.NiemeierClasses.halfE_bG
#print axioms RH.NiemeierClasses.nuRoot_dot
#print axioms RH.NiemeierClasses.nu_goodLat
#print axioms RH.NiemeierClasses.nu_isIsom_golay
#print axioms RH.NiemeierClasses.leech_row_golay
