import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Theta24
import Vendor.Whole.Dec14.PrimeLadder.PrimeLadder
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.AuxLemmas

/-!
# An even unimodular lattice between `2ℤ²⁴` and `ℤ²⁴` with 48 roots is `N(A₁²⁴)`

Tom, 2026-12-25 (the Niemeier job, the Leech row). Let `A ⊂ ℚ²⁴` (form `½ x · y`) be even unimodular (`GoodLatN`) and contain
the frame `2eᵢ` (`FrameLat`). Then `A ⊂ ℤ²⁴` (`FrameLat.int`), and `A` is Construction A of its code
`codeA A = {y mod 2 : y ∈ A}` (`mem_iff_codeA`). The code is self-dual (`codeA_selfDual`), so of dimension 12 and size
`2¹²`; doubly even (`codeA_doublyEven`). With a basis of the code as generator matrix (`genA`, `latA_genA`), the counts
`RH.PlaneJoins.rA_one`, `rA_two` and the theta identity `r(2) + 24 r(1) = 196560` (`rL_shell_two24`) give, when `A` has 48
roots, no word of weight 4 and 759 of weight 8 (`wcount_four`, `wcount_eight`): the code is an extended binary Golay code
in the sense of the Sphere-Packing corpus (**`codeA_isGolay`**). By the corpus's uniqueness of the Golay code
(`Shell4IsometryAux.exists_perm24_equiv_concrete_of_isExtendedBinaryGolayCode`, used by name) the codes of two such lattices
differ by a permutation of coordinates, which carries one lattice onto the other: **`frameLat_isIsom_golay`**, `A` is
isometric to `latA golayLeech`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.PlaneJoins
open RH.D16Rung (toQ toQ_apply toQ_dot latA mem_latA IsIsom)
open RH.LeechLattice (golayLeech)
open SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
  (Code IsExtendedBinaryGolayCode IsLinearCode permuteCode permuteWord minDist weight)
open SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory renaming hammingDist → hdist

theorem z2cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- `2eᵢ` in `ℚ²⁴`. -/
def twoE (i : Fin 24) : Fin 24 → ℚ := Pi.single i 2

theorem toQ_single_two (i : Fin 24) : toQ 24 (Pi.single i 2) = twoE i := by
  funext j
  by_cases h : j = i
  · subst h; simp [twoE, toQ_apply]
  · simp [twoE, toQ_apply, Pi.single_apply, h]

/-- An even unimodular lattice of `ℚ²⁴` containing the frame `2eᵢ`. -/
structure FrameLat (A : AddSubgroup (Fin 24 → ℚ)) : Prop where
  good : GoodLatN A
  two : ∀ i, twoE i ∈ A

variable {A : AddSubgroup (Fin 24 → ℚ)}

theorem dot_twoE (x : Fin 24 → ℚ) (i : Fin 24) : x ⬝ᵥ twoE i = 2 * x i := by
  rw [twoE, dotProduct_single]; ring

/-- **A frame lattice is integral in coordinates.** -/
theorem FrameLat.int (hA : FrameLat A) {x : Fin 24 → ℚ} (hx : x ∈ A) : ∃ y : Fin 24 → ℤ, toQ 24 y = x := by
  have h : ∀ i, ∃ t : ℤ, x i = t := fun i => by
    obtain ⟨t, ht⟩ := hA.good.integral x hx _ (hA.two i)
    rw [dot_twoE] at ht
    exact ⟨t, by linarith⟩
  choose y hy using h
  exact ⟨y, funext fun i => by rw [toQ_apply, hy i]⟩

/-- `2z ∈ A` for every integer `z`. -/
theorem FrameLat.two_mul_mem (hA : FrameLat A) (z : Fin 24 → ℤ) : toQ 24 ((2 : ℤ) • z) ∈ A := by
  have he : toQ 24 ((2 : ℤ) • z) = ∑ i, z i • twoE i := by
    funext j
    simp only [toQ_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, twoE, Pi.single_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
    ring
  rw [he]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hA.two i) _

/-- The code of a frame lattice: the reductions mod 2 of its integer vectors. -/
def codeA (hA : FrameLat A) : Submodule (ZMod 2) (Fin 24 → ZMod 2) where
  carrier := {w | ∃ y : Fin 24 → ℤ, toQ 24 y ∈ A ∧ redN 24 y = w}
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    exact ⟨y + y', by rw [map_add]; exact A.add_mem hy hy', by rw [map_add]⟩
  zero_mem' := ⟨0, by rw [map_zero]; exact A.zero_mem, by rw [map_zero]⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, rfl⟩
    rcases z2cases c with rfl | rfl
    · exact ⟨0, by rw [map_zero]; exact A.zero_mem, by rw [map_zero, zero_smul]⟩
    · exact ⟨y, hy, by rw [one_smul]⟩

theorem mem_iff_codeA (hA : FrameLat A) (y : Fin 24 → ℤ) : toQ 24 y ∈ A ↔ redN 24 y ∈ codeA hA := by
  constructor
  · intro h; exact ⟨y, h, rfl⟩
  · rintro ⟨y', hy', he⟩
    have hz : ∀ i, ∃ z : ℤ, y i - y' i = 2 * z := fun i => by
      have h1 := congrFun he i
      simp only [redN_apply] at h1
      have : ((y i - y' i : ℤ) : ZMod 2) = 0 := by push_cast; rw [h1, sub_self]
      obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
      exact ⟨z, hz⟩
    choose z hz using hz
    have : y = y' + (2 : ℤ) • z := funext fun i => by simp [hz i] ; linarith [hz i]
    rw [this, map_add]
    exact A.add_mem hy' (hA.two_mul_mem z)

theorem lift_mem_of_codeA (hA : FrameLat A) {w : Fin 24 → ZMod 2} (hw : w ∈ codeA hA) : toQ 24 (lift w) ∈ A :=
  (mem_iff_codeA hA _).2 (by rw [redN_lift]; exact hw)

theorem redN_dot (y y' : Fin 24 → ℤ) : ((y ⬝ᵥ y' : ℤ) : ZMod 2) = redN 24 y ⬝ᵥ redN 24 y' := by
  simp [dotProduct, redN]

/-- **The code is doubly even.** -/
theorem codeA_doublyEven (hA : FrameLat A) {w : Fin 24 → ZMod 2} (hw : w ∈ codeA hA) : 4 ∣ wt w := by
  obtain ⟨t, ht⟩ := hA.good.even _ (lift_mem_of_codeA hA hw)
  rw [toQ_dot] at ht
  have ht' : (lift w ⬝ᵥ lift w : ℤ) = 4 * t := by exact_mod_cast ht
  have h := dot_self_sub_wt (lift w)
  rw [redN_lift, ht'] at h
  have : (4 : ℤ) ∣ (wt w : ℤ) := by
    have := dvd_sub (dvd_mul_right 4 t) h
    simpa using this
  exact_mod_cast this

/-- **The code is self-orthogonal.** -/
theorem codeA_orth (hA : FrameLat A) {w w' : Fin 24 → ZMod 2} (hw : w ∈ codeA hA) (hw' : w' ∈ codeA hA) :
    w ⬝ᵥ w' = 0 := by
  obtain ⟨t, ht⟩ := hA.good.integral _ (lift_mem_of_codeA hA hw) _ (lift_mem_of_codeA hA hw')
  rw [toQ_dot] at ht
  have ht' : (lift w ⬝ᵥ lift w' : ℤ) = 2 * t := by exact_mod_cast ht
  have h := redN_dot (lift w) (lift w')
  rw [redN_lift, redN_lift, ht'] at h
  rw [← h]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- **The code contains its dual.** -/
theorem codeA_dual (hA : FrameLat A) {w : Fin 24 → ZMod 2} (hw : ∀ c ∈ codeA hA, w ⬝ᵥ c = 0) : w ∈ codeA hA := by
  have hmem : toQ 24 (lift w) ∈ A := hA.good.dual _ fun x hx => by
    obtain ⟨y, rfl⟩ := hA.int hx
    have h0 := hw _ ((mem_iff_codeA hA y).1 hx)
    have h := redN_dot (lift w) y
    rw [redN_lift, h0] at h
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  have := (mem_iff_codeA hA _).1 hmem
  rwa [redN_lift] at this

/-! ## A generator matrix -/

/-- The dimension of the code. -/
noncomputable abbrev kA (hA : FrameLat A) : ℕ := Module.finrank (ZMod 2) (codeA hA)

/-- The rows of a basis of the code. -/
noncomputable def genA (hA : FrameLat A) : Matrix (Fin (kA hA)) (Fin 24) (ZMod 2) :=
  fun i => ((Module.finBasis (ZMod 2) (codeA hA) i : codeA hA) : Fin 24 → ZMod 2)

theorem genA_mem (hA : FrameLat A) (i : Fin (kA hA)) : genA hA i ∈ codeA hA :=
  (Module.finBasis (ZMod 2) (codeA hA) i).2

theorem rowCode_genA (hA : FrameLat A) : rowCode (genA hA) = codeA hA := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    show v ᵥ* genA hA ∈ codeA hA
    rw [vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (genA_mem hA i)
  · intro hw
    let b := Module.finBasis (ZMod 2) (codeA hA)
    refine ⟨b.repr ⟨w, hw⟩, ?_⟩
    show b.repr ⟨w, hw⟩ ᵥ* genA hA = w
    rw [vecMul_eq_sum]
    have h := b.sum_repr ⟨w, hw⟩
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h'
    simpa [genA, b] using h'

theorem genA_inj (hA : FrameLat A) : Function.Injective fun v => v ᵥ* genA hA := by
  intro v v' h
  let b := Module.finBasis (ZMod 2) (codeA hA)
  have hli := b.linearIndependent
  have h0 : ∑ i, (v - v') i • b i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have : (v - v') ᵥ* genA hA = 0 := by rw [sub_vecMul]; exact sub_eq_zero.2 h
    rw [vecMul_eq_sum] at this
    simpa [genA, b] using this
  have := Fintype.linearIndependent_iff.1 hli _ h0
  funext i
  exact sub_eq_zero.1 (this i)

theorem constrA_genA (hA : FrameLat A) (y : Fin 24 → ℤ) : y ∈ constrA (genA hA) ↔ toQ 24 y ∈ A := by
  rw [mem_iff_codeA hA]
  show redN 24 y ∈ rowCode (genA hA) ↔ _
  rw [rowCode_genA]

/-- **The lattice is Construction A of its code.** -/
theorem latA_genA (hA : FrameLat A) : latA (genA hA) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (constrA_genA hA y).1 hy
  · intro hx
    obtain ⟨y, rfl⟩ := hA.int hx
    exact ⟨y, (constrA_genA hA y).2 hx, rfl⟩

theorem genA_doublyEven (hA : FrameLat A) : ∀ w ∈ rowCode (genA hA), 4 ∣ wt w := fun w hw =>
  codeA_doublyEven hA (by rwa [rowCode_genA] at hw)

/-- **Dimension 12.** -/
theorem kA_eq (hA : FrameLat A) : kA hA = 12 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (genA hA)) = codeA hA := by
    apply le_antisymm
    · intro w hw
      refine codeA_dual hA fun c hc => ?_
      rw [← rowCode_genA] at hc
      obtain ⟨v, rfl⟩ := hc
      have h0 : genA hA *ᵥ w = 0 := hw
      show w ⬝ᵥ (v ᵥ* genA hA) = 0
      rw [dotProduct_comm, ← dotProduct_mulVec, h0, dotProduct_zero]
    · intro w hw
      show genA hA *ᵥ w = 0
      funext i
      show genA hA i ⬝ᵥ w = 0
      exact codeA_orth hA (genA_mem hA i) hw
  have h := RH.PrimeLadder.finrank_ker_eq (genA hA)
  rw [hker, rowCode_genA] at h
  have h2 : kA hA ≤ 24 := by
    have := Submodule.finrank_le (codeA hA)
    rwa [Module.finrank_fin_fun] at this
  unfold kA at h2 ⊢
  omega

/-! ## The weights and the Golay code -/

/-- `r(2) + 24 r(1) = 196560` for every even unimodular lattice of `ℚ²⁴`. -/
theorem rL_shell_two24 (hB : GoodLatN A) : rL A 2 + 24 * rL A 1 = 196560 := by
  haveI := discreteTopology_latR hB
  have h := lattice_shell_two (evenNormSq_latR hB) (unimodular_latR hB)
  rwa [rR_latR, rR_latR] at h

theorem wcount_four (hA : FrameLat A) (h48 : rL A 1 = 48) : wcount (genA hA) 4 = 0 := by
  have h := rA_one (genA_inj hA) (genA_doublyEven hA)
  rw [rA, latA_genA, h48] at h
  omega

theorem wcount_eight (hA : FrameLat A) (h48 : rL A 1 = 48) : wcount (genA hA) 8 = 759 := by
  have h := rA_two (genA_inj hA) (genA_doublyEven hA)
  rw [rA, latA_genA, wcount_four hA h48] at h
  have h2 := rL_shell_two24 hA.good
  rw [h48] at h2
  omega

theorem weight_eq_wt (w : Fin 24 → ZMod 2) : weight w = wt w := by
  unfold weight wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases z2cases (w i) with h | h <;> rw [h] <;> decide

theorem wt_ge_eight (hA : FrameLat A) (h48 : rL A 1 = 48) {w : Fin 24 → ZMod 2} (hw : w ∈ codeA hA)
    (hne : w ≠ 0) : 8 ≤ wt w := by
  have h4 := codeA_doublyEven hA hw
  have h0 : wt w ≠ 0 := fun h => hne (eq_zero_of_wt w h)
  have hne4 : wt w ≠ 4 := by
    intro hw4
    rw [← rowCode_genA] at hw
    obtain ⟨v, rfl⟩ := hw
    have := wcount_four hA h48
    rw [wcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ v) hw4
  obtain ⟨m, hm⟩ := h4
  omega

/-- **The code of a frame lattice with 48 roots is an extended binary Golay code.** -/
theorem codeA_isGolay (hA : FrameLat A) (h48 : rL A 1 = 48) :
    IsExtendedBinaryGolayCode ((codeA hA : Set (Fin 24 → ZMod 2)) : Code 24) := by
  classical
  refine ⟨⟨(codeA hA).zero_mem, fun x y hx hy => (codeA hA).add_mem hx hy⟩, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
      ZMod.card]
    have := kA_eq hA
    unfold kA at this
    rw [this]
  · -- a word of weight 8
    have h8 := wcount_eight hA h48
    obtain ⟨v, hv⟩ : ∃ v, v ∈ Finset.univ.filter fun v : Fin (kA hA) → ZMod 2 => wt (v ᵥ* genA hA) = 8 :=
      Finset.card_pos.1 (by rw [← wcount, h8]; norm_num)
    rw [Finset.mem_filter] at hv
    have hvmem : v ᵥ* genA hA ∈ codeA hA := by rw [← rowCode_genA]; exact ⟨v, rfl⟩
    apply le_antisymm
    · refine Nat.sInf_le ⟨v ᵥ* genA hA, 0, hvmem, (codeA hA).zero_mem, fun h => ?_, ?_⟩
      · rw [h] at hv
        have : wt (0 : Fin 24 → ZMod 2) = 0 := by simp [wt]
        omega
      · rw [hdist]
        simp only [Pi.zero_apply, add_zero]
        rw [show (fun i => (v ᵥ* genA hA) i) = v ᵥ* genA hA from rfl, weight_eq_wt, hv.2]
    · refine le_csInf ⟨_, v ᵥ* genA hA, 0, hvmem, (codeA hA).zero_mem, fun h => ?_, rfl⟩ ?_
      · rw [h] at hv
        have : wt (0 : Fin 24 → ZMod 2) = 0 := by simp [wt]
        omega
      · rintro d ⟨x, y, hx, hy, hxy, rfl⟩
        rw [hdist, weight_eq_wt]
        refine wt_ge_eight hA h48 ((codeA hA).add_mem hx hy) fun h => hxy ?_
        funext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        have h2 : x i = -y i := eq_neg_of_add_eq_zero_left this
        rw [h2, ZMod.neg_eq_self_mod_two]

/-! ## Two frame lattices with 48 roots are isometric -/

/-- The permutation of coordinates `x ↦ x ∘ ρ`. -/
def permQ (ρ : Equiv.Perm (Fin 24)) : (Fin 24 → ℚ) →ₗ[ℚ] (Fin 24 → ℚ) := LinearMap.funLeft ℚ ℚ ρ

theorem permQ_dot (ρ : Equiv.Perm (Fin 24)) (x y : Fin 24 → ℚ) : permQ ρ x ⬝ᵥ permQ ρ y = x ⬝ᵥ y := by
  simp only [permQ, LinearMap.funLeft_apply, dotProduct]
  exact Equiv.sum_comp ρ (fun i => x i * y i)

theorem isIsom_of_code_perm {B : AddSubgroup (Fin 24 → ℚ)} (hA : FrameLat A) (hB : FrameLat B) (ρ : Equiv.Perm (Fin 24))
    (hρ : permuteWord ρ '' (codeA hA : Set (Fin 24 → ZMod 2)) = (codeA hB : Set (Fin 24 → ZMod 2))) :
    IsIsom A B := by
  refine ⟨permQ ρ, permQ_dot ρ, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hA.int hx
    have hc : permuteWord ρ (redN 24 y) ∈ (codeA hB : Set (Fin 24 → ZMod 2)) :=
      hρ ▸ ⟨redN 24 y, (mem_iff_codeA hA y).1 hx, rfl⟩
    have e : (permQ ρ).toAddMonoidHom (toQ 24 y) = toQ 24 (y ∘ ρ) := rfl
    rw [e, mem_iff_codeA hB]
    exact hc
  · intro hz
    obtain ⟨y', rfl⟩ := hB.int hz
    have hc : redN 24 y' ∈ (codeA hB : Set (Fin 24 → ZMod 2)) := (mem_iff_codeA hB y').1 hz
    rw [← hρ] at hc
    obtain ⟨w, hw, hwe⟩ := hc
    refine ⟨toQ 24 (y' ∘ ρ.symm), (mem_iff_codeA hA _).2 ?_, ?_⟩
    · have : redN 24 (y' ∘ ρ.symm) = w := by
        funext i
        have := congrFun hwe (ρ.symm i)
        simp only [permuteWord, Equiv.apply_symm_apply, redN_apply] at this
        simp only [redN_apply, Function.comp_apply]
        exact this.symm
      rw [this]
      exact hw
    · funext i
      simp [permQ, LinearMap.funLeft_apply, toQ_apply]

/-- **Two frame lattices with 48 roots are isometric** (uniqueness of the Golay code). -/
theorem frameLat_isIsom {B : AddSubgroup (Fin 24 → ℚ)} (hA : FrameLat A) (hB : FrameLat B) (hA48 : rL A 1 = 48)
    (hB48 : rL B 1 = 48) : IsIsom A B := by
  obtain ⟨σA, hσA⟩ :=
    SPPort.SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps.Shell4IsometryAux.exists_perm24_equiv_concrete_of_isExtendedBinaryGolayCode
      _ (codeA_isGolay hA hA48)
  obtain ⟨σB, hσB⟩ :=
    SPPort.SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps.Shell4IsometryAux.exists_perm24_equiv_concrete_of_isExtendedBinaryGolayCode
      _ (codeA_isGolay hB hB48)
  refine isIsom_of_code_perm hA hB (σB.symm.trans σA) ?_
  have hinv : ∀ w : Fin 24 → ZMod 2, permuteWord σB.symm (permuteWord σB w) = w := fun w => by
    funext i; simp [permuteWord]
  have e1 : permuteWord (σB.symm.trans σA) = permuteWord σB.symm ∘ permuteWord σA := by
    funext w i; rfl
  rw [e1, Set.image_comp]
  unfold permuteCode at hσA hσB
  rw [hσA, ← hσB, ← Set.image_comp]
  simp only [Function.comp_def, hinv, Set.image_id']

/-- `latA golayLeech` is a frame lattice with 48 roots. -/
theorem frameLat_golay : FrameLat (latA golayLeech) :=
  ⟨goodLatN_latA typeII_golay, fun i => by rw [← toQ_single_two]; exact mem_latA.2 ⟨_, two_single_mem _ i, rfl⟩⟩

/-- **Every even unimodular lattice of `ℚ²⁴` containing the frame `2eᵢ` and with 48 roots is `N(A₁²⁴)`.** -/
theorem frameLat_isIsom_golay (hA : FrameLat A) (h48 : rL A 1 = 48) : IsIsom A (latA golayLeech) :=
  frameLat_isIsom hA frameLat_golay h48 roots_twentyfour.1

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.FrameLat.int
#print axioms RH.NiemeierClasses.mem_iff_codeA
#print axioms RH.NiemeierClasses.codeA_doublyEven
#print axioms RH.NiemeierClasses.codeA_orth
#print axioms RH.NiemeierClasses.codeA_dual
#print axioms RH.NiemeierClasses.rowCode_genA
#print axioms RH.NiemeierClasses.genA_inj
#print axioms RH.NiemeierClasses.latA_genA
#print axioms RH.NiemeierClasses.kA_eq
#print axioms RH.NiemeierClasses.rL_shell_two24
#print axioms RH.NiemeierClasses.wcount_four
#print axioms RH.NiemeierClasses.wcount_eight
#print axioms RH.NiemeierClasses.codeA_isGolay
#print axioms RH.NiemeierClasses.isIsom_of_code_perm
#print axioms RH.NiemeierClasses.frameLat_isIsom
#print axioms RH.NiemeierClasses.frameLat_isIsom_golay
