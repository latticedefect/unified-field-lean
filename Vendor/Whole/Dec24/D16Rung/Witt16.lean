import Mathlib
import Vendor.Whole.Dec24.D16Rung.Reciprocity

/-!
# Witt's classification in rank 16, for lattices with a frame of roots

Tom, 2026-12-24: "prove Witt's classification in rank 16".

Every even unimodular lattice of `ℚ¹⁶` with sixteen mutually orthogonal roots is isometric to `E8 ⊕ E8` or to `D16⁺`,
with no classification of codes or of root systems: the frame makes the lattice Construction A of a doubly-even self-dual
code, any two such lattices are joined by 2-neighbour steps, and the two classes are closed under 2-neighbours.

* **The two classes are closed under 2-neighbours** (`nbr2_E_class`, `nbr2_D_class`, `inG_of_mem_NbV`): every 2-neighbour
  of `E8 ⊕ E8` is `E8 ⊕ E8` (class 0) or `D16⁺` (`RH.D16Rung.classTo_D_of_S8`); every 2-neighbour of `D16⁺` is `E8 ⊕ E8`
  (class 0) or a reflection of `D16⁺` (the 24 types with a vector of half-norm 4, `RH.D16Rung.rep4_ok`, moved to any line
  of the type by `classTo_congr`); by equivariance the same holds for every lattice isometric to either.
* **Frame lattices are joined by 2-neighbour steps** (`FrameLat`, `codeOf`, `FrameLat.step`, `FrameLat.inG_of_inG`): for
  frame lattices `2ℤ¹⁶ ⊆ M, N ⊆ ℤ¹⁶`, a vector `d ∈ N` off `M` gives the 2-neighbour of `M` along `2d`, again a frame
  lattice, whose code misses strictly fewer words of the code of `N`; when nothing is missed the two lattices are equal by
  duality (`eq_of_code_subset`). So **Construction A of every doubly-even self-dual code of length 16 is `E8 ⊕ E8` or
  `D16⁺`** (`FrameLat.inG`), starting from `latA H2`.
* **A frame of roots gives Construction A** (`HasRootFrame`, `frameMap`, `exists_frameLat_of_rootFrame`): with
  orthogonal roots `r₁, …, r₁₆`, `y ↦ ½ Σ yᵢ rᵢ` is an isometry carrying a frame lattice onto the lattice.
* **Witt from frames** (`inG_of_rootFrame`, `wittRank16_of_frames`, `wardBalanced16_of_frames`): `FrameRank16` (every even
  unimodular lattice of `ℚ¹⁶` has a frame of sixteen orthogonal roots) gives `RH.D16Rung.WittRank16`, hence
  `WardBalanced16 genusNbr`. The frame is the root-system input; the theta side (480 roots, the 2-design) is
  `Vendor/Whole/Dec24/WittSixteen/`, the root side `Vendor/Whole/Dec24/WittRoots/`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily

/-! ## 1. The two classes are closed under 2-neighbours -/

/-- `X` is isometric to `E8 ⊕ E8` or to `D16⁺`. -/
def InG (X : AddSubgroup V16) : Prop := IsIsom X (latA H2) ∨ IsIsom X (latA d16Gen)

theorem InG.of_isIsom {X Y : AddSubgroup V16} (h : IsIsom X Y) (hY : InG Y) : InG X :=
  hY.imp (fun h' => h.trans h') (fun h' => h.trans h')

/-- The class towards `X` of a line of `D16⁺/2` depends only on its type. -/
theorem classTo_permC (X : AddSubgroup V16) (σ : Equiv.Perm (Fin 14)) :
    ∀ c, ClassTo certD X (permC σ c) ↔ ClassTo certD X c := by
  refine Equiv.Perm.swap_induction_on σ (fun c => by rw [permC_one]) (fun f x y hxy ih c => ?_)
  rw [permC_mul, ih, ← Tr_swap hxy]
  exact classTo_Tr certD X (rt_norm x y hxy) c

theorem classTo_congr (X : AddSubgroup V16) {c c' : Fin 16 → ZMod 2} (h0 : c 0 = c' 0) (h1 : c 1 = c' 1)
    (hw : wt c = wt c') : ClassTo certD X c ↔ ClassTo certD X c' := by
  obtain ⟨σ, rfl⟩ := exists_permC h0 h1 hw
  exact (classTo_permC X σ c).symm

/-- **Every 2-neighbour of `E8 ⊕ E8` is `E8 ⊕ E8` or `D16⁺`.** -/
theorem nbr2_E_class {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 GH) {v : Fin 16 → ℤ} (hv : IsLift2 certH c v) :
    InG (nbr2 H2 v) := by
  by_cases h : Class2 certH c
  · obtain ⟨v', hv', hE⟩ := h
    left
    rwa [nbr2_eq_of_lift hv hv']
  · right
    rw [class2_certH_iff hc, not_not] at h
    have h' := classTo_D_of_S8 h.1 h.2
    rw [append_lo_hi'] at h'
    obtain ⟨v', hv', hD⟩ := h'
    rwa [nbr2_eq_of_lift hv hv']

/-- **Every 2-neighbour of `D16⁺` is `E8 ⊕ E8` or `D16⁺`.** -/
theorem nbr2_D_class {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 GD) {v : Fin 16 → ℤ} (hv : IsLift2 certD c v) :
    InG (nbr2 d16Gen v) := by
  by_cases h : Class2 certD c
  · obtain ⟨v', hv', hE⟩ := h
    left
    rwa [nbr2_eq_of_lift hv hv']
  · right
    have hk : wt c < 15 := by have := wt_le c; omega
    have hst := sameType_canon c
    have ht := lines2_congr hst.1 hst.2.1 hst.2.2 hc
    have hnot : ¬ (c 1 = 0 ∧ (wt c = 7 ∨ wt c = 8)) := fun h' => h ((class2_certD_iff hc).2 h')
    have ht' := ht
    simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    obtain ⟨hα, hmod⟩ := rep4_ok (c 0) (c 1) ⟨wt c, hk⟩ ht'.1 ht'.2 hnot
    obtain ⟨vt, hvt⟩ := certD.exists_lift2 ht
    set a : Fin 16 → ℤ := rep4 (c 0) (c 1) (wt c) ᵥ* certD.B with ha
    have haa : a ⬝ᵥ a = 8 := by
      rw [ha, certD.dot, show certD.G = GD from rfl, hα]
      norm_num
    have h4 : (4 : ℚ) ≠ 0 := by norm_num
    have hcq : toQ 16 a ⬝ᵥ toQ 16 a = 2 * (4 : ℚ) := by rw [toQ_dot, haa]; norm_num
    have hcl : ClassTo certD (latA d16Gen) (canon (c 0) (c 1) (wt c)) := by
      refine ⟨vt, hvt, ?_⟩
      rw [nbr2_eq_refl4 certD (certD.lift_of_mod hmod) haa hvt]
      exact IsIsom.symm' ⟨refl (toQ 16 a) 4, refl_dot h4 hcq, rfl⟩
    obtain ⟨v', hv', hD⟩ := (classTo_congr _ hst.1 hst.2.1 hst.2.2).2 hcl
    rwa [nbr2_eq_of_lift hv hv']

theorem inG_NbV_E {B : AddSubgroup V16} (hB : B ∈ NbV 2 (latA H2)) : InG B := by
  obtain ⟨w, hw, rfl⟩ := hB
  obtain ⟨c, hc, v, rfl, hv⟩ := lift2_of_admV certH hw
  rw [← nbr2_eq_nbV]
  exact nbr2_E_class hc hv

theorem inG_NbV_D {B : AddSubgroup V16} (hB : B ∈ NbV 2 (latA d16Gen)) : InG B := by
  obtain ⟨w, hw, rfl⟩ := hB
  obtain ⟨c, hc, v, rfl, hv⟩ := lift2_of_admV certD hw
  rw [← nbr2_eq_nbV]
  exact nbr2_D_class hc hv

/-- **The two classes are closed under 2-neighbours**: a 2-neighbour of a lattice isometric to `E8 ⊕ E8` or `D16⁺` is
isometric to one of them. -/
theorem inG_of_mem_NbV {X Y : AddSubgroup V16} (hX : InG X) (hY : Y ∈ NbV 2 X) : InG Y := by
  have back : ∀ L : AddSubgroup V16, IsIsom X L → (∀ B ∈ NbV 2 L, InG B) → InG Y := by
    intro L hXL hL
    obtain ⟨g, hg⟩ := isIsom_iff_act.1 hXL.symm'
    have h1 : actL g⁻¹ Y ∈ NbV 2 L := by
      have := actL_mem_NbV g⁻¹ hY
      rwa [← hg, ← actL_mul, inv_mul_cancel, actL_one] at this
    exact InG.of_isIsom (isIsom_iff_act.2 ⟨g⁻¹, rfl⟩) (hL _ h1)
  rcases hX with hE | hD
  · exact back _ hE fun B hB => inG_NbV_E hB
  · exact back _ hD fun B hB => inG_NbV_D hB

/-! ## 2. Frame lattices are joined to `E8 ⊕ E8` by 2-neighbour steps -/

/-- A frame lattice: even unimodular, with `2ℤ¹⁶ ⊆ M ⊆ ℤ¹⁶` (Construction A of a doubly-even self-dual code). -/
structure FrameLat (M : AddSubgroup V16) : Prop where
  good : GoodLat M
  intCoord : ∀ x ∈ M, ∃ y : Fin 16 → ℤ, toQ 16 y = x
  two : ∀ i, twoE16 i ∈ M

theorem toQ_two_smul (y : Fin 16 → ℤ) : toQ 16 ((2 : ℤ) • y) = ∑ i, y i • twoE16 i := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [twoE16, toQ_apply, mul_comm]
  · intro i _ hij
    simp [twoE16, Ne.symm hij]
  · simp

theorem FrameLat.two_smul_mem {M : AddSubgroup V16} (hM : FrameLat M) (y : Fin 16 → ℤ) :
    toQ 16 ((2 : ℤ) • y) ∈ M := by
  rw [toQ_two_smul]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hM.two i) _

theorem liftZ_redN_sub (y : Fin 16 → ℤ) : ∃ z : Fin 16 → ℤ, liftZ (redN 16 y) - y = (2 : ℤ) • z := by
  have hd : ∀ i, (2 : ℤ) ∣ liftZ (redN 16 y) i - y i := fun i => by
    have h2 : ((liftZ (redN 16 y) i - y i : ℤ) : ZMod 2) = 0 := by
      have := congrFun (liftZ_mod (redN 16 y)) i
      push_cast
      rw [this, redN_apply', sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  choose z hz using hd
  exact ⟨z, funext fun i => by rw [Pi.sub_apply, hz i]; rfl⟩

/-- Membership in a frame lattice depends only on the reduction mod 2. -/
theorem FrameLat.mem_iff {M : AddSubgroup V16} (hM : FrameLat M) (y : Fin 16 → ℤ) :
    toQ 16 y ∈ M ↔ toQ 16 (liftZ (redN 16 y)) ∈ M := by
  obtain ⟨z, hz⟩ := liftZ_redN_sub y
  have hzM := hM.two_smul_mem z
  have : toQ 16 (liftZ (redN 16 y)) = toQ 16 y + toQ 16 ((2 : ℤ) • z) := by
    rw [← map_add, ← hz, add_sub_cancel]
  rw [this]
  exact ⟨fun h => add_mem h hzM, fun h => by simpa using sub_mem h hzM⟩

open Classical in
/-- The code of a frame lattice: the classes mod 2 of its vectors. -/
noncomputable def codeOf (M : AddSubgroup V16) : Finset (Fin 16 → ZMod 2) :=
  univ.filter fun c => toQ 16 (liftZ c) ∈ M

theorem mem_codeOf {M : AddSubgroup V16} {c : Fin 16 → ZMod 2} : c ∈ codeOf M ↔ toQ 16 (liftZ c) ∈ M := by
  classical
  simp [codeOf]

/-- Two frame lattices with nested codes are equal (duality). -/
theorem FrameLat.eq_of_code_subset {M N : AddSubgroup V16} (hM : FrameLat M) (hN : FrameLat N)
    (h : codeOf N ⊆ codeOf M) : N = M := by
  have hNM : N ≤ M := by
    intro x hx
    obtain ⟨y, rfl⟩ := hN.intCoord x hx
    rw [hM.mem_iff]
    exact mem_codeOf.1 (h (mem_codeOf.2 ((hN.mem_iff y).1 hx)))
  refine le_antisymm hNM fun x hx => hN.good.dual x fun y hy => hM.good.integral x hx y (hNM hy)

/-- **One 2-neighbour step towards `N`**: for `d ∈ N` off `M`, the 2-neighbour of `M` along `2d` is a frame lattice whose
code meets the code of `N` in strictly more. -/
theorem FrameLat.step {M N : AddSubgroup V16} (hM : FrameLat M) (hN : FrameLat N) {d : Fin 16 → ℤ}
    (hdN : toQ 16 d ∈ N) (hdM : toQ 16 d ∉ M) :
    nbV M 2 ((2 : ℚ) • toQ 16 d) ∈ NbV 2 M ∧ FrameLat (nbV M 2 ((2 : ℚ) • toQ 16 d)) ∧
      codeOf N \ codeOf (nbV M 2 ((2 : ℚ) • toQ 16 d)) ⊂ codeOf N \ codeOf M := by
  set v : V16 := (2 : ℚ) • toQ 16 d with hv
  have hv2 : v = toQ 16 ((2 : ℤ) • d) := by rw [hv, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
  have hhalf : ((2 : ℕ) : ℚ)⁻¹ • v = toQ 16 d := by
    rw [hv, Nat.cast_ofNat, inv_smul_smul₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
  have hadm : AdmV M 2 v := by
    refine ⟨hv2 ▸ hM.two_smul_mem d, hhalf ▸ hdM, ?_⟩
    obtain ⟨t, ht⟩ := hN.good.even _ hdN
    exact ⟨t, by rw [hv, smul_dotProduct, dotProduct_smul, ht, smul_eq_mul, smul_eq_mul]; push_cast; ring⟩
  have hwB : toQ 16 d ∈ nbV M 2 v := by
    rw [← hhalf]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  have hsubN : ∀ x ∈ M, x ∈ N → x ∈ nbV M 2 v := by
    intro x hxM hxN
    obtain ⟨t, ht⟩ := hN.good.integral x hxN _ hdN
    refine AddSubgroup.mem_sup_left ⟨hxM, t, ?_⟩
    rw [hv, dotProduct_smul, ht, smul_eq_mul]
    push_cast
    ring
  have hframe : FrameLat (nbV M 2 v) := by
    refine ⟨goodLat_nbV hM.good Nat.prime_two hadm, fun x hx => ?_, fun i => ?_⟩
    · obtain ⟨y, ⟨hyM, -⟩, k, rfl⟩ := mem_nbV.1 hx
      obtain ⟨y', rfl⟩ := hM.intCoord y hyM
      refine ⟨y' + k • d, ?_⟩
      rw [map_add, map_zsmul, hhalf]
    · refine AddSubgroup.mem_sup_left ⟨hM.two i, d i, ?_⟩
      rw [hv, dotProduct_smul, twoE16, single_dotProduct, toQ_apply, smul_eq_mul]
      push_cast
      ring
  refine ⟨⟨v, hadm, rfl⟩, hframe, ?_⟩
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨redN 16 d, ?_, ?_⟩
    · refine Finset.mem_sdiff.2 ⟨mem_codeOf.2 ((hN.mem_iff d).1 hdN), fun h => hdM ?_⟩
      exact (hM.mem_iff d).2 (mem_codeOf.1 h)
    · intro h
      exact (Finset.mem_sdiff.1 h).2 (mem_codeOf.2 ((hframe.mem_iff d).1 hwB))
  · intro c hc
    obtain ⟨hcN, hcB⟩ := Finset.mem_sdiff.1 hc
    refine Finset.mem_sdiff.2 ⟨hcN, fun hcM => hcB (mem_codeOf.2 ?_)⟩
    exact hsubN _ (mem_codeOf.1 hcM) (mem_codeOf.1 hcN)

/-- **Frame lattices are joined by 2-neighbour steps**: if one is `E8 ⊕ E8` or `D16⁺`, so is every other. -/
theorem FrameLat.inG_of_inG : ∀ (n : ℕ) {M N : AddSubgroup V16}, FrameLat M → FrameLat N → InG M →
    (codeOf N \ codeOf M).card = n → InG N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M N hM hN hGM hn
    by_cases hsub : codeOf N ⊆ codeOf M
    · rw [FrameLat.eq_of_code_subset hM hN hsub]
      exact hGM
    · obtain ⟨c, hcN, hcM⟩ := Finset.not_subset.1 hsub
      have hdN : toQ 16 (liftZ c) ∈ N := mem_codeOf.1 hcN
      have hdM : toQ 16 (liftZ c) ∉ M := fun h => hcM (mem_codeOf.2 h)
      obtain ⟨hnb, hframe, hlt⟩ := hM.step hN hdN hdM
      exact ih _ (hn ▸ Finset.card_lt_card hlt) hframe hN (inG_of_mem_NbV hGM hnb) rfl

theorem frameLat_E : FrameLat (latA H2) where
  good := goodLat_E
  intCoord x hx := by
    obtain ⟨y, -, rfl⟩ := mem_latA.1 hx
    exact ⟨y, rfl⟩
  two i := twoE16_mem H2 i

/-- **Construction A of every doubly-even self-dual code of length 16 is `E8 ⊕ E8` or `D16⁺`**: every frame lattice is
joined to `E8 ⊕ E8` by 2-neighbour steps, and the two classes are closed under 2-neighbours. -/
theorem FrameLat.inG {N : AddSubgroup V16} (hN : FrameLat N) : InG N :=
  FrameLat.inG_of_inG _ frameLat_E hN (Or.inl (isIsom_iff_act.2 ⟨1, actL_one _⟩)) rfl

/-! ## 3. A frame of roots makes a lattice Construction A -/

/-- `A` contains sixteen mutually orthogonal roots (`½ r · r = 2`). -/
def HasRootFrame (A : AddSubgroup V16) : Prop :=
  ∃ r : Fin 16 → V16, (∀ i, r i ∈ A) ∧ ∀ i j, r i ⬝ᵥ r j = if i = j then 4 else 0

/-- The frame map `y ↦ ½ Σ yᵢ rᵢ`. -/
def frameMap (r : Fin 16 → V16) : V16 →ₗ[ℚ] V16 where
  toFun y := (2 : ℚ)⁻¹ • ∑ i, y i • r i
  map_add' y y' := by simp [add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a y := by
    show (2 : ℚ)⁻¹ • ∑ i, (a • y) i • r i = a • ((2 : ℚ)⁻¹ • ∑ i, y i • r i)
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

theorem frameMap_dot {r : Fin 16 → V16} (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 4 else 0) (y y' : V16) :
    frameMap r y ⬝ᵥ frameMap r y' = y ⬝ᵥ y' := by
  show ((2 : ℚ)⁻¹ • ∑ i, y i • r i) ⬝ᵥ ((2 : ℚ)⁻¹ • ∑ j, y' j • r j) = y ⬝ᵥ y'
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have : (∑ i, y i • r i) ⬝ᵥ (∑ j, y' j • r j) = 4 * (y ⬝ᵥ y') := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul]
    simp only [mul_ite, mul_zero, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [this]
  ring

theorem frameMap_twoE {r : Fin 16 → V16} (i : Fin 16) : frameMap r (twoE16 i) = r i := by
  show (2 : ℚ)⁻¹ • ∑ j, twoE16 i j • r j = r i
  rw [Finset.sum_eq_single i]
  · rw [twoE16, Pi.single_eq_same, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
  · intro j _ hji
    rw [twoE16, Pi.single_eq_of_ne hji, zero_smul]
  · simp

/-- **A lattice with a frame of sixteen orthogonal roots is isometric to a frame lattice**, Construction A of a
doubly-even self-dual code. -/
theorem exists_frameLat_of_rootFrame {A : AddSubgroup V16} (hA : GoodLat A) (hF : HasRootFrame A) :
    ∃ N : AddSubgroup V16, FrameLat N ∧ IsIsom A N := by
  obtain ⟨r, hrA, hr⟩ := hF
  have hdot := frameMap_dot hr
  let e : V16 ≃ₗ[ℚ] V16 := LinearEquiv.ofInjectiveEndo (frameMap r) (dot_injective hdot)
  have he : ∀ x, e x = frameMap r x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x
  let g : isoGroup := ⟨e, fun x y => by rw [he, he, hdot]⟩
  refine ⟨actL g⁻¹ A, ⟨goodLat_actL g⁻¹ hA, fun x hx => ?_, fun i => ?_⟩, isIsom_iff_act.2 ⟨g⁻¹, rfl⟩⟩
  · -- integer coordinates: `2 xᵢ = x · 2eᵢ = (g x) · rᵢ ∈ 2ℤ`
    have hgx : g.1 x ∈ A := by
      have h0 : g.1 x ∈ actL g (actL g⁻¹ A) := mem_actL.2 ⟨x, hx, rfl⟩
      rwa [← actL_mul, mul_inv_cancel, actL_one] at h0
    have hint : ∀ i, ∃ z : ℤ, x i = z := by
      intro i
      obtain ⟨t, ht⟩ := hA.integral _ hgx _ (hrA i)
      refine ⟨t, ?_⟩
      have h1 : g.1 x ⬝ᵥ r i = x ⬝ᵥ twoE16 i := by
        rw [← frameMap_twoE (r := r) i, ← he, g.2]
      rw [h1, twoE16, dotProduct_single] at ht
      linarith
    choose z hz using hint
    exact ⟨z, funext fun i => by rw [toQ_apply, hz i]⟩
  · refine mem_actL.2 ⟨r i, hrA i, ?_⟩
    apply e.injective
    show e (e.symm (r i)) = e (twoE16 i)
    rw [LinearEquiv.apply_symm_apply, he, frameMap_twoE]

/-! ## 4. Witt's classification from a frame of roots -/

/-- **Witt's classification for every even unimodular lattice of rank 16 with a frame of roots**: it is isometric to
`E8 ⊕ E8` or to `D16⁺`. -/
theorem inG_of_rootFrame {A : AddSubgroup V16} (hA : GoodLat A) (hF : HasRootFrame A) : InG A := by
  obtain ⟨N, hN, hAN⟩ := exists_frameLat_of_rootFrame hA hF
  exact InG.of_isIsom hAN hN.inG

/-- Every even unimodular lattice of `ℚ¹⁶` has sixteen mutually orthogonal roots (the root-system input). -/
def FrameRank16 : Prop := ∀ A : AddSubgroup V16, GoodLat A → HasRootFrame A

/-- **Witt's classification in rank 16 from the frame statement.** -/
theorem wittRank16_of_frames (hF : FrameRank16) : WittRank16 := fun A hA => inG_of_rootFrame hA (hF A hA)

/-- **`WardBalanced16` for the lattices' own counts, from the frame statement.** -/
theorem wardBalanced16_of_frames (hF : FrameRank16) : WardBalanced16 genusNbr :=
  wardBalanced16_lattices (wittRank16_of_frames hF)

end RH.D16Rung

#print axioms RH.D16Rung.InG.of_isIsom
#print axioms RH.D16Rung.classTo_permC
#print axioms RH.D16Rung.classTo_congr
#print axioms RH.D16Rung.nbr2_E_class
#print axioms RH.D16Rung.nbr2_D_class
#print axioms RH.D16Rung.inG_NbV_E
#print axioms RH.D16Rung.inG_NbV_D
#print axioms RH.D16Rung.inG_of_mem_NbV
#print axioms RH.D16Rung.toQ_two_smul
#print axioms RH.D16Rung.FrameLat.two_smul_mem
#print axioms RH.D16Rung.liftZ_redN_sub
#print axioms RH.D16Rung.FrameLat.mem_iff
#print axioms RH.D16Rung.mem_codeOf
#print axioms RH.D16Rung.FrameLat.eq_of_code_subset
#print axioms RH.D16Rung.FrameLat.step
#print axioms RH.D16Rung.FrameLat.inG_of_inG
#print axioms RH.D16Rung.frameLat_E
#print axioms RH.D16Rung.FrameLat.inG
#print axioms RH.D16Rung.frameMap_dot
#print axioms RH.D16Rung.frameMap_twoE
#print axioms RH.D16Rung.exists_frameLat_of_rootFrame
#print axioms RH.D16Rung.inG_of_rootFrame
#print axioms RH.D16Rung.wittRank16_of_frames
#print axioms RH.D16Rung.wardBalanced16_of_frames
