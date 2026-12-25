import Mathlib
import Vendor.Whole.Nov18.TwoSheets
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair

/-!
# The Golay sheet pair is the Leech lattice: the shells

`RH.TwoSheets.golayShell n` counts the vectors of norm `2n` of the pair `sheet0 ∪ sheetB` over the extended
quadratic-residue code mod 23; `RH.PlaneJoins.rL leechQ n` counts those of the tree's Leech lattice. Here the two counts
are proved equal, by the bijection that a permutation of the 24 coordinates gives.

* **The code** (§1). `mem_span2`: the words of `RH.TwoSheets.span2` are the span over `𝔽₂` of the generators' words.
  `qrPerm`: one permutation of the coordinates (Sage, code isomorphism) with `u ∈` the quadratic-residue code iff
  `u ∘ qrPerm ∈ rowCode golayLeech` (`mem_golayWords_iff`), from two certificates `qr_eq`, `golayLeech_eq_qr` checked by
  the kernel. So the code of `√8 Λ` (`RH.LeechLattice.leechCode_eq`) is the quadratic-residue code of `RH.TwoSheets`.
* **The sheets** (§2). `mem_sheet0_iff`: `y ∈ sheet0` iff `y ∘ qrPerm ∈ leechHalf`, i.e. iff `2 (y ∘ qrPerm)` is an even
  vector of `√8 Λ`. `mem_sheetB_iff`: `x ∈ sheetB` iff `x ∘ qrPerm` is an odd vector of `√8 Λ`. No sign changes are needed:
  the row `(−3, 1, …, 1)` of the Leech matrix is `≡ 1 (mod 4)` everywhere.
* **The shells** (§3). `rL_leechQ_int`: `rL leechQ n` counts `x ∈ √8 Λ` with `x · x = 16 n`; **`golayShell_eq_rL`**:
  `golayShell n = rL leechQ n` for every `n`.

Used by name: `RH.LeechLattice.{leechInt, leechHalf, leechInt_even_iff, leechInt_mod_two, leechM_23_mem, golayLeech}`,
`RH.CodeLadder.{maskWord, maskGen, bitZ_xor}`, `RH.PlaneJoins.{leechQ, mem_leechQ, halfDot_leechQ, rL}`,
`RH.TwoSheets.{sheet0, sheetB, codeOf, span2, golayGens, golayWords, golayShell}`.
-/

set_option autoImplicit false

namespace RH.GolayTheta

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.LeechLattice RH.PlaneJoins
open RH.TwoSheets (sheet0 sheetB codeOf span2 golayGens golayWords golayShell)

/-! ## 1. The quadratic-residue code is the code of `√8 Λ` -/

theorem maskWord_xor (n a b : ℕ) : maskWord n (a ^^^ b) = maskWord n a + maskWord n b :=
  funext fun j => bitZ_xor a b j

/-- The words listed by the fold of `span2`, from any starting list: a starting word plus a word of the span. -/
theorem mem_foldl_span (n : ℕ) (gens : List ℕ) (acc : List ℕ) (u : Fin n → ZMod 2) :
    (∃ w ∈ gens.foldl (fun acc g => acc ++ acc.map (fun w => w ^^^ g)) acc, maskWord n w = u) ↔
      ∃ a ∈ acc, ∃ s ∈ Submodule.span (ZMod 2) (maskWord n '' {g | g ∈ gens}), maskWord n a + s = u := by
  induction gens generalizing acc with
  | nil => simp
  | cons g gs ih =>
    have hset : maskWord n '' {x | x ∈ g :: gs} = insert (maskWord n g) (maskWord n '' {x | x ∈ gs}) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext x
      simp
    rw [List.foldl_cons, ih, hset]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact ⟨a, ha, s, Submodule.span_mono (Set.subset_insert _ _) hs, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        refine ⟨b, hb, maskWord n g + s, Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.span_mono (Set.subset_insert _ _) hs), ?_⟩
        rw [maskWord_xor, add_assoc]
    · rintro ⟨a, ha, s, hs, rfl⟩
      obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hs
      rcases zmod2_cases c with rfl | rfl
      · exact ⟨a, List.mem_append_left _ ha, z, hz, by rw [zero_smul, zero_add]⟩
      · refine ⟨a ^^^ g, List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩), z, hz, ?_⟩
        rw [maskWord_xor, one_smul, add_assoc]

/-- **The words of `span2` are the span over `𝔽₂`.** -/
theorem mem_span2 (n : ℕ) (gens : List ℕ) (u : Fin n → ZMod 2) :
    (∃ w ∈ span2 gens, maskWord n w = u) ↔ u ∈ Submodule.span (ZMod 2) (maskWord n '' {g | g ∈ gens}) := by
  have h0 : maskWord n 0 = 0 := funext fun j => bitZ_zero_left j
  rw [span2, mem_foldl_span]
  simp [h0]

/-- The generators of the quadratic-residue code, indexed. -/
def qrMask : Fin 12 → ℕ :=
  ![7973, 15946, 17118, 42195, 84390, 145311, 290622, 1005026, 1179174, 2358348, 4716696, 8729438]

theorem qrMask_list : golayGens = List.ofFn qrMask := by decide

/-- The generator matrix of the quadratic-residue code mod 23, extended. -/
def qrGen : Matrix (Fin 12) (Fin 24) (ZMod 2) := maskGen 24 qrMask

theorem span_golayGens : Submodule.span (ZMod 2) (maskWord 24 '' {g | g ∈ golayGens}) = rowCode qrGen := by
  have h : maskWord 24 '' {g | g ∈ golayGens} = Set.range qrGen.row := by
    ext u
    rw [qrMask_list]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' qrMask g).1 hg
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨qrMask i, (List.mem_ofFn' qrMask _).2 ⟨i, rfl⟩, rfl⟩
  rw [h]
  exact (range_vecMulLinear qrGen).symm

/-- The coordinate permutation (Sage, code isomorphism). -/
def qrPermFun : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 15, 17, 20, 5, 8, 13, 6, 18, 11, 10, 7, 16, 19, 22, 14, 21, 12, 23, 9]

/-- Its inverse. -/
def qrPermInv : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 8, 11, 15, 9, 23, 14, 13, 21, 10, 19, 5, 16, 6, 12, 17, 7, 20, 18, 22]

/-- **The permutation of the 24 coordinates that carries the quadratic-residue Golay code to the code of `√8 Λ`.** -/
def qrPerm : Equiv.Perm (Fin 24) where
  toFun := qrPermFun
  invFun := qrPermInv
  left_inv := fun x => by revert x; decide
  right_inv := fun x => by revert x; decide

/-- Certificate: the generators of the quadratic-residue code in those of `golayLeech`. -/
def certQL : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  !![1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1;
    1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1;
    0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1;
    0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1;
    0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]

/-- Certificate: the generators of `golayLeech` in those of the quadratic-residue code. -/
def certLQ : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  !![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0;
    1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1;
    1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0;
    1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1;
    0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1;
    1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
    0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1;
    0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1;
    0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1;
    0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1;
    0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]

theorem qr_eq : qrGen.submatrix id qrPerm = certQL * golayLeech := by decide +kernel

theorem golayLeech_eq_qr : golayLeech = certLQ * qrGen.submatrix id qrPerm := by decide +kernel

theorem vecMul_submatrix_perm (v : Fin 12 → ZMod 2) :
    v ᵥ* qrGen.submatrix id qrPerm = (v ᵥ* qrGen) ∘ qrPerm := by
  funext j
  simp [vecMul, dotProduct, submatrix]

/-- **Under `qrPerm` the quadratic-residue code is `rowCode golayLeech`**, the code of `√8 Λ`. -/
theorem mem_qrGen_iff (u : Fin 24 → ZMod 2) : u ∈ rowCode qrGen ↔ u ∘ qrPerm ∈ rowCode golayLeech := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v ᵥ* certQL, ?_⟩
    rw [vecMulLinear_apply, vecMulLinear_apply, vecMul_vecMul, ← qr_eq, vecMul_submatrix_perm]
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* certLQ, ?_⟩
    rw [vecMulLinear_apply, golayLeech_eq_qr, ← vecMul_vecMul, vecMul_submatrix_perm] at hv
    rw [vecMulLinear_apply]
    funext i
    have := congrFun hv (qrPerm.symm i)
    simpa using this

/-- **The Golay code of `RH.TwoSheets` is the code of `√8 Λ` under `qrPerm`**: a set of coordinates is a word of
`codeOf 24 golayWords` iff its indicator, moved by `qrPerm`, is in `rowCode golayLeech`. -/
theorem mem_golayWords_iff (P : Fin 24 → Prop) [DecidablePred P] :
    univ.filter P ∈ codeOf 24 golayWords ↔
      (fun i => if P (qrPerm i) then (1 : ZMod 2) else 0) ∈ rowCode golayLeech := by
  have h1 : univ.filter P ∈ codeOf 24 golayWords ↔
      ∃ w ∈ span2 golayGens, maskWord 24 w = fun i => if P i then (1 : ZMod 2) else 0 := by
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [Finset.ext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [RH.TwoSheets.supp, Finset.mem_filter, Finset.mem_univ, true_and, maskWord, bitZ]
    by_cases hP : P i <;> by_cases hw : w.testBit i = true <;> simp [hP, hw]
  rw [h1, mem_span2, span_golayGens, mem_qrGen_iff]
  rfl

/-! ## 2. The two sheets are the even and the odd half of `√8 Λ` -/

theorem sum_comp_perm (y : Fin 24 → ℤ) : ∑ i, (y ∘ qrPerm) i = ∑ i, y i := Equiv.sum_comp qrPerm y

theorem dot_comp_perm (y : Fin 24 → ℤ) : (y ∘ qrPerm) ⬝ᵥ (y ∘ qrPerm) = ∑ i, y i ^ 2 := by
  rw [← Equiv.sum_comp qrPerm fun i => y i ^ 2]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

theorem redN_eq_ite {n : ℕ} (y : Fin n → ℤ) : redN n y = fun i => if Odd (y i) then (1 : ZMod 2) else 0 := by
  funext i
  rw [redN_apply]
  split_ifs with h
  · exact ZMod.intCast_eq_one_iff_odd.2 h
  · exact ZMod.intCast_eq_zero_iff_even.2 (Int.not_odd_iff_even.1 h)

/-- **`sheet0` is the even half of the Leech lattice**: `y ∈ sheet0` iff `y ∘ qrPerm ∈ Λ₀ = leechHalf`. -/
theorem mem_sheet0_iff (y : Fin 24 → ℤ) : y ∈ sheet0 (codeOf 24 golayWords) ↔ y ∘ qrPerm ∈ leechHalf := by
  have h : (y ∘ qrPerm ∈ constrA golayLeech) ↔ univ.filter (fun i => Odd (y i)) ∈ codeOf 24 golayWords := by
    rw [mem_golayWords_iff]
    show redN 24 (y ∘ qrPerm) ∈ rowCode golayLeech ↔ _
    rw [redN_eq_ite]
    rfl
  rw [mem_leechHalf, h, sum_comp_perm, Int.dvd_iff_emod_eq_zero]
  rfl

theorem leechM_23_sum : ∑ i, leechM 23 i = 20 := by decide +kernel

theorem leechM_23_emod (i : Fin 24) : leechM 23 i % 4 = 1 := by
  rw [leechM_23_apply]
  split_ifs <;> decide

/-- The odd vectors of `√8 Λ`: `(−3, 1, …, 1) + 2 Λ₀`. -/
theorem leechInt_odd_iff (x : Fin 24 → ℤ) :
    x ∈ leechInt ∧ Odd (x 0) ↔ ∃ y ∈ leechHalf, x = leechM 23 + (2 : ℤ) • y := by
  constructor
  · rintro ⟨hx, h0⟩
    have hev : x - leechM 23 ∈ leechEven := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
      have h1 : (x i : ZMod 2) = 1 := by
        rw [leechInt_mod_two hx i]
        exact ZMod.intCast_eq_one_iff_odd.2 h0
      have h2 : (leechM 23 i : ZMod 2) = 1 := by
        rw [leechM_23_apply]
        split_ifs <;> decide
      rw [Pi.sub_apply, Int.cast_sub, h1, h2, sub_self]
    obtain ⟨y, hy, hxy⟩ := (leechInt_even_iff _).1 ⟨leechInt.sub_mem hx leechM_23_mem, hev⟩
    exact ⟨y, hy, by rw [← hxy]; abel⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨leechInt.add_mem leechM_23_mem ((leechInt_even_iff _).2 ⟨y, hy, rfl⟩).1, ?_⟩
    have h := leechM_23_emod 0
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.odd_iff]
    omega

/-- **`sheetB` is the odd half of the Leech lattice**: `x ∈ sheetB` iff `x ∘ qrPerm` is an odd vector of `√8 Λ`. -/
theorem mem_sheetB_iff (x : Fin 24 → ℤ) :
    x ∈ sheetB (codeOf 24 golayWords) ↔ x ∘ qrPerm ∈ leechInt ∧ Odd ((x ∘ qrPerm) 0) := by
  rw [leechInt_odd_iff]
  have key : ∀ y : Fin 24 → ℤ, x ∘ qrPerm = leechM 23 + (2 : ℤ) • y →
      ((univ.filter (fun i => x i % 4 = 3) ∈ codeOf 24 golayWords ∧ (∑ i, x i) % 8 = 4) ↔ y ∈ leechHalf) := by
    intro y hy
    have hi : ∀ i, x (qrPerm i) = leechM 23 i + 2 * y i := fun i => congrFun hy i
    have hs : ∑ i, x i = 20 + 2 * ∑ i, y i := by
      rw [← sum_comp_perm, hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, leechM_23_sum]
    have hc : (fun i => if x (qrPerm i) % 4 = 3 then (1 : ZMod 2) else 0) = redN 24 y := by
      rw [redN_eq_ite]
      funext i
      have h4 := leechM_23_emod i
      have : x (qrPerm i) % 4 = 3 ↔ Odd (y i) := by
        rw [hi, Int.odd_iff]
        omega
      simp only [this]
    rw [mem_golayWords_iff, hc, mem_leechHalf]
    refine and_congr Iff.rfl ?_
    omega
  constructor
  · rintro ⟨hodd, hC⟩
    have hy : x ∘ qrPerm = leechM 23 + (2 : ℤ) • fun i => (x (qrPerm i) - leechM 23 i) / 2 := by
      funext i
      have h1 := Int.odd_iff.1 (hodd (qrPerm i))
      have h4 := leechM_23_emod i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      omega
    exact ⟨_, (key _ hy).1 hC, hy⟩
  · rintro ⟨y, hyh, hy⟩
    refine ⟨fun i => ?_, (key y hy).2 hyh⟩
    have hi : x (qrPerm (qrPerm.symm i)) = leechM 23 (qrPerm.symm i) + 2 * y (qrPerm.symm i) :=
      congrFun hy (qrPerm.symm i)
    have h4 := leechM_23_emod (qrPerm.symm i)
    rw [Equiv.apply_symm_apply] at hi
    rw [hi, Int.odd_iff]
    omega

/-! ## 3. The shells -/

/-- **The shells of `leechQ` in integers**: `rL leechQ n` counts the `x ∈ √8 Λ` with `x · x = 16 n`. -/
theorem rL_leechQ_int (n : ℕ) : rL leechQ n = {x : Fin 24 → ℤ | x ∈ leechInt ∧ x ⬝ᵥ x = 16 * (n : ℤ)}.ncard := by
  have hinj : Function.Injective fun x : Fin 24 → ℤ => (2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x := by
    intro x x' h
    exact RH.D16Rung.toQ_injective (smul_right_injective (Fin 24 → ℚ) (by norm_num : (2 : ℚ)⁻¹ ≠ 0) h)
  rw [rL, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext q
  constructor
  · rintro ⟨hq, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_leechQ.1 hq
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [halfDot_leechQ] at h
    have h' : ((x ⬝ᵥ x : ℤ) : ℚ) = ((16 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨mem_leechQ.2 ⟨x, hx, rfl⟩, ?_⟩
    show RH.AbsoluteShtuka.halfDot 24 ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) = _
    rw [halfDot_leechQ, h]
    push_cast
    ring

theorem finite_dot_self (N : ℕ) : {x : Fin 24 → ℤ | x ⬝ᵥ x = (N : ℤ)}.Finite := by
  refine (Set.finite_Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).subset fun x hx => ?_
  have h : ∀ i, x i ∈ Finset.Icc (-(N : ℤ)) N := fun i => abs_le_of_sq (by
    rw [← (hx : x ⬝ᵥ x = (N : ℤ))]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  exact ⟨fun i => (Finset.mem_Icc.1 (h i)).1, fun i => (Finset.mem_Icc.1 (h i)).2⟩

theorem comp_perm_injective : Function.Injective fun y : Fin 24 → ℤ => y ∘ qrPerm := fun y y' h => by
  funext i
  have := congrFun h (qrPerm.symm i)
  simpa using this

/-- The even vectors of the shell are `sheet0`'s. -/
theorem shell_even (n : ℕ) :
    {y | y ∈ sheet0 (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 4 * (n : ℤ)}.ncard =
      {x : Fin 24 → ℤ | (x ∈ leechInt ∧ x ∈ leechEven) ∧ x ⬝ᵥ x = 16 * (n : ℤ)}.ncard := by
  have hinj : Function.Injective fun y : Fin 24 → ℤ => (2 : ℤ) • (y ∘ qrPerm) := fun y y' h =>
    comp_perm_injective (smul_right_injective (Fin 24 → ℤ) (two_ne_zero' ℤ) h)
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext x
  have hdot : ∀ y : Fin 24 → ℤ, ((2 : ℤ) • y) ⬝ᵥ ((2 : ℤ) • y) = 4 * (y ⬝ᵥ y) := fun y => by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  constructor
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨(leechInt_even_iff _).2 ⟨_, (mem_sheet0_iff y).1 hy, rfl⟩, ?_⟩
    show ((2 : ℤ) • (y ∘ qrPerm)) ⬝ᵥ ((2 : ℤ) • (y ∘ qrPerm)) = _
    rw [hdot, dot_comp_perm, h]
    ring
  · rintro ⟨hx, h⟩
    obtain ⟨z, hz, rfl⟩ := (leechInt_even_iff x).1 hx
    have hzz : (z ∘ qrPerm.symm) ∘ qrPerm = z := by
      funext i
      simp
    refine ⟨z ∘ qrPerm.symm, ⟨(mem_sheet0_iff _).2 (by rw [hzz]; exact hz), ?_⟩, ?_⟩
    · rw [← dot_comp_perm, hzz]
      rw [hdot] at h
      linarith
    · show (2 : ℤ) • ((z ∘ qrPerm.symm) ∘ qrPerm) = _
      rw [hzz]

/-- The odd vectors of the shell are `sheetB`'s. -/
theorem shell_odd (n : ℕ) :
    {x | x ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, x i ^ 2 = 16 * (n : ℤ)}.ncard =
      {x : Fin 24 → ℤ | (x ∈ leechInt ∧ Odd (x 0)) ∧ x ⬝ᵥ x = 16 * (n : ℤ)}.ncard := by
  rw [← Set.ncard_image_of_injective _ comp_perm_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨(mem_sheetB_iff y).1 hy, (dot_comp_perm y).trans h⟩
  · rintro ⟨hx, h⟩
    have hzz : (x ∘ qrPerm.symm) ∘ qrPerm = x := by
      funext i
      simp
    refine ⟨x ∘ qrPerm.symm, ⟨(mem_sheetB_iff _).2 (by rw [hzz]; exact hx), ?_⟩, hzz⟩
    rw [← dot_comp_perm, hzz]
    exact h

/-- **The Golay sheet pair has the shells of the Leech lattice**: `golayShell n = rL leechQ n` for every `n`. The vectors
`y` of `sheet0` go to the even vectors `2 (y ∘ qrPerm)` of `√8 Λ`, those of `sheetB` to the odd vectors `x ∘ qrPerm`. -/
theorem golayShell_eq_rL (n : ℕ) : golayShell n = rL leechQ n := by
  have hfin : ∀ p : (Fin 24 → ℤ) → Prop, {x : Fin 24 → ℤ | p x ∧ x ⬝ᵥ x = 16 * (n : ℤ)}.Finite := fun p =>
    (finite_dot_self (16 * n)).subset fun x hx => by
      show x ⬝ᵥ x = ((16 * n : ℕ) : ℤ)
      rw [hx.2]
      push_cast
      rfl
  rw [golayShell, shell_even, shell_odd, rL_leechQ_int, ← Set.ncard_union_eq ?_ (hfin _) (hfin _)]
  · congr 1
    ext x
    constructor
    · rintro (⟨⟨hx, -⟩, h⟩ | ⟨⟨hx, -⟩, h⟩) <;> exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      rcases Int.even_or_odd (x 0) with h0 | h0
      · refine Or.inl ⟨⟨hx, fun i => ?_⟩, h⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
        rw [leechInt_mod_two hx i]
        exact ZMod.intCast_eq_zero_iff_even.2 h0
      · exact Or.inr ⟨⟨hx, h0⟩, h⟩
  · rw [Set.disjoint_left]
    rintro x ⟨⟨-, he⟩, -⟩ ⟨⟨-, ho⟩, -⟩
    exact Int.not_even_iff_odd.2 ho (even_iff_two_dvd.2 (he 0))

end RH.GolayTheta

#print axioms RH.GolayTheta.mem_span2
#print axioms RH.GolayTheta.mem_golayWords_iff
#print axioms RH.GolayTheta.mem_sheet0_iff
#print axioms RH.GolayTheta.mem_sheetB_iff
#print axioms RH.GolayTheta.rL_leechQ_int
#print axioms RH.GolayTheta.golayShell_eq_rL
