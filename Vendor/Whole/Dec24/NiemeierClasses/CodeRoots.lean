import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Theta24

/-!
# The roots of a 2-neighbour of a code lattice

Tom, 2026-12-24 (the Niemeier job). The fourteen classes of the table that are not Construction A of a binary code are
2-neighbours of Construction A lattices (`latA gen`, a Type II code of length 24) along a vector `v ∈ constrA gen` with at
least 17 odd coordinates. For such a step the roots are counted from the code:

* `constrA_roots_eq`: the roots of `latA gen` are the list `rootList W` (the `48` vectors `±2eᵢ` and the 16 sign patterns on
  each weight-4 word of `W`) as soon as the list has no repeats and `48 + 16 A₄` entries (`RH.PlaneJoins.rA_one`): no
  enumeration of `ℤ²⁴`, the count closes it.
* `nbr_shell_one`: the roots of the neighbour `nbVN (latA gen) 2 v` are the roots `y` of `latA gen` with `4 ∣ y · v`; a vector
  of the other coset `v/2 + M` has at least 17 odd coordinates in `2x`, so `x · x ≥ 17/4 > 4`.
* `nbr_roots`: so `r(1)` of the neighbour is the length of a filtered list, a kernel computation.
* `nbr_goodLat`, `nbr_plane`: the neighbour is even unimodular, and the map of its step (`RH.D16Rung.map_nbrIso`, with dual
  `2eᵢ`) carries it, plus the plane, onto `latA gen ⊕ U`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.PlaneJoins

/-! ## 1. The roots of a code lattice as a list -/

/-- `±2eᵢ`. -/
def twoVec (i : Fin 24) (b : Bool) : Fin 24 → ℤ := fun j => if j = i then (if b then 2 else -2) else 0

/-- The signed word: `±1` on the bits of `m`, the sign of the `r`-th bit given by bit `r` of `s`. -/
def signVec (m s : ℕ) : Fin 24 → ℤ := fun i =>
  if m.testBit i then (if s.testBit (popCount i m) then -1 else 1) else 0

/-- The candidate roots: `±2eᵢ` and the 16 sign patterns on each mask of `W`. -/
def rootList (W : List ℕ) : List (Fin 24 → ℤ) :=
  ((List.finRange 24).flatMap fun i => [twoVec i true, twoVec i false]) ++
    W.flatMap fun m => (List.range 16).map (signVec m)

theorem length_rootList (W : List ℕ) : (rootList W).length = 48 + 16 * W.length := by
  simp only [rootList, List.length_append, List.length_flatMap, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  simp [List.sum_replicate, List.map_const', List.length_finRange]
  ring

theorem redN_twoVec (i : Fin 24) (b : Bool) : redN 24 (twoVec i b) = 0 := by
  funext j
  simp only [redN_apply, twoVec, Pi.zero_apply]
  split_ifs <;> decide

theorem redN_signVec (m s : ℕ) : redN 24 (signVec m s) = maskWord 24 m := by
  funext j
  simp only [redN_apply, signVec, maskWord, bitZ]
  split_ifs <;> decide

theorem twoVec_dot (i : Fin 24) (b : Bool) : twoVec i b ⬝ᵥ twoVec i b = 4 := by
  rw [dotProduct, Finset.sum_eq_single i (fun j _ hj => by simp [twoVec, hj]) (by simp)]
  cases b <;> simp [twoVec]

/-- The words of `W` are codewords: each is `spanMask` of a coefficient mask. -/
def MasksIn (k : ℕ) (g : Fin k → ℕ) (W : List ℕ) : Prop := ∀ m ∈ W, ∃ c, spanMask k g c = m

/-- **The list is made of roots** of `latA (maskGen 24 g)`, once the signed words have norm 4. -/
theorem rootList_mem {k : ℕ} {g : Fin k → ℕ} {W : List ℕ} (hW : MasksIn k g W)
    (hn : ∀ m ∈ W, ∀ s ∈ List.range 16, signVec m s ⬝ᵥ signVec m s = 4) :
    ∀ y ∈ rootList W, y ∈ constrA (maskGen 24 g) ∧ y ⬝ᵥ y = 4 := by
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨show redN 24 _ ∈ rowCode (maskGen 24 g) by rw [redN_twoVec]; exact Submodule.zero_mem _, twoVec_dot _ _⟩
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨show redN 24 _ ∈ rowCode (maskGen 24 g) by rw [redN_twoVec]; exact Submodule.zero_mem _, twoVec_dot _ _⟩
  · obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    refine ⟨?_, hn m hm s hs⟩
    obtain ⟨c, rfl⟩ := hW m hm
    show redN 24 _ ∈ rowCode _
    rw [redN_signVec, maskWord_spanMask]
    exact LinearMap.mem_range.2 ⟨maskWord k c, rfl⟩

/-- **The roots of a code lattice are the list**, by counting: the list has no repeats and `48 + 16 A₄` entries. -/
theorem constrA_roots_eq {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)}
    (hinj : Function.Injective fun v => v ᵥ* gen) (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) (R : List (Fin 24 → ℤ))
    (hR : ∀ y ∈ R, y ∈ constrA gen ∧ y ⬝ᵥ y = 4) (hnd : R.Nodup) (hlen : R.length = 48 + 16 * wcount gen 4) :
    {y : Fin 24 → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4} = {y | y ∈ R} := by
  have hc : {y : Fin 24 → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4}.ncard = 48 + 16 * wcount gen 4 := by
    have h1 := rA_one hinj hd
    rw [rA_eq_int] at h1
    rw [← h1]
    congr 1
  have hR' : {y | y ∈ R} = ((R.toFinset : Finset (Fin 24 → ℤ)) : Set (Fin 24 → ℤ)) := by
    ext y
    simp
  have hRc : {y | y ∈ R}.ncard = R.length := by
    rw [hR', Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  symm
  refine Set.eq_of_subset_of_ncard_le (fun y hy => hR y hy) ?_ ?_
  · rw [hc, hRc, hlen]
  · exact Set.finite_of_ncard_pos (by rw [hc]; omega)

/-! ## 2. The neighbour along a vector with at least 17 odd coordinates -/

/-- The number of odd coordinates is at most the norm. -/
theorem card_odd_le (z : Fin 24 → ℤ) : ((Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ z i).card : ℤ) ≤ z ⬝ᵥ z := by
  rw [dotProduct, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (2 : ℤ) ∣ z i
  · simp only [h, not_true_eq_false, if_false, Nat.cast_zero]
    exact mul_self_nonneg _
  · simp only [h, not_false_eq_true, if_true, Nat.cast_one]
    have : z i ≠ 0 := fun h0 => h (by rw [h0]; exact dvd_zero 2)
    have := mul_self_pos.2 this
    omega

variable {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)}

/-- The integer vector of a vector of `latA gen`. -/
theorem exists_int_of_mem_latA {x : Fin 24 → ℚ} (hx : x ∈ latA gen) : ∃ y ∈ constrA gen, toQ 24 y = x :=
  mem_latA.1 hx

/-- **The roots of the neighbour**: for `v ∈ constrA gen` with `16 ∣ v · v` and at least 17 odd coordinates, the vectors of
`nbVN (latA gen) 2 v` with `½ x · x = 2` are the roots `y` of `latA gen` with `4 ∣ y · v`. -/
theorem nbr_shell_one {v : Fin 24 → ℤ} (hv : v ∈ constrA gen) (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t)
    (hodd : 17 ≤ (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card) :
    shellL (nbVN (latA gen) 2 (toQ 24 v)) 1 =
      toQ 24 '' {y | (y ∈ constrA gen ∧ y ⬝ᵥ y = 4) ∧ (4 : ℤ) ∣ y ⬝ᵥ v} := by
  obtain ⟨tv, htv⟩ := hvv
  ext x
  constructor
  · rintro ⟨hx, hxx⟩
    obtain ⟨y', ⟨hy'A, t, ht⟩, k', rfl⟩ := mem_nbVN.1 hx
    obtain ⟨y, hy, rfl⟩ := exists_int_of_mem_latA hy'A
    have hyv : y ⬝ᵥ v = 4 * t := by
      rw [toQ_dot] at ht
      have : ((y ⬝ᵥ v : ℤ) : ℚ) = ((4 * t : ℤ) : ℚ) := by rw [ht]; push_cast; ring
      exact_mod_cast this
    rcases Int.even_or_odd' k' with ⟨j, rfl | rfl⟩
    · -- even multiple: a vector of `latA gen`
      have hmem : y + j • v ∈ constrA gen := add_mem hy (AddSubgroup.zsmul_mem _ hv j)
      have hx' : toQ 24 y + (2 * j : ℤ) • ((2 : ℕ) : ℚ)⁻¹ • toQ 24 v = toQ 24 (y + j • v) := by
        funext i
        simp [toQ_apply, smul_eq_mul, zsmul_eq_mul]
        ring
      rw [hx'] at hxx ⊢
      refine ⟨y + j • v, ⟨⟨hmem, ?_⟩, ?_⟩, rfl⟩
      · rw [halfDot_toQ] at hxx
        have : (((y + j • v) ⬝ᵥ (y + j • v) : ℤ) : ℚ) = ((4 : ℤ) : ℚ) := by
          push_cast at hxx ⊢
          linarith
        exact_mod_cast this
      · refine ⟨t + 4 * j * tv, ?_⟩
        rw [add_dotProduct, smul_dotProduct, hyv, htv, smul_eq_mul]
        ring
    · -- odd multiple: `2x` has an odd coordinate wherever `v` does
      exfalso
      set z : Fin 24 → ℤ := 2 • (y + j • v) + v with hz
      have h2x : (2 : ℚ) • (toQ 24 y + (2 * j + 1 : ℤ) • ((2 : ℕ) : ℚ)⁻¹ • toQ 24 v) = toQ 24 z := by
        funext i
        simp [hz, toQ_apply, smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
        ring
      have hzz : z ⬝ᵥ z = 16 := by
        have h1 : halfDot 24 (toQ 24 z) (toQ 24 z) = 4 * 2 := by
          rw [← h2x]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hxx]
          norm_num
        rw [halfDot_toQ] at h1
        have : ((z ⬝ᵥ z : ℤ) : ℚ) = ((16 : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      have hodd' : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i) ⊆ (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ z i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro h
        apply hi
        have : v i = z i - 2 * (y i + j * v i) := by
          rw [hz]
          simp
          ring
        rw [this]
        exact dvd_sub h (dvd_mul_right 2 _)
      have h1 := card_odd_le z
      have h2 := Finset.card_le_card hodd'
      rw [hzz] at h1
      omega
  · rintro ⟨y, ⟨⟨hy, hyy⟩, t, ht⟩, rfl⟩
    refine ⟨AddSubgroup.mem_sup_left ⟨mem_latA.2 ⟨y, hy, rfl⟩, t, ?_⟩, ?_⟩
    · rw [toQ_dot, ht]
      push_cast
      ring
    · rw [halfDot_toQ, hyy]
      norm_num

/-- **`r(1)` of the neighbour is a filtered list**, given the roots of `latA gen` as a list `R`. -/
theorem nbr_roots {v : Fin 24 → ℤ} (hv : v ∈ constrA gen) (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t)
    (hodd : 17 ≤ (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card) (R : List (Fin 24 → ℤ)) (hnd : R.Nodup)
    (hRe : {y : Fin 24 → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4} = {y | y ∈ R}) :
    rL (nbVN (latA gen) 2 (toQ 24 v)) 1 = (R.filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ v)).length := by
  rw [rL, nbr_shell_one hv hvv hodd, Set.ncard_image_of_injective _ toQ_injective]
  have : {y | (y ∈ constrA gen ∧ y ⬝ᵥ y = 4) ∧ (4 : ℤ) ∣ y ⬝ᵥ v} =
      (((R.filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ v)).toFinset : Finset (Fin 24 → ℤ)) : Set (Fin 24 → ℤ)) := by
    ext y
    have h := Set.ext_iff.1 hRe y
    simp only [Set.mem_setOf_eq] at h
    simp only [Set.mem_setOf_eq, List.coe_toFinset, List.mem_filter, decide_eq_true_eq, h]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnd.filter _)]

/-- `v` is admissible for a 2-step from `latA gen`. -/
theorem nbr_adm {v : Fin 24 → ℤ} (hv : v ∈ constrA gen) (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t) {i0 : Fin 24}
    (hi0 : ¬ (2 : ℤ) ∣ v i0) : AdmVN (latA gen) 2 (toQ 24 v) := by
  obtain ⟨t, ht⟩ := hvv
  refine ⟨mem_latA.2 ⟨v, hv, rfl⟩, fun h => ?_, t, ?_⟩
  · obtain ⟨y, -, hy⟩ := mem_latA.1 h
    have := congrFun hy i0
    simp only [toQ_apply, Pi.smul_apply, smul_eq_mul] at this
    apply hi0
    refine ⟨y i0, ?_⟩
    have h' : ((v i0 : ℤ) : ℚ) = ((2 * y i0 : ℤ) : ℚ) := by push_cast; rw [this]; push_cast; ring
    exact_mod_cast h'
  · rw [toQ_dot, ht]
    push_cast
    ring

/-- **The neighbour is even unimodular.** -/
theorem nbr_goodLat (hA : GoodLatN (latA gen)) {v : Fin 24 → ℤ} (hv : v ∈ constrA gen)
    (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t) {i0 : Fin 24} (hi0 : ¬ (2 : ℤ) ∣ v i0) :
    GoodLatN (nbVN (latA gen) 2 (toQ 24 v)) :=
  goodLatN_nbVN hA Nat.prime_two (nbr_adm hv hvv hi0)

/-- **The step, plus the plane**: the map `nbrIso` of the step along `v` with dual `2e_{i₀}` (`v_{i₀}` odd) carries
`nbVN (latA gen) 2 v ⊕ U` onto `latA gen ⊕ U` and keeps the form; so the neighbour and `latA gen` are one lattice at
rank 26. -/
theorem nbr_plane (hA : GoodLatN (latA gen)) {v : Fin 24 → ℤ} (hv : v ∈ constrA gen)
    (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t) {i0 : Fin 24} (hi0 : ¬ (2 : ℤ) ∣ v i0) :
    (plusU (nbVN (latA gen) 2 (toQ 24 v))).map
        (nbrIso (halfDot 24) 2 (toQ 24 v) (toQ 24 (twoVec i0 true))).toAddMonoidHom = plusU (latA gen) ∧
      IsIsomU (halfDot 24) (nbVN (latA gen) 2 (toQ 24 v)) (latA gen) := by
  obtain ⟨t, ht⟩ := hvv
  obtain ⟨s, hs⟩ : ∃ s : ℤ, v i0 = 2 * s + 1 := by
    rcases Int.even_or_odd' (v i0) with ⟨s, h | h⟩
    · exact absurd ⟨s, h⟩ hi0
    · exact ⟨s, h⟩
  have htwo : toQ 24 (twoVec i0 true) ∈ latA gen :=
    mem_latA.2 ⟨_, show redN 24 _ ∈ rowCode gen by rw [redN_twoVec]; exact Submodule.zero_mem _, rfl⟩
  have hyv : halfDot 24 (toQ 24 (twoVec i0 true)) (toQ 24 v) = 1 + ((2 : ℕ) : ℚ) * ((s : ℤ) : ℚ) := by
    rw [halfDot_toQ, dotProduct, Finset.sum_eq_single i0 (fun j _ hj => by simp [twoVec, hj]) (by simp)]
    simp only [twoVec, if_true]
    rw [hs]
    push_cast
    ring
  have hvv' : halfDot 24 (toQ 24 v) (toQ 24 v) = 2 * ((2 : ℕ) : ℚ) ^ 2 * ((t : ℤ) : ℚ) := by
    rw [halfDot_toQ, ht]
    push_cast
    ring
  have m1 := map_nbrIso (halfDot_symm 24) hA.isIntegral hA.isEven two_ne_zero (mem_latA.2 ⟨v, hv, rfl⟩) htwo hyv hvv'
  rw [← nbVN_eq_kneserL', Nat.cast_ofNat] at m1
  exact ⟨m1, ⟨_, formU_nbrIso _ (halfDot_symm 24) two_ne_zero _ _, m1⟩⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.length_rootList
#print axioms RH.NiemeierClasses.redN_twoVec
#print axioms RH.NiemeierClasses.redN_signVec
#print axioms RH.NiemeierClasses.twoVec_dot
#print axioms RH.NiemeierClasses.rootList_mem
#print axioms RH.NiemeierClasses.constrA_roots_eq
#print axioms RH.NiemeierClasses.card_odd_le
#print axioms RH.NiemeierClasses.nbr_shell_one
#print axioms RH.NiemeierClasses.nbr_roots
#print axioms RH.NiemeierClasses.nbr_adm
#print axioms RH.NiemeierClasses.nbr_goodLat
#print axioms RH.NiemeierClasses.nbr_plane
