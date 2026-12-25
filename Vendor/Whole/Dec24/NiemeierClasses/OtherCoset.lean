import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.CodeRoots

/-!
# The roots of a 2-neighbour of a code lattice along a vector with twelve odd coordinates

Tom, 2026-12-24 (the Niemeier job). `CodeRoots.lean` counts the roots of `nbVN (latA gen) 2 v` when `v` has at least 17 odd
coordinates: the coset `v/2 + M` then holds none. Here `v` has exactly twelve odd coordinates, and the coset does hold roots:
`z = 2x` is `±1` on the odd set, and on the even set it is `0` but for one `±2`.

* `rootList_nodup`, `signVec_norm`: the list `rootList W` has no repeats and its signed words have norm 4, from a small check
  on each mask of `W` (`OkWord`); no comparison of vectors.
* `zOf`, `cosetSet_eq`: the roots `z` of the coset are the vectors `zOf v w b`, for `w` a codeword that differs from `v/2`
  in exactly one even place (`OnePlace`), `b` a sign.
* `cosetSet_ncard`: so there are `2 #{w ∈ C : OnePlace v w}` of them, a filter over the coefficient masks.
* **`nbr_roots_twelve`**: `r(1)` of the neighbour is the filtered list of the roots of `latA gen`, plus that number.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.PlaneJoins

/-! ## 1. The root list has no repeats -/

/-- A weight-4 mask below `2²⁴`, whose bits are numbered `0, 1, 2, 3` by `popCount`. -/
def OkWord (m : ℕ) : Prop := m < 2 ^ 24 ∧ popCount 24 m = 4 ∧ ∀ r < 4, ∃ i : Fin 24, m.testBit i = true ∧ popCount i m = r

instance (m : ℕ) : Decidable (OkWord m) := by unfold OkWord; infer_instance

theorem signVec_norm {m : ℕ} (hm : OkWord m) (s : ℕ) : signVec m s ⬝ᵥ signVec m s = 4 := by
  have h : ∀ i, signVec m s i * signVec m s i = if maskWord 24 m i ≠ 0 then 1 else 0 := by
    intro i
    simp only [signVec, maskWord, bitZ]
    split_ifs <;> simp_all
  rw [dotProduct, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have := wt_maskWord 24 m
  rw [hm.2.1, RH.CodeLadder.wt] at this
  rw [this]
  rfl

theorem signVec_ne_zero_iff (m s : ℕ) (i : Fin 24) : signVec m s i ≠ 0 ↔ m.testBit i = true := by
  simp only [signVec]
  split_ifs <;> simp_all

theorem signVec_inj {m m' s s' : ℕ} (hm : OkWord m) (hm' : OkWord m') (hs : s < 16) (hs' : s' < 16)
    (h : signVec m s = signVec m' s') : m = m' ∧ s = s' := by
  have hmm : m = m' := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < 24
    · have := (signVec_ne_zero_iff m s ⟨i, hi⟩).symm.trans ((not_congr (by rw [h])).trans (signVec_ne_zero_iff m' s' ⟨i, hi⟩))
      exact Bool.eq_iff_iff.2 this
    · have hle : 2 ^ 24 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (hm.1.trans_le hle), Nat.testBit_lt_two_pow (hm'.1.trans_le hle)]
  subst hmm
  refine ⟨rfl, Nat.eq_of_testBit_eq fun r => ?_⟩
  by_cases hr : r < 4
  · obtain ⟨i, hi, hir⟩ := hm.2.2 r hr
    have := congrFun h i
    simp only [signVec, hi, if_true, hir] at this
    revert this
    cases s.testBit r <;> cases s'.testBit r <;> simp
  · have hle : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hs) hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hs') hle)]

theorem redN_eq_zero_iff_okWord {m : ℕ} (hm : OkWord m) (s : ℕ) : redN 24 (signVec m s) ≠ 0 := by
  rw [redN_signVec]
  intro h
  have := wt_maskWord 24 m
  rw [h, hm.2.1] at this
  simp [RH.CodeLadder.wt] at this

/-- **The root list has no repeats**, when `W` has none and its masks are good. -/
theorem rootList_nodup {W : List ℕ} (hW : ∀ m ∈ W, OkWord m) (hnd : W.Nodup) : (rootList W).Nodup := by
  refine List.Nodup.append ?_ ?_ ?_
  · refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      intro h
      have := congrFun h i
      simp [twoVec] at this
    · refine (List.nodup_finRange 24).imp ?_
      intro i j hij y hy hy'
      have h1 : y i ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [twoVec]
      apply h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl <;> simp [twoVec, hij]
  · refine List.nodup_flatMap.2 ⟨fun m hm => ?_, ?_⟩
    · refine List.Nodup.map_on (fun s hs s' hs' h => ?_) List.nodup_range
      exact (signVec_inj (hW m hm) (hW m hm) (List.mem_range.1 hs) (List.mem_range.1 hs') h).2
    · refine List.Pairwise.imp_of_mem ?_ hnd
      intro m m' hm hm' hne y hy hy'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      obtain ⟨s', hs', h⟩ := List.mem_map.1 hy'
      exact hne (signVec_inj (hW m hm) (hW m' hm') (List.mem_range.1 hs) (List.mem_range.1 hs') h.symm).1
  · intro y hy hy'
    obtain ⟨m, hm, h'⟩ := List.mem_flatMap.1 hy'
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 h'
    apply redN_eq_zero_iff_okWord (hW m hm) s
    obtain ⟨i, -, h⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rw [h, redN_twoVec]

/-! ## 2. The other coset -/

/-- `v/2` off the odd set, mod 2. -/
def halfRed (v : Fin 24 → ℤ) (i : Fin 24) : ZMod 2 := ((v i / 2 : ℤ) : ZMod 2)

/-- The even places where `w` differs from `v/2`. -/
def offPlaces (v : Fin 24 → ℤ) (w : Fin 24 → ZMod 2) : Finset (Fin 24) :=
  Finset.univ.filter fun i => (2 : ℤ) ∣ v i ∧ w i ≠ halfRed v i

/-- `w` differs from `v/2` in exactly one even place. -/
def OnePlace (v : Fin 24 → ℤ) (w : Fin 24 → ZMod 2) : Prop := (offPlaces v w).card = 1

instance (v : Fin 24 → ℤ) : DecidablePred (OnePlace v) := fun w => by unfold OnePlace; infer_instance

/-- The root of the coset (times 2) of the word `w` and the sign `b`. -/
def zOf (v : Fin 24 → ℤ) (w : Fin 24 → ZMod 2) (b : Bool) : Fin 24 → ℤ := fun i =>
  if (2 : ℤ) ∣ v i then (if w i = halfRed v i then 0 else if b then 2 else -2)
  else (if w i = halfRed v i then 1 else -1)

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem int_zmod2_eq_iff (a b : ℤ) : ((a : ZMod 2) = (b : ZMod 2)) ↔ (2 : ℤ) ∣ a - b := by
  rw [← sub_eq_zero, ← Int.cast_sub]
  exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2

/-- `y` with `z = 2y + v`, coordinate by coordinate: the residue of `yᵢ` and `zᵢ` against `vᵢ/2`. -/
theorem red_eq_iff_even {a y : ℤ} (ha : (2 : ℤ) ∣ a) : ((y : ZMod 2) = ((a / 2 : ℤ) : ZMod 2)) ↔ (4 : ℤ) ∣ 2 * y + a := by
  rw [int_zmod2_eq_iff]
  omega

theorem red_eq_iff_odd {a y : ℤ} (ha : ¬ (2 : ℤ) ∣ a) :
    ((y : ZMod 2) = ((a / 2 : ℤ) : ZMod 2)) ↔ (4 : ℤ) ∣ 2 * y + a - 1 := by
  rw [int_zmod2_eq_iff]
  omega

/-- The vectors `z = 2x` of norm 16 of the other coset. -/
def cosetSet {k : ℕ} (gen : Matrix (Fin k) (Fin 24) (ZMod 2)) (v : Fin 24 → ℤ) : Set (Fin 24 → ℤ) :=
  {z | z ⬝ᵥ z = 16 ∧ ∃ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ v ∧ z = 2 • y + v}

/-- `zOf v w b = 2y + v` with `y` a lift of `w`. -/
theorem zOf_lift (v : Fin 24 → ℤ) (w : Fin 24 → ZMod 2) (b : Bool) :
    ∃ y : Fin 24 → ℤ, zOf v w b = 2 • y + v ∧ redN 24 y = w := by
  have h : ∀ i, ∃ y : ℤ, zOf v w b i = 2 * y + v i ∧ (y : ZMod 2) = w i := by
    intro i
    have hd : (2 : ℤ) ∣ zOf v w b i - v i := by
      simp only [zOf]
      split_ifs <;> omega
    obtain ⟨y, hy⟩ := hd
    refine ⟨y, by omega, ?_⟩
    by_cases hv : (2 : ℤ) ∣ v i
    · have hi := red_eq_iff_even (y := y) hv
      by_cases hw : w i = halfRed v i
      · rw [hw, halfRed, hi]
        simp only [zOf, hv, hw, if_true] at hy
        omega
      · have hne : ¬ ((y : ZMod 2) = ((v i / 2 : ℤ) : ZMod 2)) := by
          rw [hi]
          simp only [zOf, hv, hw, if_true, if_false] at hy
          split_ifs at hy <;> omega
        change ¬ w i = ((v i / 2 : ℤ) : ZMod 2) at hw
        rcases zmod2_cases (y : ZMod 2) with h1 | h1 <;> rcases zmod2_cases (w i) with h2 | h2 <;>
          rcases zmod2_cases ((v i / 2 : ℤ) : ZMod 2) with h3 | h3 <;> simp_all
    · have hi := red_eq_iff_odd (y := y) hv
      by_cases hw : w i = halfRed v i
      · rw [hw, halfRed, hi]
        simp only [zOf, hv, hw, if_true, if_false] at hy
        omega
      · have hne : ¬ ((y : ZMod 2) = ((v i / 2 : ℤ) : ZMod 2)) := by
          rw [hi]
          simp only [zOf, hv, hw, if_false] at hy
          omega
        change ¬ w i = ((v i / 2 : ℤ) : ZMod 2) at hw
        rcases zmod2_cases (y : ZMod 2) with h1 | h1 <;> rcases zmod2_cases (w i) with h2 | h2 <;>
          rcases zmod2_cases ((v i / 2 : ℤ) : ZMod 2) with h3 | h3 <;> simp_all
  choose y hy hy' using h
  refine ⟨y, ?_, ?_⟩
  · funext i
    rw [hy i]
    simp
  · funext i
    rw [redN_apply, hy' i]

/-- The norm of `zOf`: twelve odd places and one `±2`. -/
theorem zOf_norm {v : Fin 24 → ℤ} (hodd : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card = 12)
    {w : Fin 24 → ZMod 2} (hw : OnePlace v w) (b : Bool) : zOf v w b ⬝ᵥ zOf v w b = 16 := by
  have h : ∀ i, zOf v w b i * zOf v w b i =
      (if ¬ (2 : ℤ) ∣ v i then 1 else 0) + (if (2 : ℤ) ∣ v i ∧ w i ≠ halfRed v i then 4 else 0) := by
    intro i
    by_cases h1 : (2 : ℤ) ∣ v i <;> by_cases h2 : w i = halfRed v i <;> cases b <;> simp [zOf, h1, h2]
  rw [dotProduct, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, hodd]
  have : (Finset.univ.filter fun i => (2 : ℤ) ∣ v i ∧ w i ≠ halfRed v i).card = 1 := hw
  rw [this]
  norm_num

/-- **A vector of norm 16 of the coset is a `zOf`.** -/
theorem eq_zOf {v y : Fin 24 → ℤ} (hodd : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card = 12)
    (hz : (2 • y + v) ⬝ᵥ (2 • y + v) = 16) : OnePlace v (redN 24 y) ∧ ∃ b, 2 • y + v = zOf v (redN 24 y) b := by
  set z : Fin 24 → ℤ := 2 • y + v with hzdef
  have hzi : ∀ i, z i = 2 * y i + v i := fun i => by simp [hzdef]
  set O := Finset.univ.filter fun i : Fin 24 => ¬ (2 : ℤ) ∣ v i with hO
  set E := Finset.univ.filter fun i : Fin 24 => (2 : ℤ) ∣ v i with hE
  have hsplit : ∑ i ∈ E, z i * z i + ∑ i ∈ O, z i * z i = 16 := by
    rw [← hz, dotProduct]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hO1 : ∀ i ∈ O, 1 ≤ z i * z i := fun i hi => by
    have h := (Finset.mem_filter.1 hi).2
    have : z i ≠ 0 := by rw [hzi]; omega
    have := mul_self_pos.2 this
    omega
  have hE0 : ∀ i ∈ E, 0 ≤ z i * z i := fun i _ => mul_self_nonneg _
  have hOs : (12 : ℤ) ≤ ∑ i ∈ O, z i * z i := by
    have := Finset.sum_le_sum hO1
    rw [Finset.sum_const, hodd] at this
    simpa using this
  -- on the odd set `z = ±1`
  have hOone : ∀ i ∈ O, z i * z i = 1 := by
    intro i hi
    by_contra hne
    have hzo : ¬ (2 : ℤ) ∣ z i := by
      have h := (Finset.mem_filter.1 hi).2
      rw [hzi]; omega
    have h9 : 9 ≤ z i * z i := by
      have h1 : z i ≠ 1 := fun h => hne (by rw [h]; norm_num)
      have h2 : z i ≠ -1 := fun h => hne (by rw [h]; norm_num)
      rcases le_or_gt (z i) 0 with h | h
      · have : z i ≤ -3 := by omega
        nlinarith
      · have : 3 ≤ z i := by omega
        nlinarith
    have h1 := Finset.add_sum_erase O (fun i => z i * z i) hi
    have h2 : (11 : ℤ) ≤ ∑ j ∈ O.erase i, z j * z j := by
      have := Finset.sum_le_sum fun j (hj : j ∈ O.erase i) => hO1 j (Finset.mem_of_mem_erase hj)
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hodd] at this
      simpa using this
    have h3 := Finset.sum_nonneg hE0
    omega
  have hOsum : ∑ i ∈ O, z i * z i = 12 := by
    rw [Finset.sum_congr rfl hOone, Finset.sum_const, hodd]
    norm_num
  have hEsum : ∑ i ∈ E, z i * z i = 4 := by omega
  -- on the even set, exactly one `±2`
  have hEeven : ∀ i ∈ E, z i ≠ 0 → 4 ≤ z i * z i := by
    intro i hi hne
    have h := (Finset.mem_filter.1 hi).2
    have h2 : (2 : ℤ) ∣ z i := by rw [hzi]; omega
    obtain ⟨t, ht⟩ := h2
    have : t ≠ 0 := by rintro rfl; exact hne (by rw [ht]; rfl)
    have := mul_self_pos.2 this
    rw [ht]
    nlinarith
  obtain ⟨j, hjE, hj0⟩ : ∃ j ∈ E, z j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun i hi => by rw [hcon i hi]; rfl] at hEsum
    norm_num at hEsum
  have hrest : z j * z j = 4 ∧ ∀ i ∈ E, i ≠ j → z i = 0 := by
    have h1 := Finset.add_sum_erase E (fun i => z i * z i) hjE
    have h2 : 0 ≤ ∑ i ∈ E.erase j, z i * z i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h3 := hEeven j hjE hj0
    refine ⟨by omega, fun i hi hij => ?_⟩
    have h4 : ∑ i ∈ E.erase j, z i * z i = 0 := by omega
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (z i)).1 h4 i (Finset.mem_erase.2 ⟨hij, hi⟩)
    exact mul_self_eq_zero.1 this
  have hj2 : z j = 2 ∨ z j = -2 := by
    have : (z j - 2) * (z j + 2) = 0 := by linarith [hrest.1]
    rcases mul_eq_zero.1 this with h | h
    · left; omega
    · right; omega
  have hred : ∀ i, (redN 24 y i = halfRed v i ↔ if (2 : ℤ) ∣ v i then (4 : ℤ) ∣ z i else (4 : ℤ) ∣ z i - 1) := by
    intro i
    rw [redN_apply, halfRed, hzi]
    split_ifs with h
    · exact red_eq_iff_even h
    · exact red_eq_iff_odd h
  have hoff : offPlaces v (redN 24 y) = {j} := by
    ext i
    simp only [offPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hij
      apply h2
      rw [hred i, if_pos h1, hrest.2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩) hij]
      exact dvd_zero _
    · rintro rfl
      have h1 := (Finset.mem_filter.1 hjE).2
      refine ⟨h1, ?_⟩
      rw [Ne, hred i, if_pos h1]
      omega
  refine ⟨by rw [OnePlace, hoff, Finset.card_singleton], decide (z j = 2), ?_⟩
  funext i
  by_cases h1 : (2 : ℤ) ∣ v i
  · by_cases hij : i = j
    · subst hij
      have h2 : ¬ redN 24 y i = halfRed v i := by
        rw [hred i, if_pos h1]
        omega
      simp only [zOf, if_pos h1, if_neg h2, decide_eq_true_eq]
      split_ifs <;> omega
    · have h0 := hrest.2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩) hij
      have h2 : redN 24 y i = halfRed v i := by
        rw [hred i, if_pos h1, h0]
        exact dvd_zero _
      simp only [zOf, if_pos h1, if_pos h2, h0]
  · have h2 := hOone i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    have h3 : z i = 1 ∨ z i = -1 := by
      have : (z i - 1) * (z i + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · left; omega
      · right; omega
    simp only [zOf, if_neg h1]
    by_cases h4 : redN 24 y i = halfRed v i
    · rw [if_pos h4]
      rw [hred i, if_neg h1] at h4
      omega
    · rw [if_neg h4]
      rw [hred i, if_neg h1] at h4
      omega

/-- `zOf` determines the word and the sign. -/
theorem zOf_inj {v : Fin 24 → ℤ} {w w' : Fin 24 → ZMod 2} {b b' : Bool} (hw : OnePlace v w)
    (h : zOf v w b = zOf v w' b') : w = w' ∧ b = b' := by
  have hww : ∀ i, (w i = halfRed v i ↔ w' i = halfRed v i) := by
    intro i
    have := congrFun h i
    simp only [zOf] at this
    by_cases h1 : w i = halfRed v i <;> by_cases h2 : w' i = halfRed v i <;> simp only [h1, h2, if_true, if_false] at this ⊢
    · split_ifs at this <;> omega
    · split_ifs at this <;> omega
  refine ⟨funext fun i => ?_, ?_⟩
  · have := hww i
    rcases zmod2_cases (w i) with h1 | h1 <;> rcases zmod2_cases (w' i) with h2 | h2 <;>
      rcases zmod2_cases (halfRed v i) with h3 | h3 <;> simp_all
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hw
    have hj' : j ∈ offPlaces v w := by rw [hj]; exact Finset.mem_singleton_self j
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj'
    have h3 : ¬ w' j = halfRed v j := fun h' => h2 ((hww j).2 h')
    have := congrFun h j
    simp only [zOf, if_pos h1, if_neg h2, if_neg h3] at this
    cases b <;> cases b' <;> simp_all

variable {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)}

/-- **The coset's vectors of norm 16** are the `zOf v w b`, `w` a codeword with `OnePlace`. -/
theorem cosetSet_eq (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) {v : Fin 24 → ℤ} (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t)
    (hodd : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card = 12) :
    cosetSet gen v = (fun p : (Fin 24 → ZMod 2) × Bool => zOf v p.1 p.2) ''
      ({w | w ∈ rowCode gen ∧ OnePlace v w} ×ˢ Set.univ) := by
  obtain ⟨t, ht⟩ := hvv
  ext z
  constructor
  · rintro ⟨hz, y, hy, -, rfl⟩
    obtain ⟨h1, b, h2⟩ := eq_zOf hodd hz
    exact ⟨(redN 24 y, b), ⟨⟨hy, h1⟩, trivial⟩, h2.symm⟩
  · rintro ⟨⟨w, b⟩, ⟨⟨hw, h1⟩, -⟩, rfl⟩
    obtain ⟨y, hy, hyw⟩ := zOf_lift v w b
    have hyA : y ∈ constrA gen := show redN 24 y ∈ rowCode gen by rw [hyw]; exact hw
    have hn := zOf_norm hodd h1 b
    refine ⟨hn, y, hyA, ?_, hy⟩
    obtain ⟨s, hs⟩ := constrA_even_of_doublyEven _ hd hyA
    rw [hy] at hn
    have : (2 • y + v) ⬝ᵥ (2 • y + v) = 4 * (y ⬝ᵥ y) + 4 * (y ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [two_nsmul, add_dotProduct, dotProduct_add, dotProduct_comm v y]
      ring
    rw [this, ht] at hn
    omega

/-- **Their number**: twice the number of codewords with `OnePlace`. -/
theorem cosetSet_ncard (hinj : Function.Injective fun u => u ᵥ* gen) (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) {v : Fin 24 → ℤ}
    (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t) (hodd : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card = 12) :
    (cosetSet gen v).ncard = 2 * (Finset.univ.filter fun u : Fin k → ZMod 2 => OnePlace v (u ᵥ* gen)).card := by
  rw [cosetSet_eq hd hvv hodd, Set.InjOn.ncard_image, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]
  · congr 1
    rw [← Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨hw, h1⟩
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hw
      exact ⟨u, h1, rfl⟩
    · rintro ⟨u, h1, rfl⟩
      exact ⟨LinearMap.mem_range.2 ⟨u, rfl⟩, h1⟩
  · rintro ⟨w, b⟩ ⟨⟨-, h1⟩, -⟩ ⟨w', b'⟩ - h
    obtain ⟨e1, e2⟩ := zOf_inj h1 h
    exact Prod.ext e1 e2

/-! ## 3. The shell of the neighbour -/

/-- **The roots of the neighbour**: those of `latA gen` with `4 ∣ y · v`, and the halves of `cosetSet`. -/
theorem nbr_shell_two {v : Fin 24 → ℤ} (hv : v ∈ constrA gen) (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t) :
    shellL (nbVN (latA gen) 2 (toQ 24 v)) 1 =
      toQ 24 '' {y | (y ∈ constrA gen ∧ y ⬝ᵥ y = 4) ∧ (4 : ℤ) ∣ y ⬝ᵥ v} ∪
        (fun z => (2 : ℚ)⁻¹ • toQ 24 z) '' cosetSet gen v := by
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
    · left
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
    · right
      have hmem : y + j • v ∈ constrA gen := add_mem hy (AddSubgroup.zsmul_mem _ hv j)
      have h2x : (2 : ℚ) • (toQ 24 y + (2 * j + 1 : ℤ) • ((2 : ℕ) : ℚ)⁻¹ • toQ 24 v) = toQ 24 (2 • (y + j • v) + v) := by
        funext i
        simp [toQ_apply, smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
        ring
      refine ⟨2 • (y + j • v) + v, ⟨?_, y + j • v, hmem, ⟨t + 4 * j * tv, ?_⟩, rfl⟩, ?_⟩
      · have h1 : halfDot 24 (toQ 24 (2 • (y + j • v) + v)) (toQ 24 (2 • (y + j • v) + v)) = 4 * 2 := by
          rw [← h2x]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hxx]
          norm_num
        rw [halfDot_toQ] at h1
        have : (((2 • (y + j • v) + v) ⬝ᵥ (2 • (y + j • v) + v) : ℤ) : ℚ) = ((16 : ℤ) : ℚ) := by push_cast at h1 ⊢; linarith
        exact_mod_cast this
      · rw [add_dotProduct, smul_dotProduct, hyv, htv, smul_eq_mul]
        ring
      · simp only
        rw [← h2x, smul_smul]
        norm_num
  · rintro (⟨y, ⟨⟨hy, hyy⟩, t, ht⟩, rfl⟩ | ⟨z, ⟨hz, y, hy, ⟨t, ht⟩, rfl⟩, rfl⟩)
    · refine ⟨AddSubgroup.mem_sup_left ⟨mem_latA.2 ⟨y, hy, rfl⟩, t, ?_⟩, ?_⟩
      · rw [toQ_dot, ht]
        push_cast
        ring
      · rw [halfDot_toQ, hyy]
        norm_num
    · refine ⟨mem_nbVN.2 ⟨toQ 24 y, ⟨mem_latA.2 ⟨y, hy, rfl⟩, t, ?_⟩, 1, ?_⟩, ?_⟩
      · rw [toQ_dot, ht]
        push_cast
        ring
      · funext i
        simp [toQ_apply, smul_eq_mul]
        ring
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [halfDot_toQ, hz]
        norm_num

/-- **`r(1)` of the neighbour along `v` with twelve odd coordinates.** -/
theorem nbr_roots_twelve (hinj : Function.Injective fun u => u ᵥ* gen) (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w)
    {v : Fin 24 → ℤ} (hv : v ∈ constrA gen) (hvv : ∃ t : ℤ, v ⬝ᵥ v = 16 * t)
    (hodd : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card = 12) (R : List (Fin 24 → ℤ)) (hnd : R.Nodup)
    (hRe : {y : Fin 24 → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4} = {y | y ∈ R}) :
    rL (nbVN (latA gen) 2 (toQ 24 v)) 1 = (R.filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ v)).length +
      2 * (Finset.univ.filter fun u : Fin k → ZMod 2 => OnePlace v (u ᵥ* gen)).card := by
  have hhalf : Function.Injective fun z : Fin 24 → ℤ => (2 : ℚ)⁻¹ • toQ 24 z := fun a b h =>
    toQ_injective (smul_right_injective _ (by norm_num : (2 : ℚ)⁻¹ ≠ 0) h)
  have hset : {y | (y ∈ constrA gen ∧ y ⬝ᵥ y = 4) ∧ (4 : ℤ) ∣ y ⬝ᵥ v} =
      (((R.filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ v)).toFinset : Finset (Fin 24 → ℤ)) : Set (Fin 24 → ℤ)) := by
    ext y
    have h := Set.ext_iff.1 hRe y
    simp only [Set.mem_ofPred_eq] at h
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, decide_eq_true_eq, h]
  have hfin : (cosetSet gen v).Finite := by
    rw [cosetSet_eq hd hvv hodd]
    exact (Set.toFinite _).image _
  obtain ⟨i0, hi0⟩ : ∃ i0, ¬ (2 : ℤ) ∣ v i0 := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [hodd]; norm_num : 0 < (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card)
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  rw [rL, nbr_shell_two hv hvv, Set.ncard_union_eq ?_ ?_ (hfin.image _), Set.ncard_image_of_injective _ toQ_injective,
    Set.ncard_image_of_injective _ hhalf, cosetSet_ncard hinj hd hvv hodd, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hnd.filter _)]
  · rw [Set.disjoint_left]
    rintro x ⟨y, -, rfl⟩ ⟨z, ⟨-, y', -, -, rfl⟩, h⟩
    apply hi0
    have := congrFun h i0
    simp only [Pi.smul_apply, toQ_apply, smul_eq_mul, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply] at this
    refine ⟨y i0 - y' i0, ?_⟩
    have h' : ((v i0 : ℤ) : ℚ) = ((2 * (y i0 - y' i0) : ℤ) : ℚ) := by
      push_cast at this ⊢
      simp at this
      linarith
    exact_mod_cast h'
  · rw [hset]
    exact (Finset.finite_toSet _).image _

/-! ## 4. The count over the coefficient masks -/

/-- `OnePlace` of a mask word, read on bits: `off` marks the even places, `half` the bits of `v/2` there. -/
theorem onePlace_mask {v : Fin 24 → ℤ} {off half : ℕ} (h1 : ∀ i : Fin 24, (off.testBit i = true ↔ (2 : ℤ) ∣ v i))
    (h2 : ∀ i : Fin 24, (2 : ℤ) ∣ v i → bitZ half i = halfRed v i) (m : ℕ) :
    OnePlace v (maskWord 24 m) ↔ popCount 24 ((m ^^^ half) &&& off) = 1 := by
  rw [OnePlace, ← wt_maskWord, RH.CodeLadder.wt]
  have : offPlaces v (maskWord 24 m) = Finset.univ.filter fun i => maskWord 24 ((m ^^^ half) &&& off) i ≠ 0 := by
    ext i
    simp only [offPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (2 : ℤ) ∣ v i
    · have h3 := (h1 i).2 h
      rw [← h2 i h]
      simp only [maskWord, bitZ, Nat.testBit_and, Nat.testBit_xor, h3, Bool.and_true, h, true_and]
      cases m.testBit i <;> cases half.testBit i <;> simp
    · have h3 : off.testBit i = false := by
        rw [Bool.eq_false_iff, Ne, h1 i]
        exact h
      simp [maskWord, bitZ, Nat.testBit_and, h3, h]
  rw [this]

theorem onePlace_count {g : Fin k → ℕ} {v : Fin 24 → ℤ} {off half : ℕ}
    (h1 : ∀ i : Fin 24, (off.testBit i = true ↔ (2 : ℤ) ∣ v i))
    (h2 : ∀ i : Fin 24, (2 : ℤ) ∣ v i → bitZ half i = halfRed v i) :
    (Finset.univ.filter fun u : Fin k → ZMod 2 => OnePlace v (u ᵥ* maskGen 24 g)).card =
      ((Finset.range (2 ^ k)).filter fun c => popCount 24 ((spanMask k g c ^^^ half) &&& off) = 1).card := by
  rw [card_filter_maskGen 24 g (OnePlace v)]
  simp only [onePlace_mask h1 h2]

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.signVec_norm
#print axioms RH.NiemeierClasses.signVec_inj
#print axioms RH.NiemeierClasses.rootList_nodup
#print axioms RH.NiemeierClasses.zOf_lift
#print axioms RH.NiemeierClasses.zOf_norm
#print axioms RH.NiemeierClasses.eq_zOf
#print axioms RH.NiemeierClasses.zOf_inj
#print axioms RH.NiemeierClasses.cosetSet_eq
#print axioms RH.NiemeierClasses.cosetSet_ncard
#print axioms RH.NiemeierClasses.nbr_shell_two
#print axioms RH.NiemeierClasses.nbr_roots_twelve
#print axioms RH.NiemeierClasses.onePlace_mask
#print axioms RH.NiemeierClasses.onePlace_count
