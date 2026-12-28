import Vendor.Whole.Dec25.ToricCode.SeamWordQ
import Vendor.Whole.Dec25.ToricCode.OddSheets

/-!
# The odd sheets modulo a prime

`OddSheets.lean` has the sheets that block the twist by `-1`. Here the twist is by a centre element of prime order `q`: the
seam is a word with values in `ℤ/q`, and link fields change a word by the signed sum over the links of a face (`UndoesQ`).
A sheet is now the support of a codeword: a connected set `A` of faces that carries a word `c` of
`RH.CubeGlue.faceCode (ZMod q) L`, not zero exactly on `A`, whose pairing with the seam is not zero.

* **`exists_oddSheetQ_subset`**: if no link field undoes `w` on a set `S` of faces, `S` contains an odd sheet of `w`.
  `exists_oddSheetQ_of_codeword`: the half of it that needs no prime.
  `exists_undoesQ_iff`: a link field that undoes `w` on `S` exists exactly when `S` contains no odd sheet of `w`.
* **`sq_le_card_of_mem_oddSheetsQ`**: an odd sheet of the seam of any pair of directions at any place, with any value `u`,
  has at least `L²` faces. `plane_mem_oddSheetsQ`: for `u ≠ 0` every plane in the directions of the seam is one, with
  exactly `L²` faces.
* **`card_oddSheetsQ_plane_le`**, **`sum_oddSheetsQ_plane_le`**: the count from the seam. The base `sheetBase = 576` and the
  prefactor `L²` do not depend on `q`: the count is of the sets `A`, not of the words `c` on them.
* `mem_oddSheetsQ_plane_iff`: for `u ≠ 0` the odd sheets are the connected supports of the codewords with flux through the
  pair `r`. Neither the place of the seam nor the value `u` matters (`oddSheetsQ_plane_eq`).
* `oddSheetsQ_two`: for `q = 2` these are the odd sheets of `OddSheets.lean`.

What it stands on:
* Mathlib's `Submodule.exists_le_ker_of_notMem`, the separation of a vector from a subspace, in place of `perp_perp`: this
  is where `q` has to be prime.
* `mem_faceCode`, `wrap_cubes`, `wrap_plane`, `planeWord_mem` of `RH.CubeGlue`; `wrapAt_apply`, `wrapAt_eq_wrap`,
  `sq_le_weight`, `planeWord_weight` of `FaceDistance.lean`, all over any commutative ring.
* `card_conn_through_le`, `card_planeSeam`, `sum_pow_card_le` of `OddSheets.lean`.

Why it is here: it is the sheet half of the area law for a twist by a centre element of prime order, as `OddSheets.lean` is
for `-1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue Finset
open YangMills.Animals (Conn)

variable {L : ℕ} [NeZero L] {q : ℕ}

/-! ## 1. Codewords and their parts -/

omit [NeZero L] in
/-- A link that a face turns round is a link the face meets. -/
theorem meets_ne_zero_of_turnQ {p : Face L} {l : Link L} (h : ((RH.ColourGlue.turn p l : ℤ) : ZMod q) ≠ 0) :
    meets p l ≠ 0 := by
  intro h0
  refine h ?_
  have : RH.ColourGlue.turn p l = 0 := by
    unfold meets at h0
    unfold RH.ColourGlue.turn
    split_ifs at h0 ⊢ <;> omega
  rw [this, Int.cast_zero]

open Classical in
/-- The word `c` kept on `K` and zero elsewhere. -/
def keepOn (K : Finset (Face L)) (c : Face L → ZMod q) : Face L → ZMod q := fun p => if p ∈ K then c p else 0

omit [NeZero L] in
theorem keepOn_of_mem {K : Finset (Face L)} (c : Face L → ZMod q) {p : Face L} (h : p ∈ K) : keepOn K c p = c p :=
  if_pos h

omit [NeZero L] in
theorem keepOn_of_notMem {K : Finset (Face L)} (c : Face L → ZMod q) {p : Face L} (h : p ∉ K) : keepOn K c p = 0 :=
  if_neg h

/-- A codeword kept on a set `K` that contains every face of its support sharing a link with a face of `K` is a
codeword. -/
theorem keepOn_mem {c : Face L → ZMod q} (hc : c ∈ faceCode (ZMod q) L) {K : Finset (Face L)}
    (hK : ∀ p ∈ K, ∀ p', c p' ≠ 0 → LinkAdj p p' → p' ∈ K) : keepOn K c ∈ faceCode (ZMod q) L := by
  rw [mem_faceCode] at hc ⊢
  intro l
  by_cases h : ∃ p ∈ K, meets p l ≠ 0
  · obtain ⟨p, hp, hl⟩ := h
    rw [← hc l]
    refine Finset.sum_congr rfl fun p' _ => ?_
    by_cases h1 : ((RH.ColourGlue.turn p' l : ℤ) : ZMod q) = 0
    · rw [h1, zero_mul, zero_mul]
    · by_cases h2 : c p' = 0
      · simp [keepOn, h2]
      · rw [keepOn_of_mem c (hK p hp p' h2 ⟨l, hl, meets_ne_zero_of_turnQ h1⟩)]
  · push Not at h
    refine Finset.sum_eq_zero fun p' _ => ?_
    by_cases hp : p' ∈ K
    · have : ((RH.ColourGlue.turn p' l : ℤ) : ZMod q) = 0 := by
        by_contra h1
        exact meets_ne_zero_of_turnQ h1 (h p' hp)
      rw [this, zero_mul]
    · rw [keepOn_of_notMem c hp, mul_zero]

/-! ## 2. The odd sheets of a word modulo `q` -/

open Classical in
/-- The odd sheets of a word `w` modulo `q`: the sets of faces connected through shared links that are the support of a
codeword whose pairing with `w` is not zero. -/
def oddSheetsQ (w : Face L → ZMod q) : Finset (Finset (Face L)) :=
  univ.filter fun A => Conn LinkAdj A ∧
    ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 ↔ p ∈ A) ∧ ∑ p, w p * c p ≠ 0

theorem mem_oddSheetsQ {w : Face L → ZMod q} {A : Finset (Face L)} :
    A ∈ oddSheetsQ w ↔ Conn LinkAdj A ∧
      ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 ↔ p ∈ A) ∧ ∑ p, w p * c p ≠ 0 := by
  simp [oddSheetsQ]

/-- A codeword supported in `S` pairs to zero with every word that a link field undoes on `S`. -/
theorem sum_mul_eq_zero_of_undoesQ {w c : Face L → ZMod q} {z : Link L → ZMod q} {S : Finset (Face L)}
    (hz : UndoesQ w z S) (hc : c ∈ faceCode (ZMod q) L) (hS : ∀ p, c p ≠ 0 → p ∈ S) : ∑ p, w p * c p = 0 := by
  rw [mem_faceCode] at hc
  have h1 : ∀ p, w p * c p = ∑ l, z l * (((RH.ColourGlue.turn p l : ℤ) : ZMod q) * c p) := fun p => by
    by_cases hp : c p = 0
    · simp [hp]
    · rw [← hz p (hS p hp), Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => by rw [← Finset.mul_sum, hc l, mul_zero]

/-- **For `q = 2` these are the odd sheets of `OddSheets.lean`.** -/
theorem oddSheetsQ_two (w : Face L → ZMod 2) : oddSheetsQ w = oddSheetsOf w := by
  have h01 : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 := by decide
  ext A
  rw [mem_oddSheetsQ, mem_oddSheetsOf]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨c, hc, hA, hw⟩
    have e : ind A = c := by
      funext p
      by_cases hp : p ∈ A
      · rw [ind, if_pos hp, (h01 _).1 ((hA p).2 hp)]
      · rw [ind, if_neg hp]
        by_contra h
        exact hp ((hA p).1 (Ne.symm h))
    rw [← sum_mul_ind, e]
    exact ⟨hc, (h01 _).1 hw⟩
  · rintro ⟨hc, hw⟩
    refine ⟨ind A, hc, fun p => by simp [ind], ?_⟩
    rw [sum_mul_ind, hw]
    exact one_ne_zero

/-- **A codeword in `S` with nonzero pairing puts an odd sheet in `S`**, for any `q`. Take one with the fewest faces. The part of
it joined to one of its faces and the rest are both codewords, and one of the two has nonzero pairing. -/
theorem exists_oddSheetQ_of_codeword (w : Face L → ZMod q) (S : Finset (Face L))
    (h : ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 → p ∈ S) ∧ ∑ p, w p * c p ≠ 0) : ∃ A ∈ oddSheetsQ w, A ⊆ S := by
  classical
  obtain ⟨c₀, hc₀, hS₀, hw₀⟩ := h
  -- `G A`: the set `A` is the support of a codeword with nonzero pairing
  obtain ⟨G, hG⟩ : ∃ G : Finset (Face L) → Prop, ∀ A, G A ↔
      ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 ↔ p ∈ A) ∧ ∑ p, w p * c p ≠ 0 := ⟨_, fun _ => Iff.rfl⟩
  have hex : (S.powerset.filter G).Nonempty :=
    ⟨S.filter fun p => c₀ p ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      (hG _).2 ⟨c₀, hc₀, fun p => ⟨fun hp => Finset.mem_filter.2 ⟨hS₀ p hp, hp⟩, fun hp => (Finset.mem_filter.1 hp).2⟩,
        hw₀⟩⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (S.powerset.filter G) Finset.card hex
  have hAS : A ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1
  obtain ⟨c, hc, hcA, hw⟩ := (hG A).1 (Finset.mem_filter.1 hA).2
  have hmin' : ∀ B ⊆ A, ∀ c' ∈ faceCode (ZMod q) L, (∀ p, c' p ≠ 0 ↔ p ∈ B) → ∑ p, w p * c' p ≠ 0 → A.card ≤ B.card :=
    fun B hB c' h1 h2 h3 =>
      hmin B (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hB.trans hAS), (hG B).2 ⟨c', h1, h2, h3⟩⟩)
  clear hmin hex hG hA
  refine ⟨A, mem_oddSheetsQ.2 ⟨fun p hp p' hp' => ?_, c, hc, hcA, hw⟩, hAS⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Finset (Face L), ∀ a, a ∈ K ↔
      a ∈ A ∧ Relation.ReflTransGen (fun a b => LinkAdj a b ∧ a ∈ A ∧ b ∈ A) p a :=
    ⟨A.filter fun a => Relation.ReflTransGen (fun a b => LinkAdj a b ∧ a ∈ A ∧ b ∈ A) p a, fun a => Finset.mem_filter⟩
  have hKA : K ⊆ A := fun a ha => ((hKdef a).1 ha).1
  have hpK : p ∈ K := (hKdef p).2 ⟨hp, Relation.ReflTransGen.refl⟩
  have hKc : keepOn K c ∈ faceCode (ZMod q) L := keepOn_mem hc fun a ha b hb hab =>
    (hKdef b).2 ⟨(hcA b).1 hb, ((hKdef a).1 ha).2.tail ⟨hab, hKA ha, (hcA b).1 hb⟩⟩
  by_cases h1 : ∑ p, w p * keepOn K c p = 0
  · have hrest : ∑ p, w p * (c - keepOn K c) p ≠ 0 := by
      have e : ∑ p, w p * (c - keepOn K c) p = ∑ p, w p * c p - ∑ p, w p * keepOn K c p := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => mul_sub _ _ _
      rw [e, h1, sub_zero]
      exact hw
    have hs : ∀ a, (c - keepOn K c) a ≠ 0 ↔ a ∈ A \ K := fun a => by
      rw [Finset.mem_sdiff, ← hcA a, Pi.sub_apply]
      by_cases ha : a ∈ K
      · rw [keepOn_of_mem c ha, sub_self]
        exact ⟨fun h2 => absurd rfl h2, fun h2 => absurd ha h2.2⟩
      · rw [keepOn_of_notMem c ha, sub_zero]
        exact ⟨fun h2 => ⟨h2, ha⟩, fun h2 => h2.1⟩
    have h2 := hmin' (A \ K) Finset.sdiff_subset _ (Submodule.sub_mem _ hc hKc) hs hrest
    have hlt : (A \ K).card < A.card := Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs' =>
      (Finset.mem_sdiff.1 (hs' hp)).2 hpK⟩
    exact absurd h2 (not_le.2 hlt)
  · have hs : ∀ a, keepOn K c a ≠ 0 ↔ a ∈ K := fun a => by
      by_cases ha : a ∈ K
      · rw [keepOn_of_mem c ha]
        exact ⟨fun _ => ha, fun _ => (hcA a).2 (hKA ha)⟩
      · rw [keepOn_of_notMem c ha]
        exact ⟨fun h2 => absurd rfl h2, fun h2 => absurd h2 ha⟩
    have hKe : K = A := Finset.eq_of_subset_of_card_le hKA (hmin' K hKA _ hKc hs h1)
    rw [← hKe] at hp'
    exact ((hKdef p').1 hp').2

section Prime

variable [Fact q.Prime]

/-- If no link field undoes `w` on `S`, a codeword supported in `S` has a nonzero pairing with `w`: the words the link
fields reach on `S` are a subspace, and a linear form separates `w` from it. -/
theorem exists_codeword_of_not_undoesQ (w : Face L → ZMod q) (S : Finset (Face L))
    (h : ¬∃ z : Link L → ZMod q, UndoesQ w z S) :
    ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 → p ∈ S) ∧ ∑ p, w p * c p ≠ 0 := by
  classical
  let C : Submodule (ZMod q) (Face L → ZMod q) :=
    { carrier := {x | ∃ z : Link L → ZMod q, ∀ p ∈ S, x p = ∑ l, ((RH.ColourGlue.turn p l : ℤ) : ZMod q) * z l}
      zero_mem' := ⟨0, fun p _ => by simp⟩
      add_mem' := by
        rintro x y ⟨z, hz⟩ ⟨t, ht⟩
        exact ⟨z + t, fun p hp => by simp [hz p hp, ht p hp, mul_add, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro a x ⟨z, hz⟩
        exact ⟨a • z, fun p hp => by simp [hz p hp, Finset.mul_sum, mul_left_comm]⟩ }
  have hC : w ∉ C := by
    rintro ⟨z, hz⟩
    exact h ⟨z, fun p hp => (hz p hp).symm⟩
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hC
  set c : Face L → ZMod q := fun p => f (fun j => if p = j then 1 else 0) with hcdef
  have hfc : ∀ x, f x = ∑ p, x p * c p := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [smul_eq_mul, hcdef]
  have h0 : ∀ x ∈ C, ∑ p, x p * c p = 0 := fun x hx => by
    rw [← hfc]
    exact LinearMap.mem_ker.1 (hker hx)
  refine ⟨c, ?_, fun p hp => ?_, by rwa [← hfc]⟩
  · rw [mem_faceCode]
    intro l
    exact h0 (fun p => ((RH.ColourGlue.turn p l : ℤ) : ZMod q)) ⟨Pi.single l 1, fun p _ => by simp [Pi.single_apply]⟩
  · by_contra hn
    refine hp (LinearMap.mem_ker.1 (hker ⟨0, fun p' hp' => ?_⟩))
    have : p ≠ p' := fun e => hn (e ▸ hp')
    simp [this]

/-- **If no link field undoes the word `w` on `S`, then `S` contains an odd sheet of `w`.** -/
theorem exists_oddSheetQ_subset (w : Face L → ZMod q) (S : Finset (Face L))
    (h : ¬∃ z : Link L → ZMod q, UndoesQ w z S) : ∃ A ∈ oddSheetsQ w, A ⊆ S :=
  exists_oddSheetQ_of_codeword w S (exists_codeword_of_not_undoesQ w S h)

/-- **A link field that undoes `w` on `S` exists exactly when `S` contains no odd sheet of `w`.** -/
theorem exists_undoesQ_iff (w : Face L → ZMod q) (S : Finset (Face L)) :
    (∃ z : Link L → ZMod q, UndoesQ w z S) ↔ ∀ A ∈ oddSheetsQ w, ¬A ⊆ S := by
  constructor
  · rintro ⟨z, hz⟩ A hA hAS
    obtain ⟨-, c, hc, hcA, hw⟩ := mem_oddSheetsQ.1 hA
    exact hw (sum_mul_eq_zero_of_undoesQ hz hc fun p hp => hAS ((hcA p).1 hp))
  · intro h
    by_contra hn
    obtain ⟨A, hA, hAS⟩ := exists_oddSheetQ_subset w S hn
    exact h A hA hAS

end Prime

/-! ## 3. The seam of a pair of directions -/

/-- The pairing of a word with the seam of value `u` is `u` times its flux at the place of the seam. -/
theorem sum_planeSeamQ_mul (r : Pair) (a b : ZMod L) (u : ZMod q) (c : Face L → ZMod q) :
    ∑ p, planeSeamQ r a b u p * c p = u * wrapAt r a b c := by
  rw [wrapAt_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [planeSeamQ]
  · intro r' _ hr
    simp [planeSeamQ, hr]
  · simp

/-- On the code the pairing is `u` times 't Hooft's flux, whatever the place of the seam. -/
theorem sum_planeSeamQ_mul_eq_wrap (r : Pair) (a b : ZMod L) (u : ZMod q) {c : Face L → ZMod q}
    (hc : c ∈ faceCode (ZMod q) L) : ∑ p, planeSeamQ r a b u p * c p = u * wrap r c := by
  rw [sum_planeSeamQ_mul, wrapAt_eq_wrap r a b hc]

/-- **An odd sheet of the seam has at least `L²` faces.** -/
theorem sq_le_card_of_mem_oddSheetsQ {r : Pair} {a b : ZMod L} {u : ZMod q} {A : Finset (Face L)}
    (hA : A ∈ oddSheetsQ (planeSeamQ r a b u)) : L ^ 2 ≤ A.card := by
  obtain ⟨-, c, hc, hcA, hw⟩ := mem_oddSheetsQ.1 hA
  rw [sum_planeSeamQ_mul_eq_wrap r a b u hc] at hw
  have e : (univ.filter fun p => c p ≠ 0) = A := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcA]
  rw [← e]
  exact sq_le_weight hc fun hcub => hw (by rw [wrap_cubes r hcub, mul_zero])

/-- An odd sheet of the seam contains a face of the seam. -/
theorem exists_seam_face_of_mem_oddSheetsQ {r : Pair} {a b : ZMod L} {u : ZMod q} {A : Finset (Face L)}
    (hA : A ∈ oddSheetsQ (planeSeamQ r a b u)) : ∃ v ∈ univ.filter (fun p : Face L => planeSeam r a b p ≠ 0), v ∈ A := by
  obtain ⟨-, c, -, hcA, hw⟩ := mem_oddSheetsQ.1 hA
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => left_ne_zero_of_mul hv ?_⟩,
    (hcA v).1 (right_ne_zero_of_mul hv)⟩
  by_cases h : v.2 = r ∧ v.1 r.1.1 = a ∧ v.1 r.1.2 = b
  · rw [planeSeam, if_pos h] at h0
    exact absurd h0 one_ne_zero
  · exact if_neg h

/-- **The sheet count from the seam**: at most `L² · sheetBase^{n−1}` odd sheets of the seam have `n` faces, for every
`q` and every value `u`. -/
theorem card_oddSheetsQ_plane_le (r : Pair) (a b : ZMod L) (u : ZMod q) (n : ℕ) :
    ((oddSheetsQ (planeSeamQ r a b u)).filter fun A => A.card = n).card ≤ L ^ 2 * sheetBase ^ (n - 1) := by
  rw [← card_planeSeam r a b]
  exact card_conn_through_le _ _ (fun A hA => ⟨(mem_oddSheetsQ.1 hA).1, exists_seam_face_of_mem_oddSheetsQ hA⟩) n

/-- **The odd sheets of the seam against a small weight per face**, for every `q` and every value `u`. -/
theorem sum_oddSheetsQ_plane_le (r : Pair) (a b : ZMod L) (u : ZMod q) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : (sheetBase : ℝ) * ε ≤ 1 / 2) :
    ∑ A ∈ oddSheetsQ (planeSeamQ r a b u), ε ^ A.card ≤ (L : ℝ) ^ 2 * ((sheetBase : ℝ) * ε) ^ (L ^ 2) := by
  refine (sum_pow_card_le (fun A hA => sq_le_card_of_mem_oddSheetsQ hA) (card_oddSheetsQ_plane_le r a b u) h0 h).trans ?_
  have hr : 0 ≤ (sheetBase : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h0
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
  push_cast
  linarith [sq_nonneg (L : ℝ)]

section Prime

variable [Fact q.Prime]

/-- **For `u ≠ 0` the odd sheets of the seam are the connected supports of the codewords with flux through its pair of
directions.** -/
theorem mem_oddSheetsQ_plane_iff (r : Pair) (a b : ZMod L) {u : ZMod q} (hu : u ≠ 0) (A : Finset (Face L)) :
    A ∈ oddSheetsQ (planeSeamQ r a b u) ↔ Conn LinkAdj A ∧
      ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 ↔ p ∈ A) ∧ wrap r c ≠ 0 := by
  rw [mem_oddSheetsQ]
  refine and_congr_right fun _ => exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  rw [sum_planeSeamQ_mul_eq_wrap r a b u hc]
  exact mul_ne_zero_iff_left hu

/-- **Neither the place of the seam nor the value of the twist changes the odd sheets**, as long as the value is not
zero. -/
theorem oddSheetsQ_plane_eq (r : Pair) (a b a' b' : ZMod L) {u u' : ZMod q} (hu : u ≠ 0) (hu' : u' ≠ 0) :
    oddSheetsQ (planeSeamQ r a b u) = oddSheetsQ (planeSeamQ r a' b' u') := by
  ext A
  rw [mem_oddSheetsQ_plane_iff r a b hu, mem_oddSheetsQ_plane_iff r a' b' hu']

open Classical in
/-- **Every plane that wraps round the lattice in the directions of the seam is an odd sheet**, with exactly `L²` faces, for
every value `u ≠ 0`. -/
theorem plane_mem_oddSheetsQ (r : Pair) (a b : ZMod L) {u : ZMod q} (hu : u ≠ 0) (y : LatticeSite L) :
    (univ.filter fun p : Face L => planeWord (ZMod q) r y p ≠ 0) ∈ oddSheetsQ (planeSeamQ r a b u) ∧
      (univ.filter fun p : Face L => planeWord (ZMod q) r y p ≠ 0).card = L ^ 2 := by
  set P := univ.filter fun p : Face L => planeWord (ZMod q) r y p ≠ 0 with hP
  have hcard : P.card = L ^ 2 := by
    rw [hP, ← planeWord_weight (R := ZMod q) r y]
  have hn : ¬∃ z : Link L → ZMod q, UndoesQ (planeSeamQ r a b u) z P := by
    rintro ⟨z, hz⟩
    have h0 := sum_mul_eq_zero_of_undoesQ hz (planeWord_mem (R := ZMod q) r y) fun p hp =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
    rw [sum_planeSeamQ_mul_eq_wrap r a b u (planeWord_mem r y), wrap_plane, if_pos rfl, mul_one] at h0
    exact hu h0
  obtain ⟨A, hA, hAP⟩ := exists_oddSheetQ_subset (planeSeamQ r a b u) P hn
  have : A = P := Finset.eq_of_subset_of_card_le hAP (hcard ▸ sq_le_card_of_mem_oddSheetsQ hA)
  exact ⟨this ▸ hA, hcard⟩

end Prime

end RH.ToricCode
