import Vendor.Whole.Dec25.ToricCode.SeamWord
import Vendor.Whole.Dec25.ToricCode.FaceDistance
import Vendor.Whole.Dec25.ToricCode.WalshDual
import Vendor.Whole.Nov17.YmGapNewer.Z2Animals

/-!
# The odd sheets of the 4D lattice: what blocks the seam, how large they are, how many there are

An odd sheet is a set of faces of the periodic lattice `(ℤ/L)⁴` that is connected through shared links, closed modulo 2
(it has an even number of faces at every link, counted with `RH.CubeGlue.meets`), and meets the seam of the twist an odd
number of times. These are the sheets that a flux has to fill to feel the twist.

* **`exists_oddSheet_subset`**: if no signs on the links undo the seam on a set `S` of faces, then `S` contains an odd
  sheet. `exists_undoes_iff`: signs that undo the seam on `S` exist exactly when `S` contains no odd sheet.
* **`sq_le_card_of_mem_oddSheets`**: an odd sheet has at least `L²` faces. `plane_mem_oddSheets`: the plane that wraps
  round the lattice in the directions `0, 1` is an odd sheet and has exactly `L²`, so the bound is attained and the set
  of odd sheets is not empty.
* **`card_oddSheets_le`**: at most `6 L⁴ · 576^{n−1}` odd sheets have `n` faces. The base `sheetBase = 576 = 24²` is the
  square of the number of neighbour labels of a face: four links, six faces on each.
* **`sum_oddSheets_le`**: with a weight `ε` per face and `576 ε ≤ 1/2`, all the odd sheets together weigh at most
  `L⁴ (576 ε)^{L²}`.

For every plane and place:
* `oddSheetsOf w`: the odd sheets of any word `w` in place of the seam (`oddSheetsOf_seamWord`: the ones above).
  `exists_oddSheetOf_subset`, `exists_undoesW_iff`, `card_oddSheetsOf_le` hold for every `w`.
* `sq_le_card_of_mem_oddSheetsOf`, `plane_mem_oddSheetsOf`, `sum_oddSheetsOf_le`: the bound `L²`, its planes and the sum
  for the seam `planeSeam q a b` of any pair of directions at any place, by `sum_planeSeam_mul` and `wrapAt_eq_wrap`.
* **`card_oddSheetsOf_plane_le`, `sum_oddSheetsOf_plane_le`**: the count from the seam. A sheet has to cross the seam, and
  the seam has `L²` faces (`card_planeSeam`), so the prefactor is `L²` in place of the volume.

What it stands on:
* `perp_perp` (`WalshDual`): a word that the link signs cannot reach on `S` is seen by a word orthogonal to all that they
  can reach; that word lives on `S` and is a codeword (`mem_faceCode_two_iff`, `SeamWord`).
* `sq_le_weight`, `wrapAt_eq_wrap`, `wrapAt_plane`, `planeWord_weight`, `card_face` (`FaceDistance`), and `wrap_cubes`,
  `planeWord_mem` of `RH.CubeGlue`: an odd sheet carries flux, so it is not made of cubes and has the
  weight `L²` of the code.
* `YangMills.Animals.card_conn_le` (ym_gap's `Z2Animals`, brought into the build for this file): the connected sets of
  `k` points through a point number at most `D^{2(k−1)}`.

The same statements are in ym_gap on its own types, for faces that share a cube instead of a link: `comp_closed`,
`exists_odd_piece` and `piece_card_ge` in `YMGap/Z2Peierls.lean`.

Why it is here: the count of the sheets and the "at least `L²` faces" are the two inputs of the area law for the twist,
`Vendor.Whole.Dec25.ToricCode.TwistArea`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue Finset
open YangMills.Animals (Conn)

variable {L : ℕ} [NeZero L]

/-! ## 1. The neighbours of a face -/

omit [NeZero L] in
theorem linkAdj_symm (p p' : Face L) (h : LinkAdj p p') : LinkAdj p' p := h.imp fun _ hl => ⟨hl.2, hl.1⟩

/-- The four links of a face. -/
def linkOf (p : Face L) : Fin 4 → Link L :=
  ![(p.1, p.2.1.1), (latticeShift p.1 p.2.1.1, p.2.1.2), (latticeShift p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

/-- The pair of directions made of `μ` and the `k`-th other direction. -/
def pairAt (μ : Fin 4) (k : Fin 3) : Pair :=
  if h : μ < μ.succAbove k then ⟨(μ, μ.succAbove k), h⟩
  else ⟨(μ.succAbove k, μ), lt_of_le_of_ne (not_lt.1 h) (Fin.succAbove_ne μ k)⟩

/-- The six faces on a link: for each of the three other directions, the face that starts at the link and the one a step
back. -/
def faceAt (l : Link L) (k : Fin 3) (b : Bool) : Face L :=
  (if b then back l.1 (l.2.succAbove k) else l.1, pairAt l.2 k)

/-- The 24 neighbour labels of a face: one of its four links, then one of the six faces on that link. -/
def nbFace (p : Face L) (i : Fin 4 × Fin 3 × Bool) : Face L := faceAt (linkOf p i.1) i.2.1 i.2.2

omit [NeZero L] in
theorem exists_linkOf {p : Face L} {l : Link L} (h : meets p l ≠ 0) : ∃ i, linkOf p i = l := by
  by_contra hn
  push Not at hn
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  simp only [linkOf, Matrix.cons_val] at h0 h1 h2 h3
  exact h (by simp only [meets, if_neg h0, if_neg h1, if_neg h2, if_neg h3])

theorem pairAt_left {a b : Fin 4} (h : a < b) : ∃ k, a.succAbove k = b ∧ pairAt a k = ⟨(a, b), h⟩ := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h.ne'
  subst hk
  exact ⟨k, rfl, dif_pos h⟩

theorem pairAt_right {a b : Fin 4} (h : a < b) : ∃ k, b.succAbove k = a ∧ pairAt b k = ⟨(a, b), h⟩ := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h.ne
  subst hk
  exact ⟨k, rfl, dif_neg h.not_gt⟩

omit [NeZero L] in
/-- Every face that meets a link is one of the six faces on it. -/
theorem exists_faceAt {p : Face L} {l : Link L} (h : meets p l ≠ 0) : ∃ k b, faceAt l k b = p := by
  obtain ⟨i, rfl⟩ := exists_linkOf h
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hab' : a < b := hab
  obtain ⟨k, hk, hk'⟩ := pairAt_left hab'
  obtain ⟨m, hm, hm'⟩ := pairAt_right hab'
  fin_cases i
  · exact ⟨k, false, Prod.ext rfl hk'⟩
  · refine ⟨m, true, Prod.ext ?_ hm'⟩
    show back (latticeShift x a) (b.succAbove m) = x
    rw [hm, back_shift]
  · refine ⟨k, true, Prod.ext ?_ hk'⟩
    show back (latticeShift x b) (a.succAbove k) = x
    rw [hk, back_shift]
  · exact ⟨m, false, Prod.ext rfl hm'⟩

omit [NeZero L] in
/-- Every face that shares a link with `p` has a label. -/
theorem exists_nbFace (p p' : Face L) (h : LinkAdj p p') : ∃ i, nbFace p i = p' := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨i, rfl⟩ := exists_linkOf h1
  obtain ⟨k, b, hb⟩ := exists_faceAt h2
  exact ⟨(i, k, b), hb⟩

/-! ## 2. The odd sheets -/

open Classical in
/-- The odd sheets: the sets of faces that are connected through shared links, closed modulo 2, and meet the seam an odd
number of times. -/
def oddSheets (L : ℕ) [NeZero L] : Finset (Finset (Face L)) :=
  univ.filter fun A => Conn LinkAdj A ∧ ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, seamWord L p = 1

open Classical in
/-- The odd sheets of a word `w`: the sets of faces that are connected through shared links, closed modulo 2, and meet `w`
an odd number of times. -/
def oddSheetsOf (w : Face L → ZMod 2) : Finset (Finset (Face L)) :=
  univ.filter fun A => Conn LinkAdj A ∧ ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, w p = 1

theorem oddSheetsOf_seamWord : oddSheetsOf (seamWord L) = oddSheets L := rfl

theorem mem_oddSheetsOf {w : Face L → ZMod 2} {A : Finset (Face L)} :
    A ∈ oddSheetsOf w ↔ Conn LinkAdj A ∧ ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, w p = 1 := by
  simp [oddSheetsOf]

theorem mem_oddSheets {A : Finset (Face L)} :
    A ∈ oddSheets L ↔ Conn LinkAdj A ∧ ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, seamWord L p = 1 := by
  simp [oddSheets]

theorem sum_mul_ind (f : Face L → ZMod 2) (A : Finset (Face L)) : ∑ p, f p * ind A p = ∑ p ∈ A, f p := by
  simp [ind, Finset.sum_ite_mem]

/-- A part `K` of a closed set `A` that contains every face of `A` sharing a link with a face of `K` is closed. -/
theorem ind_mem_of_closed_under {A K : Finset (Face L)} (hA : ind A ∈ faceCode (ZMod 2) L) (hKA : K ⊆ A)
    (hK : ∀ q ∈ K, ∀ q' ∈ A, LinkAdj q q' → q' ∈ K) : ind K ∈ faceCode (ZMod 2) L := by
  rw [mem_faceCode_two_iff] at hA ⊢
  intro l
  by_cases h : ∃ q ∈ K, meets q l ≠ 0
  · obtain ⟨q, hq, hl⟩ := h
    rw [← hA l]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : meets p l = 0
    · simp [hp]
    · have : p ∈ K ↔ p ∈ A := ⟨fun h => hKA h, fun h => hK q hq p h ⟨l, hl, hp⟩⟩
      simp only [ind, this]
  · push Not at h
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p ∈ K
    · simp [h p hp]
    · simp [ind, hp]

/-- If `S` contains a closed set of faces that meets `w` an odd number of times, no signs undo `w` on `S`. -/
theorem not_undoesW {w : Face L → ZMod 2} {S A : Finset (Face L)} (hAS : A ⊆ S) (hA : ind A ∈ faceCode (ZMod 2) L)
    (h1 : ∑ p ∈ A, w p = 1) : ¬∃ z : Link L → ZMod 2, UndoesW w z S := by
  rintro ⟨z, hz⟩
  rw [mem_faceCode_two_iff] at hA
  have h : ∑ p ∈ A, w p = 0 := by
    rw [← Finset.sum_congr rfl fun p hp => hz p (hAS hp), Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_mul, ← sum_mul_ind (fun p => (meets p l : ZMod 2)), hA l, zero_mul]
  rw [h] at h1
  exact absurd h1 (by decide)

/-- If no signs undo `w` on `S`, a closed set of faces that meets `w` an odd number of times lies in `S`: the
words the signs reach on `S` are a linear code, and `perp_perp` gives a word that sees `w` and not the code. -/
theorem exists_closed_oddW (w : Face L → ZMod 2) (S : Finset (Face L)) (h : ¬∃ z : Link L → ZMod 2, UndoesW w z S) :
    ∃ A ⊆ S, ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, w p = 1 := by
  classical
  let C : Submodule (ZMod 2) (Face L → ZMod 2) :=
    { carrier := {x | ∃ z : Link L → ZMod 2, ∀ p ∈ S, x p = ∑ l, (meets p l : ZMod 2) * z l}
      zero_mem' := ⟨0, fun p _ => by simp⟩
      add_mem' := by
        rintro x y ⟨z, hz⟩ ⟨w, hw⟩
        exact ⟨z + w, fun p hp => by simp [hz p hp, hw p hp, mul_add, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro c x ⟨z, hz⟩
        exact ⟨c • z, fun p hp => by simp [hz p hp, Finset.mul_sum, mul_left_comm]⟩ }
  have hC : w ∉ perp (perp C) := by
    rw [perp_perp]
    rintro ⟨z, hz⟩
    exact h ⟨z, fun p hp => (hz p hp).symm⟩
  rw [mem_perp] at hC
  push Not at hC
  obtain ⟨a, ha, hne⟩ := hC
  rw [mem_perp] at ha
  have hoff : ∀ p, p ∉ S → a p = 0 := fun p hp => by
    have := ha (Pi.single p 1) ⟨0, fun q hq => by
      have : q ≠ p := fun e => hp (e ▸ hq)
      simp [this]⟩
    simpa [Pi.single_apply] using this
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hind : ind (univ.filter fun p => a p ≠ 0) = a := by
    funext p
    rcases h01 (a p) with h0 | h0 <;> simp [ind, h0]
  refine ⟨univ.filter fun p => a p ≠ 0, fun p hp => ?_, ?_, ?_⟩
  · by_contra hn
    exact (Finset.mem_filter.1 hp).2 (hoff p hn)
  · rw [hind, mem_faceCode_two_iff]
    intro l
    exact ha (fun p => (meets p l : ZMod 2)) ⟨Pi.single l 1, fun p _ => by simp [Pi.single_apply]⟩
  · rw [← sum_mul_ind, hind]
    have e : ∑ p, w p * a p = ∑ p, a p * w p := Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [e]
    exact (h01 _).resolve_left hne

/-- **If no signs on the links undo the word `w` on `S`, then `S` contains an odd sheet of `w`.** A smallest closed odd set in `S` is
connected: the part joined to one of its faces and the rest are both closed, and one of the two is odd. -/
theorem exists_oddSheetOf_subset (w : Face L → ZMod 2) (S : Finset (Face L)) (h : ¬∃ z : Link L → ZMod 2, UndoesW w z S) :
    ∃ A ∈ oddSheetsOf w, A ⊆ S := by
  classical
  obtain ⟨A₀, hA₀S, hA₀, hA₀1⟩ := exists_closed_oddW w S h
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image
    (S.powerset.filter fun A => ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, w p = 1) Finset.card
    ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA₀S, hA₀, hA₀1⟩⟩
  obtain ⟨hAS, hAc, hA1⟩ := Finset.mem_filter.1 hA
  rw [Finset.mem_powerset] at hAS
  refine ⟨A, mem_oddSheetsOf.2 ⟨fun p hp p' hp' => ?_, hAc, hA1⟩, hAS⟩
  set K := A.filter fun q => Relation.ReflTransGen (fun a b => LinkAdj a b ∧ a ∈ A ∧ b ∈ A) p q with hK
  have hKA : K ⊆ A := Finset.filter_subset _ _
  have hpK : p ∈ K := Finset.mem_filter.2 ⟨hp, Relation.ReflTransGen.refl⟩
  have hKc : ind K ∈ faceCode (ZMod 2) L := ind_mem_of_closed_under hAc hKA fun q hq q' hq' hadj =>
    Finset.mem_filter.2 ⟨hq', (Finset.mem_filter.1 hq).2.tail ⟨hadj, hKA hq, hq'⟩⟩
  have hsub : ind (A \ K) = ind A - ind K := by
    funext q
    by_cases h1 : q ∈ K
    · simp [ind, h1, hKA h1]
    · simp [ind, h1]
  have hsum := Finset.sum_sdiff (f := w) hKA
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h01 (∑ q ∈ K, w q) with h0 | h1
  · rw [h0, add_zero, hA1] at hsum
    have := hmin (A \ K) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.sdiff_subset.trans hAS),
      hsub ▸ Submodule.sub_mem _ hAc hKc, hsum⟩)
    have hlt : (A \ K).card < A.card := Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs =>
      (Finset.mem_sdiff.1 (hs hp)).2 hpK⟩
    omega
  · have := hmin K (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hKA.trans hAS), hKc, h1⟩)
    have hKe : K = A := Finset.eq_of_subset_of_card_le hKA this
    exact (Finset.mem_filter.1 (hKe ▸ hp' : p' ∈ K)).2

/-- **Signs that undo `w` on `S` exist exactly when `S` contains no odd sheet of `w`.** -/
theorem exists_undoesW_iff (w : Face L → ZMod 2) (S : Finset (Face L)) :
    (∃ z : Link L → ZMod 2, UndoesW w z S) ↔ ∀ A ∈ oddSheetsOf w, ¬A ⊆ S := by
  constructor
  · intro h A hA hAS
    obtain ⟨-, h2, h3⟩ := mem_oddSheetsOf.1 hA
    exact not_undoesW hAS h2 h3 h
  · intro h
    by_contra hn
    obtain ⟨A, hA, hAS⟩ := exists_oddSheetOf_subset w S hn
    exact h A hA hAS

/-! The same four for the seam of the twist, `w = seamWord L`. -/

/-- If `S` contains a closed set of faces that meets the seam an odd number of times, no signs undo the seam on `S`. -/
theorem not_undoes {S A : Finset (Face L)} (hAS : A ⊆ S) (hA : ind A ∈ faceCode (ZMod 2) L)
    (h1 : ∑ p ∈ A, seamWord L p = 1) : ¬∃ z : Link L → ZMod 2, Undoes z S :=
  not_undoesW hAS hA h1

/-- If no signs undo the seam on `S`, a closed set of faces that meets the seam an odd number of times lies in `S`. -/
theorem exists_closed_odd (S : Finset (Face L)) (h : ¬∃ z : Link L → ZMod 2, Undoes z S) :
    ∃ A ⊆ S, ind A ∈ faceCode (ZMod 2) L ∧ ∑ p ∈ A, seamWord L p = 1 :=
  exists_closed_oddW (seamWord L) S h

/-- **If no signs on the links undo the seam on `S`, then `S` contains an odd sheet.** -/
theorem exists_oddSheet_subset (S : Finset (Face L)) (h : ¬∃ z : Link L → ZMod 2, Undoes z S) :
    ∃ A ∈ oddSheets L, A ⊆ S :=
  exists_oddSheetOf_subset (seamWord L) S h

/-- **Signs that undo the seam on `S` exist exactly when `S` contains no odd sheet.** -/
theorem exists_undoes_iff (S : Finset (Face L)) :
    (∃ z : Link L → ZMod 2, Undoes z S) ↔ ∀ A ∈ oddSheets L, ¬A ⊆ S :=
  exists_undoesW_iff (seamWord L) S

/-! ## 3. The size of an odd sheet -/

theorem card_support_ind (A : Finset (Face L)) : (univ.filter fun p => ind A p ≠ 0).card = A.card := by
  congr 1
  ext p
  simp [ind]

/-- The sum of a word against the seam of `q` at the place `(a, b)` is its flux `wrapAt` there. -/
theorem sum_planeSeam_mul (q : Pair) (a b : ZMod L) (c : Face L → ZMod 2) :
    ∑ p, planeSeam q a b p * c p = wrapAt q a b c := by
  rw [wrapAt_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single q]
  · simp [planeSeam]
  · intro r _ hr
    simp [planeSeam, hr]
  · simp

/-- **An odd sheet of the seam of any pair of directions at any place has at least `L²` faces.** -/
theorem sq_le_card_of_mem_oddSheetsOf {q : Pair} {a b : ZMod L} {A : Finset (Face L)}
    (hA : A ∈ oddSheetsOf (planeSeam q a b)) : L ^ 2 ≤ A.card := by
  obtain ⟨-, hc, h1⟩ := mem_oddSheetsOf.1 hA
  rw [← card_support_ind]
  refine sq_le_weight hc fun hcub => ?_
  have h := wrapAt_eq_wrap q a b hc
  rw [← sum_planeSeam_mul, sum_mul_ind, h1, wrap_cubes _ hcub] at h
  exact one_ne_zero h

/-- **An odd sheet has at least `L²` faces.** -/
theorem sq_le_card_of_mem_oddSheets {A : Finset (Face L)} (hA : A ∈ oddSheets L) : L ^ 2 ≤ A.card := by
  rw [← oddSheetsOf_seamWord, seamWord_eq_planeSeam] at hA
  exact sq_le_card_of_mem_oddSheetsOf hA

open Classical in
/-- **Every plane that wraps round the lattice in the directions `q` is an odd sheet of the seam of `q` at every place**,
with exactly `L²` faces. It contains an odd sheet, which has at least `L²` faces and so is all of it. -/
theorem plane_mem_oddSheetsOf (q : Pair) (a b : ZMod L) (y : LatticeSite L) :
    (univ.filter fun p : Face L => planeWord (ZMod 2) q y p ≠ 0) ∈ oddSheetsOf (planeSeam q a b) ∧
      (univ.filter fun p : Face L => planeWord (ZMod 2) q y p ≠ 0).card = L ^ 2 := by
  set P := univ.filter fun p : Face L => planeWord (ZMod 2) q y p ≠ 0 with hP
  have hcard : P.card = L ^ 2 := by
    rw [hP, ← planeWord_weight (R := ZMod 2) q y]
  have hind : ind P = planeWord (ZMod 2) q y := by
    funext p
    simp only [ind, hP, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold planeWord
    split_ifs <;> simp_all
  have hPc : ind P ∈ faceCode (ZMod 2) L := hind ▸ planeWord_mem q y
  have hP1 : ∑ p ∈ P, planeSeam q a b p = 1 := by
    rw [← sum_mul_ind, sum_planeSeam_mul, hind, wrapAt_plane, if_pos rfl]
  obtain ⟨A, hA, hAP⟩ := exists_oddSheetOf_subset (planeSeam q a b) P (not_undoesW subset_rfl hPc hP1)
  have : A = P := Finset.eq_of_subset_of_card_le hAP (hcard ▸ sq_le_card_of_mem_oddSheetsOf hA)
  exact ⟨this ▸ hA, hcard⟩

open Classical in
/-- **The plane that wraps round the lattice in the directions `0, 1` is an odd sheet**, with exactly `L²` faces. -/
theorem plane_mem_oddSheets (y : LatticeSite L) :
    (univ.filter fun p : Face L => planeWord (ZMod 2) ⟨(0, 1), by decide⟩ y p ≠ 0) ∈ oddSheets L ∧
      (univ.filter fun p : Face L => planeWord (ZMod 2) ⟨(0, 1), by decide⟩ y p ≠ 0).card = L ^ 2 := by
  rw [← oddSheetsOf_seamWord, seamWord_eq_planeSeam]
  exact plane_mem_oddSheetsOf _ _ _ y

/-! ## 4. The count -/

/-- The base of the sheet count: the square of the 24 neighbour labels of a face. -/
def sheetBase : ℕ := 576

theorem sheetBase_eq : sheetBase = Fintype.card (Fin 4 × Fin 3 × Bool) ^ 2 := by
  simp [sheetBase]

omit [NeZero L] in
/-- Connected sets of `n` faces that each contain a face of `T` number at most `|T| · sheetBase^{n−1}`. -/
theorem card_conn_through_le (F : Finset (Finset (Face L))) (T : Finset (Face L))
    (hF : ∀ A ∈ F, Conn LinkAdj A ∧ ∃ v ∈ T, v ∈ A) (n : ℕ) :
    (F.filter fun A => A.card = n).card ≤ T.card * sheetBase ^ (n - 1) := by
  classical
  have hsub : (F.filter fun A => A.card = n) ⊆
      T.biUnion fun v => (F.filter fun A => v ∈ A).filter fun A => A.card = n := by
    intro A hA
    obtain ⟨hA, hn⟩ := Finset.mem_filter.1 hA
    obtain ⟨v, hT, hv⟩ := (hF A hA).2
    exact Finset.mem_biUnion.2 ⟨v, hT, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hA, hv⟩, hn⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun v _ => YangMills.Animals.card_conn_le LinkAdj nbFace linkAdj_symm exists_nbFace v
    (F.filter fun A => v ∈ A) (fun A hA => ?_) n).trans ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    exact ⟨(hF A h1).1, h2⟩
  · rw [Finset.sum_const, smul_eq_mul, pow_mul, ← sheetBase_eq]

/-- An odd sheet of `w` contains a face where `w` is not zero. -/
theorem exists_face_of_mem_oddSheetsOf {w : Face L → ZMod 2} {A : Finset (Face L)} (hA : A ∈ oddSheetsOf w) :
    ∃ v ∈ univ.filter (fun p => w p ≠ 0), v ∈ A := by
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [(mem_oddSheetsOf.1 hA).2.2]; exact one_ne_zero : ∑ p ∈ A, w p ≠ 0)
  exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, hv⟩

/-- **The sheet count for any word**: at most `6 L⁴ · sheetBase^{n−1}` odd sheets of `w` have `n` faces. -/
theorem card_oddSheetsOf_le (w : Face L → ZMod 2) (n : ℕ) :
    ((oddSheetsOf w).filter fun A => A.card = n).card ≤ 6 * L ^ 4 * sheetBase ^ (n - 1) := by
  rw [← card_face, ← Finset.card_univ]
  refine card_conn_through_le _ _ (fun A hA => ⟨(mem_oddSheetsOf.1 hA).1, ?_⟩) n
  obtain ⟨v, -, hv⟩ := exists_face_of_mem_oddSheetsOf hA
  exact ⟨v, Finset.mem_univ _, hv⟩

/-- **The sheet count**: at most `6 L⁴ · sheetBase^{n−1}` odd sheets have `n` faces. -/
theorem card_oddSheets_le (n : ℕ) :
    ((oddSheets L).filter fun A => A.card = n).card ≤ 6 * L ^ 4 * sheetBase ^ (n - 1) :=
  card_oddSheetsOf_le (seamWord L) n

/-- The seam of `q` at a place has `L²` faces: the other two directions are free. -/
theorem card_planeSeam (q : Pair) (a b : ZMod L) :
    (univ.filter fun p : Face L => planeSeam q a b p ≠ 0).card = L ^ 2 := by
  classical
  let t : Fin 4 → Finset (ZMod L) := fun i => if i = q.1.1 then {a} else if i = q.1.2 then {b} else univ
  have ht : ∀ x : LatticeSite L, x ∈ Fintype.piFinset t ↔ x q.1.1 = a ∧ x q.1.2 = b := by
    intro x
    rw [Fintype.mem_piFinset]
    constructor
    · intro h
      have h1 := h q.1.1
      have h2 := h q.1.2
      simp only [t, if_true, if_neg q.2.ne', Finset.mem_singleton] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ i
      simp only [t]
      split_ifs with e1 e2
      · rw [e1, h1]; exact Finset.mem_singleton_self _
      · rw [e2, h2]; exact Finset.mem_singleton_self _
      · exact Finset.mem_univ _
  have hcard : (Fintype.piFinset t).card = L ^ 2 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_four]
    obtain ⟨⟨m, n⟩, hmn⟩ := q
    fin_cases m <;> fin_cases n <;> first
      | exact absurd hmn (by decide)
      | simp [t, ZMod.card, sq]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun x _ => ((x, q) : Face L)) ?_ ?_ ?_
  · intro x hx
    simp [planeSeam, (ht x).1 hx]
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · rintro ⟨x, r⟩ hp
    have hp' : r = q ∧ x q.1.1 = a ∧ x q.1.2 = b := by
      by_contra hn
      exact (Finset.mem_filter.1 hp).2 (if_neg hn)
    exact ⟨x, (ht x).2 hp'.2, Prod.ext rfl hp'.1.symm⟩

/-- **The sheet count from the seam**: every odd sheet of the seam of `q` at `(a, b)` contains one of the `L²` faces of
that seam, so at most `L² · sheetBase^{n−1}` of them have `n` faces. -/
theorem card_oddSheetsOf_plane_le (q : Pair) (a b : ZMod L) (n : ℕ) :
    ((oddSheetsOf (planeSeam q a b)).filter fun A => A.card = n).card ≤ L ^ 2 * sheetBase ^ (n - 1) := by
  rw [← card_planeSeam q a b]
  exact card_conn_through_le _ _ (fun A hA => ⟨(mem_oddSheetsOf.1 hA).1, exists_face_of_mem_oddSheetsOf hA⟩) n

/-- A family of sets of at least `L²` faces, at most `N · sheetBase^{n−1}` of them with `n` faces, weighs at most
`(N / 288) (sheetBase · ε)^{L²}`. -/
theorem sum_pow_card_le {F : Finset (Finset (Face L))} {N : ℕ} (hsize : ∀ A ∈ F, L ^ 2 ≤ A.card)
    (hcount : ∀ n, (F.filter fun A => A.card = n).card ≤ N * sheetBase ^ (n - 1))
    {ε : ℝ} (h0 : 0 ≤ ε) (h : (sheetBase : ℝ) * ε ≤ 1 / 2) :
    ∑ A ∈ F, ε ^ A.card ≤ (N : ℝ) / 288 * ((sheetBase : ℝ) * ε) ^ (L ^ 2) := by
  classical
  set r : ℝ := (sheetBase : ℝ) * ε with hr
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) h0
  have hL : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hmaps : ∀ A ∈ F, A.card ∈ Finset.Ico (L ^ 2) (6 * L ^ 4 + 1) := fun A hA =>
    Finset.mem_Ico.2 ⟨hsize A hA, Nat.lt_succ_of_le (card_face (L := L) ▸ Finset.card_le_univ A)⟩
  have hterm : ∀ n ∈ Finset.Ico (L ^ 2) (6 * L ^ 4 + 1),
      ∑ A ∈ F.filter (fun A => A.card = n), ε ^ A.card ≤ (N : ℝ) / 576 * r ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (Finset.mem_Ico.1 hn).1; omega⟩
    rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2], Finset.sum_const, nsmul_eq_mul]
    have hc : ((F.filter fun A => A.card = m + 1).card : ℝ) ≤ (N : ℝ) * (sheetBase : ℝ) ^ m := by
      exact_mod_cast hcount (m + 1)
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg h0 _)).trans (le_of_eq ?_)
    rw [hr, mul_pow, pow_succ (sheetBase : ℝ) m, show (sheetBase : ℝ) = 576 by norm_num [sheetBase]]
    ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ n ∈ Finset.Ico (L ^ 2) (6 * L ^ 4 + 1), r ^ n ≤ 2 * r ^ (L ^ 2) := by
    refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hr0 (L ^ 2)]
  calc (N : ℝ) / 576 * ∑ n ∈ Finset.Ico (L ^ 2) (6 * L ^ 4 + 1), r ^ n
      ≤ (N : ℝ) / 576 * (2 * r ^ (L ^ 2)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (N : ℝ) / 288 * r ^ (L ^ 2) := by ring

/-- **The odd sheets of the seam of `q` against a small weight per face, counted from the seam**: the prefactor is the
number `L²` of places where a sheet can cross the seam. -/
theorem sum_oddSheetsOf_plane_le (q : Pair) (a b : ZMod L) {ε : ℝ} (h0 : 0 ≤ ε) (h : (sheetBase : ℝ) * ε ≤ 1 / 2) :
    ∑ A ∈ oddSheetsOf (planeSeam q a b), ε ^ A.card ≤ (L : ℝ) ^ 2 * ((sheetBase : ℝ) * ε) ^ (L ^ 2) := by
  refine (sum_pow_card_le (fun A hA => sq_le_card_of_mem_oddSheetsOf hA) (card_oddSheetsOf_plane_le q a b) h0 h).trans ?_
  have hr : 0 ≤ (sheetBase : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h0
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
  push_cast
  linarith [sq_nonneg (L : ℝ)]

/-- **The odd sheets of the seam of any pair at any place against a small weight per face.** -/
theorem sum_oddSheetsOf_le (q : Pair) (a b : ZMod L) {ε : ℝ} (h0 : 0 ≤ ε) (h : (sheetBase : ℝ) * ε ≤ 1 / 2) :
    ∑ A ∈ oddSheetsOf (planeSeam q a b), ε ^ A.card ≤ (L : ℝ) ^ 4 * ((sheetBase : ℝ) * ε) ^ (L ^ 2) := by
  have hr : 0 ≤ (sheetBase : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h0
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  exact (sum_oddSheetsOf_plane_le q a b h0 h).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) (pow_nonneg hr _))

/-- **The odd sheets against a small weight per face.** -/
theorem sum_oddSheets_le {ε : ℝ} (h0 : 0 ≤ ε) (h : (sheetBase : ℝ) * ε ≤ 1 / 2) :
    ∑ A ∈ oddSheets L, ε ^ A.card ≤ (L : ℝ) ^ 4 * ((sheetBase : ℝ) * ε) ^ (L ^ 2) := by
  rw [← oddSheetsOf_seamWord, seamWord_eq_planeSeam]
  exact sum_oddSheetsOf_le _ _ _ h0 h

end RH.ToricCode
