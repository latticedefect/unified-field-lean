import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Dec31.FamilyCoupling.Moves
import Vendor.Whole.Dec30.ThesisCh8.Generations

/-!
# The four colours of `E₈` are family, colour, left and right, and electric charge is the colour digit over three

**In plain words.** The tree builds `E₈` from four hexagonal lattices `A₂` glued by the nine words of the tetracode (`RH.ColourGlue.e8_glue`). It also finds the Standard Model's matter among the roots of `E₈`, one generation for each of three families (`RH.ThesisCh8.gen16`, `t3`, `hyp`). The two files use the same eight coordinates in a different
order. Put them in the same order and the four hexagonal lattices are the three families, the three colours, and the two weak groups, left and right.

* `mat`: the isometry. It only changes the order of the coordinates: `(x₀, x₁, x₂, x₇, x₆, x₃, x₄, x₅)`. `mat_lat`, `mat_ip`: it takes `E₈` onto `E₈` and keeps every product. **`placeRoot_eq`**: it takes the four `A₂` of the tetracode to the family `SU(3)` (places 0, 1, 2), the colour `SU(3)` (places 5, 6, 7), and the two that are left.
* **`left_weak`**, **`right_weak`**: the third `A₂` contains the root `e₃ + e₄` of `SU(2)_L` (`RH.ThesisCh8.su2L_root`) and reads `t3`; the fourth contains `e₃ − e₄`, and `12 Y` is three times what it reads less twice the sum of the colour places. `hands_blind`: each weak root is at right angles to the other three `A₂`.
* `digit i y`: the digit of `y` on the `i`-th `A₂`, modulo three: `digit_eq`. **`digits_word`**: the four digits of a vector are a word of the tetracode: `left = family + colour`, `right = family − colour`. **`matter_glue`**: and `E₈` is exactly what pairs to whole numbers and has such digits. `card_word`, `card_gauge`: 27 roots for each word but zero, 24 for zero.
* `charge`: the electric charge of `charges`, `12 Q = 3·4T₃ + 12Y`, as a linear form on all of `E₈` (`charge_gen`). `charge_roots`: it is zero on family and colour, and `±1` or `0` on the two weak groups.
* **`charge_colour`**: for every vector of `E₈`, `3Q` is a whole number and is minus the colour digit modulo three. **`fractional_iff`**: so the charge is fractional exactly when the state is coloured. `charge_hands`: it is also the left digit less the right one: the form reads only the two weak groups, and the glue makes that the colour.
* **`charge_forced`**: this is not special to this form. Any additive charge that is whole on the roots without colour is a multiple `k/3` of the colour digit, up to whole numbers, with one `k` for all quarks.
* **`where_states_are`**: what the words say. A quark of matter is on exactly one hand, left or right. A state of matter without colour is on both. A coloured state without family is on both: it is a boson of `E₆` that turns quarks into leptons. `colour_never_alone`: nothing carries colour and nothing else.
* **`generation_hands`**: on the sixteen of `gen16`: no colour exactly for the leptons; among the quarks, nothing on the right exactly for the weak doublets.

**What it teaches.** Electric charge does not touch colour: no gluon carries it. It counts only left and right. That a quark has a third of a charge is the glue of `E₈`: a word is fixed by two of its letters, so left less right is colour. The same rule gives `left + right` as the family, up to sign.

**Conventions.** The quark `3` has digit `1` and the charges `2/3` and `−1/3`, both minus one third up to a whole number; so the charge is *minus* the digit over three. "Left" and "right" are `SU(3)_L × SU(3)_R` of trinification, each with its weak `SU(2)` inside; the fields here are all left-handed, and a right-handed quark
appears as its antiquark, in the word with no left digit.

**Triviality check.** `charge_colour` is one line in coordinates. What is not in the coordinates is that the tree's tetracode, moved by a reordering, is the table of matter, and `charge_forced`. That the charge is fractional exactly with colour was found in the charges of github.com/emad-ii/physics (`Clocks.lean`), for one clock on the roots; the join to the tetracode, all of `E₈` and
`charge_forced` are not there.

**What is not here.** That nature's matter is this. The choice of `gen16` in `E₈` was made to have the charges of the Standard Model.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourColours

open Finset RH.GluedGenus RH.ColourGlue RH.ThesisCh8
open RH.FamilyCoupling (V8 ip ip_expand Lat root_iff lat_add root_of)

/-! ## 1. The isometry -/

/-- Where each place of the generation's coordinates comes from. -/
def place : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 7, 6, 3, 4, 5]
  invFun := ![0, 1, 2, 5, 6, 7, 4, 3]
  left_inv := by decide
  right_inv := by decide

/-- **The isometry**: the coordinates of the tetracode in the order of the generation. -/
def mat : V8 ≃+ V8 where
  toFun x := fun i => x (place i)
  invFun y := fun i => y (place.symm i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_add' x y := rfl

theorem mat_apply (x : V8) : mat x = ![x 0, x 1, x 2, x 7, x 6, x 3, x 4, x 5] := by
  funext i; fin_cases i <;> rfl

theorem mat_symm_apply (y : V8) : mat.symm y = ![y 0, y 1, y 2, y 5, y 6, y 7, y 4, y 3] := by
  funext i; fin_cases i <;> rfl

/-- It takes `E₈` onto `E₈`. -/
theorem mat_lat (x : V8) : Lat (mat x) ↔ Lat x := by
  have s : ∑ i, mat x i = ∑ i, x i := Equiv.sum_comp place x
  unfold RH.FamilyCoupling.Lat InE8Dbl
  rw [s]
  refine and_congr_left fun _ => ⟨fun h i => ?_, fun h i => h (place i)⟩
  have := h (place.symm i)
  rwa [show mat x (place.symm i) = x i from congrArg x (place.apply_symm_apply i)] at this

theorem mat_symm_lat {y : V8} (hy : Lat y) : Lat (mat.symm y) := (mat_lat _).1 (by rwa [mat.apply_symm_apply])

/-- It keeps every product. -/
theorem mat_ip (x y : V8) : ip (mat x) (mat y) = ip x y := Equiv.sum_comp place fun i => x i * y i

theorem mat_root (x : V8) : mat x ∈ e8RootsDbl ↔ x ∈ e8RootsDbl := by rw [root_iff, root_iff, mat_lat, mat_ip]

/-- The simple roots of family, colour, left and right: the images of the four `A₂` of the tetracode. -/
def placeRoot (i : Fin 4) (a : Fin 2) : V8 := mat (colourRoot i a)

/-- **Family, colour, left, right.** -/
theorem placeRoot_eq :
    (placeRoot 0 0 = ![2, -2, 0, 0, 0, 0, 0, 0] ∧ placeRoot 0 1 = ![0, 2, -2, 0, 0, 0, 0, 0]) ∧
    (placeRoot 1 0 = ![0, 0, 0, 0, 0, 2, -2, 0] ∧ placeRoot 1 1 = ![0, 0, 0, 0, 0, 0, 2, -2]) ∧
    (placeRoot 2 0 = ![-1, -1, -1, 1, 1, -1, -1, -1] ∧ placeRoot 2 1 = ![0, 0, 0, -2, -2, 0, 0, 0]) ∧
    (placeRoot 3 0 = ![-1, -1, -1, -1, 1, 1, 1, 1] ∧ placeRoot 3 1 = ![0, 0, 0, 2, -2, 0, 0, 0]) := by
  simp only [placeRoot, mat_apply]; decide

theorem placeRoot_gram (i j : Fin 4) (a b : Fin 2) : ip (placeRoot i a) (placeRoot j b) = 4 * if i = j then (if a = b then 2 else -1) else 0 :=
  (mat_ip _ _).trans (colourRoot_gram i j a b)

/-- The family roots are the tree's outside `SU(3)`, `RH.ThesisCh8.colourA2`; the other three `A₂` are in its `E₆`, `neutral`. -/
theorem placeRoot_split : (∀ a, placeRoot 0 a ∈ colourA2) ∧ ∀ i a, i ≠ 0 → placeRoot i a ∈ neutral := by
  have r : ∀ i a, placeRoot i a ∈ e8RootsDbl := fun i a => (root_iff _).2 ⟨(mat_lat _).2 (colourRoot_mem i a), by rw [placeRoot_gram]; simp⟩
  refine ⟨fun a => mem_filter.2 ⟨r 0 a, ?_⟩, fun i a h => mem_filter.2 ⟨r i a, ?_⟩⟩
  · simp only [placeRoot, mat_apply]; revert a; decide
  · simp only [placeRoot, mat_apply]; revert i a; decide

/-- **The third `A₂` is left**: its second root is, up to sign, the root `e₃ + e₄` of `SU(2)_L`, and reads `4T₃`. -/
theorem left_weak (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) : placeRoot 2 1 = -![0, 0, 0, 2, 2, 0, 0, 0] ∧ ip (lift s y) (placeRoot 2 1) = -(2 * t3 y) := by
  refine ⟨by rw [placeRoot_eq.2.2.1.2]; decide, ?_⟩
  rw [placeRoot_eq.2.2.1.2, ip_expand]; simp [lift, t3]; ring

/-- **The fourth `A₂` is right**: its second root is `e₃ − e₄`, and `12Y` is three halves of what it reads less twice the sum of the colour places. -/
theorem right_weak (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) : 2 * hyp y = 3 * ip (lift s y) (placeRoot 3 1) - 4 * (y 2 + y 3 + y 4) := by
  rw [placeRoot_eq.2.2.2.2, ip_expand]; simp [lift, hyp]; ring

/-- Each hand is blind to the other three `A₂`. -/
theorem hands_blind (i j : Fin 4) (h : i ≠ j) (a b : Fin 2) : ip (placeRoot i a) (placeRoot j b) = 0 := by rw [placeRoot_gram, if_neg h, mul_zero]

/-! ## 2. The four digits -/

/-- The digit of `y` on family (0), colour (1), left (2), right (3), modulo three. -/
def digit (i : Fin 4) (y : V8) : ZMod 3 := slot i (mat.symm y)

theorem digit_mat (i : Fin 4) (x : V8) : digit i (mat x) = slot i x := by rw [digit, mat.symm_apply_apply]

theorem digit_eq (y : V8) : digit 0 y = 2 * (y 0 + y 1 + y 2) ∧ digit 1 y = 2 * (y 5 + y 6 + y 7) ∧
    digit 2 y = 2 * (y 0 + y 1 + y 2 + y 5 + y 6 + y 7) ∧ digit 3 y = 2 * (y 0 + y 1 + y 2) + (y 5 + y 6 + y 7) := by
  have h := slot_eq (mat.symm y)
  rw [mat_symm_apply] at h
  simpa [digit, mat_symm_apply] using h

/-- The digit is the difference of the two pairings with the simple roots, modulo three. -/
theorem digit_pair {y : V8} {i : Fin 4} {p q : ℤ} (h0 : ip y (placeRoot i 0) = 4 * p) (h1 : ip y (placeRoot i 1) = 4 * q) : ((p - q : ℤ) : ZMod 3) = digit i y := by
  rw [← mat.apply_symm_apply y, placeRoot, mat_ip] at h0 h1
  exact slot_of_pair h0 h1

/-- **The four digits are a word of the tetracode**: left is family plus colour, right is family less colour. -/
theorem digits_word (y : V8) : (fun i => digit i y) ∈ tetracode ∧ digit 2 y = digit 0 y + digit 1 y ∧ digit 3 y = digit 0 y - digit 1 y := by
  have h := slots_mem (mat.symm y)
  refine ⟨h, h.1, h.2.trans ?_⟩
  show digit 0 y + 2 * digit 1 y = _
  rw [show (2 : ZMod 3) = -1 by decide]; ring

/-- **`E₈` is family, colour, left and right, glued by the tetracode.** -/
theorem matter_glue (y : Fin 8 → ℚ) : (∃ x, Lat x ∧ ∀ k, (x k : ℚ) = y k)
    ↔ ∃ d : Fin 4 → Fin 2 → ℤ, (∀ i a, ∑ k, y k * placeRoot i a k = 4 * d i a) ∧ (fun i => ((d i 0 - d i 1 : ℤ) : ZMod 3)) ∈ tetracode := by
  have h := e8_glue fun k => y (place.symm k)
  have l : (∃ x, Lat x ∧ ∀ k, (x k : ℚ) = y k) ↔ ∃ x, InE8Dbl x ∧ ∀ k, (x k : ℚ) = y (place.symm k) := by
    constructor
    · rintro ⟨x, hx, e⟩; exact ⟨mat.symm x, mat_symm_lat hx, fun k => e _⟩
    · rintro ⟨x, hx, e⟩; exact ⟨mat x, (mat_lat x).2 hx, fun k => (e _).trans (by rw [place.symm_apply_apply])⟩
  rw [l, h]
  refine exists_congr fun d => and_congr_left fun _ => forall_congr' fun i => forall_congr' fun a => ?_
  rw [← Equiv.sum_comp place]
  simp only [Equiv.symm_apply_apply]; rfl

/-- The roots with the word `w`. -/
def withWord (w : Fin 4 → ZMod 3) : Finset V8 := e8RootsDbl.filter fun y => ∀ i, digit i y = w i

theorem card_withWord (w : Fin 4 → ZMod 3) : (withWord w).card = (rootsOf w).card := by
  symm
  refine card_bij (fun x _ => mat x) (fun x hx => ?_) (fun x _ y _ h => mat.injective h) fun y hy => ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_rootsOf.1 hx
    refine mem_filter.2 ⟨(mat_root x).2 ((root_iff x).2 ⟨h1, ?_⟩), fun i => (digit_mat i x).trans (h3 i)⟩
    rw [← h2]; exact sum_congr rfl fun i _ => (pow_two _).symm
  · obtain ⟨h1, h3⟩ := mem_filter.1 hy
    obtain ⟨h1, h2⟩ := (root_iff y).1 h1
    refine ⟨mat.symm y, mem_rootsOf.2 ⟨⟨mat_symm_lat h1, ?_⟩, h3⟩, mat.apply_symm_apply y⟩
    rw [← mat.apply_symm_apply y, mat_ip] at h2
    rw [← h2]; exact sum_congr rfl fun i _ => pow_two _

/-- **27 roots for each word but zero**, and `card_gauge`: 24 for zero, the gauge bosons of the four `SU(3)`. -/
theorem card_word {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : (withWord w).card = 27 := (card_withWord w).trans (card_rootsOf hw h0)
theorem card_gauge : (withWord 0).card = 24 := (card_withWord 0).trans card_rootsOf_zero

/-! ## 3. The electric charge -/

/-- **The electric charge**, `Q = (3y₃ − (y₅ + y₆ + y₇))/6` in the doubled coordinates. -/
def charge : V8 →+ ℚ where
  toFun y := (3 * y 3 - (y 5 + y 6 + y 7)) / 6
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; push_cast; ring

theorem charge_apply (y : V8) : charge y = (3 * y 3 - (y 5 + y 6 + y 7)) / 6 := rfl

/-- It is the charge of the generation: `12 Q = 3·4T₃ + 12Y`. -/
theorem charge_gen (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) : 12 * charge (lift s y) = 3 * t3 y + hyp y := by
  rw [charge_apply]; simp [lift, t3, hyp]; ring

/-- **It is zero on family and colour**, and one unit or none on the roots of left and right. -/
theorem charge_roots : (∀ a, charge (placeRoot 0 a) = 0) ∧ (∀ a, charge (placeRoot 1 a) = 0) ∧
    charge (placeRoot 2 0) = 1 ∧ charge (placeRoot 2 1) = -1 ∧ charge (placeRoot 3 0) = -1 ∧ charge (placeRoot 3 1) = 1 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, g, h⟩ := placeRoot_eq
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · show charge (placeRoot 0 0) = 0; rw [a, charge_apply]; simp
    · show charge (placeRoot 0 1) = 0; rw [b, charge_apply]; simp
  · fin_cases i
    · show charge (placeRoot 1 0) = 0; rw [c, charge_apply]; simp
    · show charge (placeRoot 1 1) = 0; rw [d, charge_apply]; simp
  · rw [e, charge_apply]; simp; norm_num
  · rw [f, charge_apply]; simp; norm_num
  · rw [g, charge_apply]; simp; norm_num
  · rw [h, charge_apply]; simp; norm_num

/-- **Three times the charge is a whole number, and modulo three it is minus the colour digit**, for every vector of `E₈`. -/
theorem charge_colour {y : V8} (hy : Lat y) : ∃ n : ℤ, 3 * charge y = n ∧ (n : ZMod 3) = -digit 1 y := by
  have p3 := hy.1 3; have p5 := hy.1 5; have p6 := hy.1 6; have p7 := hy.1 7
  obtain ⟨n, hn⟩ : ∃ n, 2 * n = 3 * y 3 - (y 5 + y 6 + y 7) := ⟨(3 * y 3 - (y 5 + y 6 + y 7)) / 2, by omega⟩
  refine ⟨n, ?_, ?_⟩
  · have : (2 : ℚ) * n = 3 * y 3 - (y 5 + y 6 + y 7) := by exact_mod_cast hn
    rw [charge_apply]; linarith
  · have h := congrArg (Int.cast : ℤ → ZMod 3) hn
    have t : (3 : ZMod 3) = 0 := by decide
    push_cast at h
    rw [(digit_eq y).2.1]
    linear_combination 2 * h + (-(n : ZMod 3) + 2 * y 3) * t

/-- The same number is the left digit less the right digit. -/
theorem charge_hands {y : V8} (hy : Lat y) : ∃ n : ℤ, 3 * charge y = n ∧ (n : ZMod 3) = digit 2 y - digit 3 y := by
  obtain ⟨n, h1, h2⟩ := charge_colour hy
  obtain ⟨-, h3, h4⟩ := digits_word y
  refine ⟨n, h1, ?_⟩
  have t : (3 : ZMod 3) = 0 := by decide
  rw [h2, h3, h4]; linear_combination -digit 1 y * t

/-- **The charge is fractional exactly when the state is coloured.** -/
theorem fractional_iff {y : V8} (hy : Lat y) : (¬ ∃ m : ℤ, charge y = m) ↔ digit 1 y ≠ 0 := by
  obtain ⟨n, h1, h2⟩ := charge_colour hy
  rw [not_iff_not, ← neg_eq_zero, ← h2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm] at h1; exact_mod_cast h1.symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast at h1; linarith

/-! ## 4. The charge is forced to be thirds of the colour -/

/-- Eight roots without colour digit: two gluons and a base of `E₆`. -/
def plain : Fin 8 → V8 := ![![0, 0, 0, 0, 0, 2, -2, 0], ![0, 0, 0, 0, 0, 0, 2, -2], ![2, -2, 0, 0, 0, 0, 0, 0], ![0, 2, -2, 0, 0, 0, 0, 0], ![0, 0, 2, -2, 0, 0, 0, 0],
  ![0, 0, 0, 2, -2, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 0, 0], ![-1, -1, -1, -1, 1, 1, 1, 1]]

theorem plain_root (k : Fin 8) : plain k ∈ e8RootsDbl ∧ digit 1 (plain k) = 0 := by
  constructor
  · fin_cases k <;> exact root_of (by decide) (by decide) (by decide)
  · rw [(digit_eq _).2.1]; revert k; decide

/-- **They span what has no colour digit.** -/
theorem plain_span {y : V8} (hy : Lat y) (h : digit 1 y = 0) : ∃ c : Fin 8 → ℤ, y = ∑ k, c k • plain k := by
  have h3 : (3 : ℤ) ∣ y 5 + y 6 + y 7 := by
    rw [(digit_eq y).2.1] at h
    have t : (3 : ZMod 3) = 0 := by decide
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
    push_cast; linear_combination 2 * h - ((y 5 : ZMod 3) + y 6 + y 7) * t
  obtain ⟨m, hm⟩ := h3
  obtain ⟨p, s⟩ := hy
  rw [Fin.sum_univ_eight] at s
  have p1 := p 1; have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5; have p6 := p 6; have p7 := p 7
  have q : m % 2 = y 0 % 2 := by omega
  obtain ⟨c0, e0⟩ : ∃ c, 2 * c = y 5 - m := ⟨(y 5 - m) / 2, by omega⟩
  obtain ⟨c1, e1⟩ : ∃ c, 2 * c = y 5 + y 6 - 2 * m := ⟨(y 5 + y 6 - 2 * m) / 2, by omega⟩
  obtain ⟨c2, e2⟩ : ∃ c, 2 * c = y 0 + m := ⟨(y 0 + m) / 2, by omega⟩
  obtain ⟨c3, e3⟩ : ∃ c, 2 * c = y 0 + y 1 + 2 * m := ⟨(y 0 + y 1 + 2 * m) / 2, by omega⟩
  obtain ⟨c4, e4⟩ : ∃ c, 2 * c = y 0 + y 1 + y 2 + 3 * m := ⟨(y 0 + y 1 + y 2 + 3 * m) / 2, by omega⟩
  obtain ⟨c6, e6⟩ : ∃ c, 4 * c = y 0 + y 1 + y 2 + y 3 + y 4 + 3 * m := ⟨(y 0 + y 1 + y 2 + y 3 + y 4 + 3 * m) / 4, by omega⟩
  obtain ⟨c5, e5⟩ : ∃ c, 2 * c = m + 2 * c6 - y 4 := ⟨(m + 2 * c6 - y 4) / 2, by omega⟩
  clear p p1 p2 p3 p4 p5 p6 p7 s q
  refine ⟨![c0, c1, c2, c3, c4, c5, c6, m], ?_⟩
  funext i
  fin_cases i <;> simp [Fin.sum_univ_eight, plain] <;> linarith

/-- **The charge has to be thirds of the colour.** Take any additive charge that is whole on the roots without colour: the leptons, the weak bosons, the gluons. Then three times any charge is whole, and there is one `k`, modulo three, with `3 f(y) ≡ k · colour digit` for every vector of `E₈`. -/
theorem charge_forced (f : V8 →+ ℚ) (h : ∀ y ∈ e8RootsDbl, digit 1 y = 0 → ∃ m : ℤ, f y = m) :
    ∃ k : ℤ, ∀ y, Lat y → ∃ n : ℤ, 3 * f y = n ∧ (n : ZMod 3) = k * digit 1 y := by
  have whole : ∀ y, Lat y → digit 1 y = 0 → ∃ m : ℤ, f y = m := fun y hy h0 => by
    obtain ⟨c, rfl⟩ := plain_span hy h0
    choose m hm using fun k => h _ (plain_root k).1 (plain_root k).2
    refine ⟨∑ k, c k * m k, ?_⟩
    rw [map_sum]; push_cast
    exact sum_congr rfl fun k _ => by rw [map_zsmul, hm, zsmul_eq_mul]
  have add : ∀ u v, digit 1 (u + v) = digit 1 u + digit 1 v := fun u v => by
    rw [(digit_eq _).2.1, (digit_eq _).2.1, (digit_eq _).2.1]; simp only [Pi.add_apply]; push_cast; ring
  have smul : ∀ (n : ℤ) u, digit 1 (n • u) = n * digit 1 u := fun n u => by
    rw [(digit_eq _).2.1, (digit_eq _).2.1]; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have lat_smul : ∀ (n : ℤ) {u : V8}, Lat u → Lat (n • u) := fun n u hu => by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact Int.ModEq.mul_left n (hu.1 i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; rw [Int.mul_emod, hu.2]; simp
  have t : (3 : ZMod 3) = 0 := by decide
  -- one quark
  let u : V8 := ![2, 0, 0, 0, 0, 2, 0, 0]
  have hu : Lat u := ⟨by decide, by decide⟩
  have du : digit 1 u = 1 := by rw [(digit_eq u).2.1]; decide
  obtain ⟨k, hk⟩ := whole ((3 : ℤ) • u) (lat_smul 3 hu) (by rw [smul]; push_cast; rw [t, zero_mul])
  rw [map_zsmul, zsmul_eq_mul] at hk
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, (d : ZMod 3) = digit 1 y := ⟨(digit 1 y).val, by simp⟩
  obtain ⟨m, hm⟩ := whole (y + (-d) • u) (lat_add hy (lat_smul _ hu)) (by rw [add, smul, du, ← hd]; push_cast; ring)
  rw [map_add, map_zsmul, zsmul_eq_mul] at hm
  refine ⟨3 * m + d * k, ?_, ?_⟩
  · push_cast at hm hk ⊢; linear_combination 3 * hm + d * hk
  · push_cast; rw [← hd, t]; ring

/-! ## 5. What the words say -/

/-- **Where a state is.** For the digits of any vector of `E₈`, `0, 1, 2, 3` being family, colour, left, right.
* A quark of matter (family and colour) is on exactly one hand.
* Matter without colour is on both hands.
* Colour without family is on both hands.
* On one hand only means family and colour both. -/
theorem where_states_are (y : V8) :
    (digit 0 y ≠ 0 → digit 1 y ≠ 0 → (digit 2 y = 0 ↔ digit 3 y ≠ 0)) ∧
    (digit 0 y ≠ 0 → digit 1 y = 0 → digit 2 y ≠ 0 ∧ digit 3 y ≠ 0) ∧
    (digit 0 y = 0 → digit 1 y ≠ 0 → digit 2 y ≠ 0 ∧ digit 3 y ≠ 0) ∧
    (digit 2 y ≠ 0 → digit 3 y = 0 → digit 0 y ≠ 0 ∧ digit 1 y ≠ 0) := by
  obtain ⟨-, h2, h3⟩ := digits_word y
  rw [h2, h3]
  generalize digit 0 y = a; generalize digit 1 y = b
  revert a b; decide

/-- **Nothing carries colour and nothing else**: a vector of `E₈` with a colour digit has exactly two more. -/
theorem colour_never_alone {y : V8} (h : digit 1 y ≠ 0) : (univ.filter fun i : Fin 4 => i ≠ 1 ∧ digit i y ≠ 0).card = 2 := by
  have t := tetracode_weight (digits_word y).1 fun e => h (congrFun e 1)
  have : (univ.filter fun i : Fin 4 => digit i y ≠ 0) = insert 1 (univ.filter fun i : Fin 4 => i ≠ 1 ∧ digit i y ≠ 0) := by
    ext i; by_cases e : i = 1
    · subst e; simp [h]
    · simp [e]
  rw [this, card_insert_of_notMem (by simp)] at t
  omega

/-- **The generation by its words.** On the sixteen of `gen16`, in the first family: no colour digit exactly for the leptons (equal colour places); and for the quarks, nothing on the right exactly for the weak doublets, `t3 ≠ 0`. -/
theorem generation_hands : ∀ y ∈ gen16, digit 0 (lift ![1, -1, -1] y) = 1 ∧ (digit 1 (lift ![1, -1, -1] y) = 0 ↔ y 2 = y 3 ∧ y 3 = y 4) ∧
    (digit 1 (lift ![1, -1, -1] y) ≠ 0 → (digit 3 (lift ![1, -1, -1] y) = 0 ↔ t3 y ≠ 0) ∧ (digit 2 (lift ![1, -1, -1] y) = 0 ↔ t3 y = 0)) := by
  intro y hy
  have e := digit_eq (lift ![1, -1, -1] y)
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  have p := gen16_pm y hy
  have s := (mem_filter.1 hy).2
  rw [Fin.sum_univ_five] at s
  have l : lift ![1, -1, -1] y 0 = 1 ∧ lift ![1, -1, -1] y 1 = -1 ∧ lift ![1, -1, -1] y 2 = -1 ∧ lift ![1, -1, -1] y 5 = y 2 ∧ lift ![1, -1, -1] y 6 = y 3 ∧ lift ![1, -1, -1] y 7 = y 4 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨l0, l1, l2, l5, l6, l7⟩ := l
  rw [l0, l1, l2, l5, l6, l7, t3]
  rcases p 0 with h0 | h0 <;> rcases p 1 with h1 | h1 <;> rcases p 2 with h2 | h2 <;> rcases p 3 with h3 | h3 <;> rcases p 4 with h4 | h4 <;>
    rw [h0, h1, h2, h3, h4] at s ⊢ <;> first | (exfalso; revert s; decide) | decide

end RH.FourColours
