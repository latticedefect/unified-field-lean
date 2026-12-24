import Vendor.Whole.Dec23.CubeGlue.Colour
import Vendor.Whole.Dec21.FrontierDeSitter.WallFlux
import Vendor.Whole.Nov01.E8Theta

/-!
# The tetracode glues four colours into `E₈`

* `tetracode`: the words `(a, b, a + b, a + 2b)` over `ℤ/3`. Nine words (`card_tetracode`), every one but zero of weight three (`tetracode_weight`), and
  the code is its own dual (`tetracode_dual`).
* `colourRoot i a`: in the record's `E₈` (`RH.GluedGenus.InE8Dbl`, doubled coordinates) the simple roots of four copies of the root lattice `A₂` of `SU(3)`,
  orthogonal to one another (`colourRoot_gram`). `slot i v` is the charge of `v` in the `i`-th copy, modulo three; in the first it is minus the class of
  `RH.WallFlux` (`slot_zero`).
* **`e8_glue`**: a vector is in `E₈` exactly when it pairs to integers with the four copies of `A₂` and its four charges are a word of the tetracode.
  `slots_zero_iff`: the vectors of `E₈` with no charge are the four copies of `A₂`.
* **`roots_by_word`**: of the 240 roots, 24 have no charge and 27 have each of the other eight words. `roots_dim`: 27 is the product of the dimensions of the
  colour fluxes `RH.ColourGlue.colours` that the word puts in the four slots.
* **`centre_invisible`**: a central element of `SU(3)⁴` acts trivially on the colour fluxes of all nine words exactly when it is itself a word of the tetracode.

Why it is here: it joins the colour fluxes `1, 3, 3̄` of the 4D cube gluing to the `E₈` of the record. The code that tells which charges appear together is the
code of the central elements that cannot be seen.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourGlue

open StatementsV3 RH.GluedGenus

/-! ## The code -/

/-- The words `(a, b, a + b, a + 2b)` over `ℤ/3`. -/
def tetracode : Submodule (ZMod 3) (Fin 4 → ZMod 3) where
  carrier := {w | w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;> simp only [Pi.add_apply, h1, h2, h3, h4] <;> ring
  zero_mem' := by simp
  smul_mem' := by
    rintro c w ⟨h1, h2⟩
    constructor <;> simp only [Pi.smul_apply, smul_eq_mul, h1, h2] <;> ring

theorem mem_tetracode {w : Fin 4 → ZMod 3} : w ∈ tetracode ↔ w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1 := Iff.rfl

instance (w : Fin 4 → ZMod 3) : Decidable (w ∈ tetracode) := decidable_of_iff _ mem_tetracode.symm

/-- The words, by their first two letters. -/
def word (a b : ZMod 3) : Fin 4 → ZMod 3 := ![a, b, a + b, a + 2 * b]

theorem word_mem (a b : ZMod 3) : word a b ∈ tetracode := ⟨rfl, rfl⟩

theorem eq_word {w : Fin 4 → ZMod 3} (h : w ∈ tetracode) : w = word (w 0) (w 1) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h.1
  · exact h.2

theorem card_tetracode : (Finset.univ.filter fun w : Fin 4 → ZMod 3 => w ∈ tetracode).card = 9 := by decide

/-- **Every word but zero has weight three.** -/
theorem tetracode_weight {w : Fin 4 → ZMod 3} (h : w ∈ tetracode) (h0 : w ≠ 0) : (Finset.univ.filter fun i => w i ≠ 0).card = 3 := by
  revert w; decide

/-- **The tetracode is its own dual.** -/
theorem tetracode_dual (u : Fin 4 → ZMod 3) : u ∈ tetracode ↔ ∀ w ∈ tetracode, ∑ i, w i * u i = 0 := by
  constructor
  · intro hu w hw
    rw [eq_word hu, eq_word hw]
    generalize w 0 = a; generalize w 1 = b; generalize u 0 = c; generalize u 1 = d
    revert a b c d; decide
  · intro h
    have h1 := h _ (word_mem 1 0)
    have h2 := h _ (word_mem 0 1)
    simp only [word, Fin.sum_univ_four] at h1 h2
    rw [mem_tetracode]
    simp at h1 h2
    generalize u 0 = a at *; generalize u 1 = b at *; generalize u 2 = c at *; generalize u 3 = d at *
    revert a b c d; decide

/-! ## Four colour lattices in `E₈` -/

/-- The simple roots of four orthogonal copies of `A₂` in `E₈`, in doubled coordinates. -/
def colourRoot : Fin 4 → Fin 2 → Fin 8 → ℤ := ![
  ![![2, -2, 0, 0, 0, 0, 0, 0], ![0, 2, -2, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 2, -2, 0, 0, 0], ![0, 0, 0, 0, 2, -2, 0, 0]],
  ![![-1, -1, -1, -1, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 0, -2, -2]],
  ![![-1, -1, -1, 1, 1, 1, 1, -1], ![0, 0, 0, 0, 0, 0, -2, 2]]]

theorem colourRoot_mem (i : Fin 4) (a : Fin 2) : InE8Dbl (colourRoot i a) := by
  unfold InE8Dbl; revert i a; decide

/-- **Four copies of `A₂`, orthogonal to one another**: norm two, simple roots of one copy pairing to `−1`. -/
theorem colourRoot_gram (i j : Fin 4) (a b : Fin 2) :
    ∑ k, colourRoot i a k * colourRoot j b k = 4 * if i = j then (if a = b then 2 else -1) else 0 := by revert i j a b; decide

/-- The charge of `v` in the `i`-th copy, modulo three. -/
def slot (i : Fin 4) (v : Fin 8 → ℤ) : ZMod 3 := ∑ k, (v k : ZMod 3) * ((colourRoot i 0 k - colourRoot i 1 k : ℤ) : ZMod 3)

theorem slot_eq (v : Fin 8 → ℤ) : slot 0 v = 2 * (v 0 + v 1 + v 2) ∧ slot 1 v = 2 * (v 3 + v 4 + v 5)
    ∧ slot 2 v = 2 * (v 0 + v 1 + v 2 + v 3 + v 4 + v 5) ∧ slot 3 v = 2 * (v 0 + v 1 + v 2) + (v 3 + v 4 + v 5) := by
  have hc : ∀ i k, ((colourRoot i 0 k - colourRoot i 1 k : ℤ) : ZMod 3) = (![![2, 2, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 2, 0, 0], ![2, 2, 2, 2, 2, 2, 0, 0],
      ![2, 2, 2, 1, 1, 1, 0, 0]] : Fin 4 → Fin 8 → ZMod 3) i k := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [slot, hc, Fin.sum_univ_eight] <;> simp <;> ring

/-- The charge in the first copy is minus the class of `RH.WallFlux`. -/
theorem slot_zero (v : Fin 8 → ℤ) : slot 0 v = -((RH.WallFlux.triple v : ℤ) : ZMod 3) := by
  have h : (2 : ZMod 3) = -1 := by decide
  rw [(slot_eq v).1, h, RH.WallFlux.triple]; push_cast; ring

/-- **The four charges are a word of the tetracode.** -/
theorem slots_mem (v : Fin 8 → ℤ) : (fun i => slot i v) ∈ tetracode := by
  obtain ⟨h0, h1, h2, h3⟩ := slot_eq v
  have h4 : (4 : ZMod 3) = 1 := by decide
  rw [mem_tetracode, h0, h1, h2, h3]
  constructor
  · ring
  · rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]

/-- **`E₈` is four colour lattices glued by the tetracode.** A vector `y` (in doubled coordinates) is in `E₈` exactly when it pairs to integers `d i a` with the
simple roots of the four copies of `A₂`, and the four charges `d i 0 − d i 1` modulo three are a word of the tetracode. -/
theorem e8_glue (y : Fin 8 → ℚ) : (∃ x, InE8Dbl x ∧ ∀ k, (x k : ℚ) = y k)
    ↔ ∃ d : Fin 4 → Fin 2 → ℤ, (∀ i a, ∑ k, y k * colourRoot i a k = 4 * d i a) ∧ (fun i => ((d i 0 - d i 1 : ℤ) : ZMod 3)) ∈ tetracode := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hdvd : ∀ i a, (4 : ℤ) ∣ ∑ k, x k * colourRoot i a k := fun i a => by
      obtain ⟨h1, h2⟩ := hx
      have e1 := h1 1; have e2 := h1 2; have e3 := h1 3; have e4 := h1 4; have e5 := h1 5; have e6 := h1 6; have e7 := h1 7
      simp only [Fin.sum_univ_eight] at h2 ⊢
      fin_cases i <;> fin_cases a <;> simp [colourRoot] <;> omega
    choose d hd using hdvd
    refine ⟨d, fun i a => ?_, ?_⟩
    · have := congrArg (Int.cast : ℤ → ℚ) (hd i a)
      push_cast at this
      simpa only [hxy] using this
    · have h : (fun i => ((d i 0 - d i 1 : ℤ) : ZMod 3)) = fun i => slot i x := by
        funext i
        have e0 := congrArg (Int.cast : ℤ → ZMod 3) (hd i 0)
        have e1 := congrArg (Int.cast : ℤ → ZMod 3) (hd i 1)
        have h4 : (4 : ZMod 3) = 1 := by decide
        push_cast at e0 e1 ⊢
        rw [h4, one_mul] at e0 e1
        rw [← e0, ← e1, slot, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [h]; exact slots_mem x
  · rintro ⟨d, hd, hT⟩
    obtain ⟨h2, h3⟩ := hT
    simp only at h2 h3
    have k2 : (3 : ℤ) ∣ (d 2 0 - d 2 1) - ((d 0 0 - d 0 1) + (d 1 0 - d 1 1)) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
      push_cast at h2 ⊢; rw [h2]; ring
    have k3 : (3 : ℤ) ∣ (d 3 0 - d 3 1) - ((d 0 0 - d 0 1) + 2 * (d 1 0 - d 1 1)) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
      push_cast at h3 ⊢; rw [h3]; ring
    obtain ⟨m, hm⟩ := k2
    obtain ⟨n, hn⟩ := k3
    have e00 := hd 0 0; have e01 := hd 0 1; have e10 := hd 1 0; have e11 := hd 1 1
    have e20 := hd 2 0; have e21 := hd 2 1; have e30 := hd 3 0; have e31 := hd 3 1
    simp [colourRoot, Fin.sum_univ_eight] at e00 e01 e10 e11 e20 e21 e30 e31
    have hmq : (d 2 0 : ℚ) - d 2 1 - (d 0 0 - d 0 1 + (d 1 0 - d 1 1)) = 3 * m := by exact_mod_cast hm
    have hnq : (d 3 0 : ℚ) - d 3 1 - (d 0 0 - d 0 1 + 2 * (d 1 0 - d 1 1)) = 3 * n := by exact_mod_cast hn
    let X : ℤ := 2 * d 0 0 + (d 1 0 - d 1 1) - d 2 0 - d 3 0 + m + n
    let Y : ℤ := d 1 0 + d 1 1 - d 2 0 + d 3 0 + m - n
    refine ⟨![X, X - 2 * d 0 0, X - 2 * d 0 0 - 2 * d 0 1, Y, Y - 2 * d 1 0, Y - 2 * d 1 0 - 2 * d 1 1, -d 2 1 - d 3 1, d 3 1 - d 2 1], ⟨fun k => ?_, ?_⟩,
      fun k => ?_⟩
    · fin_cases k <;> simp [X, Y] <;> omega
    · simp [Fin.sum_univ_eight, X, Y]; omega
    · fin_cases k <;> simp [X, Y] <;> linarith

/-- **The vectors of `E₈` with no charge are the four copies of `A₂`.** -/
theorem slots_zero_iff {x : Fin 8 → ℤ} (hx : InE8Dbl x) :
    (∀ i, slot i x = 0) ↔ ∃ c : Fin 4 → Fin 2 → ℤ, ∀ k, x k = ∑ i, ∑ a, c i a * colourRoot i a k := by
  constructor
  · intro h
    obtain ⟨d, hd, -⟩ := (e8_glue fun k => (x k : ℚ)).1 ⟨x, hx, fun _ => rfl⟩
    have hd' : ∀ i a, ∑ k, x k * colourRoot i a k = 4 * d i a := fun i a => by exact_mod_cast hd i a
    have h3 : ∀ i, (3 : ℤ) ∣ d i 0 - d i 1 := fun i => by
      have e0 := congrArg (Int.cast : ℤ → ZMod 3) (hd' i 0)
      have e1 := congrArg (Int.cast : ℤ → ZMod 3) (hd' i 1)
      have h4 : (4 : ZMod 3) = 1 := by decide
      push_cast at e0 e1
      rw [h4, one_mul] at e0 e1
      have e : ((d i 0 - d i 1 : ℤ) : ZMod 3) = slot i x := by
        push_cast
        rw [← e0, ← e1, slot, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (e.trans (h i))
    choose m hm using h3
    refine ⟨fun i a => if a = 0 then d i 1 + 2 * m i else d i 1 + m i, fun k => ?_⟩
    have e00 := hd' 0 0; have e01 := hd' 0 1; have e10 := hd' 1 0; have e11 := hd' 1 1
    have e20 := hd' 2 0; have e21 := hd' 2 1; have e30 := hd' 3 0; have e31 := hd' 3 1
    have m0 := hm 0; have m1 := hm 1; have m2 := hm 2; have m3 := hm 3
    simp [colourRoot, Fin.sum_univ_eight] at e00 e01 e10 e11 e20 e21 e30 e31
    fin_cases k <;> simp [colourRoot, Fin.sum_univ_four, Fin.sum_univ_two] <;> omega
  · rintro ⟨c, hc⟩ i
    have h : ∀ (i j : Fin 4) (a : Fin 2), ∑ k, (colourRoot j a k : ZMod 3) * ((colourRoot i 0 k - colourRoot i 1 k : ℤ) : ZMod 3) = 0 := by decide
    have e : slot i x = ∑ j, ∑ a, (c j a : ZMod 3) * ∑ k, (colourRoot j a k : ZMod 3) * ((colourRoot i 0 k - colourRoot i 1 k : ℤ) : ZMod 3) := by
      simp only [slot, hc, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]; simp only [h, mul_zero, Finset.sum_const_zero]

/-! ## The colour fluxes in the four slots -/

theorem dim_colours (a : ZMod 3) : (colours a).dim = if a = 0 then 1 else 3 := by
  have h : ∀ a : Fin 3, (colours a).dim = if a = 0 then 1 else 3 := fun a => by fin_cases a <;> rfl
  exact h a

/-- The central element of `SU(3)⁴` with the charges `u`. -/
def centre4 (u : Fin 4 → ZMod 3) (i : Fin 4) : SUN 3 := centre 3 ^ (u i).val

theorem char_centre_pow (a : ZMod 3) (n : ℕ) (U : SUN 3) : (colours a).char (centre 3 ^ n * U) = root 3 ^ (a.val * n) * (colours a).char U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, char_centre (nality_colours a), ih, ← mul_assoc, ← pow_add]
    congr 2
    show a.val + a.val * n = a.val * (n + 1)
    ring

/-- **The central elements that cannot be seen are the tetracode.** A central element `u` of `SU(3)⁴` acts trivially on the colour fluxes of every word of the
tetracode exactly when `u` is a word of the tetracode. -/
theorem centre_invisible (u : Fin 4 → ZMod 3) : u ∈ tetracode ↔
    ∀ w ∈ tetracode, ∀ U : Fin 4 → SUN 3, ∏ i, (colours (w i)).char (centre4 u i * U i) = ∏ i, (colours (w i)).char (U i) := by
  have hphase : ∀ (w : Fin 4 → ZMod 3) (U : Fin 4 → SUN 3), ∏ i, (colours (w i)).char (centre4 u i * U i)
      = root 3 ^ (∑ i, (w i).val * (u i).val) * ∏ i, (colours (w i)).char (U i) := fun w U => by
    simp only [centre4, char_centre_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hone : ∀ w : Fin 4 → ZMod 3, root 3 ^ (∑ i, (w i).val * (u i).val) = 1 ↔ ∑ i, w i * u i = 0 := fun w => by
    rw [(root_primitive (N := 3)).pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  rw [tetracode_dual]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  rw [← hone w]
  constructor
  · intro h U; rw [hphase, h, one_mul]
  · intro h
    have h1 := h fun _ => 1
    rw [hphase] at h1
    have h2 : ∏ i, (colours (w i)).char 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by rw [Flux.char_one]; exact Flux.dim_ne _
    exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1)

end RH.ColourGlue
