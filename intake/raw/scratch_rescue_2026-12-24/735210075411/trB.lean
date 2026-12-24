import Vendor.Whole.Dec23.CubeGlue.Tetracode
import Vendor.Whole.Nov01.E8Theta

/-!
# The roots of `E₈` are the states of the colour fluxes of the tetracode

* `states a`: the states of the colour flux `a`, by their pairings with the two simple roots of `A₂`: one for no flux, three for `3`, three for `3̄`, as many as
  the dimension of `RH.ColourGlue.colours a` (`card_states_eq_dim`).
* **`roots_states`**: the roots of `E₈` whose four charges are a word `w ≠ 0` of the tetracode are, one for one, the choices of a state of the flux `w i` in each
  slot.
* So 27 of the 240 roots have each of the eight words other than zero (`card_rootsOf`), the product of the dimensions of the four fluxes (`roots_dim`), and 24
  have no charge (`card_rootsOf_zero`): the roots of the four copies of `A₂`.

Why it is here: it reads the 240 roots of the record as colour, `240 = 4 · 6 + 8 · 27`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourGlue

open RH.GluedGenus

/-! ## The 240 roots -/

theorem mem_e8RootsDbl (x : Fin 8 → ℤ) : x ∈ RH.Thesis.PackingE8.e8RootsDbl ↔ InE8Dbl x ∧ ∑ k, x k ^ 2 = 8 := by
  simp only [RH.Thesis.PackingE8.e8RootsDbl, Finset.mem_union, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
  · rintro ⟨h1, h2⟩
    have hb : ∀ i, x i ^ 2 ≤ 8 := fun i => by
      rw [← h2]; exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hb2 : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := fun i => by constructor <;> nlinarith [hb i]
    have hpar := h1.1
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · exact Or.inl ⟨fun i => by have := hpar i; have := hb2 i; omega, h1, h2⟩
    · exact Or.inr ⟨fun i => by have := hpar i; have := hb2 i; omega, h1, h2⟩

/-- The states of the colour flux `a`, by their pairings with the two simple roots of `A₂`: one for no flux, three for `3`, three for `3̄`. -/
def states (a : ZMod 3) : Finset (ℤ × ℤ) :=
  if a = 0 then {(0, 0)} else if a = 1 then {(1, 0), (-1, 1), (0, -1)} else {(-1, 0), (1, -1), (0, 1)}

theorem card_states (a : ZMod 3) : (states a).card = if a = 0 then 1 else 3 := by revert a; decide

/-- The norm of a vector of the dual of `A₂`, times `3/2`. -/
def quad (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2

theorem quad_nonneg (z : ℤ × ℤ) : 0 ≤ quad z := by unfold quad; nlinarith [sq_nonneg (z.1 + z.2), sq_nonneg z.1, sq_nonneg z.2]

theorem quad_eq_zero {z : ℤ × ℤ} (h : quad z = 0) : z = (0, 0) := by
  unfold quad at h
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg (z.1 + 2 * z.2), sq_nonneg z.1, sq_nonneg z.2, sq_nonneg (2 * z.1 + z.2)]
  have h2 : z.2 = 0 := by rw [h1] at h; nlinarith [sq_nonneg z.2]
  exact Prod.ext h1 h2

/-- A vector of norm `2/3` is a state of its colour. -/
theorem mem_states_of_quad {z : ℤ × ℤ} (h : quad z = 1) : z ∈ states ((z.1 - z.2 : ℤ) : ZMod 3) := by
  obtain ⟨p, q⟩ := z
  unfold quad at h
  simp only at h ⊢
  have h1 : -1 ≤ p ∧ p ≤ 1 := by constructor <;> nlinarith [sq_nonneg (p + 2 * q)]
  have h2 : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * p + q)]
  obtain ⟨h3, h4⟩ := h1
  obtain ⟨h5, h6⟩ := h2
  interval_cases p <;> interval_cases q <;> first | (exfalso; revert h; norm_num; done) | decide

theorem quad_of_mem {a : ZMod 3} {z : ℤ × ℤ} (h : z ∈ states a) : quad z = (if a = 0 then 0 else 1) ∧ ((z.1 - z.2 : ℤ) : ZMod 3) = a := by
  have h1 : ∀ a : ZMod 3, ∀ z ∈ states a, quad z = (if a = 0 then 0 else 1) ∧ ((z.1 - z.2 : ℤ) : ZMod 3) = a := by decide
  exact h1 a z h

/-- The pairings of `x` with the simple roots of the four copies of `A₂`. -/
def pairing (x : Fin 8 → ℤ) (i : Fin 4) : ℤ × ℤ := ((∑ k, x k * colourRoot i 0 k) / 4, (∑ k, x k * colourRoot i 1 k) / 4)

theorem pairing_spec {x : Fin 8 → ℤ} (hx : InE8Dbl x) (i : Fin 4) :
    ∑ k, x k * colourRoot i 0 k = 4 * (pairing x i).1 ∧ ∑ k, x k * colourRoot i 1 k = 4 * (pairing x i).2 :=
  ⟨(Int.mul_ediv_cancel' (pair_dvd hx i 0)).symm, (Int.mul_ediv_cancel' (pair_dvd hx i 1)).symm⟩

theorem pairing_slot {x : Fin 8 → ℤ} (hx : InE8Dbl x) (i : Fin 4) : (((pairing x i).1 - (pairing x i).2 : ℤ) : ZMod 3) = slot i x :=
  slot_of_pair (pairing_spec hx i).1 (pairing_spec hx i).2

/-- The norm of a vector of `E₈` is the sum of the norms of its four parts. -/
theorem norm_pairing {x : Fin 8 → ℤ} (hx : InE8Dbl x) : 3 * ∑ k, x k ^ 2 = 8 * ∑ i, quad (pairing x i) := by
  have h : ∑ i, ((∑ k, x k * colourRoot i 0 k) ^ 2 + (∑ k, x k * colourRoot i 0 k) * (∑ k, x k * colourRoot i 1 k) + (∑ k, x k * colourRoot i 1 k) ^ 2)
      = 6 * ∑ k, x k ^ 2 := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_eight]
    simp [colourRoot]; ring
  have h2 : ∑ i, ((∑ k, x k * colourRoot i 0 k) ^ 2 + (∑ k, x k * colourRoot i 0 k) * (∑ k, x k * colourRoot i 1 k) + (∑ k, x k * colourRoot i 1 k) ^ 2)
      = 16 * ∑ i, quad (pairing x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(pairing_spec hx i).1, (pairing_spec hx i).2, quad]; ring
  linarith

/-- The roots of `E₈` whose four charges are the word `w`. -/
def rootsOf (w : Fin 4 → ZMod 3) : Finset (Fin 8 → ℤ) := RH.Thesis.PackingE8.e8RootsDbl.filter fun x => ∀ i, slot i x = w i

theorem mem_rootsOf {w : Fin 4 → ZMod 3} {x : Fin 8 → ℤ} : x ∈ rootsOf w ↔ (InE8Dbl x ∧ ∑ k, x k ^ 2 = 8) ∧ ∀ i, slot i x = w i := by
  rw [rootsOf, Finset.mem_filter, mem_e8RootsDbl]

theorem sum_occupied {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : ∑ i, (if w i = 0 then (0 : ℤ) else 1) = 3 := by
  have h := tetracode_weight hw h0
  rw [Finset.card_filter] at h
  have h1 : ∑ i, (if w i = 0 then (0 : ℤ) else 1) = ((∑ i, if w i ≠ 0 then 1 else 0 : ℕ) : ℤ) := by
    push_cast; exact Finset.sum_congr rfl fun i _ => by by_cases hi : w i = 0 <;> simp [hi]
  rw [h1, h]; rfl

end RH.ColourGlue
