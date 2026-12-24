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

attribute [local irreducible] RH.Thesis.PackingE8.e8RootsDbl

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

/-- **The roots of a word are the states of its colour fluxes**: `x ↦` its pairings is a bijection from the roots with charges `w ≠ 0` to the choices of one state of
the flux `w i` in each slot. -/
theorem roots_states {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) :
    Set.BijOn pairing (rootsOf w) (Fintype.piFinset fun i => states (w i)) := by
  have h3 := sum_occupied hw h0
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun d hd => ?_⟩
  · obtain ⟨⟨hE, hn⟩, hs⟩ := mem_rootsOf.1 hx
    have hq := norm_pairing hE
    rw [hn] at hq
    have hq3 : ∑ i, quad (pairing x i) = 3 := by linarith
    have hge : ∀ i, (if w i = 0 then (0 : ℤ) else 1) ≤ quad (pairing x i) := fun i => by
      split_ifs with hi
      · exact quad_nonneg _
      · by_contra hlt
        have hz := quad_eq_zero (le_antisymm (by omega) (quad_nonneg (pairing x i)))
        have := pairing_slot hE i
        rw [hz, hs i] at this
        exact hi (by rw [← this]; decide)
    have heq : ∀ i, quad (pairing x i) = if w i = 0 then (0 : ℤ) else 1 := fun i =>
      ((Finset.sum_eq_sum_iff_of_le fun i _ => hge i).1 (by rw [h3, hq3]) i (Finset.mem_univ i)).symm
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have hi := heq i
    split_ifs at hi with hwi
    · rw [quad_eq_zero hi, hwi]; decide
    · have := mem_states_of_quad hi
      rwa [pairing_slot hE i, hs i] at this
  · obtain ⟨⟨hE, -⟩, -⟩ := mem_rootsOf.1 hx
    obtain ⟨⟨hE', -⟩, -⟩ := mem_rootsOf.1 hy
    have hp : ∀ i a, ∑ k, x k * colourRoot i a k = ∑ k, y k * colourRoot i a k := fun i a => by
      have e := congrFun hxy i
      have e1 := pairing_spec hE i
      have e2 := pairing_spec hE' i
      rw [e] at e1
      fin_cases a
      · exact e1.1.trans e2.1.symm
      · exact e1.2.trans e2.2.symm
    have e00 := hp 0 0; have e01 := hp 0 1; have e10 := hp 1 0; have e11 := hp 1 1
    have e20 := hp 2 0; have e21 := hp 2 1; have e30 := hp 3 0; have e31 := hp 3 1
    simp [colourRoot, Fin.sum_univ_eight] at e00 e01 e10 e11 e20 e21 e30 e31
    funext k
    fin_cases k <;> simp <;> omega
  · have hd' := fun i => quad_of_mem (Fintype.mem_piFinset.1 (Finset.mem_coe.1 hd) i)
    have hword : (fun i => (((d i).1 - (d i).2 : ℤ) : ZMod 3)) = w := funext fun i => (hd' i).2
    -- the vector with the given pairings
    let y : Fin 8 → ℚ := fun k => ∑ i, ((2 * (d i).1 + (d i).2 : ℚ) / 3 * colourRoot i 0 k + ((d i).1 + 2 * (d i).2 : ℚ) / 3 * colourRoot i 1 k)
    have hy : ∀ i a, ∑ k, y k * colourRoot i a k = 4 * (((![(d i).1, (d i).2] : Fin 2 → ℤ) a : ℤ) : ℚ) := fun i a => by
      simp only [y, Fin.sum_univ_eight, Fin.sum_univ_four]
      fin_cases i <;> fin_cases a <;> simp [colourRoot] <;> ring
    obtain ⟨x, hE, hx⟩ := (e8_glue y).2 ⟨fun i => ![(d i).1, (d i).2], hy, by
      have : (fun i => (((![(d i).1, (d i).2] : Fin 2 → ℤ) 0 - (![(d i).1, (d i).2] : Fin 2 → ℤ) 1 : ℤ) : ZMod 3)) = w := hword
      rw [this]; exact hw⟩
    have hpair : pairing x = d := by
      funext i
      have h1 := pairing_spec hE i
      have h2 := hy i 0
      have h4 := hy i 1
      simp only [← hx] at h2 h4
      have h5 : ∑ k, x k * colourRoot i 0 k = 4 * (d i).1 := by exact_mod_cast h2
      have h6 : ∑ k, x k * colourRoot i 1 k = 4 * (d i).2 := by exact_mod_cast h4
      exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])
    refine ⟨x, mem_rootsOf.2 ⟨⟨hE, ?_⟩, fun i => ?_⟩, hpair⟩
    · have hq := norm_pairing hE
      rw [hpair, Finset.sum_congr rfl fun i _ => (hd' i).1, h3] at hq
      linarith
    · rw [← pairing_slot hE i, hpair]; exact (hd' i).2

/-- **27 roots have each of the eight words other than zero.** -/
theorem card_rootsOf {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : (rootsOf w).card = 27 := by
  have h := (roots_states hw h0)
  have h1 : (rootsOf w).card = (Fintype.piFinset fun i => states (w i)).card :=
    Finset.card_bij (fun x _ => pairing x) (fun x hx => Finset.mem_coe.1 (h.mapsTo hx)) (fun x hx y hy e => h.injOn hx hy e) fun d hd => by
      obtain ⟨x, hx, e⟩ := h.surjOn (Finset.mem_coe.2 hd); exact ⟨x, hx, e⟩
  rw [h1, Fintype.card_piFinset]
  simp only [card_states, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [show (Finset.univ.filter fun i => ¬ w i = 0).card = 3 from tetracode_weight hw h0]; norm_num

/-- A set of 240 elements sorted by the words of the tetracode, with 27 for each word other than zero, has 24 for zero. -/
theorem card_by_word {X : Type} (s : Finset X) (f : X → Fin 4 → ZMod 3) (hf : ∀ x, f x ∈ tetracode)
    (h : ∀ w ∈ tetracode, w ≠ 0 → (s.filter fun x => ∀ i, f x i = w i).card = 27) (hs : s.card = 240) :
    (s.filter fun x => ∀ i, f x i = (0 : Fin 4 → ZMod 3) i).card = 24 := by
  let T : Finset (Fin 4 → ZMod 3) := Finset.univ.filter fun w => w ∈ tetracode
  have h0 : (0 : Fin 4 → ZMod 3) ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, tetracode.zero_mem⟩
  have hT : (T.erase 0).card = 8 := by rw [Finset.card_erase_of_mem h0, show T.card = 9 from card_tetracode]
  have h2 : ∀ w, (s.filter fun x => f x = w) = s.filter fun x => ∀ i, f x i = w i := fun w => Finset.filter_congr fun x _ => funext_iff
  rw [Finset.card_eq_sum_card_fiberwise (s := s) (f := f) (t := T) fun x _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf x⟩)] at hs
  simp only [h2] at hs
  rw [← Finset.add_sum_erase _ _ h0, Finset.sum_congr rfl fun w hw =>
    h w (Finset.mem_filter.1 (Finset.mem_of_mem_erase hw)).2 (Finset.ne_of_mem_erase hw), Finset.sum_const, hT, smul_eq_mul] at hs
  omega

/-- **24 roots have no charge**: the roots of the four copies of `A₂`. -/
theorem card_rootsOf_zero : (rootsOf 0).card = 24 :=
  card_by_word RH.Thesis.PackingE8.e8RootsDbl (fun x i => slot i x) slots_mem (fun _ hw h0 => card_rootsOf hw h0) RH.Thesis.PackingE8.e8RootsDbl_card

/-- **The states of a colour flux are as many as its dimension.** -/
theorem card_states_eq_dim (a : ZMod 3) : (states a).card = (colours a).dim := by rw [card_states, dim_colours]

/-- The 27 roots of a word are the product of the dimensions of the colour fluxes in its four slots. -/
theorem roots_dim {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : (rootsOf w).card = ∏ i, (colours (w i)).dim := by
  rw [card_rootsOf hw h0]
  simp only [dim_colours, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [show (Finset.univ.filter fun i => ¬ w i = 0).card = 3 from tetracode_weight hw h0]; norm_num

end RH.ColourGlue
