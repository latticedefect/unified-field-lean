import Vendor.Whole.Dec25.AbcStacking.ColourHand
import Vendor.Whole.Dec24.NiemeierClasses.Theta24

/-!
# Twelve crystals weigh the handedness of a universe five eighths
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourStack

open RH.ColourGlue RH.HoleComplexTime RH.HalphenFlow RH.GaussMean RH.AbcStacking RH.NiemeierClasses RH.PlaneJoins RH.AbsoluteShtuka
open Matrix
open scoped Real

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq instDecidableEqFin

/-! ## 1. The Golay code is its own dual -/

theorem golay_add (c c' : Fin 6 → ZMod 3) : golay (c + c') = golay c + golay c' := by
  funext i
  fin_cases i <;> simp [golay] <;> ring

theorem golay_norm : ∀ c : Fin 6 → ZMod 3, ∑ i, golay c i * golay c i = 0 := by decide +kernel

theorem golay_orth (c c' : Fin 6 → ZMod 3) : ∑ i, golay c i * golay c' i = 0 := by
  have h := golay_norm (c + c')
  have h1 := golay_norm c
  have h2 := golay_norm c'
  have e : ∑ i, golay (c + c') i * golay (c + c') i = ∑ i, golay c i * golay c i + ∑ i, golay c' i * golay c' i + 2 * ∑ i, golay c i * golay c' i := by
    rw [golay_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  rw [h, h1, h2] at e
  have h3 := three_zero
  linear_combination (∑ i, golay c i * golay c' i) * h3 + e

/-- The first six letters from the last six. -/
def head6 (v : Fin 6 → ZMod 3) (j : Fin 6) : ZMod 3 := -∑ k : Fin 6, v k * golay (Pi.single j 1) (Fin.natAdd 6 k)

theorem golay_head : ∀ v : Fin 6 → ZMod 3, (∀ j : Fin 6, golay (head6 v) (Fin.castAdd 6 j) = head6 v j) ∧ ∀ k : Fin 6, golay (head6 v) (Fin.natAdd 6 k) = v k := by
  decide +kernel

theorem golay_unit : ∀ j i : Fin 6, golay (Pi.single j 1) (Fin.castAdd 6 i) = if i = j then 1 else 0 := by decide +kernel

/-- **A word at right angles to all words is a word.** -/
theorem golay_dual {w : Fin 12 → ZMod 3} (h : ∀ c, ∑ i, w i * golay c i = 0) : w ∈ Set.range golay := by
  let v : Fin 6 → ZMod 3 := fun k => w (Fin.natAdd 6 k)
  have h1 : ∀ j : Fin 6, w (Fin.castAdd 6 j) = head6 v j := fun j => by
    have e := h (Pi.single j 1)
    rw [Fin.sum_univ_add (a := 6) (b := 6) (fun i : Fin (6 + 6) => w i * golay (Pi.single j 1) i)] at e
    simp only [golay_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    exact eq_neg_of_add_eq_zero_left e
  refine ⟨head6 v, funext fun i => ?_⟩
  obtain ⟨g1, g2⟩ := golay_head v
  refine Fin.addCases (m := 6) (n := 6) (motive := fun i : Fin (6 + 6) => golay (head6 v) i = w i) (fun j => ?_) (fun k => ?_) i
  · rw [g1 j, h1 j]
  · exact g2 k

/-! ## 2. Four crystals in eight dimensions -/

/-- The pairing of two states of a crystal. -/
def pairA (d e : ℚ × ℚ) : ℚ := (2 * d.1 * e.1 + d.1 * e.2 + d.2 * e.1 + 2 * d.2 * e.2) / 3

/-- The states of a vector of `ℚ⁸` in four crystals at right angles. -/
def part8 (u : Fin 8 → ℚ) : Fin 4 → ℚ × ℚ :=
  ![(u 1, (u 0 - u 1 - u 2 - u 3) / 2), ((u 2 - u 3 - u 4 - u 5) / 2, u 5), ((-u 0 - u 2 - u 4 + u 6) / 2, -u 6), ((-u 0 - u 3 + u 4 + u 7) / 2, -u 7)]

/-- The vector with these states. -/
def whole8 (d : Fin 4 → ℚ × ℚ) : Fin 8 → ℚ :=
  let p := fun l => (2 * (d l).1 + (d l).2) / 3
  let q := fun l => ((d l).1 + 2 * (d l).2) / 3
  ![q 0 - p 2 - p 3, 2 * p 0 - q 0, -q 0 + p 1 - p 2, -q 0 - p 1 - p 3, -p 1 - p 2 + p 3, -p 1 + 2 * q 1, p 2 - 2 * q 2, p 3 - 2 * q 3]

theorem part8_whole8 (d : Fin 4 → ℚ × ℚ) (l : Fin 4) : part8 (whole8 d) l = d l := by
  fin_cases l <;> refine Prod.ext ?_ ?_ <;> simp [part8, whole8] <;> ring

theorem whole8_part8 (u : Fin 8 → ℚ) (k : Fin 8) : whole8 (part8 u) k = u k := by
  fin_cases k <;> simp [part8, whole8] <;> ring

theorem dot8 (u v : Fin 8 → ℚ) : ∑ k, u k * v k = 2 * ∑ l, pairA (part8 u l) (part8 v l) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four, part8, pairA]
  ring

theorem part8_add (u v : Fin 8 → ℚ) (l : Fin 4) : part8 (u + v) l = part8 u l + part8 v l := by
  fin_cases l <;> refine Prod.ext ?_ ?_ <;> simp [part8] <;> ring

/-! ## 3. Twelve crystals in twenty-four dimensions -/

/-- The states of a vector of `ℚ²⁴` in twelve crystals, four in each block of eight. -/
def states12 (x : V24) (i : Fin 12) : ℚ × ℚ :=
  part8 (fun k => x (finProdFinEquiv (m := 3) (n := 8) ((finProdFinEquiv (m := 3) (n := 4)).symm i |>.1, k))) ((finProdFinEquiv (m := 3) (n := 4)).symm i).2

def whole12 (d : Fin 12 → ℚ × ℚ) : V24 := fun n =>
  whole8 (fun l => d (finProdFinEquiv (m := 3) (n := 4) ((finProdFinEquiv (m := 3) (n := 8)).symm n |>.1, l))) ((finProdFinEquiv (m := 3) (n := 8)).symm n).2

theorem states_whole (d : Fin 12 → ℚ × ℚ) (i : Fin 12) : states12 (whole12 d) i = d i := by
  unfold states12 whole12
  simp only [Equiv.symm_apply_apply]
  rw [part8_whole8]
  exact congrArg d (Equiv.apply_symm_apply _ _)

theorem whole_states (x : V24) : whole12 (states12 x) = x := by
  funext n
  unfold states12 whole12
  simp only [Equiv.symm_apply_apply]
  refine (whole8_part8 _ _).trans ?_
  exact congrArg x (Equiv.apply_symm_apply _ _)

theorem dot24 (x y : V24) : x ⬝ᵥ y = 2 * ∑ i, pairA (states12 x i) (states12 y i) := by
  rw [dotProduct, ← (finProdFinEquiv (m := 3) (n := 8)).sum_comp, ← (finProdFinEquiv (m := 3) (n := 4)).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (dot8 (fun k => x (finProdFinEquiv (j, k))) (fun k => y (finProdFinEquiv (j, k)))).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  unfold states12
  simp only [Equiv.symm_apply_apply]

theorem states_add (x y : V24) (i : Fin 12) : states12 (x + y) i = states12 x i + states12 y i := part8_add _ _ _

/-- A state as a pair of rational numbers. -/
def cst (z : ℤ × ℤ) : ℚ × ℚ := (z.1, z.2)

/-- The vector of a state of the twelve crystals. -/
def ofState (z : Fin 12 → ℤ × ℤ) : V24 := whole12 fun i => cst (z i)

theorem states_ofState (z : Fin 12 → ℤ × ℤ) (i : Fin 12) : states12 (ofState z) i = cst (z i) := states_whole _ i

theorem ofState_eq {x : V24} {z : Fin 12 → ℤ × ℤ} (h : ∀ i, states12 x i = cst (z i)) : ofState z = x := by
  rw [← whole_states x]
  exact congrArg whole12 (funext fun i => (h i).symm)

theorem ofState_injective : Function.Injective ofState := fun z w h => by
  funext i
  have e := (states_ofState z i).symm.trans ((congrArg (fun x => states12 x i) h).trans (states_ofState w i))
  simp only [cst, Prod.ext_iff] at e
  exact Prod.ext (by exact_mod_cast e.1) (by exact_mod_cast e.2)

theorem ofState_add (z w : Fin 12 → ℤ × ℤ) : ofState z + ofState w = ofState (z + w) := by
  refine (ofState_eq fun i => ?_).symm
  rw [states_add, states_ofState, states_ofState]
  refine Prod.ext ?_ ?_ <;> simp [cst]

/-- The pairing of two states, three times. -/
def pairZ (z w : Fin 12 → ℤ × ℤ) : ℤ := ∑ i, (2 * (z i).1 * (w i).1 + (z i).1 * (w i).2 + (z i).2 * (w i).1 + 2 * (z i).2 * (w i).2)

theorem dot_ofState (z w : Fin 12 → ℤ × ℤ) : ofState z ⬝ᵥ ofState w = 2 * ((pairZ z w : ℚ) / 3) := by
  rw [dot24, pairZ, Int.cast_sum, Finset.sum_div]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [states_ofState, states_ofState]
  simp only [pairA, cst]
  push_cast
  ring

theorem pairZ_word (z w : Fin 12 → ℤ × ℤ) : ((pairZ z w : ℤ) : ZMod 3) = 2 * ∑ i, word z i * word w i := by
  rw [pairZ, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold word
  push_cast
  linear_combination (((z i).1 : ZMod 3) * (w i).2 + (z i).2 * (w i).1) * three_zero

theorem whole_iff_orth (z w : Fin 12 → ℤ × ℤ) : (∃ t : ℤ, ofState z ⬝ᵥ ofState w = 2 * t) ↔ ∑ i, word z i * word w i = 0 := by
  have h3 : (3 : ℤ) ∣ pairZ z w ↔ ∑ i, word z i * word w i = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3]
    push_cast
    rw [pairZ_word]
    have k : ∀ s : ZMod 3, 2 * s = 0 ↔ s = 0 := by decide
    exact k _
  rw [← h3, dot_ofState]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : (pairZ z w : ℚ) = 3 * t := by linarith
    exact_mod_cast this
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; push_cast; ring⟩

theorem pairZ_self (z : Fin 12 → ℤ × ℤ) : pairZ z z = 2 * size z := by
  rw [pairZ, size, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold quad; ring

theorem word_add (z w : Fin 12 → ℤ × ℤ) : word (z + w) = word z + word w := by
  funext i
  simp only [word, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem word_neg (z : Fin 12 → ℤ × ℤ) : word (-z) = -word z := by
  funext i
  simp only [word, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem golay_zero : golay 0 = 0 := by decide

theorem golay_neg (c : Fin 6 → ZMod 3) : golay (-c) = -golay c := by
  have h := golay_add (-c) c
  rw [neg_add_cancel, golay_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **The lattice of twelve crystals glued by the Golay code.** -/
def twelveLat : AddSubgroup V24 where
  carrier := {x | ∃ z, word z ∈ Set.range golay ∧ ofState z = x}
  add_mem' := by
    rintro _ _ ⟨z, ⟨c, hc⟩, rfl⟩ ⟨w, ⟨c', hc'⟩, rfl⟩
    exact ⟨z + w, ⟨c + c', by rw [golay_add, hc, hc', word_add]⟩, (ofState_add z w).symm⟩
  zero_mem' := ⟨0, ⟨0, by rw [golay_zero]; funext i; simp [word]⟩, by
    have h := ofState_add 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h.symm⟩
  neg_mem' := by
    rintro _ ⟨z, ⟨c, hc⟩, rfl⟩
    refine ⟨-z, ⟨-c, by rw [golay_neg, hc, word_neg]⟩, ?_⟩
    have h := ofState_add z (-z)
    have h0 := ofState_add 0 0
    rw [add_zero] at h0
    rw [add_neg_cancel, left_eq_add.1 h0.symm] at h
    exact eq_neg_of_add_eq_zero_right h

theorem mem_twelve {z : Fin 12 → ℤ × ℤ} : ofState z ∈ twelveLat ↔ word z ∈ Set.range golay :=
  ⟨fun ⟨_, hw, e⟩ => ofState_injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- A step inside the layer of the crystal `i` reads off a coordinate of the state. -/
theorem dot_step (x : V24) (i : Fin 12) (s : ℤ × ℤ) : x ⬝ᵥ ofState (Pi.single i s) = 2 * pairA (states12 x i) (cst s) := by
  rw [dot24, Finset.sum_eq_single i]
  · rw [states_ofState, Pi.single_eq_same]
  · intro j _ hj
    rw [states_ofState, Pi.single_eq_of_ne hj]
    simp [pairA, cst]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem word_step (i : Fin 12) {s : ℤ × ℤ} (hs : ((s.1 - s.2 : ℤ) : ZMod 3) = 0) : word (Pi.single i s) = 0 := by
  funext j
  unfold word
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same]
    exact hs
  · rw [Pi.single_eq_of_ne h]
    simp

/-- **It is even and its own dual.** -/
theorem twelve_good : GoodLatN twelveLat where
  integral := by
    rintro _ ⟨z, ⟨c, hc⟩, rfl⟩ _ ⟨w, ⟨c', hc'⟩, rfl⟩
    refine (whole_iff_orth z w).2 ?_
    rw [← hc, ← hc']
    exact golay_orth c c'
  even := by
    rintro _ ⟨z, ⟨c, hc⟩, rfl⟩
    have h : (3 : ℤ) ∣ size z := by
      rw [whole_iff, ← hc]
      rcases golay_values c with k | k | k | k <;> rw [k] <;> decide
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    rw [dot_ofState, pairZ_self, ht]
    push_cast
    ring
  dual := by
    intro x hx
    have h0 : (0 : Fin 12 → ZMod 3) ∈ Set.range golay := ⟨0, golay_zero⟩
    have h1 : ∀ i, ∃ z : ℤ × ℤ, states12 x i = cst z := fun i => by
      obtain ⟨m, hm⟩ := hx _ (mem_twelve.2 (by rw [word_step i (s := (2, -1)) (by decide)]; exact h0))
      obtain ⟨n, hn⟩ := hx _ (mem_twelve.2 (by rw [word_step i (s := (-1, 2)) (by decide)]; exact h0))
      rw [dot_step] at hm hn
      simp only [pairA, cst] at hm hn
      push_cast at hm hn
      refine ⟨(m, n), Prod.ext ?_ ?_⟩
      · show (states12 x i).1 = (m : ℚ)
        linarith
      · show (states12 x i).2 = (n : ℚ)
        linarith
    choose z hz using h1
    have e : ofState z = x := ofState_eq hz
    rw [← e]
    refine mem_twelve.2 (golay_dual fun c => ?_)
    have hw : word (fun i => (((golay c i).val : ℤ), (0 : ℤ))) = golay c := by
      funext i
      unfold word
      simp
    have h2 := hx _ (mem_twelve.2 (by rw [hw]; exact ⟨c, rfl⟩))
    rw [← e, whole_iff_orth, hw] at h2
    exact h2

end RH.ColourStack
#print axioms RH.ColourStack.golay_dual
#print axioms RH.ColourStack.golay_orth
#print axioms RH.ColourStack.dot24
#print axioms RH.ColourStack.twelve_good
