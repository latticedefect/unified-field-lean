import Vendor.Whole.Dec25.AbcStacking.ColourHand
import Vendor.Whole.Dec24.NiemeierClasses.Theta24

/-!
# Twelve crystals weigh the handedness of a universe five eighths, and the three colours of one crystal give it whole

Tom, 2026-12-25: "3 is color … 111 is time and there we have likely our codes", "yeah its a time crystal and chirality abc stacking", "Push, keep chasing".

`ColourHand.lean`: every even self-dual lattice of dimension 24 gives the handed part of a universe's stacking peak a weight set by its number of roots. Here the twelve crystals whose colours are a word of the ternary Golay
code are shown to be such a lattice.

* `golay_dual`: a word at right angles to all words of the Golay code is a word of it. **`twelve_good`**: the states of twelve crystals glued by the code are an even self-dual lattice `twelveLat` of `ℚ²⁴`.
  `twelve_heat`: its heat is `twelveSum`. `twelve_roots`: it has `72` roots, the six steps inside a layer in each crystal; the coloured states are all heavier (`golay_gap`).
* **`twelve_see_hand`**: `c¹² · twelveSum y = Re(F³)² + 5/8 · Im(F³)²`, for a universe with the faces `p > q > r`, `F = p + ωq + ω²r`, at the time `y` of its hole; `c` is the arithmetic–geometric mean of `√(q − r)` and `√(p − r)`.
  `twelve_axis`: so the term that `golay_minus_cube` left over is `648 Δ`.
* **`colours_make_disc`**: with `a`, `b` the shares of no colour and of a colour in one crystal, `(b(a³ − b³))³ = 27 Δ`. **`hand_from_colours`**: `27 hand² = 256 (c⁴ b(a³ − b³))³`: the handedness of the universe from the colours
  of one crystal, with no lattice left in the statement. The factor `b` would vanish with the colour frozen out, the factor `a³ − b³` with the three colours alike: a universe is handed because its crystal is
  neither. `never_balanced`: `0 < b < a` at every time.

**Triviality check.** Known: the lattice is Niemeier's with the root system `A₂¹²`, glued by the Golay code (Conway and Sloane, chapters 7 and 16), and `b(a³ − b³) = 3 η⁸` is in the Borweins' work on cubic theta functions. The proof here is
by the lattice and its roots, not by products. New in the tree: the lattice from its states, and the joins with the hole and the universe. The two limits `b → 0` and `b → a` are `cold_confines` and `hot_frees` in `ColourFlip.lean`.

What is not here: which hand it is, since the square cannot tell left from right; that `twelveLat` is isometric to the tree's `RH.NiemeierClasses.latA2_12`, which has as many roots; a mechanism, by which colour would make a universe handed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourStack

open RH.ColourGlue RH.HoleComplexTime RH.HalphenFlow RH.GaussMean RH.AbcStacking RH.NiemeierClasses RH.PlaneJoins RH.AbsoluteShtuka
open Matrix
open scoped Real

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq instDecidableEqFin Int.instDecidableEq instDecidableEqProd instDecidableEqNat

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
    have a : ((pairZ z w : ℤ) : ZMod 3) = 0 ↔ (3 : ℤ) ∣ pairZ z w := ZMod.intCast_zmod_eq_zero_iff_dvd _ 3
    rw [← a, pairZ_word]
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

theorem golay_zero : golay 0 = 0 := by
  funext i
  fin_cases i <;> simp [golay]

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

/-! ## 4. Its heat is the sum over the twelve crystals -/

/-- The states of `n` crystals with the colours `w`. -/
theorem word_sum_n {n : ℕ} {y : ℝ} (hy : 0 < y) (w : Fin n → ZMod 3) :
    HasSum (Set.indicator {z | word z = w} fun z : Fin n → ℤ × ℤ => ∏ i, heat y (z i)) (∏ i, share (w i) y) := by
  have h0 : ∀ (i : Fin n) (z : ℤ × ℤ), 0 ≤ (if tint z = w i then heat y z else 0) := fun i z => by
    split_ifs
    · exact (heat_pos y z).le
    · exact le_rfl
  have h1 := hasSum_prod_pi (fun (i : Fin n) (z : ℤ × ℤ) => if tint z = w i then heat y z else 0) h0 fun i => summable_share hy (w i)
  have e : (Set.indicator {z | word z = w} fun z : Fin n → ℤ × ℤ => ∏ i, heat y (z i)) = fun z => ∏ i, if tint (z i) = w i then heat y (z i) else 0 := by
    funext z
    rw [Finset.prod_ite_zero]
    by_cases h : word z = w
    · rw [Set.indicator_of_mem (show z ∈ {z | word z = w} from h), if_pos (show ∀ i ∈ (Finset.univ : Finset (Fin n)), tint (z i) = w i from fun i _ => congrFun h i)]
    · rw [Set.indicator_of_notMem (show z ∉ {z | word z = w} from h), if_neg (show ¬∀ i ∈ (Finset.univ : Finset (Fin n)), tint (z i) = w i from fun k => h (funext fun i => k i (Finset.mem_univ i)))]
  rw [e]
  unfold share
  exact h1

theorem golay_injective : Function.Injective golay := fun c c' h => by
  funext j
  have := congrFun h (Fin.castAdd 6 j)
  fin_cases j <;> simpa [golay] using this

/-- **`twelveSum` is the sum over the states of the twelve crystals.** -/
theorem twelve_states {y : ℝ} (hy : 0 < y) : HasSum (Set.indicator {z | word z ∈ Set.range golay} fun z : Fin 12 → ℤ × ℤ => ∏ i, heat y (z i)) (twelveSum y) := by
  have h2 := hasSum_sum (s := (Finset.univ : Finset (Fin 6 → ZMod 3))) fun c _ => word_sum_n hy (golay c)
  refine h2.congr_fun fun z => ?_
  by_cases hz : word z ∈ Set.range golay
  · obtain ⟨c, hc⟩ := hz
    rw [Set.indicator_of_mem (show z ∈ {z | word z ∈ Set.range golay} from ⟨c, hc⟩), Finset.sum_eq_single c]
    · rw [Set.indicator_of_mem (show z ∈ {z | word z = golay c} from hc.symm)]
    · intro c' _ hne
      rw [Set.indicator_of_notMem (show z ∉ {z | word z = golay c'} from fun k => hne (golay_injective (k.symm.trans hc.symm)))]
    · intro k
      exact absurd (Finset.mem_univ _) k
  · rw [Set.indicator_of_notMem (show z ∉ {z | word z ∈ Set.range golay} from hz)]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [Set.indicator_of_notMem (show z ∉ {z | word z = golay c} from fun k => hz ⟨c, k.symm⟩)]

theorem norm_ofState (z : Fin 12 → ℤ × ℤ) : ‖emb (ofState z)‖ ^ 2 = 2 / 3 * (size z : ℝ) := by
  rw [norm_emb_sq, dot_ofState, pairZ_self]
  push_cast
  ring

/-- The states of the twelve crystals are the vectors of the lattice. -/
def stateEquiv : {z : Fin 12 → ℤ × ℤ | word z ∈ Set.range golay} ≃ latR twelveLat :=
  Equiv.ofBijective (fun z => ⟨emb (ofState z.1), emb_mem_latR (mem_twelve.2 z.2)⟩) ⟨fun z w h => Subtype.ext (ofState_injective (emb_injective (congrArg Subtype.val h))), fun v => by
    obtain ⟨x, ⟨z, hz, rfl⟩, hv⟩ := mem_latR.1 v.2
    exact ⟨⟨z, hz⟩, Subtype.ext hv⟩⟩

theorem twelve_heat {y : ℝ} (hy : 0 < y) : latHeat (latR twelveLat) y = twelveSum y := by
  have h := (hasSum_subtype_iff_indicator (f := fun z : Fin 12 → ℤ × ℤ => ∏ i, heat y (z i)) (s := {z | word z ∈ Set.range golay})).2 (twelve_states hy)
  rw [← h.tsum_eq, latHeat, ← stateEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  show Real.exp (-(π * y * ‖emb (ofState z.1)‖ ^ 2)) = ∏ i, heat y (z.1 i)
  unfold heat
  rw [norm_ofState, ← Real.exp_sum, ← Finset.mul_sum, size]
  congr 1
  push_cast
  ring

/-! ## 5. Its roots -/

/-- The six steps inside a layer. -/
def layerSteps : Finset (ℤ × ℤ) := {(2, -1), (-1, 2), (1, 1), (-1, -1), (-2, 1), (1, -2)}

theorem mem_layerSteps {s : ℤ × ℤ} (hq : quad s = 3) : s ∈ layerSteps := by
  obtain ⟨a, b⟩ := s
  unfold quad at hq
  simp only at hq
  have a1 : a ≤ 2 := by nlinarith [sq_nonneg (a + 2 * b)]
  have a2 : -2 ≤ a := by nlinarith [sq_nonneg (a + 2 * b)]
  have b1 : b ≤ 2 := by nlinarith [sq_nonneg (2 * a + b)]
  have b2 : -2 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
  interval_cases a <;> interval_cases b <;> first | omega | simp [layerSteps]

theorem step_facts : ∀ s ∈ layerSteps, quad s = 3 ∧ ((s.1 - s.2 : ℤ) : ZMod 3) = 0 ∧ s ≠ 0 := by decide

theorem size_single (i : Fin 12) (s : ℤ × ℤ) : size (Pi.single i s) = quad s := by
  rw [size, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A state of size three is one step in one layer. -/
theorem light_iff (z : Fin 12 → ℤ × ℤ) : (word z ∈ Set.range golay ∧ size z = 3) ↔ ∃ p ∈ (Finset.univ : Finset (Fin 12)) ×ˢ layerSteps, Pi.single p.1 p.2 = z := by
  constructor
  · rintro ⟨hw, hs⟩
    have h0 : word z = 0 := by
      by_contra h
      have := golay_gap hw h
      omega
    have hne : ∃ i, z i ≠ (0, 0) := by
      by_contra h
      push Not at h
      rw [size, Finset.sum_eq_zero fun i _ => by rw [h i]; rfl] at hs
      omega
    obtain ⟨i, hi⟩ := hne
    have h3 := quad_three (congrFun h0 i) hi
    have hsum : quad (z i) + ∑ j ∈ Finset.univ.erase i, quad (z j) = 3 := by
      rw [Finset.add_sum_erase _ (fun j => quad (z j)) (Finset.mem_univ i)]
      exact hs
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, quad (z j) := Finset.sum_nonneg fun j _ => quad_nonneg _
    have hz0 : ∑ j ∈ Finset.univ.erase i, quad (z j) = 0 := by omega
    refine ⟨(i, z i), Finset.mem_product.2 ⟨Finset.mem_univ i, mem_layerSteps (show quad (z i) = 3 by omega)⟩, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      exact Pi.single_eq_same _ _
    · refine (Pi.single_eq_of_ne hj _).trans ?_
      exact (quad_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => quad_nonneg _).1 hz0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))).symm
  · rintro ⟨⟨i, s⟩, hp, rfl⟩
    obtain ⟨q, c, -⟩ := step_facts s (Finset.mem_product.1 hp).2
    exact ⟨⟨0, by rw [golay_zero, word_step i c]⟩, (size_single i s).trans q⟩

theorem shell_one : shellL twelveLat 1 = ofState '' ((fun p : Fin 12 × (ℤ × ℤ) => (Pi.single p.1 p.2 : Fin 12 → ℤ × ℤ)) '' ((Finset.univ : Finset (Fin 12)) ×ˢ layerSteps : Finset _)) := by
  have hn : ∀ z, halfDot 24 (ofState z) (ofState z) = 2 * ((1 : ℕ) : ℚ) ↔ size z = 3 := fun z => by
    rw [halfDot_apply, dot_ofState, pairZ_self]
    push_cast
    constructor
    · intro h
      have : (size z : ℚ) = 3 := by linarith
      exact_mod_cast this
    · intro h
      rw [h]
      norm_num
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    obtain ⟨p, hp, e⟩ := (light_iff z).1 ⟨hz, (hn z).1 hx⟩
    exact ⟨z, ⟨p, hp, e⟩, rfl⟩
  · rintro ⟨z, ⟨p, hp, e⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (light_iff z).2 ⟨p, hp, e⟩
    exact ⟨mem_twelve.2 h1, (hn z).2 h2⟩

/-- **It has `72` roots**, the six steps in each of the twelve crystals. -/
theorem twelve_roots : rR (latR twelveLat) 1 = 72 := by
  rw [rR_latR, rL, shell_one, Set.ncard_image_of_injective _ ofState_injective, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_product]
  · decide
  · rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    have hs0 := (step_facts s (Finset.mem_product.1 hs).2).2.2
    simp only at h
    have hij : i = j := by
      by_contra k
      have e := congrFun h i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne k] at e
      exact hs0 e
    subst hij
    exact Prod.ext rfl (Pi.single_injective i h)

/-! ## 6. The join -/

/-- The twelve crystals at a time `y`: the cube of the four, less `648 Δ`. -/
theorem twelve_axis {y : ℝ} (hy : 0 < y) : twelveSum y = fourSum y ^ 3 - 81 / 32 * (mY y * aY y * dY y) ^ 4 := by
  rw [← twelve_heat hy, latHeat_axis (evenNormSq_latR twelve_good) (unimodular_latR twelve_good) hy, twelve_roots]
  push_cast
  ring

/-- **Twelve crystals glued by the Golay code weigh the handedness of a universe five eighths.** -/
theorem twelve_see_hand {p q r y : ℝ} (hpq : q < p) (hqr : r < q) (ht : HasTime (√(p - r)) (√(p - q)) y) :
    mean (√(q - r)) (√(p - r)) ^ 12 * twelveSum y = (factor p q r ^ 3).re ^ 2 + 5 / 8 * (factor p q r ^ 3).im ^ 2 := by
  rw [← twelve_heat ht.1, lattice_sees_hand (evenNormSq_latR twelve_good) (unimodular_latR twelve_good) hpq hqr ht, twelve_roots]
  norm_num

/-- **The share of a colour, times the difference of the cubes, is the cube root of the discriminant**: `(b(a³ − b³))³ = 27 Δ`. -/
theorem colours_make_disc {y : ℝ} (hy : 0 < y) : (share 1 y * (share 0 y ^ 3 - share 1 y ^ 3)) ^ 3 = 27 / 256 * (mY y * aY y * dY y) ^ 4 := by
  have h1 := golay_minus_cube y
  have h2 := twelve_axis hy
  linear_combination (1 / 24) * h1 - (1 / 24) * h2

/-- **At no time is a colour frozen out, and at none are the three colours alike.** -/
theorem never_balanced {y : ℝ} (hy : 0 < y) : 0 < share 1 y ∧ share 1 y < share 0 y := by
  obtain ⟨p2, p4, p3⟩ := pos_axis hy
  have h : 0 < (share 1 y * (share 0 y ^ 3 - share 1 y ^ 3)) ^ 3 := by rw [colours_make_disc hy]; positivity
  have h1 : 0 < share 1 y * (share 0 y ^ 3 - share 1 y ^ 3) := (Odd.pow_pos_iff (by decide)).1 h
  have h2 : 0 < share 1 y := (share_nonneg 1 y).lt_of_ne fun k => by rw [← k, zero_mul] at h1; exact lt_irrefl _ h1
  have h3 : 0 < share 0 y ^ 3 - share 1 y ^ 3 := (mul_pos_iff_of_pos_left h2).1 h1
  exact ⟨h2, lt_of_pow_lt_pow_left₀ 3 (share_nonneg 0 y) (by linarith)⟩

/-- **The handedness of a universe from the three colours of one crystal**: with `a`, `b` the shares of no colour and of a colour at the time of its hole, `27 hand² = 256 (c⁴ b(a³ − b³))³`. -/
theorem hand_from_colours {p q r y : ℝ} (hpq : q < p) (hqr : r < q) (ht : HasTime (√(p - r)) (√(p - q)) y) :
    27 * hand p q r ^ 2 = 256 * (mean (√(q - r)) (√(p - r)) ^ 4 * (share 1 y * (share 0 y ^ 3 - share 1 y ^ 3))) ^ 3 := by
  obtain ⟨-, -, g3⟩ := universe_gap hpq hqr
  have h := hand_hole hpq hqr
  obtain ⟨hy, c, hc, hM, ha⟩ := ht
  have hs : mean (RH.KerrComplexTime.D (√(p - r)) (√(p - q))) (√(p - r)) = c := scale_is_agm hy hc hM ha
  have hD := gap_scale hy hc hM ha
  rw [g3] at hs hD
  rw [hs, mul_pow, colours_make_disc hy, ← h, hD, hM, ha]
  ring

end RH.ColourStack

#print axioms RH.ColourStack.golay_dual
#print axioms RH.ColourStack.twelve_good
#print axioms RH.ColourStack.twelve_heat
#print axioms RH.ColourStack.twelve_roots
#print axioms RH.ColourStack.twelve_axis
#print axioms RH.ColourStack.twelve_see_hand
#print axioms RH.ColourStack.colours_make_disc
#print axioms RH.ColourStack.never_balanced
#print axioms RH.ColourStack.hand_from_colours
