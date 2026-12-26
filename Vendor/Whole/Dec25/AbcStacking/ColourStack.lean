import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Dec25.AbcStacking.TimeCrystal

/-!
# The layers of a close-packed crystal along (111) are the three colours

Tom, 2026-12-25: "3 is color by the way miller planes on the time crystal 111 is time and there we have likely our codes", "the idea of colour balanced photon and mass defect colour defect electron, and
colour confinement quarks". `docs/DERIVATION_CHAIN_CLEAN.md` has time along `[111]` and three colours; `RH.ColourGlue` has the colour fluxes `1, 3, 3̄` of SU(3), their triality, mesons, baryons, and the
tetracode that glues four colour lattices into `E₈`. This file is the join.

The crystal is `Fcc`: whole numbers `x` with `x₀ + x₁ + x₂` even. Time is the direction `(1,1,1)`; `height x` is the number of the `(111)` layer; `plane x` is the place in the layer, as the pairings with the two
simple roots of `A₂`, the coordinates of `RH.ColourGlue.states`; `colour x = (plane x).1 − (plane x).2` modulo three is the triality there.

* **`colour_eq_height`**: the colour of a point is minus the number of its layer, modulo three. **`over_iff`**: two layers lie over each other exactly when their colours agree: the positions `A, B, C` of the
  stack are the three trialities. `time_period`: straight up in time the crystal repeats after three layers. **`time_crystal_colour`**: they are the layers a spinning hole runs through, three to a turn.
* **`twelve_neighbours`, `up_states`, `down_states`**: of the twelve nearest steps six stay in the layer and have no colour, three go up and are the three states of one colour triplet, three go down and are
  the three states of the other. A step taken backwards in time has the opposite colour.
* **`baryon_steps`**: three steps up make a pure step in time exactly when they are the three different ones. **`neutral_iff_layer`**: a displacement is colourless exactly when its place is that of a step inside
  a layer. **`closes_neutral`**: if the fluxes of a chain of steps combine to nothing in SU(3), the whole displacement is colourless. `three_down_close`, `two_down_open`: the tree's `baryon` and `no_diquark`.
* **Mass.** With the speed of light chosen so that a step up is light-like (`interval`, `step_null`), a step and its reverse cancel (`pair_cancels`), and three different steps up have the interval `12`, all of
  it from the pairs (`mass_from_pairs`, `baryon_mass`). **`same_three_light`**: the same step three times is colourless and light-like. **`interval_counts`**: three steps up are always colourless, and their
  interval is `4` for each pair that differs.
* **Faults and confinement.** A slip of half the crystal by a vector of colour `c` leaves a stacking fault exactly when `c ≠ 0` (`slip_keeps_iff`). `perfect_is_pair`: each of the six shortest colourless slips
  is one slip of colour `1` and one of colour `2`: Shockley's two partial dislocations. **`confinement`**: with a cost for each unit of length of fault, defects on a line have a bounded cost exactly when their
  colours add to zero. `pair_energy`: two opposite ones at the distance `d` cost `d`.
* **The codes.** **`word_steps`**: for a word `w ≠ 0` of the tetracode, taking in four crystals a nearest step of the colour `w i` can be done in 27 ways, as many as there are roots of `E₈` with the charges `w`;
  they are those roots, one for one (`word_roots`); the 24 steps inside the layers of the four are the roots without charge. `three_coloured`: each such word colours exactly three of the four.

**Triviality check.** `Fcc` is `A₃`, its layers along `(1,1,1)` are cosets of `A₂` in `A₂*`, and `A₂*/A₂ = ℤ/3` is the centre of SU(3): known, and `colour_eq_height` is one line. What was not in the tree is that the
stack `ABC`, Shockley's partials and the tetracode are this one group. `confinement` is a statement about a cost per length, which is put in; that a stacking fault costs a fixed energy for each unit of area is
metallurgy, and that quarks are held by such a string is not proved by it. `interval` has its speed of light chosen.

What is not here: quarks, electrons or photons of physics. **The electron has no colour**, so in this picture it cannot be a colour defect: the free defects are the colourless ones, and the coloured ones are bound.
No masses in any unit, no dynamics, no continuum.
-/

set_option autoImplicit false

namespace RH.ColourStack

open RH.ColourGlue StatementsV3 MeasureTheory

/-- A displacement of the crystal. -/
abbrev Disp := Fin 3 → ℤ

/-- The face-centred cubic crystal. -/
def Fcc (x : Disp) : Prop := (x 0 + x 1 + x 2) % 2 = 0

instance (x : Disp) : Decidable (Fcc x) := inferInstanceAs (Decidable (_ = _))

/-- The number of the `(111)` layer. -/
def height (x : Disp) : ℤ := (x 0 + x 1 + x 2) / 2

/-- The place in the layer. -/
def plane (x : Disp) : ℤ × ℤ := (x 0 - x 1, x 1 - x 2)

/-- The colour. -/
def colour (x : Disp) : ZMod 3 := (((plane x).1 - (plane x).2 : ℤ) : ZMod 3)

theorem two_height {x : Disp} (h : Fcc x) : 2 * height x = x 0 + x 1 + x 2 := by
  unfold Fcc at h
  unfold height
  omega

theorem fcc_add {x y : Disp} (hx : Fcc x) (hy : Fcc y) : Fcc (x + y) := by
  unfold Fcc at *
  simp only [Pi.add_apply]
  omega

theorem colour_add (x y : Disp) : colour (x + y) = colour x + colour y := by
  unfold colour plane
  simp only [Pi.add_apply]
  push_cast
  ring

theorem colour_neg (x : Disp) : colour (-x) = -colour x := by
  unfold colour plane
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem three_zero : (3 : ZMod 3) = 0 := by decide

/-! ## 1. The layers are the colours -/

/-- **The colour is minus the number of the layer, modulo three.** -/
theorem colour_eq_height {x : Disp} (h : Fcc x) : colour x = -(height x : ZMod 3) := by
  have e : ((plane x).1 - (plane x).2 : ℤ) = -height x + 3 * (height x - x 1) := by
    have := two_height h
    unfold plane
    simp only
    linarith
  unfold colour
  rw [e]
  push_cast
  rw [three_zero, zero_mul, add_zero]

theorem colour_zero_iff {x : Disp} (h : Fcc x) : colour x = 0 ↔ (3 : ℤ) ∣ height x := by
  rw [colour_eq_height h, neg_eq_zero]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 3

/-- **Two layers lie over each other exactly when their numbers agree modulo three**: the places `A, B, C`. -/
theorem over_iff (a b : ℤ) : (∃ x y : Disp, Fcc x ∧ Fcc y ∧ height x = a ∧ height y = b ∧ plane x = plane y) ↔ (a : ZMod 3) = b := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl, rfl, hp⟩
    have h1 := colour_eq_height hx
    have h2 := colour_eq_height hy
    unfold colour at h1 h2
    rw [hp, h2] at h1
    exact (neg_inj.1 h1).symm
  · intro h
    have h3 : (3 : ℤ) ∣ b - a := by
      have : ((b - a : ℤ) : ZMod 3) = 0 := by push_cast; rw [h, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 this
    obtain ⟨k, hk⟩ := h3
    refine ⟨![a, a, 0], ![a + 2 * k, a + 2 * k, 2 * k], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fcc, height, plane] <;> omega

/-- **Straight up in time the crystal repeats after three layers.** -/
theorem time_period (t : ℤ) : (Fcc (fun _ => t) ↔ ∃ k : ℤ, t = 2 * k) ∧ ∀ k : ℤ, height (fun _ => 2 * k) = 3 * k := by
  constructor
  · show (t + t + t) % 2 = 0 ↔ _
    constructor
    · intro h
      exact ⟨t / 2, by omega⟩
    · rintro ⟨k, rfl⟩
      omega
  · intro k
    show (2 * k + 2 * k + 2 * k) / 2 = 3 * k
    omega

/-- **The time crystal**: the layers that a spinning hole runs through, looked at three times a turn (`RH.AbcStacking.spin_stacks`), are the same for two moments exactly when the points of the crystal
at those heights have the same colour. -/
theorem time_crystal_colour {x y : Disp} (hx : Fcc x) (hy : Fcc y) : RH.AbcStacking.layer (height x) = RH.AbcStacking.layer (height y) ↔ colour x = colour y := by
  rw [RH.AbcStacking.layer_eq_iff, colour_eq_height hx, colour_eq_height hy, neg_inj, ← sub_eq_zero, ← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm

/-! ## 2. The twelve steps -/

/-- The nearest neighbours of a point. -/
def steps : Finset Disp := (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun x => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2

/-- **Six steps stay in the layer, without colour; three go up and three go down.** -/
theorem twelve_neighbours : steps.card = 12 ∧ (∀ x ∈ steps, Fcc x) ∧ (steps.filter fun x => height x = 0).card = 6 ∧ (∀ x ∈ steps, height x = 0 → colour x = 0) ∧
    (steps.filter fun x => height x = 1).card = 3 ∧ (steps.filter fun x => height x = -1).card = 3 := by decide

/-- **The three steps up are the three states of one colour triplet.** -/
theorem up_states : (steps.filter fun x => height x = 1).image plane = states 2 := by decide

/-- **The three steps down are the three states of the other.** -/
theorem down_states : (steps.filter fun x => height x = -1).image plane = states 1 := by decide

/-- **Three steps up make a pure step in time exactly when they are the three different ones.** -/
theorem baryon_steps : ∀ x ∈ steps.filter (fun x => height x = 1), ∀ y ∈ steps.filter (fun x => height x = 1), ∀ z ∈ steps.filter (fun x => height x = 1),
    (plane (x + y + z) = (0, 0) ↔ x ≠ y ∧ y ≠ z ∧ x ≠ z) := by decide

/-- **A displacement is colourless exactly when its place is that of a displacement inside a layer.** -/
theorem neutral_iff_layer {x : Disp} (h : Fcc x) : colour x = 0 ↔ ∃ y : Disp, Fcc y ∧ height y = 0 ∧ plane y = plane x := by
  constructor
  · intro hc
    obtain ⟨k, hk⟩ := (colour_zero_iff h).1 hc
    have h2 := two_height h
    refine ⟨fun i => x i - 2 * k, ?_, ?_, ?_⟩
    · unfold Fcc at *
      simp only
      omega
    · unfold height
      simp only
      omega
    · unfold plane
      simp only
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rintro ⟨y, hy, h0, hp⟩
    have h1 := colour_eq_height hy
    rw [h0, Int.cast_zero, neg_zero] at h1
    unfold colour at h1 ⊢
    rw [← hp]
    exact h1

/-! ## 3. SU(3) -/

/-- **If the fluxes of a chain of steps combine to nothing in SU(3), the whole displacement is colourless.** -/
theorem closes_neutral {J : Type*} [Fintype J] (s : J → Disp) (h : ∫ g, ∏ j, (colours (colour (s j))).char g ∂sunHaar 3 ≠ 0) : colour (∑ j, s j) = 0 := by
  have h1 := neutral (fun j => colours (colour (s j))) (fun j => (colour (s j)).val) (fun j => nality_colours (colour (s j))) h
  have h2 : ((∑ j, (colour (s j)).val : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).2 h1
  have h3 : colour (∑ j, s j) = ∑ j, colour (s j) := by
    let f : Disp →+ ZMod 3 := ⟨⟨colour, by decide⟩, colour_add⟩
    exact map_sum f s Finset.univ
  rw [h3, ← h2]
  push_cast
  exact Finset.sum_congr rfl fun j _ => (ZMod.natCast_zmod_val _).symm

/-- Three steps down close in SU(3), in one way: the tree's baryon. -/
theorem three_down_close {x y z : Disp} (hx : colour x = 1) (hy : colour y = 1) (hz : colour z = 1) :
    ∫ g, (colours (colour x)).char g * (colours (colour y)).char g * (colours (colour z)).char g ∂sunHaar 3 = 1 := by
  rw [hx, hy, hz]
  exact baryon

/-- Two do not. -/
theorem two_down_open {x y : Disp} (hx : colour x = 1) (hy : colour y = 1) : ∫ g, (colours (colour x)).char g * (colours (colour y)).char g ∂sunHaar 3 = 0 := by
  rw [hx, hy]
  exact no_diquark

/-! ## 4. Mass -/

/-- The interval with the speed of light at which a step up is light-like: `(x₀ + x₁ + x₂)² − 2(x₀² + x₁² + x₂²)`, positive for time-like displacements. -/
def interval (x : Disp) : ℤ := (x 0 + x 1 + x 2) ^ 2 - 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- Its pairing. -/
def pairing2 (x y : Disp) : ℤ := (x 0 + x 1 + x 2) * (y 0 + y 1 + y 2) - 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)

/-- **The coloured steps are light-like**, the six steps in the layer are space-like. -/
theorem step_null : ∀ x ∈ steps, (colour x ≠ 0 → interval x = 0) ∧ (colour x = 0 → interval x = -4) := by decide

/-- A step and its reverse cancel, in colour and in everything. -/
theorem pair_cancels (x : Disp) : x + -x = 0 ∧ colour x + colour (-x) = 0 := by
  refine ⟨add_neg_cancel x, ?_⟩
  rw [colour_neg, add_neg_cancel]

/-- **For three light-like displacements all of the interval is in the pairs.** -/
theorem mass_from_pairs {x y z : Disp} (hx : interval x = 0) (hy : interval y = 0) (hz : interval z = 0) :
    interval (x + y + z) = 2 * (pairing2 x y + pairing2 y z + pairing2 z x) := by
  unfold interval pairing2 at *
  simp only [Pi.add_apply]
  linear_combination hx + hy + hz

/-- Three different steps up have the interval `12`, and each pair gives `4` of it. -/
theorem baryon_mass : ∀ x ∈ steps.filter (fun x => height x = 1), ∀ y ∈ steps.filter (fun x => height x = 1), ∀ z ∈ steps.filter (fun x => height x = 1),
    x ≠ y → y ≠ z → x ≠ z → interval (x + y + z) = 12 ∧ 2 * pairing2 x y = 4 := by decide

/-- **A colourless light-like displacement**: the same coloured step three times. It moves in the layer, at the speed of light, and its colour is `0`; three different steps are colourless too, stay over their
place, and have the interval `12`. -/
theorem same_three_light : ∀ x ∈ steps, colour x ≠ 0 → colour (x + x + x) = 0 ∧ interval (x + x + x) = 0 ∧ plane (x + x + x) ≠ (0, 0) := by decide

/-- Of three coloured steps up the interval counts the pairs that differ: `4` for each. -/
theorem interval_counts : ∀ x ∈ steps.filter (fun x => height x = 1), ∀ y ∈ steps.filter (fun x => height x = 1), ∀ z ∈ steps.filter (fun x => height x = 1),
    colour (x + y + z) = 0 ∧ interval (x + y + z) = 4 * ((if x = y then 0 else 1) + (if y = z then 0 else 1) + (if z = x then 0 else 1)) := by decide

/-! ## 5. Faults -/

/-- **A slip of colour `c` takes the places of each layer to those of the same layer exactly when `c = 0`.** -/
theorem slip_keeps_iff (p b : ℤ × ℤ) : (((p + b).1 - (p + b).2 : ℤ) : ZMod 3) = ((p.1 - p.2 : ℤ) : ZMod 3) ↔ ((b.1 - b.2 : ℤ) : ZMod 3) = 0 := by
  have e : (((p + b).1 - (p + b).2 : ℤ) : ZMod 3) = ((p.1 - p.2 : ℤ) : ZMod 3) + ((b.1 - b.2 : ℤ) : ZMod 3) := by
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  rw [e, add_eq_left]

/-- **Each of the six shortest colourless slips is one slip of colour `1` and one of colour `2`**, and `quad`, the square of the length, falls from `3` to `1 + 1`: Shockley's partial dislocations. -/
theorem perfect_is_pair : ∀ b ∈ (steps.filter fun x => height x = 0).image plane, quad b = 3 ∧ ∃ p ∈ states 1, ∃ q ∈ states 2, p + q = b ∧ quad p = 1 ∧ quad q = 1 := by decide

/-- The colour of the slip to the left of the place `n + 1` on a line with defects of the colours `c`. -/
def behind (c : ℕ → ZMod 3) (n : ℕ) : ZMod 3 := ∑ k ∈ Finset.range (n + 1), c k

/-- The length of fault up to `L`. -/
def fault (c : ℕ → ZMod 3) (L : ℕ) : ℕ := ((Finset.range L).filter fun n => behind c n ≠ 0).card

theorem behind_const {c : ℕ → ZMod 3} {N : ℕ} (hc : ∀ n ≥ N, c n = 0) {n : ℕ} (hn : N ≤ n + 1) : behind c n = ∑ k ∈ Finset.range N, c k := by
  unfold behind
  rw [← Finset.sum_range_add_sum_Ico c hn, Finset.sum_eq_zero fun k hk => hc k (Finset.mem_Ico.1 hk).1, add_zero]

/-- **Confinement**: finitely many defects on a line have a bounded length of fault exactly when their colours add to zero. -/
theorem confinement {c : ℕ → ZMod 3} {N : ℕ} (hc : ∀ n ≥ N, c n = 0) : (∃ B, ∀ L, fault c L ≤ B) ↔ ∑ k ∈ Finset.range N, c k = 0 := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra h
    have h1 := hB (N + B + 1)
    have h2 : (Finset.Ico N (N + B + 1)).card ≤ fault c (N + B + 1) := by
      refine Finset.card_le_card fun n hn => ?_
      obtain ⟨a, b⟩ := Finset.mem_Ico.1 hn
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 b, by rw [behind_const hc (by omega)]; exact h⟩
    rw [Nat.card_Ico] at h2
    omega
  · intro h
    refine ⟨N, fun L => ?_⟩
    have : (Finset.range L).filter (fun n => behind c n ≠ 0) ⊆ Finset.range N := by
      intro n hn
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hn
      by_contra k
      exact h2 (by rw [behind_const hc (by have := Finset.mem_range.not.1 k; omega)]; exact h)
    exact (Finset.card_le_card this).trans_eq (Finset.card_range N)

/-- **Two opposite colours at the distance `d` cost `d`.** -/
theorem pair_energy {a : ZMod 3} (ha : a ≠ 0) {d L : ℕ} (hd : 0 < d) (hL : d ≤ L) : fault (fun n => if n = 0 then a else if n = d then -a else 0) L = d := by
  have hb : ∀ n, behind (fun n => if n = 0 then a else if n = d then -a else 0) n = if n < d then a else 0 := by
    intro n
    induction n with
    | zero => simp [behind, hd]
    | succ n ih =>
      unfold behind at ih ⊢
      rw [Finset.sum_range_succ, ih]
      rcases lt_trichotomy (n + 1) d with h | h | h
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos h, add_zero]
      · rw [if_pos (by omega), if_neg (by omega), if_pos h, if_neg (by omega), add_neg_cancel]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
  have : (Finset.range L).filter (fun n => behind (fun n => if n = 0 then a else if n = d then -a else 0) n ≠ 0) = Finset.range d := by
    ext n
    rw [Finset.mem_filter, hb, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra k
      exact h (if_neg k)
    · intro h
      exact ⟨by omega, by rw [if_pos h]; exact ha⟩
  rw [fault, this, Finset.card_range]

/-! ## 6. The codes -/

/-- The nearest steps of the colour `a ≠ 0`; for `a = 0`, staying put. -/
def move (a : ZMod 3) : Finset Disp := if a = 0 then {0} else steps.filter fun x => colour x = a

theorem move_plane (a : ZMod 3) : (move a).image plane = states a ∧ (move a).card = (states a).card := by
  revert a
  decide

/-- **For a word of the tetracode the moves of the four crystals are the roots of `E₈` with those charges, 27 of each.** -/
theorem word_steps {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : ∏ i, (move (w i)).card = 27 ∧ (rootsOf w).card = 27 ∧ (rootsOf 0).card = ∑ _i : Fin 4, (steps.filter fun x => height x = 0).card := by
  refine ⟨?_, card_rootsOf hw h0, ?_⟩
  · rw [← card_rootsOf hw h0, roots_dim hw h0]
    exact Finset.prod_congr rfl fun i _ => by rw [(move_plane _).2, card_states_eq_dim]
  · rw [card_rootsOf_zero, twelve_neighbours.2.2.1]
    simp

/-- And the moves are the roots, one for one: a root is known by the places of its four moves. -/
theorem word_roots {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) :
    Set.BijOn pairing (rootsOf w) (Fintype.piFinset fun i => (move (w i)).image plane) := by
  simp only [(move_plane _).1]
  exact roots_states hw h0

/-- Each word but zero colours exactly three of the four crystals. -/
theorem three_coloured {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : (Finset.univ.filter fun i => w i ≠ 0).card = 3 := tetracode_weight hw h0

end RH.ColourStack

#print axioms RH.ColourStack.colour_eq_height
#print axioms RH.ColourStack.over_iff
#print axioms RH.ColourStack.time_period
#print axioms RH.ColourStack.time_crystal_colour
#print axioms RH.ColourStack.twelve_neighbours
#print axioms RH.ColourStack.up_states
#print axioms RH.ColourStack.down_states
#print axioms RH.ColourStack.baryon_steps
#print axioms RH.ColourStack.neutral_iff_layer
#print axioms RH.ColourStack.closes_neutral
#print axioms RH.ColourStack.three_down_close
#print axioms RH.ColourStack.two_down_open
#print axioms RH.ColourStack.step_null
#print axioms RH.ColourStack.mass_from_pairs
#print axioms RH.ColourStack.baryon_mass
#print axioms RH.ColourStack.same_three_light
#print axioms RH.ColourStack.interval_counts
#print axioms RH.ColourStack.slip_keeps_iff
#print axioms RH.ColourStack.perfect_is_pair
#print axioms RH.ColourStack.confinement
#print axioms RH.ColourStack.pair_energy
#print axioms RH.ColourStack.word_steps
#print axioms RH.ColourStack.word_roots
