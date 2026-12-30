import Vendor.Whole.Dec25.AbcStacking.ColourStack
import Definitions.Def_RH_Lattice_ThermoPacking

/-!
# The mass of a path of coloured light: 4 for every pair of steps with different colours

Tom, 2026-12-30: "Prove the mass rule". It comes from a reading of the origin document (`docs/DERIVATION_CHAIN_CLEAN.md`), whose sentence is
"mass is trapped light" (§4.1.2), with time along `[111]` and the face diagonals `[110], [101], [011]` as red, green and blue.

**What the tree had**, used here by name, all in `RH.ColourStack` (25 December): the crystal `Fcc`, its layer number `height`, the place in the
layer `plane`, the triality `colour`, the twelve `steps`; the `interval` with the speed of light at which a coloured step is light-like (`step_null`);
its pairing `pairing2`; the rule for three steps (`interval_counts`), and `baryon_mass`, `same_three_light`. From `Thermo47`, the hexagonal
norm `Nhex (p, q) = p² + pq + q²`.

**Paths.** A path is any finite family of steps up, `s j ∈ up`, the three steps red `(1,1,0)`, green `(1,0,1)`, blue `(0,1,1)`.
* **`mass_rule`**: `interval (Σ s) = 4 · #{i < j : s i ≠ s j}`. Mass squared is 4 for each pair of steps of different colours, for a path of
  any length. `mass_rule_ordered` counts each pair twice. **`mass_counts`**: with `r` red, `g` green and `b` blue steps it is `4 (rg + gb + br)`.
* **`mass_rule_signed`**: with steps back in time allowed as well, a pair of different axes counts `+` when both go the same way in time and `−`
  when they go opposite ways.
* **`light_iff`**: the path is light-like exactly when all its steps are one colour. `path_causal`: no path is faster than light.
* **`energy_momentum`**: `3 · interval x = 4 (height x² − Nhex (plane x))` for every displacement of the crystal: mass squared is energy squared
  less momentum squared, the energy the number of layers, the momentum the hexagonal length of the place.
* **`rest_iff`**: the path ends over its starting place exactly when it has as many red as green as blue steps; then its interval is
  `12 k²` with `k` steps of each (`rest_mass`). **`mass_le`**, `mass_eq_iff`: among paths of `n` steps `3 · interval ≤ 4 n²`, with equality
  exactly at rest.
* **`colour_path`**: the colour of a path is minus its number of steps modulo 3, so a light-like path is colourless exactly when its length is a
  multiple of 3 (`colourless_iff`).
* **The document's counts.** `balanced_is_rest`: `143 + 143 + 143`, its photon, is at rest, with interval `245388`. `one_short`: with one red step
  fewer it has a colour and moves. `one_colour_is_light`: `429` steps of one colour are colourless, light-like, and move.

**What it teaches.** No step has a mass; the mass is between the steps. A path of light is massive exactly as far as it turns, and the paths that
turn evenly through the three colours get nowhere and are bodies at rest. So "mass is trapped light" holds on this lattice, with the document's two
labels exchanged: what it balances is the body, and light is one colour kept.

**Triviality check.** `interval` is a quadratic form and the three steps are null vectors with equal pairings, so `mass_rule` is the expansion of a
square; it is the invariant mass of a set of photons in three directions at `120°`. For three steps it was in the tree. The
content is that one count, unlike pairs, gives the interval at every length, and what follows for light, rest and colour.

**What is not here.** Quarks, electrons or photons of physics, and masses in any unit. The speed of light is chosen so that a coloured step is
light-like. The mass grows with the length of the path: nothing here picks a length, so nothing here gives a particle's mass.
-/

set_option autoImplicit false

namespace RH.MassRule

open RH.ColourStack Finset
open Thermo47 (Nhex)

/-- The three steps up. -/
def up : Finset Disp := steps.filter fun x => height x = 1

/-- Red, green and blue: the face diagonals `[110], [101], [011]`. -/
def red : Disp := ![1, 1, 0]
def green : Disp := ![1, 0, 1]
def blue : Disp := ![0, 1, 1]

theorem up_eq : up = {red, green, blue} := by decide

/-! ### The interval is a square, and a sum over pairs -/

theorem interval_eq (x : Disp) : interval x = pairing2 x x := by unfold interval pairing2; ring

theorem pairing2_comm (x y : Disp) : pairing2 x y = pairing2 y x := by unfold pairing2; ring

/-- The pairing in its first place, as an additive map. -/
def pairL (y : Disp) : Disp →+ ℤ := AddMonoidHom.mk' (fun x => pairing2 x y) fun a b => by
  simp only [pairing2, Pi.add_apply]; ring

theorem pairing2_sum {J : Type*} [Fintype J] (s : J → Disp) :
    pairing2 (∑ i, s i) (∑ j, s j) = ∑ i, ∑ j, pairing2 (s i) (s j) := by
  have h : ∀ y, pairing2 (∑ i, s i) y = ∑ i, pairing2 (s i) y := fun y => map_sum (pairL y) s univ
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing2_comm, h]
  exact sum_congr rfl fun j _ => pairing2_comm _ _

/-- Two steps up pair to 2 when their colours differ and to 0 when they agree. -/
theorem up_pairing : ∀ x ∈ up, ∀ y ∈ up, pairing2 x y = if x = y then 0 else 2 := by decide

/-- **The mass rule, each pair counted twice.** -/
theorem mass_rule_ordered {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    interval (∑ j, s j) = 2 * ((univ.filter fun p : J × J => s p.1 ≠ s p.2).card : ℤ) := by
  rw [interval_eq, pairing2_sum, card_filter, Nat.cast_sum, mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [up_pairing _ (h i) _ (h j)]
  by_cases e : s i = s j <;> simp [e]

/-- **The mass rule**: mass squared is 4 for every pair of steps of different colours, for a path of any length. -/
theorem mass_rule {J : Type*} [Fintype J] [LinearOrder J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    interval (∑ j, s j) = 4 * ((univ.filter fun p : J × J => p.1 < p.2 ∧ s p.1 ≠ s p.2).card : ℤ) := by
  have hswap : (univ.filter fun p : J × J => p.2 < p.1 ∧ s p.1 ≠ s p.2).card =
      (univ.filter fun p : J × J => p.1 < p.2 ∧ s p.1 ≠ s p.2).card := by
    refine card_equiv (Equiv.prodComm J J) fun p => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact and_congr_right fun _ => ne_comm
  have hsplit : (univ.filter fun p : J × J => s p.1 ≠ s p.2) =
      (univ.filter fun p : J × J => p.1 < p.2 ∧ s p.1 ≠ s p.2) ∪ (univ.filter fun p : J × J => p.2 < p.1 ∧ s p.1 ≠ s p.2) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hne
      rcases lt_trichotomy p.1 p.2 with hl | he | hg
      · exact Or.inl ⟨hl, hne⟩
      · exact absurd (congrArg s he) hne
      · exact Or.inr ⟨hg, hne⟩
    · rintro (hp | hp) <;> exact hp.2
  have hdis : Disjoint (univ.filter fun p : J × J => p.1 < p.2 ∧ s p.1 ≠ s p.2) (univ.filter fun p : J × J => p.2 < p.1 ∧ s p.1 ≠ s p.2) := by
    rw [disjoint_filter]
    exact fun p _ h1 h2 => lt_asymm h1.1 h2.1
  rw [mass_rule_ordered s h, hsplit, card_union_of_disjoint hdis, hswap]
  push_cast; ring

/-- Two coloured steps, up or down: the pairing is 0 on one axis, and otherwise 2 with the sign of the two directions in time. -/
theorem coloured_pairing : ∀ x ∈ steps, colour x ≠ 0 → ∀ y ∈ steps, colour y ≠ 0 →
    pairing2 x y = 2 * (height x * height y * if x = y ∨ x = -y then 0 else 1) := by decide

/-- **The mass rule with steps back in time**: a pair of different axes adds when both steps go the same way in time and takes away when they go
opposite ways. -/
theorem mass_rule_signed {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ steps) (hc : ∀ j, colour (s j) ≠ 0) :
    interval (∑ j, s j) = 2 * ∑ i, ∑ j, height (s i) * height (s j) * if s i = s j ∨ s i = -s j then 0 else 1 := by
  rw [interval_eq, pairing2_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => coloured_pairing _ (h i) (hc i) _ (h j) (hc j)

/-! ### Light -/

/-- **A path is light-like exactly when it keeps one colour.** -/
theorem light_iff {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) : interval (∑ j, s j) = 0 ↔ ∀ i j, s i = s j := by
  rw [mass_rule_ordered s h, mul_eq_zero, or_iff_right (by norm_num), Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_univ, forall_const, not_not, Prod.forall]

/-- No path of steps up is faster than light. -/
theorem path_causal {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) : 0 ≤ interval (∑ j, s j) := by
  rw [mass_rule_ordered s h]; positivity

/-! ### Colours counted -/

/-- The displacement of `r` red, `g` green and `b` blue steps. -/
def rgb (r g b : ℤ) : Disp := r • red + g • green + b • blue

theorem rgb_eq (r g b : ℤ) : rgb r g b = ![r + g, r + b, g + b] := by
  ext i; fin_cases i <;> simp [rgb, red, green, blue]

/-- **`4 (rg + gb + br)`**, for all whole numbers: a negative count is a count of steps back in time. -/
theorem interval_rgb (r g b : ℤ) : interval (rgb r g b) = 4 * (r * g + g * b + b * r) := by
  rw [rgb_eq]; simp only [interval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Every displacement of the crystal is one combination of the three colours. -/
theorem rgb_unique {x : Disp} (hx : Fcc x) : ∃! c : ℤ × ℤ × ℤ, x = rgb c.1 c.2.1 c.2.2 := by
  unfold Fcc at hx
  refine ⟨((x 0 + x 1 - x 2) / 2, (x 0 + x 2 - x 1) / 2, (x 1 + x 2 - x 0) / 2), ?_, ?_⟩
  · simp only [rgb_eq]
    ext i; fin_cases i <;> simp <;> omega
  · rintro ⟨r, g, b⟩ h
    simp only [rgb_eq] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    ext <;> simp <;> omega

/-- How many steps of a path have the colour `c`. -/
def count {J : Type*} [Fintype J] (s : J → Disp) (c : Disp) : ℕ := (univ.filter fun j => s j = c).card

/-- A path ends where its three counts say. -/
theorem path_eq_rgb {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    ∑ j, s j = rgb (count s red) (count s green) (count s blue) := by
  have e : ∀ x ∈ up, x = (if x = red then red else 0) + (if x = green then green else 0) + (if x = blue then blue else 0) := by decide
  rw [sum_congr rfl fun j _ => e (s j) (h j), sum_add_distrib, sum_add_distrib]
  simp only [← sum_filter, sum_const, rgb, count, natCast_zsmul]

/-- The counts add to the number of steps. -/
theorem count_add {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    count s red + count s green + count s blue = Fintype.card J := by
  have e : ∀ x ∈ up, (1 : ℕ) = (if x = red then 1 else 0) + (if x = green then 1 else 0) + (if x = blue then 1 else 0) := by decide
  rw [← card_univ, card_eq_sum_ones, sum_congr rfl fun j _ => e (s j) (h j), sum_add_distrib, sum_add_distrib]
  simp only [count, card_filter]

/-- **The mass rule by counts.** -/
theorem mass_counts {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    interval (∑ j, s j) = 4 * ((count s red : ℤ) * count s green + count s green * count s blue + count s blue * count s red) := by
  rw [path_eq_rgb s h, interval_rgb]

/-! ### Energy, momentum, rest -/

/-- **Mass squared is energy squared less momentum squared**, for every displacement of the crystal: the energy is the number of layers, the
momentum squared the hexagonal norm of the place in the layer. -/
theorem energy_momentum {x : Disp} (hx : Fcc x) : 3 * interval x = 4 * (height x ^ 2 - Nhex (plane x)) := by
  have h := two_height hx
  have h2 : 4 * height x ^ 2 = (x 0 + x 1 + x 2) ^ 2 := by rw [← h]; ring
  rw [mul_sub, h2]
  simp only [interval, Nhex, plane]; ring

theorem nhex_nonneg (p : ℤ × ℤ) : 0 ≤ Nhex p := by unfold Nhex; nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem nhex_eq_zero {p : ℤ × ℤ} : Nhex p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    unfold Nhex at h
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg (p.1 + 2 * p.2), sq_nonneg p.1]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
    exact Prod.ext h1 h2
  · rintro rfl; rfl

theorem rgb_fcc (r g b : ℤ) : Fcc (rgb r g b) := by
  rw [rgb_eq]; simp only [Fcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega

theorem height_rgb (r g b : ℤ) : height (rgb r g b) = r + g + b := by
  rw [rgb_eq]; simp only [height, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega

theorem plane_rgb (r g b : ℤ) : plane (rgb r g b) = (g - b, r - g) := by
  rw [rgb_eq]; simp only [plane, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ext <;> simp

/-- The energy of a path is its number of steps. -/
theorem height_path {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) : height (∑ j, s j) = Fintype.card J := by
  rw [path_eq_rgb s h, height_rgb, ← count_add s h]; push_cast; ring

/-- **A path is at rest exactly when its colours are balanced**: it ends over its starting place exactly when it has as many red as green as blue
steps. -/
theorem rest_iff {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    plane (∑ j, s j) = (0, 0) ↔ count s red = count s green ∧ count s green = count s blue := by
  rw [path_eq_rgb s h, plane_rgb, Prod.mk.injEq]
  omega

/-- At rest with `k` steps of each colour the interval is `12 k²`. -/
theorem rest_mass (k : ℤ) : plane (rgb k k k) = (0, 0) ∧ interval (rgb k k k) = 12 * k ^ 2 := by
  refine ⟨by rw [plane_rgb]; simp, by rw [interval_rgb]; ring⟩

/-- **The mass is at most the energy**: `3 · interval ≤ 4 n²` for a path of `n` steps. -/
theorem mass_le {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) : 3 * interval (∑ j, s j) ≤ 4 * (Fintype.card J : ℤ) ^ 2 := by
  have hf : Fcc (∑ j, s j) := by rw [path_eq_rgb s h]; exact rgb_fcc _ _ _
  rw [energy_momentum hf, height_path s h]
  linarith [nhex_nonneg (plane (∑ j, s j))]

/-- **It is all of the energy exactly at rest.** -/
theorem mass_eq_iff {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) :
    3 * interval (∑ j, s j) = 4 * (Fintype.card J : ℤ) ^ 2 ↔ count s red = count s green ∧ count s green = count s blue := by
  have hf : Fcc (∑ j, s j) := by rw [path_eq_rgb s h]; exact rgb_fcc _ _ _
  rw [energy_momentum hf, height_path s h, ← rest_iff s h, ← nhex_eq_zero]
  constructor <;> intro e <;> linarith

/-! ### Colour -/

/-- The colour of a path is minus its number of steps, modulo 3. -/
theorem colour_path {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) : colour (∑ j, s j) = -(Fintype.card J : ZMod 3) := by
  have hf : Fcc (∑ j, s j) := by rw [path_eq_rgb s h]; exact rgb_fcc _ _ _
  rw [colour_eq_height hf, height_path s h]; push_cast; rfl

/-- A path is colourless exactly when its length is a multiple of 3, whatever its colours. -/
theorem colourless_iff {J : Type*} [Fintype J] (s : J → Disp) (h : ∀ j, s j ∈ up) : colour (∑ j, s j) = 0 ↔ 3 ∣ Fintype.card J := by
  rw [colour_path s h, neg_eq_zero]; exact ZMod.natCast_eq_zero_iff _ 3

/-! ### The origin document's counts -/

/-- **`143 + 143 + 143`, the document's photon, is a body at rest**: colourless, over its starting place, with interval `12 · 143²`. -/
theorem balanced_is_rest : colour (rgb 143 143 143) = 0 ∧ plane (rgb 143 143 143) = (0, 0) ∧ interval (rgb 143 143 143) = 245388 := by
  simp only [rgb_eq]; decide

/-- `142 + 143 + 143`, the document's electron: it has a colour, it moves, and its interval is less. -/
theorem one_short : colour (rgb 142 143 143) ≠ 0 ∧ plane (rgb 142 143 143) ≠ (0, 0) ∧ interval (rgb 142 143 143) = 244244 := by
  simp only [rgb_eq]; decide

/-- **`429` steps of one colour are light**: colourless, light-like, and moving. -/
theorem one_colour_is_light : colour (rgb 429 0 0) = 0 ∧ plane (rgb 429 0 0) ≠ (0, 0) ∧ interval (rgb 429 0 0) = 0 := by
  simp only [rgb_eq]; decide

end RH.MassRule
