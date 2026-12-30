import Vendor.Nov01.Octavians

/-!
# Thesis chapter 8 on the tree's octonions: colour's complex planes, and the time axis picked out by the integral octonions

Tom, 2026-12-30: "so lets mine the physics and close gaps", "physics might close map gaps be a bit speculative a lot of
things are here maybe just not identified".

Chapter 8 §8.1.2–8.1.3 takes colour to be `SU(3) = Stab_{G₂}(e)` acting on the three complex planes of
`{1, e}^⊥` with `J_e x = e x`, and §8.5.2 splits the seven Fano lines into the three through `e = e₇` (colour) and the four
missing it (matter). It records two gaps: the stabiliser theorem holds for **every** unit, so it "does not select a
unique direction called time" and "the assignment must come from the additional cell/frame construction"; and the
Fano 3 + 4 partition is an identification.

**Used by name** (`Vendor/Nov01/Octavians.lean`, `Definitions/Def_RH_Lattice_Octavians.lean`): `RH.Connect.Octavians.Oct`,
`Oct.mul` (the thesis's cross product), `Oct.alternative_left_vendored` (`x(xy) = (xx)y`), `eI_sq_vendored` (`eᵢ² = −1`),
`fanoLines`, `Omega` (the 240 unit octavians, `E8`), `OnLine`, **`Omega_quaternion_lines_vendored`** (three quaternion lines
carry 24 octavians, the Hurwitz units `2T`; the other four carry 8, `Q₈`).

**What is proved here.**
* **`colour_complex_structure`**: `J_e(J_e x) = −x` for left multiplication by every imaginary unit, from alternativity.
  `colour_preserves_plane`: `J_{e₇}` keeps `{1, e₇}^⊥`. `colour_frame`: on it `J_{e₇}` pairs `e₁ ↦ −e₆`, `e₂ ↦ e₅`,
  `e₃ ↦ e₄`, the three Fano lines through `e₇` (the chapter's `(e₁, e₆), (e₂, −e₅), (e₃, −e₄)` in the opposite
  orientation of the cross product).
* `fano_three_four`: every point lies on three lines and misses four.
* **`hurwitz_lines_meet_at_time`**: the three quaternion lines on which the integral octonions carry a whole Hurwitz group
  (24 units) are exactly the three lines through `e₇`; `e₇` is the only point on all three; the four lines missing `e₇`
  carry only `Q₈` (8 units).
* `assoc_counts`: of the 210 ordered triples of distinct imaginary units, 42 associate (on the seven quaternion lines) and
  168 do not (§8.5.3).

**What it teaches.**
* *The time axis is picked out by `E8`.* `G₂` is transitive on the unit imaginaries, so `Stab(e)` alone selects nothing.
  The integral octonions (the 240 octavians, the `E8` roots) are not `G₂`-invariant, and they single out one point of the
  Fano plane: the common point of the three quaternion lines carrying a whole Hurwitz unit group. That point is `e₇`, and
  the three colour planes of §8.1.3 are exactly those Hurwitz planes. This is the "additional construction" the chapter
  asks for, and it is already in the tree: `Omega_quaternion_lines_vendored` with the incidence. *Identification
  (speculative):* time is the axis the integral structure fixes; colour is the three planes where it is maximal.
* *Colour planes carry the supersingular units, matter lines do not.* The 24 Hurwitz units are the automorphisms of the
  supersingular elliptic curve in characteristic 2 (the Eichler mass `1/24`, the docstring of
  `Omega_quaternion_lines_vendored`); a matter line carries only `Q₈`. So §8.5.2's gauge/matter partition `3 + 4` is the
  partition of quaternion lines by whether the `E8` octavians contain the maximal order of the quaternion algebra ramified
  at `2` on them. *Identification (speculative)*: the Fano split is arithmetic, not a choice.
* The complex structure needs only alternativity, so colour's `ℂ³` is there for every unit; what breaks the symmetry
  between units is the lattice, not the algebra.

**Triviality check.** `colour_complex_structure` is alternativity with `eᵢ² = −1`; the incidence and the counts are
kernel-decided; `hurwitz_lines_meet_at_time` combines the tree's count with the list of lines. The content is the
reading: which point the integral structure singles out.
-/

set_option autoImplicit false

namespace RH.ThesisCh8

open RH.Connect.Octavians

/-- `(−1) x = −x` in the integral octonions. -/
theorem oct_neg_one_mul (x : Oct ℤ) : Oct.mul (Oct.e 0).neg x = x.neg := by
  cases x
  simp only [Oct.mul, Oct.e, Oct.neg]
  ext <;> simp

/-- **Left multiplication by an imaginary unit is a complex structure**: `e(e x) = −x`, from alternativity. -/
theorem colour_complex_structure (i : Fin 7) (x : Oct ℤ) : Oct.mul (eI i) (Oct.mul (eI i) x) = x.neg := by
  rw [Oct.alternative_left_vendored, eI_sq_vendored, oct_neg_one_mul]

/-- **`J_{e₇}` keeps the orthogonal complement of `1` and `e₇`.** -/
theorem colour_preserves_plane (x : Oct ℤ) (h0 : x.x0 = 0) (h7 : x.x7 = 0) :
    (Oct.mul (eI 6) x).x0 = 0 ∧ (Oct.mul (eI 6) x).x7 = 0 := by
  cases x
  simp only [Oct.mul, eI, Oct.e] at *
  constructor <;> simp [h0, h7]

/-- **The colour frame**: `J_{e₇}` pairs `e₁ ↦ −e₆`, `e₂ ↦ e₅`, `e₃ ↦ e₄` (thesis indices `eᵢ = eI (i − 1)`). -/
theorem colour_frame : Oct.mul (eI 6) (eI 0) = (eI 5).neg ∧ Oct.mul (eI 6) (eI 1) = eI 4 ∧
    Oct.mul (eI 6) (eI 2) = eI 3 := by
  decide +kernel

/-- **Three lines through every point, four missing it.** -/
theorem fano_three_four : ∀ p : Fin 7,
    (fanoLines.filter fun l => decide (p ∈ l)).length = 3 ∧ (fanoLines.filter fun l => decide (p ∉ l)).length = 4 := by
  decide +kernel

/-- **The Hurwitz lines meet at the time axis.** The quaternion lines carrying 24 unit octavians are exactly the lines
through `e₇` (index 6), `e₇` is the only point on all three, and the lines missing `e₇` carry 8. -/
theorem hurwitz_lines_meet_at_time :
    (∀ l ∈ fanoLines, (Omega.filter (OnLine l)).length = 24 ↔ (6 : Fin 7) ∈ l) ∧
      (∀ l ∈ fanoLines, (6 : Fin 7) ∉ l → (Omega.filter (OnLine l)).length = 8) ∧
      (∀ p : Fin 7, (∀ l ∈ fanoLines, (Omega.filter (OnLine l)).length = 24 → p ∈ l) ↔ p = 6) := by
  have h := Omega_quaternion_lines_vendored
  simp only [fanoLines, List.map_cons, List.map_nil, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  simp only [fanoLines, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [h1, h2, h3, h4, h5, h6, h7]
  refine ⟨by decide, by decide, fun p => ?_⟩
  fin_cases p <;> decide

/-- The associator of three imaginary units vanishes. -/
def Assoc (i j k : Fin 7) : Bool := Oct.mul (Oct.mul (eI i) (eI j)) (eI k) = Oct.mul (eI i) (Oct.mul (eI j) (eI k))

/-- **42 associative, 168 non-associative** ordered triples of distinct imaginary units. -/
theorem assoc_counts :
    (Finset.univ.filter fun t : Fin 7 × Fin 7 × Fin 7 =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ Assoc t.1 t.2.1 t.2.2 = true).card = 42 ∧
      (Finset.univ.filter fun t : Fin 7 × Fin 7 × Fin 7 =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ Assoc t.1 t.2.1 t.2.2 = false).card = 168 := by
  decide +kernel

end RH.ThesisCh8
