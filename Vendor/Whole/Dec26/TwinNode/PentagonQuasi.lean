import Vendor.Whole.Dec26.TwinNode.MillerCuts
import Vendor.Whole.Dec25.AbcStacking.TimeCrystal

/-!
# Closing round an edge with tetrahedra never repeats: the pentagonal closure is quasiperiodic

Tom, 2026-12-26: "and we get some quasiperiodicity at the pentagonal closure".

Five tetrahedra round an edge leave a gap and six do not fit (`RH.TwistedNode.gap`). Here is why nothing ever closes, and what that makes the pattern.

* `twoCos_form`, `twoCos_eq`: with `θ = arccos(1/3)`, the tetrahedral angle, `2 cos(nθ)` follows `x_{n+2} = (2/3) x_{n+1} − x_n` and is `b/3ⁿ` with `3 ∤ b`: its denominator grows at every step.
* **`tet_never_closes`**: so `2 cos(nθ) ≠ 2` for `n ≥ 1`, and no number of tetrahedra round an edge makes a whole number of turns.
* **`tet_irrational`**: `θ/2π` is irrational. **`gap_irrational`**: so is the gap of the five over a turn, `(2π − 5θ)/2π`.
* **`tetra_quasicrystal`**: the spiral that turns by `θ` at each tetrahedron and by a whole turn at each turn never repeats (`RH.AbcStacking.time_quasicrystal`): the closure of tetrahedra
  round an edge is quasiperiodic, a quasicrystal and not a crystal.

**Triviality check.** The irrationality of `arccos(1/3)/π` is classical (Niven's theorem; it is the fact `docs/DERIVATION_CHAIN_CLEAN.md` §0.2.5 cites, whose value of the gap, `7π/72`, is wrong:
the gap is `0.1284`, `7.356°`). The proof here is the denominator `3ⁿ`. New in the tree: the statement, and its join to the time quasicrystal.

What is not here: a Penrose tiling as a set of tiles, or the icosahedral packings; and the strain by which a real five-fold twinned particle closes the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.TwistedNode Real

/-- `2 cos (nθ)` for `cos θ = 1/3`, by its recursion. -/
def twoCos : ℕ → ℚ
  | 0 => 2
  | 1 => 2 / 3
  | n + 2 => 2 / 3 * twoCos (n + 1) - twoCos n

/-- **Its denominator is `3ⁿ` exactly**: `twoCos n = b / 3ⁿ` with `3 ∤ b`. -/
theorem twoCos_form : ∀ n : ℕ, ∃ b : ℤ, ¬(3 : ℤ) ∣ b ∧ twoCos n = b / 3 ^ n
  | 0 => ⟨2, by decide, by simp [twoCos]⟩
  | 1 => ⟨2, by decide, by simp [twoCos]⟩
  | n + 2 => by
    obtain ⟨b0, h0, e0⟩ := twoCos_form n
    obtain ⟨b1, h1, e1⟩ := twoCos_form (n + 1)
    refine ⟨2 * b1 - 9 * b0, fun k => h1 ?_, ?_⟩
    · have : (3 : ℤ) ∣ 2 * b1 := by
        have h9 : (3 : ℤ) ∣ 9 * b0 := dvd_mul_of_dvd_left (by norm_num) b0
        have := dvd_add k h9
        rwa [sub_add_cancel] at this
      exact (Int.Prime.dvd_mul' (by norm_num) this).resolve_left (by decide)
    · rw [twoCos, e0, e1]
      push_cast
      field_simp
      ring

theorem twoCos_ne_two {n : ℕ} (hn : 0 < n) : twoCos n ≠ 2 := by
  obtain ⟨b, hb, e⟩ := twoCos_form n
  intro h
  rw [h] at e
  have e' : (b : ℚ) = 2 * 3 ^ n := by
    have : (3 : ℚ) ^ n ≠ 0 := by positivity
    field_simp at e
    linarith
  have : b = 2 * 3 ^ n := by exact_mod_cast e'
  apply hb
  rw [this]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Dvd.intro (2 * 3 ^ m) (by ring)

theorem cos_tet : cos tet = 1 / 3 := by
  rw [tet, Real.cos_arccos (by norm_num) (by norm_num)]

theorem twoCos_eq : ∀ n : ℕ, (twoCos n : ℝ) = 2 * cos (n * tet)
  | 0 => by simp [twoCos]
  | 1 => by simp [twoCos, cos_tet]; norm_num
  | n + 2 => by
    rw [twoCos]
    push_cast
    rw [twoCos_eq (n + 1), twoCos_eq n]
    push_cast
    have h := cos_add ((n + 1 : ℝ) * tet) tet
    have h' := cos_sub ((n + 1 : ℝ) * tet) tet
    have e1 : ((n + 1 : ℝ) * tet + tet) = (n + 2 : ℝ) * tet := by ring
    have e2 : ((n + 1 : ℝ) * tet - tet) = (n : ℝ) * tet := by ring
    rw [e1] at h
    rw [e2] at h'
    rw [cos_tet] at h h'
    linear_combination -2 * h - 2 * h'

/-- **No number of tetrahedra round an edge makes a whole number of turns.** -/
theorem tet_never_closes {n : ℕ} (hn : 0 < n) (m : ℤ) : (n : ℝ) * tet ≠ 2 * π * m := by
  intro h
  have k := twoCos_eq n
  rw [h, show 2 * π * (m : ℝ) = (m : ℝ) * (2 * π) by ring, cos_int_mul_two_pi, mul_one] at k
  exact twoCos_ne_two hn (by exact_mod_cast k)

/-- **The tetrahedral angle is no rational part of a turn.** -/
theorem tet_irrational : Irrational (tet / (2 * π)) := by
  rintro ⟨q, hq⟩
  have hpi := pi_pos
  have hd : 0 < q.den := q.den_pos
  have e : (q.den : ℝ) * tet = 2 * π * q.num := by
    have : tet = 2 * π * q := by rw [hq]; field_simp
    rw [this, Rat.cast_def]
    field_simp
  exact tet_never_closes hd _ e

/-- **The gap of the five tetrahedra is no rational part of a turn either.** -/
theorem gap_irrational : Irrational ((2 * π - 5 * tet) / (2 * π)) := by
  rintro ⟨q, hq⟩
  apply tet_irrational
  refine ⟨(1 - q) / 5, ?_⟩
  have hpi := pi_pos
  push_cast
  rw [hq]
  field_simp
  ring

/-- **The tetrahedra round an edge are a quasicrystal**: the spiral that turns by the tetrahedral angle at each step and by a whole turn at each turn never repeats
(`RH.AbcStacking.time_quasicrystal`). -/
theorem tetra_quasicrystal (s : ℝ) :
    (∀ t, RH.HoleQuasicrystal.spiral ![tet, 2 * π] (t + s) = RH.HoleQuasicrystal.spiral ![tet, 2 * π] t) ↔ s = 0 :=
  RH.AbcStacking.time_quasicrystal tet_irrational s

end RH.TwinNode

#print axioms RH.TwinNode.twoCos_form
#print axioms RH.TwinNode.twoCos_eq
#print axioms RH.TwinNode.tet_never_closes
#print axioms RH.TwinNode.tet_irrational
#print axioms RH.TwinNode.gap_irrational
#print axioms RH.TwinNode.tetra_quasicrystal
