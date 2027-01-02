import Mathlib
import Definitions.Def_RH_Lattice_ThermoPacking

/-!
# The crystal has no diode: the split six to one is not in its geometry

Tom, 2027-01-01: "The crystal's 6-to-1 split". The derivation chain, §9.1.4 (`docs/DERIVATION_CHAIN_CLEAN.md`, l. 23830): seven boundary holes of a prism cell, six downstream and one upstream, "discovered via simulation", a diode with the net forward flow `5/7` (§D.5.3A). Is the split in the crystal?

The crystal is `Thermo47.cuboct`, its twelve first neighbours `±eᵢ ± eⱼ`.

* **`no_diode`**: for every axis `a`, as many neighbours lie ahead of it as behind: `s` and `−s` are both steps (`neg_mem`). **`no_six_one`**: so no axis splits them six ahead and one behind.
* **`time_axis`**: along `[111]`, the chain's time axis: three ahead, six across, three behind. **`across_hexagon`**: the six across are a hexagon, each beside two of the others. That is the chain's "hexagonal ring of six", and it lies across time, not downstream.
* `cube_axis`: along `[001]`, four, four and four.
* **`first_shell`**: going out from a start, each of the twelve neighbours has one way back, four across and seven out.
* **`second_shell`**: at the distance two the ways back are one, two or four, by place. So the crystal has no fixed split `q : 1`, which is why its walk comes to rest (`Crystal.crystal_stops`).

`DiodeTree.lean`: where six to one is forced.

**What it teaches.** The split six to one is what a network of seven neighbours with no closed loop has at every place: the seventh is the way back. The crystal does not have it, along any axis or from any start, because it is the same seen from `s` and from `−s`. A diode needs something that tells `s` from `−s`; in the chain that is the spin along `[111]`, put in with the simulation and not derived.

**Triviality check.** `no_diode` is the symmetry `s ↦ −s`; the counts are finite checks on the twelve steps.

**What it is not.** A statement on the chain's prism cell or its seven holes, which are not in the tree. A reason that the crystal should have a spin.
-/

set_option autoImplicit false

namespace RH.PrimeSpeeds.Diode

open Finset Thermo47

/-- The product of a step with an axis. -/
def dot (s a : ℤ × ℤ × ℤ) : ℤ := s.1 * a.1 + s.2.1 * a.2.1 + s.2.2 * a.2.2

theorem dot_neg (s a : ℤ × ℤ × ℤ) : dot (-s) a = -dot s a := by simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

theorem neg_mem : ∀ s ∈ cuboct, -s ∈ cuboct := by decide

/-- **No axis has more neighbours ahead than behind.** For every axis `a`, the twelve steps of the crystal put as many on the far side as on the near side: the step `s` and the step `−s` are both there. -/
theorem no_diode (a : ℤ × ℤ × ℤ) : (cuboct.filter fun s => 0 < dot s a).card = (cuboct.filter fun s => dot s a < 0).card := by
  refine card_nbij' (fun s => -s) (fun s => -s) ?_ ?_ (fun s _ => neg_neg s) (fun s _ => neg_neg s)
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨neg_mem s h1, by rw [dot_neg]; linarith⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨neg_mem s h1, by rw [dot_neg]; linarith⟩

/-- So no axis splits them six ahead and one behind. -/
theorem no_six_one (a : ℤ × ℤ × ℤ) : ¬ ((cuboct.filter fun s => 0 < dot s a).card = 6 ∧ (cuboct.filter fun s => dot s a < 0).card = 1) := by
  rintro ⟨h1, h2⟩; rw [no_diode] at h1; omega

/-- **Along the time axis `[111]`: three ahead, six across, three behind.** -/
theorem time_axis : (cuboct.filter fun s => 0 < dot s (1, 1, 1)).card = 3 ∧ (cuboct.filter fun s => dot s (1, 1, 1) = 0).card = 6 ∧
    (cuboct.filter fun s => dot s (1, 1, 1) < 0).card = 3 := by decide

/-- **The six across the time axis are a hexagon**: each has exactly two of the others as neighbours. -/
theorem across_hexagon : ∀ s ∈ cuboct.filter (fun s => dot s (1, 1, 1) = 0),
    ((cuboct.filter fun t => dot t (1, 1, 1) = 0).filter fun t => t - s ∈ cuboct).card = 2 := by decide

/-- Along a cube axis: four, four and four. -/
theorem cube_axis : (cuboct.filter fun s => 0 < dot s (0, 0, 1)).card = 4 ∧ (cuboct.filter fun s => dot s (0, 0, 1) = 0).card = 4 ∧
    (cuboct.filter fun s => dot s (0, 0, 1) < 0).card = 4 := by decide

/-! ## Out from a start -/

/-- The neighbours of `v` that are back at the start. -/
def back1 (v : ℤ × ℤ × ℤ) : ℕ := (cuboct.filter fun s => v + s = 0).card
/-- Those at the same distance one. -/
def across1 (v : ℤ × ℤ × ℤ) : ℕ := (cuboct.filter fun s => v + s ∈ cuboct).card

/-- **From the first shell: one back, four across, seven out**, at each of the twelve. -/
theorem first_shell : ∀ v ∈ cuboct, back1 v = 1 ∧ across1 v = 4 ∧ 12 - back1 v - across1 v = 7 := by decide

/-- The neighbours of `w` in the first shell. -/
def back2 (w : ℤ × ℤ × ℤ) : ℕ := (cuboct.filter fun s => w + s ∈ cuboct).card

/-- The second shell: the sums of two steps that are neither the start nor a step. -/
def IsSecond (w : ℤ × ℤ × ℤ) : Prop := w ≠ 0 ∧ w ∉ cuboct ∧ ∃ s ∈ cuboct, w - s ∈ cuboct

/-- **In the second shell the number of ways back is one, two or four**: it is not the same at every place, so there is no split `q : 1`. -/
theorem second_shell : (IsSecond (2, 2, 0) ∧ back2 (2, 2, 0) = 1) ∧ (IsSecond (2, 1, 1) ∧ back2 (2, 1, 1) = 2) ∧ (IsSecond (2, 0, 0) ∧ back2 (2, 0, 0) = 4) := by
  refine ⟨⟨⟨by decide, by decide, (1, 1, 0), by decide, by decide⟩, by decide⟩, ⟨⟨by decide, by decide, (1, 1, 0), by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, (1, 1, 0), by decide, by decide⟩, by decide⟩⟩

end RH.PrimeSpeeds.Diode
