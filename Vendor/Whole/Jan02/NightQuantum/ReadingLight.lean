import Vendor.Whole.Jan02.NightLight.FlipRate
import Vendor.Whole.Jan01.ThesisCh11.QM

/-!
# To ask light where it is costs it its flips

**Tom's idea** (thesis, chapter 5, §5.5.4): energy is a count of flips, and light is the wave that misses none.

A network has `N` ways out of each place, `B i j` of them from `i` to `j`, and the weights `m`. The energy of a wave is `N − B`, the rate of the flips it misses (`RH.NightLight.FlipRate`). Means are taken with the weights `m`.

* `light_free`: light, the wave that is the same everywhere, has the mean energy 0.
* **`place_energy`**: a particle that is surely at the place `v` has the mean energy `N − B v v`: all the flips of the network but those that come straight back.
* `light_chance`: light is found at `v` with the chance `m_v/Σ m`.
* **`reading_light`**: so, when light has been asked for its place and the answer is not told, its mean energy is `N − (Σ m_v B v v)/Σ m`.
* **`reading_light_167`**: at 167 that is `228/83` of the 3 flips. The 83 is `Σ m`, and the 21 that is left out is `Σ m_v B v v`; both are summed there from the network.

**What was there**, used by name or beside it: `RH.NightLight.FlipRate.light_misses_none` (a wave misses no flip exactly if it is light); `RH.ThesisCh11.probe_is_self_loops`, the same energy `3 − B v v` as a mean over the waves, seen from one place. What a reading of the place leaves, each place with its chance and no coherence between two, is `RH.Snap.snap_of_int`, `snap_diag` (not imported: its file rests on 18,477 others).

**What it teaches.** Light has no energy on the network only while no one asks where it is. The answer takes away nearly all its flips: what is kept are the ways that lead back to the same curve.

**What it is not.** Who pays. The energy is given by what does the asking, and that is not modelled here.

**Triviality check.** The mean of a matrix in a state at one place is its entry on the diagonal. The content is that this entry counts loops, and the sum at 167.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.ReadingLight

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The mean energy of a wave**, in flips missed for each unit of time. -/
def meanEnergy (m : ι → ℝ) (B : Matrix ι ι ℝ) (N : ℝ) (f : ι → ℝ) : ℝ := (∑ i, m i * f i * (N * f i - (B *ᵥ f) i)) / ∑ i, m i * f i ^ 2

/-- The chance to find the wave at the place `v`. -/
def chance (m : ι → ℝ) (f : ι → ℝ) (v : ι) : ℝ := m v * f v ^ 2 / ∑ i, m i * f i ^ 2

/-- The mean energy after the place has been asked and the answer not told. -/
def afterReading (m : ι → ℝ) (B : Matrix ι ι ℝ) (N : ℝ) (f : ι → ℝ) : ℝ := ∑ v, chance m f v * meanEnergy m B N (Pi.single v 1)

omit [DecidableEq ι] in
/-- Light has no energy. -/
theorem light_free (m : ι → ℝ) {B : Matrix ι ι ℝ} {N : ℝ} (hrow : ∀ i, ∑ j, B i j = N) : meanEnergy m B N (fun _ => 1) = 0 := by
  have h : ∀ i, (B *ᵥ fun _ => (1 : ℝ)) i = N := fun i => by simp [mulVec, dotProduct, hrow i]
  simp only [meanEnergy, h, mul_one, sub_self, mul_zero, sum_const_zero, zero_div]

/-- **A particle at the place `v` misses all flips but those that come straight back.** -/
theorem place_energy {m : ι → ℝ} (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (N : ℝ) (v : ι) : meanEnergy m B N (Pi.single v 1) = N - B v v := by
  have h : ∀ i, (B *ᵥ Pi.single v (1 : ℝ)) i = B i v := fun i => by simp
  have a : ∑ i, m i * (Pi.single v (1 : ℝ) : ι → ℝ) i * (N * (Pi.single v (1 : ℝ) : ι → ℝ) i - B i v) = m v * (N - B v v) := by
    rw [sum_eq_single v (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring) (by simp), Pi.single_eq_same]; ring
  have b : ∑ i, m i * (Pi.single v (1 : ℝ) : ι → ℝ) i ^ 2 = m v := by
    rw [sum_eq_single v (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring) (by simp), Pi.single_eq_same]; ring
  simp only [meanEnergy, h]
  rw [a, b, mul_div_cancel_left₀ _ (hm v).ne']

omit [DecidableEq ι] in
theorem light_chance (m : ι → ℝ) (v : ι) : chance m (fun _ => 1) v = m v / ∑ i, m i := by simp [chance]

/-- **What light has after it was asked where it is.** -/
theorem reading_light [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (N : ℝ) :
    afterReading m B N (fun _ => 1) = N - (∑ v, m v * B v v) / ∑ i, m i := by
  have s : 0 < ∑ i, m i := sum_pos (fun i _ => hm i) univ_nonempty
  simp only [afterReading, light_chance, place_energy hm]
  have e : ∀ v, m v / (∑ i, m i) * (N - B v v) = (m v * N - m v * B v v) / (∑ i, m i) := fun v => by ring
  simp only [e, ← sum_div, sum_sub_distrib, ← sum_mul]
  rw [sub_div, mul_div_cancel_left₀ _ s.ne']

open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

/-- **At 167**: light has none before, and `228/83` of its 3 flips are missed after. -/
theorem reading_light_167 :
    meanEnergy (fun i => (mass167 i : ℝ)) (B167.map (Int.cast : ℤ → ℝ)) 3 (fun _ => 1) = 0 ∧
      afterReading (fun i => (mass167 i : ℝ)) (B167.map (Int.cast : ℤ → ℝ)) 3 (fun _ => 1) = 228 / 83 := by
  have hm : ∀ i, 0 < mass167 i := by decide
  have h1 : ∑ v, mass167 v * B167 v v = 21 := by decide +kernel
  have h2 : ∑ v, mass167 v = 83 := by decide +kernel
  have h3 : ∀ i, ∑ j, B167 i j = 3 := by decide +kernel
  constructor
  · exact light_free _ fun i => by have := h3 i; simp only [Matrix.map_apply]; exact_mod_cast this
  · rw [reading_light fun i => by exact_mod_cast hm i]
    have a : ∑ v, (mass167 v : ℝ) * (B167.map (Int.cast : ℤ → ℝ)) v v = 21 := by simp only [Matrix.map_apply]; exact_mod_cast h1
    have b : ∑ v, (mass167 v : ℝ) = 83 := by exact_mod_cast h2
    rw [a, b]; norm_num

end RH.NightQuantum.ReadingLight

#print axioms RH.NightQuantum.ReadingLight.light_free
#print axioms RH.NightQuantum.ReadingLight.place_energy
#print axioms RH.NightQuantum.ReadingLight.reading_light
#print axioms RH.NightQuantum.ReadingLight.reading_light_167
