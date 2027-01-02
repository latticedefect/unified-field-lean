import Vendor.Whole.Jan02.PulseRow.PulseRow
import Vendor.Whole.Jan01.PairWaves.WaveWeight

/-!
# The ground of a row of pulses carries light before any limit

Tom, 2027-01-02: "wire it up into our theory". `RH.PulseRow.pulses_become_light` has the light in the limit of close pulses. `RH.PairWaves.wave_weighs` (1 January) has it for every smooth plane wave, with no limit: the wave is empty space exactly if its ground, the wave taken away, solves
Einstein's equations with a stream of light of the wave's energy. Here the row is put into that theorem.

* `side_eq`: the two sides of the row are its ground `√(AB)` stretched by `e^h` and by `e^(−h)`, `h = ½ log (A/B)`; the rate of `h` is the shear (`stretch_deriv`).
* **`row_weighs`**: for every small enough spacing, between the pulses, the ground solves Einstein's equations with a stream of light whose energy is twice the square of the shear there. Exact, at each spacing.

So the three steps are one: what the pair of pulses does to light (`waves_focus_as_matter`), what a wave weighs (`wave_weighs`), and the limit (`pulses_become_light`, where that energy tends to `2q²`).

**Triviality check.** It is `wave_weighs` applied to the row; the work is to write the row as a ground and a stretch.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PulseRow

open Set Filter RH.GravityLaw
open RH.ExactRipple (rosen stream)
open RH.PairWaves (crest wave_weighs weight axis3 lam_mul lam_axis)
open scoped Topology

/-- The ground of the row: the mean size of its two sides. -/
def ground (q w u : ℝ) : ℝ := √(height q w u * height (-q) w u)

/-- How far the two sides are stretched from it. -/
def stretch (q w u : ℝ) : ℝ := Real.log (height q w u / height (-q) w u) / 2

theorem side_eq {q w u : ℝ} (hA : 0 < height q w u) (hB : 0 < height (-q) w u) :
    crest 1 (ground q w) (stretch q w) u = height q w u ∧ crest (-1) (ground q w) (stretch q w) u = height (-q) w u := by
  have h1 : ground q w u = Real.exp ((Real.log (height q w u) + Real.log (height (-q) w u)) / 2) := by
    rw [ground, ← Real.log_mul hA.ne' hB.ne', Real.exp_half, Real.exp_log (mul_pos hA hB)]
  rw [crest, crest, h1, stretch, Real.log_div hA.ne' hB.ne', ← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [show (Real.log (height q w u) + Real.log (height (-q) w u)) / 2 + 1 * ((Real.log (height q w u) - Real.log (height (-q) w u)) / 2) = Real.log (height q w u) by ring, Real.exp_log hA]
  · rw [show (Real.log (height q w u) + Real.log (height (-q) w u)) / 2 + -1 * ((Real.log (height q w u) - Real.log (height (-q) w u)) / 2) = Real.log (height (-q) w u) by ring, Real.exp_log hB]

/-- The mean rate of opening of the two sides. -/
def opening (q w u : ℝ) : ℝ := (slope q w u / height q w u + slope (-q) w u / height (-q) w u) / 2

section deriv
variable {q w u : ℝ} (dA : HasDerivAt (height q w) (slope q w u) u) (dB : HasDerivAt (height (-q) w) (slope (-q) w u) u) (hA : 0 < height q w u) (hB : 0 < height (-q) w u)
include dA dB hA hB

/-- **The stretch grows at the rate of the shear.** -/
theorem stretch_deriv : HasDerivAt (stretch q w) (shear q w u) u := by
  refine (((dA.fun_div dB hB.ne').log (div_pos hA hB).ne').div_const 2).congr_deriv ?_
  rw [shear]; field_simp

theorem ground_deriv : HasDerivAt (ground q w) (ground q w u * opening q w u) u := by
  refine ((dA.fun_mul dB).sqrt (mul_pos hA hB).ne').congr_deriv ?_
  have h := Real.mul_self_sqrt (mul_pos hA hB).le
  have h0 : 0 < √(height q w u * height (-q) w u) := Real.sqrt_pos.2 (mul_pos hA hB)
  rw [ground, opening]
  generalize √(height q w u * height (-q) w u) = g at h h0 ⊢
  field_simp
  linear_combination (slope q w u * height (-q) w u + height q w u * slope (-q) w u) * -h

theorem rate_deriv (sA : HasDerivAt (slope q w) 0 u) (sB : HasDerivAt (slope (-q) w) 0 u) :
    HasDerivAt (shear q w) (-(2 * shear q w u * opening q w u)) u ∧ HasDerivAt (opening q w) (-(opening q w u ^ 2 + shear q w u ^ 2)) u := by
  have a := sA.fun_div dA hA.ne'
  have b := sB.fun_div dB hB.ne'
  constructor
  · refine ((a.fun_sub b).div_const 2).congr_deriv ?_
    rw [shear, opening]; field_simp; ring
  · refine ((a.fun_add b).div_const 2).congr_deriv ?_
    rw [shear, opening]; field_simp; ring
end deriv

/-- **The ground of the row carries the light of its shear**, exactly, at every small enough spacing and everywhere between the pulses. -/
theorem row_weighs {q T : ℝ} (hT : 0 < T) (hq : |q| * T < Real.pi / 2) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), EinsteinEquation (rosen (ground q w) (ground q w)) 0 1 (fun p => stream (2 * shear q w (p 0) ^ 2) p) {p | p 0 ∈ Ioo 0 T ∧ ∀ n : ℕ, p 0 ≠ n * w} := by
  obtain ⟨C, hC, H⟩ := both_near q hT hq
  filter_upwards [H, (pulses_become_light hT hq).1, self_mem_nhdsWithin] with w h hv hw0 p hp
  have hw : 0 < w := hw0
  obtain ⟨g1, g2⟩ := gap_le hw hp.1.1.le
  obtain ⟨I, hI⟩ : ∃ I, I = Ioo (gap w (p 0) * w) (gap w (p 0) * w + w) ∩ Ioo 0 T := ⟨_, rfl⟩
  have hIo : IsOpen I := hI ▸ isOpen_Ioo.inter isOpen_Ioo
  have hpI : p 0 ∈ I := hI ▸ ⟨⟨lt_of_le_of_ne g1 (hp.2 _).symm, g2⟩, hp.1⟩
  have hT' : ∀ u ∈ I, u ∈ Ioo 0 T := fun u hu => (hI ▸ hu : u ∈ Ioo (gap w (p 0) * w) (gap w (p 0) * w + w) ∩ Ioo 0 T).2
  have hn : ∀ u ∈ I, ∀ n : ℕ, u ≠ n * w := fun u hu n e => by
    have h1 := (hI ▸ hu : u ∈ Ioo (gap w (p 0) * w) (gap w (p 0) * w + w) ∩ Ioo 0 T).1
    rw [e] at h1
    have h2 : (gap w (p 0) : ℝ) < n := lt_of_mul_lt_mul_right h1.1 hw.le
    have h3 : (n : ℝ) < gap w (p 0) + 1 := lt_of_mul_lt_mul_right (by linarith [h1.2]) hw.le
    have h2' : gap w (p 0) < n := by exact_mod_cast h2
    have h3' : n < gap w (p 0) + 1 := by exact_mod_cast h3
    omega
  have pos := fun u (hu : u ∈ I) => h u (Ioo_subset_Icc_self (hT' u hu))
  have dA := fun u (hu : u ∈ I) => height_deriv q hw (hT' u hu).1 (hn u hu)
  have dB := fun u (hu : u ∈ I) => height_deriv (-q) hw (hT' u hu).1 (hn u hu)
  have d := fun u (hu : u ∈ I) => rate_deriv (dA u hu).1.self_of_nhds (dB u hu).1.self_of_nhds (pos u hu).1 (pos u hu).2.1 (dA u hu).2 (dB u hu).2
  have gd := fun u (hu : u ∈ I) => ground_deriv (dA u hu).1.self_of_nhds (dB u hu).1.self_of_nhds (pos u hu).1 (pos u hu).2.1
  have key := (wave_weighs (a := ground q w) (a₁ := fun u => ground q w u * opening q w u) (a₂ := fun u => ground q w u * opening q w u * opening q w u + ground q w u * -(opening q w u ^ 2 + shear q w u ^ 2))
    (w := stretch q w) (w₁ := shear q w) (w₂ := fun u => -(2 * shear q w u * opening q w u)) hIo gd (fun u hu => (gd u hu).fun_mul (d u hu).2)
    (fun u hu => stretch_deriv (dA u hu).1.self_of_nhds (dB u hu).1.self_of_nhds (pos u hu).1 (pos u hu).2.1) (fun u hu => (d u hu).1)
    (fun u hu => (Real.sqrt_pos.2 (mul_pos (pos u hu).1 (pos u hu).2.1)).ne')).1 ?_
  · intro k j
    have hk := key p hpI k j
    rw [hk]
    have hpi := Real.pi_pos.ne'
    simp only [stream, mul_ite, mul_zero, weight, lam_mul, lam_axis]
    congr 1; field_simp; ring
  · intro p' hp' k j
    have hv' := hv p' ⟨hT' _ hp', hn _ hp'⟩ k j
    have e : rosen (crest 1 (ground q w) (stretch q w)) (crest (-1) (ground q w) (stretch q w)) =ᶠ[𝓝 p'] pulseWave q w := by
      filter_upwards [((continuous_apply (0 : Fin 4)).tendsto p').eventually (hIo.mem_nhds hp')] with r hr
      have s := side_eq (pos _ hr).1 (pos _ hr).2.1
      rw [pulseWave, rosen, rosen, s.1, s.2]
    exact (RH.GravityLaw.Calculus.ricci_congr e k j).trans hv'

end RH.PulseRow

#print axioms RH.PulseRow.row_weighs
