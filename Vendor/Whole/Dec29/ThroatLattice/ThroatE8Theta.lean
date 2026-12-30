import Vendor.Whole.Dec29.ThroatLattice.ThroatDuality
import Vendor.Whole.Dec25.AbcStacking.ColourHole

/-!
# The throat over the `E₈` code is the theta function of `E₈`: four coloured crystals

`RH.ThroatLattice.throat_e8` (2026-12-29) summed the throat over construction A of the extended Hamming code and found the
code's weight enumerator at the two halves of one coordinate, `Q₀⁸ + 14 Q₀⁴Q₁⁴ + Q₁⁸`. The tree had the theta function of
`E₈` since 2026-12-25 in another model of the lattice, doubled coordinates glued by the tetracode:
`RH.ColourStack.crystals_are_E8`, `fourSum y = θ_{E₈}(iy) = ½(θ₂⁸ + θ₃⁸ + θ₄⁸)`, and `crystals_axis`,
`fourSum y = M⁴ − M²a² + a⁴` with `M = θ₃(iy)²`, `a = θ₂(iy)²` the mass and spin of a Kerr hole at the time `y`
(`RH.HoleComplexTime`). Here the two are one:

* `theta3_axis`, `theta2_axis`: on the imaginary axis `θ₃(it)` is the throat's `thA t`, `θ₂(it)` the sum over half
  integers; `cellO_eq`: the odd half of a coordinate is `θ₂` at twice the width, as `cellE_eq` has the even half as `θ₃`.
* `mass_cells`, `spin_cells`: with Jacobi's duplication (`RH.HoleComplexTime.theta3_sq`, `theta2_sq`), the hole at the time
  `S` has mass `E² + O²` and spin `2EO`, `E`, `O` the two halves at the width `S`.
* **`fourSum_cells`**: so `fourSum S = E⁸ + 14 E⁴O⁴ + O⁸`, the Hamming enumerator.
* **`throat_e8_theta`**: the throat over the `E₈` code at the widths `a`, `b` is `K⁸ · fourSum(S)`,
  `S = e^{2a} + e^{2b}`, `K` the throat's constant, and `fourSum(S) = θ_{E₈}(iS)`.

So the throat's width is the hole's time: the code lattice's Gaussian sum is the four crystals' sum at `y = S`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatLattice

open Real Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.Thesis.Throat RH.CellDefect SPPort

theorem iy_coe {t : ℝ} (ht : 0 < t) : ((RH.HalphenFlow.iy t ht : UpperHalfPlane) : ℂ) = Complex.I * t := rfl

/-- **`θ₃` on the imaginary axis is the throat's `thA`.** -/
theorem theta3_axis {t : ℝ} (ht : 0 < t) : Θ₃ (RH.HalphenFlow.iy t ht) = ((thA t : ℝ) : ℂ) := by
  unfold Θ₃ Θ₃_term thA
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_exp, iy_coe]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * (n : ℂ) ^ 2 * (t : ℂ)) * Complex.I_sq

/-- **`θ₂` on the imaginary axis is the sum over the half integers.** -/
theorem theta2_axis {t : ℝ} (ht : 0 < t) :
    Θ₂ (RH.HalphenFlow.iy t ht) = ((∑' n : ℤ, exp (-(π * t) * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
  unfold Θ₂ Θ₂_term
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_exp, iy_coe]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 * (t : ℂ)) * Complex.I_sq

/-- **The odd half of a coordinate is `θ₂` at twice the width.** -/
theorem cellO_eq {s : ℝ} : cellO s = ∑' n : ℤ, exp (-(π * (2 * s)) * ((n : ℝ) + 1 / 2) ^ 2) := by
  unfold cellO
  have hinj : Function.Injective fun k : ℤ => 2 * k + 1 := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun k => ?_
    rw [if_pos (by push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add])]
    congr 1
    push_cast
    ring
  · intro m hm
    rw [Function.mem_support] at hm
    by_contra hne
    apply hm
    rw [if_neg]
    intro h1
    have h1' : ((m - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h1, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1'
    obtain ⟨k, hk⟩ := h1'
    exact hne ⟨k, by simp only; omega⟩

theorem theta3_cell {s : ℝ} (hs : 0 < s) : Θ₃ (RH.HalphenFlow.iy (2 * s) (by positivity)) = ((cellE s : ℝ) : ℂ) := by
  rw [theta3_axis, cellE_eq]

theorem theta2_cell {s : ℝ} (hs : 0 < s) : Θ₂ (RH.HalphenFlow.iy (2 * s) (by positivity)) = ((cellO s : ℝ) : ℂ) := by
  rw [theta2_axis, cellO_eq]

/-- **The hole at the time `S` has the mass `E² + O²`.** -/
theorem mass_cells {s : ℝ} (hs : 0 < s) : RH.HoleComplexTime.mY s = cellE s ^ 2 + cellO s ^ 2 := by
  have h := RH.HoleComplexTime.theta3_sq (RH.HalphenFlow.iy s hs)
  rw [RH.HoleComplexTime.dbl_iy hs, theta3_cell hs, theta2_cell hs] at h
  have hm := (RH.HoleComplexTime.coe_axis hs).1
  unfold RH.HoleComplexTime.massT at hm
  rw [hm] at h
  exact_mod_cast h

/-- **The hole at the time `S` has the spin `2EO`.** -/
theorem spin_cells {s : ℝ} (hs : 0 < s) : RH.HoleComplexTime.aY s = 2 * cellO s * cellE s := by
  have h := RH.HoleComplexTime.theta2_sq (RH.HalphenFlow.iy s hs)
  rw [RH.HoleComplexTime.dbl_iy hs, theta3_cell hs, theta2_cell hs] at h
  have ha := (RH.HoleComplexTime.coe_axis hs).2.1
  unfold RH.HoleComplexTime.spinT at ha
  rw [ha] at h
  exact_mod_cast h

/-- **The four crystals' sum at the time `S` is the Hamming enumerator of the two halves at the width `S`.** -/
theorem fourSum_cells {s : ℝ} (hs : 0 < s) :
    RH.ColourStack.fourSum s = cellE s ^ 8 + 14 * cellE s ^ 4 * cellO s ^ 4 + cellO s ^ 8 := by
  rw [RH.ColourStack.crystals_axis hs, mass_cells hs, spin_cells hs]
  ring

/-- **The throat over the `E₈` code is `K⁸` times the theta function of `E₈`** at `i(e^{2a} + e^{2b})`, the four coloured
crystals of `RH.ColourStack` at that time. -/
theorem throat_e8_theta (a b : ℝ) :
    HasSum (fun v : constrA hamGen => dilateN 8 a (fun i => ((v : Fin 8 → ℤ) i : ℝ) / √2) *
        dilateN 8 b (fun i => ((v : Fin 8 → ℤ) i : ℝ) / √2))
      (throatK a b ^ 8 * RH.ColourStack.fourSum (throatS a b)) ∧
    ((RH.ColourStack.fourSum (throatS a b) : ℝ) : ℂ) = RH.E8Modular.thE8 (Complex.I * throatS a b) := by
  refine ⟨?_, RH.ColourStack.crystals_are_E8 (throatS_pos a b)⟩
  have h := (throat_e8 a b).1
  obtain ⟨h0, h1⟩ := thrQ_halves a b
  rw [fourSum_cells (throatS_pos a b)]
  convert h using 1
  rw [h0, h1]
  ring

end RH.ThroatLattice
