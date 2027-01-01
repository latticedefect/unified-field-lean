import Vendor.Whole.Jan01.GasCharge.Neutral
import Vendor.Whole.Dec31.PrimonGas.Charged
import Vendor.Whole.Dec25.AbcStacking.SpinPrime

/-!
# The mass of a hole and the colour of a crystal are each one neutral gas and one charged gas

Over all the times of the Kerr holes the mass is `4 π^{−s} Γ(s) ζ(s) L(s, χ₋₄)` and the crystal's share of no colour is
`6 (√3/2π)^s Γ(s) ζ(s) L(s, χ₋₃)` (`RH.CornerWave`, `RH.HolePrimon`, 25 December). They were called gases of the primes, which
they are for `Re s > 1`, where the products over the primes converge. Between the walls, where the holes' tones are, there was
no gas, only the continued function. Here there is one, for `½ < Re s < 1`: `ζ` is the neutral gas with its counterterm
(`neutral_gas`), and `L` is the charged gas with none (`RH.PrimonGas.charged_gas`).

* `neutral x s`, `charged χ x s`: the two gases on the primes up to `x`. **`two_gases`**: `s/(s − 1)` times their product tends
  to `ζ(s) L(s, χ)`.
* **`hole_mass_gases`**, **`crystal_gases`**: so the wave from the cusp is, at the corner `i`, the neutral gas and the gas with
  the charge mod 4; at the corner `ρ`, the neutral gas and the gas with the charge mod 3.
* **`mass_over_time`**, **`spin_over_time`**: between the walls, the mass of the holes over all their times, and their spin,
  which is `2^s − 1` times it.
* **`crystal_over_time`**, **`colour_over_time`**: the same for the crystal and for the share of a colour, `(3^s − 1)/2` times it.

**What it teaches.** The neutral gas is the same in the hole and in the crystal. What tells them apart is the charge: mod 4 for
the mass, mod 3 for the colour. Only the neutral gas has the pole at `s = 1`, and only it needs something taken off.

**Triviality.** Products of limits; the content is in `charged_gas` (GRH), in the counterterm (RH) and in the two corners.

**Not here.** A gas on the line `Re s = ½`, where the silent tones are: there the products do not converge (`RH.DeepLine`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Set
open scoped Real
open RH.CornerWave RH.HolePrimon RH.SpinPrime RH.EisensteinTorus RH.HoleComplexTime RH.HalphenFlow RH.ColourGlue RH.ColourStack

namespace RH.GasCharge

/-! ## 1. The two gases -/

/-- The neutral gas on the primes up to `x`, with the density of its species taken off. -/
def neutral (x : ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-s))⁻¹) * Complex.exp (-RH.DeepRH.EN (x + 1) s)

/-- The gas on the primes up to `x` whose prime `p` carries the charge `χ(p)`, with nothing taken off. -/
def charged {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹

theorem neutral_tendsto {s : ℂ} (hs : 1 / 2 < s.re) : Tendsto (fun x => neutral x s) atTop (𝓝 (bare s / s)) :=
  (neutral_gas hs).comp (tendsto_add_atTop_nat 1)

theorem charged_tendsto {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun x => charged χ x s) atTop (𝓝 (DirichletCharacter.LFunction χ s)) := RH.PrimonGas.charged_gas N χ hχ hs

/-- **The neutral gas and the charged gas together** are `ζ(s) L(s, χ)`, at every `Re s > ½` off the pole. -/
theorem two_gases {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun x => s / (s - 1) * (neutral x s * charged χ x s)) atTop
      (𝓝 (riemannZeta s * DirichletCharacter.LFunction χ s)) := by
  have h := ((neutral_tendsto hs).mul (charged_tendsto χ hχ hs)).const_mul (s / (s - 1))
  have hs0 : s ≠ 0 := fun k => by rw [k, Complex.zero_re] at hs; linarith
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [bare_of_ne h1] at h
  have e : s / (s - 1) * ((s - 1) * riemannZeta s / s * DirichletCharacter.LFunction χ s) =
      riemannZeta s * DirichletCharacter.LFunction χ s := by
    field_simp
  rwa [e] at h

/-! ## 2. The two corners of the table -/

open RH.DLadder.Low in
/-- The wave at the corner `i`, continued: `2 E*(i, s) = 4 π^{−s} Γ(s) ζ(s) L(s, χ₋₄)`. -/
theorem wave_at_flat {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    2 * RH.Paths.Scattering.eisStar UpperHalfPlane.I s =
      4 * (π : ℂ) ^ (-s) * Gamma s * (riemannZeta s * DirichletCharacter.LFunction chiC s) := by
  have hs0 : s ≠ 0 := fun k => by rw [k, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have k : 2 * RH.Paths.Scattering.eisStar UpperHalfPlane.I s = (RH.Paths.Scattering.latPair UpperHalfPlane.I).Λ s := by
    unfold RH.Paths.Scattering.eisStar; ring
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hp : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun q => Real.pi_ne_zero (by exact_mod_cast q.1)
  have h := ZZ2cont_eq_Zfun2 hs0 h1
  unfold ZZ2cont Zfun2 at h
  rw [k, mass_pair, cpow_neg]
  field_simp at h ⊢
  linear_combination h

/-- **At the corner `i`**: the neutral gas, and the gas with the charge mod 4. -/
theorem hole_mass_gases {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun x => 4 * (π : ℂ) ^ (-s) * Gamma s * (s / (s - 1) * (neutral x s * charged RH.DLadder.Low.chiC x s))) atTop
      (𝓝 (2 * RH.Paths.Scattering.eisStar UpperHalfPlane.I s)) := by
  rw [wave_at_flat (by linarith) h1]
  exact (two_gases _ RH.DLadder.Low.chiC_ne_one hs h1).const_mul _

/-- **At the corner `ρ`**: the neutral gas, and the gas with the charge mod 3. -/
theorem crystal_gases {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun x => 6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ s * Gamma s *
      (s / (s - 1) * (neutral x s * charged RH.PhotonSector.chiNeg3 x s))) atTop (𝓝 (pair.Λ s)) := by
  have e : pair.Λ s = 6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ s * Gamma s *
      (riemannZeta s * DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 s) := by
    rw [crystal_wave, eisStar_rho_of_half hs h1, RH.PhotonSector.Leta0]
    ring
  rw [e]
  exact (two_gases _ RH.PhotonSector.chiNeg3_ne_one hs h1).const_mul _

/-! ## 3. Over all the times of a hole, between the walls -/

theorem ne_one_of_lt {s : ℂ} (h : s.re < 1) : s ≠ 1 := fun k => by rw [k, Complex.one_re] at h; exact lt_irrefl _ h

/-- **The mass of the holes over all their times**, its cold end `1` and its hot end `1/y` taken off, is the neutral gas and
the gas with the charge mod 4, for `½ < Re s < 1`. -/
theorem mass_over_time {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s.re < 1) :
    Tendsto (fun x => 4 * (π : ℂ) ^ (-s) * Gamma s * (s / (s - 1) * (neutral x s * charged RH.DLadder.Low.chiC x s))) atTop
      (𝓝 (mellin (fun y : ℝ => ((mY y : ℝ) : ℂ) - 1 - ((1 / y : ℝ) : ℂ)) s)) := by
  rw [(mass_strip (by linarith) h1).2]
  exact hole_mass_gases hs (ne_one_of_lt h1)

/-- **The spin of the holes over all their times**: the same two gases, times `2^s − 1`. -/
theorem spin_over_time {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s.re < 1) :
    Tendsto (fun x => ((2 : ℂ) ^ s - 1) *
      (4 * (π : ℂ) ^ (-s) * Gamma s * (s / (s - 1) * (neutral x s * charged RH.DLadder.Low.chiC x s)))) atTop
      (𝓝 (mellin (fun y : ℝ => ((aY y : ℝ) : ℂ) - ((1 / y : ℝ) : ℂ)) s)) := by
  have h := charge_gas (f := mY) (c := 1) one_lt_two (mass_strip (s := s) (by linarith) h1)
  have e : ∀ y : ℝ, 0 < y → ((aY y : ℝ) : ℂ) - ((1 / y : ℝ) : ℂ) = ((charge 2 mY y : ℝ) : ℂ) - ((1 / y : ℝ) : ℂ) :=
    fun y hy => by rw [spin_is_charge hy]
  have k : (((2 : ℝ) : ℂ) ^ s - 1) / (((2 : ℝ) : ℂ) - 1) = (2 : ℂ) ^ s - 1 := by push_cast; norm_num
  rw [RH.BerryKeating.Theta.mellin_congr_pos e, h.2, k]
  exact (hole_mass_gases hs (ne_one_of_lt h1)).const_mul _

/-- **The crystal over all the times of a hole**: the neutral gas and the gas with the charge mod 3. -/
theorem crystal_over_time {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s.re < 1) :
    Tendsto (fun x => 6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ s * Gamma s *
      (s / (s - 1) * (neutral x s * charged RH.PhotonSector.chiNeg3 x s))) atTop
      (𝓝 (mellin (fun t : ℝ => ((bright t : ℝ) : ℂ) - 1 - ((t⁻¹ : ℝ) : ℂ)) s)) := by
  rw [(between (by linarith) h1).2]
  exact crystal_gases hs (ne_one_of_lt h1)

/-- **The share of a colour over all the times**: the same two gases, times `(3^s − 1)/2`. -/
theorem colour_over_time {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s.re < 1) :
    Tendsto (fun x => ((3 : ℂ) ^ s - 1) / 2 * ((√3 : ℂ) ^ (-s) * (6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ s * Gamma s *
      (s / (s - 1) * (neutral x s * charged RH.PhotonSector.chiNeg3 x s))))) atTop
      (𝓝 (mellin (fun y : ℝ => ((share 1 y : ℝ) : ℂ) - ((1 / √3 / y : ℝ) : ℂ)) s)) := by
  have h := charge_gas (f := share 0) (c := 1 / √3) (by norm_num : (1 : ℝ) < 3) (share_strip (s := s) (by linarith) h1)
  have e : ∀ y : ℝ, 0 < y → ((share 1 y : ℝ) : ℂ) - ((1 / √3 / y : ℝ) : ℂ) =
      ((charge 3 (share 0) y : ℝ) : ℂ) - ((1 / √3 / y : ℝ) : ℂ) := fun y hy => by rw [colour_is_charge hy]
  have k : (((3 : ℝ) : ℂ) ^ s - 1) / (((3 : ℝ) : ℂ) - 1) = ((3 : ℂ) ^ s - 1) / 2 := by push_cast; norm_num
  rw [RH.BerryKeating.Theta.mellin_congr_pos e, h.2, k]
  exact ((crystal_gases hs (ne_one_of_lt h1)).const_mul _).const_mul _

end RH.GasCharge
