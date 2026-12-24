import Vendor.Whole.Dec23.CubeGlue.Colour
import Vendor.Whole.Dec21.FrontierDeSitter.WallFlux
import Vendor.Whole.Dec22.YangMillsTheta.SU3Torus
import Vendor.Whole.Dec23.OneBox.BoxFlux
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2

/-!
# The wall's clock and shift are a 't Hooft pair of the colour group

* `root_three`, `su3Torus_omega`: the cube root of unity of the colour fluxes (`RH.ColourGlue.root 3`), of the SU(3) torus
  (`RH.SU3Torus.ω`) and of the wall (`RH.HeckeGauge.centreSU3`) are one number.
* `clockSU`, `shiftSU`: the clock and shift matrices of the wall are elements of `SU(3)`.
* **`clock_shift_centre`**, **`commutator_clock_shift`**: their group commutator is the generator `RH.ColourGlue.centre 3`
  of the centre, and **`rep_commutator`**: a colour flux of triality `n` sees it as `ζⁿ`.
* `quark_char_clock`, `quark_char_shift`: the quark's character vanishes on both.
* `wilson_int`, `wilson_nat`: the Wilson line at an integer is a power of the centre generator.
* **`flat_wilson_iff`**: the Wilson lines that commute with the shift are the three centre elements.
* `oneBox_negOne_eq_centre`, `concreteHaar_negOne_eq_centre`, `genusZ_eq_centre`, `rep_negOne`: the `−1 ∈ SU(2)` of the
  four-dimensional box and of the twisted genus sector is `RH.ColourGlue.centre 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourLattice

open StatementsV3 Real

/-! ## One cube root of unity -/

/-- The root `e^{2πi/3}` of the colour fluxes is the centre `e^{2πi/3}` of the wall.

On the path: the colour group's centre (`RH.ColourGlue`) and the wall's face identifications (`RH.WallFlux`) are written
with two definitions of the same number; this makes them one. -/
theorem root_three : RH.ColourGlue.root 3 = RH.HeckeGauge.centreSU3 := by
  simp only [RH.ColourGlue.root, RH.HeckeGauge.centreSU3, Nat.cast_ofNat]

/-- The flux phase `ω` of the SU(3) torus is the centre `e^{2πi/3}` of the wall.

On the path: joins the one unit of `ℤ/3` flux of the SU(3) torus to the wall's centre and, by `root_three`, to the colour
centre. -/
theorem su3Torus_omega : RH.SU3Torus.ω = RH.HeckeGauge.centreSU3 := rfl

theorem norm_centreSU3 : ‖RH.HeckeGauge.centreSU3‖ = 1 := by
  rw [← root_three]
  exact (RH.ColourGlue.root_primitive (N := 3)).norm'_eq_one (by norm_num)

theorem centreSU3_mul_star : RH.HeckeGauge.centreSU3 * star RH.HeckeGauge.centreSU3 = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_centreSU3]
  simp

/-! ## The clock and the shift in `SU(3)` -/

theorem clock_eq_diagonal :
    RH.WallFlux.clock = Matrix.diagonal ![1, RH.HeckeGauge.centreSU3, RH.HeckeGauge.centreSU3 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RH.WallFlux.clock]

theorem clock_mem : RH.WallFlux.clock ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have h := centreSU3_mul_star
  have h1 : RH.HeckeGauge.centreSU3 * (starRingEnd ℂ) RH.HeckeGauge.centreSU3 = 1 := h
  have h2 : RH.HeckeGauge.centreSU3 ^ 2 * (starRingEnd ℂ) RH.HeckeGauge.centreSU3 ^ 2 = 1 := by
    rw [← mul_pow, h1, one_pow]
  have h3 : RH.HeckeGauge.centreSU3 * RH.HeckeGauge.centreSU3 ^ 2 = 1 := by
    rw [← pow_succ']
    exact RH.WallFlux.centre_pow_three
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, clock_eq_diagonal]
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [h1, h2]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simpa using h3

theorem shift_mem : RH.WallFlux.shift ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RH.WallFlux.shift, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · simp [RH.WallFlux.shift, Matrix.det_fin_three]

/-- The clock `diag(1, ζ, ζ²)` of the wall as an element of `SU(3)`. -/
def clockSU : SUN 3 := ⟨RH.WallFlux.clock, clock_mem⟩

/-- The shift `e₀ ↦ e₁ ↦ e₂ ↦ e₀` of the wall as an element of `SU(3)`. -/
def shiftSU : SUN 3 := ⟨RH.WallFlux.shift, shift_mem⟩

/-- **The face identifications of the wall commute up to the colour centre**: `C S = Z (S C)` in `SU(3)`, with `Z` the
generator `RH.ColourGlue.centre 3` of the centre.

On the path: turns the matrix identity `RH.WallFlux.clock_shift` into an identity in the group `SUN 3` on which the colour
fluxes of `RH.ColourGlue` are representations. -/
theorem clock_shift_centre : clockSU * shiftSU = RH.ColourGlue.centre 3 * (shiftSU * clockSU) := by
  apply Subtype.ext
  show RH.WallFlux.clock * RH.WallFlux.shift = (RH.ColourGlue.root 3 • 1) * (RH.WallFlux.shift * RH.WallFlux.clock)
  rw [RH.WallFlux.clock_shift, Matrix.smul_mul, Matrix.one_mul, root_three]

/-- **The clock and the shift are a 't Hooft pair**: their commutator `C S C⁻¹ S⁻¹` is the generator of the centre of
`SU(3)`.

On the path: the wall's fractional flux (`RH.WallFlux`) is the 't Hooft twist whose triality the colour neutrality
`RH.ColourGlue.neutral` counts. -/
theorem commutator_clock_shift : clockSU * shiftSU * clockSU⁻¹ * shiftSU⁻¹ = RH.ColourGlue.centre 3 := by
  rw [clock_shift_centre]
  group

/-- **A colour flux of triality `n` sees the commutator of the clock and the shift as `ζⁿ`.**

On the path: every flux of `RH.ColourGlue` (quark, antiquark, vacuum) is charged under the wall's twist by its triality. -/
theorem rep_commutator {r : RH.ColourGlue.Flux 3} {n : ℕ} (h : RH.ColourGlue.Nality r n) :
    r.rep (clockSU * shiftSU * clockSU⁻¹ * shiftSU⁻¹) =
      RH.HeckeGauge.centreSU3 ^ n • (1 : Matrix (Fin r.dim) (Fin r.dim) ℂ) := by
  rw [commutator_clock_shift, h, root_three]

/-- The quark's character vanishes on the clock: `1 + ζ + ζ² = 0`.

On the path: the trace of the wall's clock read as the character of the colour flux `RH.ColourGlue.quark 3`. -/
theorem quark_char_clock : (RH.ColourGlue.quark 3).char clockSU = 0 := by
  rw [RH.ColourGlue.char_quark]
  show Matrix.trace RH.WallFlux.clock = 0
  have h := (RH.ColourGlue.root_primitive (N := 3)).geom_sum_eq_zero (by norm_num)
  rw [root_three] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  rw [Matrix.trace_fin_three]
  simpa [RH.WallFlux.clock] using h

/-- The quark's character vanishes on the shift.

On the path: the trace of the wall's shift read as the character of the colour flux `RH.ColourGlue.quark 3`. -/
theorem quark_char_shift : (RH.ColourGlue.quark 3).char shiftSU = 0 := by
  rw [RH.ColourGlue.char_quark]
  show Matrix.trace RH.WallFlux.shift = 0
  simp [Matrix.trace_fin_three, RH.WallFlux.shift]

/-! ## The flat Wilson lines are the centre -/

theorem coe_centre_pow (m : ℕ) :
    ((RH.ColourGlue.centre 3 ^ m : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) = RH.HeckeGauge.centreSU3 ^ m • 1 := by
  rw [SubmonoidClass.coe_pow]
  show (RH.ColourGlue.root 3 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ^ m = _
  rw [smul_pow, one_pow, root_three]

theorem exp_eq_centreSU3_pow {x : ℂ} (m : ℕ) (k : ℤ)
    (h : x = m * (2 * π * Complex.I / 3) + k * (2 * π * Complex.I)) :
    Complex.exp x = RH.HeckeGauge.centreSU3 ^ m := by
  rw [RH.HeckeGauge.centreSU3, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, h⟩

/-- **The Wilson line at an integer `m` is the centre element `Z^(m mod 3)`.**

On the path: the discrete Wilson lines of `RH.WallFlux.wilson_commute_iff` are elements of the centre of the colour group
`SUN 3`. -/
theorem wilson_int (m : ℤ) :
    RH.WallFlux.wilson m = ((RH.ColourGlue.centre 3 ^ (m % 3).toNat : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [coe_centre_pow]
  have hr : (((m % 3).toNat : ℕ) : ℤ) = m % 3 := Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))
  have hm : (m : ℂ) = 3 * ((m / 3 : ℤ) : ℂ) + (((m % 3).toNat : ℕ) : ℂ) := by
    have e : m = 3 * (m / 3) + (((m % 3).toNat : ℕ) : ℤ) := by rw [hr]; omega
    conv_lhs => rw [e]
    push_cast
    ring
  have h1 : Complex.exp (2 * π * Complex.I * (m : ℂ) / 3) = RH.HeckeGauge.centreSU3 ^ (m % 3).toNat := by
    refine exp_eq_centreSU3_pow _ (m / 3) ?_
    rw [hm]
    ring
  have h2 : Complex.exp (-(4 * π * Complex.I * (m : ℂ) / 3)) = RH.HeckeGauge.centreSU3 ^ (m % 3).toNat := by
    refine exp_eq_centreSU3_pow _ (-2 * (m / 3) - (((m % 3).toNat : ℕ) : ℤ)) ?_
    rw [hm]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RH.WallFlux.wilson, h1, h2]

/-- **The Wilson line at a natural number `m` is the centre element `Z^m`.**

On the path: the `m`-th discrete Wilson line of the wall's transport (`RH.WallFlux.wilson`) is the `m`-th power of the
generator `RH.ColourGlue.centre 3` of the colour centre, through `wilson_int` and `RH.ColourGlue.centre_pow`
(`Z³ = 1`). -/
theorem wilson_nat (m : ℕ) :
    RH.WallFlux.wilson m = ((RH.ColourGlue.centre 3 ^ m : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := wilson_int (m : ℤ)
  rw [Int.cast_natCast] at h
  have e : ((m : ℤ) % 3).toNat = m % 3 := by omega
  rw [h, e, ← pow_eq_pow_mod m (RH.ColourGlue.centre_pow (N := 3))]

/-- **The flat Wilson lines are the three centre elements**: `wilson a` commutes with the shift exactly when it is
`Z^m` for some `m < 3`.

On the path: the flat connections of the wall's transport (`RH.WallFlux.wilson_commute_iff`) are the centre of the colour
group, the elements whose action on fluxes `RH.ColourGlue.Nality` records. -/
theorem flat_wilson_iff (a : ℝ) :
    RH.WallFlux.shift * RH.WallFlux.wilson a = RH.WallFlux.wilson a * RH.WallFlux.shift ↔
      ∃ m : ℕ, m < 3 ∧ RH.WallFlux.wilson a = ((RH.ColourGlue.centre 3 ^ m : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := (RH.WallFlux.wilson_commute_iff a).1 h
    refine ⟨(m % 3).toNat, ?_, wilson_int m⟩
    have h0 := Int.emod_nonneg m (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 3)
    omega
  · rintro ⟨m, -, hm⟩
    rw [hm, coe_centre_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-! ## One `−1` in `SU(2)` -/

theorem root_two : RH.ColourGlue.root 2 = -1 := by
  rw [RH.ColourGlue.root, show (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- **The box twist `−1 ∈ SU(2)` of the four-dimensional box is the colour centre `RH.ColourGlue.centre 2`.**

On the path: the flux split of `RH.OneBox` and the centre charges of `RH.ColourGlue` use one element. -/
theorem oneBox_negOne_eq_centre : RH.OneBox.negOne = RH.ColourGlue.centre 2 := by
  apply Subtype.ext
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = RH.ColourGlue.root 2 • 1
  rw [root_two, neg_one_smul]

/-- **The `−1 ∈ SU(2)` of the concrete Haar measure is the colour centre `RH.ColourGlue.centre 2`.**

On the path: the 't Hooft flux of the twisted genus sector (`RH.YangMillsTheta.genusZ`) is the centre element of
`RH.ColourGlue`. -/
theorem concreteHaar_negOne_eq_centre : YMIRBasin.ConcreteHaar.negOne = RH.ColourGlue.centre 2 := by
  apply Subtype.ext
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = RH.ColourGlue.root 2 • 1
  rw [root_two, neg_one_smul]

/-- **The twisted genus sector is twisted by the colour centre**: `genusZ β g n tw` is the surface amplitude at
`(centre 2)^tw`.

On the path: the two-dimensional sector with `tw` units of 't Hooft flux (`RH.YangMillsTheta`) and the colour centre of
`RH.ColourGlue` are one twist. -/
theorem genusZ_eq_centre (β : ℝ) (g n : ℕ) (tw : ZMod 2) :
    RH.YangMillsTheta.genusZ β g n tw = RH.YangMillsTheta.surface β g n (RH.ColourGlue.centre 2 ^ tw.val) := by
  rw [RH.YangMillsTheta.genusZ, concreteHaar_negOne_eq_centre]

/-- **An `SU(2)` flux of `2`-ality `n` sees the box twist as `(−1)ⁿ`.**

On the path: the box twist of `RH.OneBox` acts on every colour flux of `RH.ColourGlue` by its centre charge. -/
theorem rep_negOne {r : RH.ColourGlue.Flux 2} {n : ℕ} (h : RH.ColourGlue.Nality r n) :
    r.rep RH.OneBox.negOne = (-1 : ℂ) ^ n • (1 : Matrix (Fin r.dim) (Fin r.dim) ℂ) := by
  rw [oneBox_negOne_eq_centre, h, root_two]

end RH.ColourLattice
