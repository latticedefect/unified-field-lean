import Vendor.Whole.Dec24.PackingJoins.PackingConstant
import Vendor.Whole.Dec24.PackingJoins.ColourKissing
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MainTheorem
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.ScaledMagic
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.Defs

/-!
# Viazovska's theorem in OpenAI's constants: the densest packing in dimension 8 is `E8`, at `π⁴/384`

What the Lean states.

* The constants. **`spherePackingConstant_eight`**: OpenAI's root `SpherePackingConstant 8` is
  `ENNReal.ofReal π ^ 4 / 384`. **`packingConstant_eight`**: MetricCodes' `SpherePacking.packingConstant 8` is the same
  number. `periodicSpherePackingConstant_eight`: OpenAI's root `PeriodicSpherePackingConstant 8` is the same number.
  Each comes from Math Inc's `SPPort.SpherePacking.Dim8.MainTheorem` (`SPPort.SpherePackingConstant 8` is the density
  of `SPPort.E8Packing`) and `SPPort.E8Packing_density` (that density is `π⁴/384`), through the equalities of the
  constants in `PackingConstant.lean`.
* The magic function. **`scaledMagicAdmissible`**: Math Inc's `SPPort.SpherePacking.scaledMagic`, Viazovska's `g`
  precomposed with `x ↦ √2 x`, is an admissible function of OpenAI's Cohn–Elkies program, `CohnElkies.Admissible 8`.
  The Fourier transforms agree without change: OpenAI's `𝓕` of a test function and Math Inc's `𝓕 scaledMagic` are the
  same Schwartz-level transform, and `SchwartzMap.fourier_coe` (`fourier_testFunction_coe`) carries it to the
  function-level `𝓕 (⇑scaledMagic)` of Math Inc's value at `0`. **`quotient_scaledMagicAdmissible`**: its quotient
  `f(0) / 𝓕f(0)` is `16`.
* The linear program. `unitBallVolume_eight`: `unitBallVolume 8 = π⁴/24`. **`linearProgram_eight`**: OpenAI's
  Cohn–Elkies bound in dimension 8 is exact, `CohnElkies.linearProgram 8 = π⁴/384`. The upper bound is the magic
  function (`π⁴/24 / 2⁸ · 16`); the lower bound is OpenAI's inequality `SpherePackingConstant ≤ linearProgram` at the
  `E8` packing. `sInf_quotientSet_eight`, `isLeast_quotientSet_eight`: the infimum of the quotients is `16` and the magic
  function attains it. `ofReal_linearProgram_eight`, `e8Packing_density_eq_linearProgram`: the linear program is the
  packing constant and the density of the `E8` packing.
* The lattice. **`mem_E8_iff_inE8`**: `v ∈ SPPort.Submodule.E8 ℝ` exactly when `v = x / 2` for an `x ∈ ℤ⁸` with
  `RH.Thesis.PackingE8.InE8 x` (all coordinates of one parity, sum divisible by `4`). `mem_E8Lattice_iff` is the same
  for `SPPort.E8Lattice` in `EuclideanSpace ℝ (Fin 8)`. `E8_toAddSubgroup_eq_map_e8Int`: as subgroups, Math Inc's `E8`
  is the image under halving of the tree's doubled `E8`, `RH.E8Jitterbug.e8Int`.
* The contact points. **`e8Lattice_norm_sqrt_two`**: the vectors of `SPPort.E8Lattice` of norm `√2` are the images
  `x / 2` of the 240 roots `RH.GluedGenus.e8RootsDbl`. **`e8Packing_contact_points`**: these are the centers of
  `SPPort.E8Packing` at distance `separation = √2` from the center `0`, the balls that touch the ball at `0`.
  `e8Lattice_norm_sqrt_two_ncard`: there are 240 of them. **`e8Lattice_norm_sqrt_two_ncard_eq_kissingNumber`**: their
  number is OpenAI's `SpherePacking.kissingNumber 8`. **`e8Lattice_norm_sqrt_two_ncard_eq_colour_states`**: their
  number is `|rootsOf 0| + ∑_{w ≠ 0} ∏_i dim (colours (w i))`, the colour-flux states of the tetracode
  (`kissingNumber_eight_eq_colour_states`). `e8Lattice_norm_sqrt_two_normalized`: scaled by `1/√2` they are the points of
  the kissing configuration `e8Code`.

What it joins. OpenAI's packing constant and Cohn–Elkies linear program (openai/ten-proofs), Math Inc's formal proof of
Viazovska's theorem (the `SPPort` port of math-inc/Sphere-Packing-Lean), the tree's `E8` in doubled coordinates
(`RH.Thesis.PackingE8`, `RH.GluedGenus`, `RH.E8Jitterbug`) and its colour-flux reading (`RH.ColourGlue`) are one: the
densest packing in dimension 8 is `E8`, at density `π⁴/384`, and OpenAI's linear-programming bound meets it through
Viazovska's magic function. The 240 balls touching one ball of that packing are the 240 roots of the tree's `E8`, the
kissing number, and the colour states of four `SU(3)` fluxes glued by the tetracode.

Names. OpenAI's root constants are written with `_root_.`, Math Inc's names with `SPPort.`; `SPPort` is not opened.
-/

namespace RH.PackingJoins

open scoped FourierTransform SchwartzMap ENNReal

/-! ## The constants in dimension 8 -/

/-- **OpenAI's sphere packing constant in dimension 8**: `SpherePackingConstant 8 = π⁴/384` (Viazovska's theorem, from
Math Inc's `MainTheorem` and `E8Packing_density`). -/
theorem spherePackingConstant_eight :
    _root_.SpherePackingConstant 8 = ENNReal.ofReal Real.pi ^ 4 / 384 := by
  rw [← spPort_spherePackingConstant_eq, SPPort.SpherePacking.Dim8.MainTheorem, SPPort.E8Packing_density]

/-- **MetricCodes' packing constant in dimension 8**: `SpherePacking.packingConstant 8 = π⁴/384`. -/
theorem packingConstant_eight :
    SpherePacking.packingConstant 8 = ENNReal.ofReal Real.pi ^ 4 / 384 := by
  rw [← spPort_spherePackingConstant_eq_packingConstant, SPPort.SpherePacking.Dim8.MainTheorem,
    SPPort.E8Packing_density]

/-- OpenAI's periodic sphere packing constant in dimension 8 is `π⁴/384`: the `E8` packing is periodic, and the periodic
constant is at most the constant. -/
theorem periodicSpherePackingConstant_eight :
    _root_.PeriodicSpherePackingConstant 8 = ENNReal.ofReal Real.pi ^ 4 / 384 := by
  rw [← spPort_periodicSpherePackingConstant_eq, ← SPPort.E8Packing_density]
  refine le_antisymm ?_ ?_
  · rw [← SPPort.SpherePacking.Dim8.MainTheorem]
    exact spPort_periodicSpherePackingConstant_le 8
  · exact le_iSup (fun S : SPPort.PeriodicSpherePacking 8 => S.density) SPPort.E8Packing

/-! ## Viazovska's magic function is admissible for OpenAI's Cohn–Elkies program -/

/-- The Fourier transform of a test function of OpenAI's program, read as a function, is the Fourier transform of the
function (Mathlib's `SchwartzMap.fourier_coe`). -/
theorem fourier_testFunction_coe (f : CohnElkies.TestFunction 8) :
    ⇑(𝓕 f : CohnElkies.TestFunction 8) = 𝓕 (⇑f) := by
  rw [SchwartzMap.fourier_coe]

/-- `scaledMagic x = g (√2 • x)`. -/
theorem scaledMagic_apply (x : CohnElkies.Euclidean 8) :
    SPPort.SpherePacking.scaledMagic x = SPPort.g (Real.sqrt 2 • x) := by
  simp [SPPort.SpherePacking.scaledMagic]

/-- `scaledMagic` is radial in OpenAI's sense: its values at two points of the same norm agree. -/
theorem scaledMagic_radial : CohnElkies.IsRadial SPPort.SpherePacking.scaledMagic := by
  intro x y hxy
  rw [scaledMagic_apply, scaledMagic_apply, SPPort.MagicFunction.g.CohnElkies.g_apply_eq_gRadial_norm_sq,
    SPPort.MagicFunction.g.CohnElkies.g_apply_eq_gRadial_norm_sq, norm_smul, norm_smul, hxy]

/-- `scaledMagic` is real-valued in OpenAI's sense. -/
theorem scaledMagic_isRealValued : CohnElkies.IsRealValued SPPort.SpherePacking.scaledMagic := by
  intro x
  rw [← SPPort.SpherePacking.scaledMagic_real' x, Complex.ofReal_im]

/-- The Fourier transform of `scaledMagic` is real-valued in OpenAI's sense. -/
theorem fourier_scaledMagic_isRealValued :
    CohnElkies.IsRealValued (𝓕 SPPort.SpherePacking.scaledMagic) := by
  intro x
  rw [← SPPort.SpherePacking.scaledMagic_real_fourier' x, Complex.ofReal_im]

/-- The Fourier transform of `scaledMagic` at `0` is `1/16`. -/
theorem fourier_scaledMagic_zero :
    (𝓕 SPPort.SpherePacking.scaledMagic) (0 : CohnElkies.Euclidean 8) = 1 / 16 := by
  rw [SchwartzMap.fourier_coe]
  exact SPPort.SpherePacking.fourier_scaledMagic_zero_fun

/-- **Viazovska's scaled magic function as an admissible function of OpenAI's Cohn–Elkies program in dimension 8**:
real, radial, with real nonnegative Fourier transform, `𝓕f(0) = 1/16 > 0`, and `f(x) ≤ 0` for `‖x‖ ≥ 1`. -/
noncomputable def scaledMagicAdmissible : CohnElkies.Admissible 8 where
  function := SPPort.SpherePacking.scaledMagic
  real := scaledMagic_isRealValued
  radial := scaledMagic_radial
  fourier_real := fourier_scaledMagic_isRealValued
  fourier_nonneg := SPPort.SpherePacking.scaledMagic_cohnElkies₂'
  fourier_zero_pos := by
    rw [fourier_scaledMagic_zero]
    norm_num
  outside_nonpos := fun x hx => SPPort.SpherePacking.scaledMagic_cohnElkies₁' x hx

/-- **The quotient of the magic function is 16**: `f(0) / 𝓕f(0) = 1 / (1/16)`. -/
theorem quotient_scaledMagicAdmissible : CohnElkies.quotient scaledMagicAdmissible = 16 := by
  show (SPPort.SpherePacking.scaledMagic 0).re / ((𝓕 SPPort.SpherePacking.scaledMagic) 0).re = 16
  rw [SchwartzMap.fourier_coe]
  exact SPPort.SpherePacking.scaledMagic_ratio

/-! ## OpenAI's linear program is exact in dimension 8 -/

/-- The volume of the unit ball of `ℝ⁸` in OpenAI's formula: `unitBallVolume 8 = π⁴/4! = π⁴/24`. -/
theorem unitBallVolume_eight : CohnElkies.unitBallVolume 8 = Real.pi ^ 4 / 24 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, CohnElkies.unitBallVolume_even 4]
  norm_num [Nat.factorial]

/-- The infimum of OpenAI's quotients in dimension 8 is at most `16`, the quotient of the magic function. -/
theorem sInf_quotientSet_eight_le : sInf (CohnElkies.quotientSet 8) ≤ 16 := by
  rw [← quotient_scaledMagicAdmissible]
  exact csInf_le (CohnElkies.quotientSet_bddBelow 8) ⟨scaledMagicAdmissible, rfl⟩

/-- The magic function bounds OpenAI's linear program: `linearProgram 8 ≤ π⁴/24 / 2⁸ · 16 = π⁴/384`. -/
theorem linearProgram_eight_le : CohnElkies.linearProgram 8 ≤ Real.pi ^ 4 / 384 := by
  have h := sInf_quotientSet_eight_le
  unfold CohnElkies.linearProgram
  rw [unitBallVolume_eight]
  have hpi : 0 ≤ Real.pi ^ 4 / 24 / (2 : ℝ) ^ 8 := by positivity
  calc Real.pi ^ 4 / 24 / (2 : ℝ) ^ 8 * sInf (CohnElkies.quotientSet 8)
      ≤ Real.pi ^ 4 / 24 / (2 : ℝ) ^ 8 * 16 := mul_le_mul_of_nonneg_left h hpi
    _ = Real.pi ^ 4 / 384 := by ring

/-- The `E8` packing bounds OpenAI's linear program from below: `π⁴/384 ≤ linearProgram 8`, from
`SpherePackingConstant 8 ≤ linearProgram 8` and Viazovska's theorem. -/
theorem le_linearProgram_eight : Real.pi ^ 4 / 384 ≤ CohnElkies.linearProgram 8 := by
  have h := spPort_spherePackingConstant_le_linearProgram (n := 8) (by norm_num)
  rw [SPPort.SpherePacking.Dim8.MainTheorem, SPPort.E8Packing_density,
    ← ENNReal.ofReal_pow Real.pi_pos.le, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_div_of_pos (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (CohnElkies.linearProgram_nonneg 8)).1 h

/-- **OpenAI's Cohn–Elkies bound is exact in dimension 8**: `linearProgram 8 = π⁴/384`. -/
theorem linearProgram_eight : CohnElkies.linearProgram 8 = Real.pi ^ 4 / 384 :=
  le_antisymm linearProgram_eight_le le_linearProgram_eight

/-- The infimum of OpenAI's quotients in dimension 8 is `16`. -/
theorem sInf_quotientSet_eight : sInf (CohnElkies.quotientSet 8) = 16 := by
  have h := linearProgram_eight
  unfold CohnElkies.linearProgram at h
  rw [unitBallVolume_eight] at h
  have hpi : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_pos.ne'
  field_simp at h
  nlinarith [h, hpi, Real.pi_pos, pow_pos Real.pi_pos 4]

/-- `16` is the least quotient of OpenAI's program in dimension 8, and the magic function attains it. -/
theorem isLeast_quotientSet_eight : IsLeast (CohnElkies.quotientSet 8) 16 := by
  refine ⟨⟨scaledMagicAdmissible, quotient_scaledMagicAdmissible⟩, fun q hq => ?_⟩
  rw [← sInf_quotientSet_eight]
  exact csInf_le (CohnElkies.quotientSet_bddBelow 8) hq

/-- OpenAI's linear program in dimension 8 is OpenAI's sphere packing constant in dimension 8. -/
theorem ofReal_linearProgram_eight :
    ENNReal.ofReal (CohnElkies.linearProgram 8) = _root_.SpherePackingConstant 8 := by
  rw [spherePackingConstant_eight, linearProgram_eight, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_ofNat]

/-- The density of Math Inc's `E8` packing is OpenAI's linear program in dimension 8. -/
theorem e8Packing_density_eq_linearProgram :
    SPPort.E8Packing.density = ENNReal.ofReal (CohnElkies.linearProgram 8) := by
  rw [ofReal_linearProgram_eight, ← spPort_spherePackingConstant_eq,
    SPPort.SpherePacking.Dim8.MainTheorem]

/-! ## Math Inc's `E8` is the tree's `E8` -/

/-- **Math Inc's `E8` is the tree's `E8`, halved**: `v ∈ SPPort.Submodule.E8 ℝ` exactly when `v = x / 2` for some
`x ∈ ℤ⁸` with `RH.Thesis.PackingE8.InE8 x`. -/
theorem mem_E8_iff_inE8 (v : Fin 8 → ℝ) :
    v ∈ SPPort.Submodule.E8 ℝ ↔
      ∃ x : Fin 8 → ℤ, RH.Thesis.PackingE8.InE8 x ∧ v = fun i => (x i : ℝ) / 2 := by
  rw [SPPort.Submodule.mem_E8, AddCommGroup.modEq_zero_iff_eq_zsmul]
  constructor
  · rintro ⟨hv | hv, m, hm⟩
    · choose n hn using hv
      have hsum : (∑ i, n i) = m * 2 := by
        have : ((∑ i, n i : ℤ) : ℝ) = ((m * 2 : ℤ) : ℝ) := by
          push_cast
          simp only [hn, hm, zsmul_eq_mul]
        exact_mod_cast this
      refine ⟨fun i => 2 * n i, ⟨fun i => by simp, ?_⟩, ?_⟩
      · rw [← Finset.mul_sum, hsum]
        omega
      · funext i
        push_cast
        rw [← hn i]
        ring
    · choose n hodd hn using hv
      have hsum : (∑ i, n i) = m * 4 := by
        have : ((∑ i, n i : ℤ) : ℝ) = ((m * 4 : ℤ) : ℝ) := by
          push_cast
          simp only [hn, nsmul_eq_mul, ← Finset.mul_sum, hm, zsmul_eq_mul]
          ring
        exact_mod_cast this
      refine ⟨n, ⟨fun i => ?_, ?_⟩, ?_⟩
      · rw [Int.odd_iff.mp (hodd i), Int.odd_iff.mp (hodd 0)]
      · rw [hsum]
        omega
      · funext i
        have := hn i
        rw [nsmul_eq_mul] at this
        push_cast at this
        linarith
  · rintro ⟨x, ⟨hpar, hsum⟩, rfl⟩
    refine ⟨?_, (∑ i, x i) / 4, ?_⟩
    · rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
      · left
        intro i
        obtain ⟨k, hk⟩ : ∃ k, x i = 2 * k := ⟨x i / 2, by have := hpar i; omega⟩
        refine ⟨k, ?_⟩
        show (k : ℝ) = (x i : ℝ) / 2
        rw [hk]
        push_cast
        ring
      · right
        intro i
        refine ⟨x i, Int.odd_iff.mpr (by have := hpar i; omega), ?_⟩
        rw [nsmul_eq_mul]
        push_cast
        ring
    · obtain ⟨k, hk⟩ : ∃ k, (∑ i, x i) = 4 * k := ⟨(∑ i, x i) / 4, by omega⟩
      rw [hk, ← Finset.sum_div, zsmul_eq_mul]
      have : ((∑ i, x i : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by rw [hk]
      push_cast at this
      rw [this]
      have h4 : (4 * k) / 4 = k := by omega
      rw [h4]
      ring

/-- Math Inc's `E8Lattice` in `EuclideanSpace ℝ (Fin 8)`: `v ∈ SPPort.E8Lattice` exactly when `v = x / 2` for some
`x ∈ ℤ⁸` with `RH.Thesis.PackingE8.InE8 x`. -/
theorem mem_E8Lattice_iff (v : EuclideanSpace ℝ (Fin 8)) :
    v ∈ SPPort.E8Lattice ↔
      ∃ x : Fin 8 → ℤ, RH.Thesis.PackingE8.InE8 x ∧ v = WithLp.toLp 2 (fun i => (x i : ℝ) / 2) := by
  simp only [SPPort.E8Lattice, Submodule.mem_map, mem_E8_iff_inE8]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- Halving, `x ↦ x / 2`, as an additive map `ℤ⁸ → ℝ⁸`. -/
noncomputable def halveHom : (Fin 8 → ℤ) →+ (Fin 8 → ℝ) where
  toFun x i := (x i : ℝ) / 2
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Int.cast_add]
    ring

/-- As subgroups of `ℝ⁸`, Math Inc's `E8` is the image under halving of the tree's doubled `E8`,
`RH.E8Jitterbug.e8Int`. -/
theorem E8_toAddSubgroup_eq_map_e8Int :
    (SPPort.Submodule.E8 ℝ).toAddSubgroup = RH.E8Jitterbug.e8Int.map halveHom := by
  ext v
  rw [Submodule.mem_toAddSubgroup, mem_E8_iff_inE8, AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-! ## The contact points of the `E8` packing -/

/-- The point `x / 2` of `EuclideanSpace ℝ (Fin 8)` for a vector `x ∈ ℤ⁸` in doubled coordinates. -/
noncomputable def e8Half (x : Fin 8 → ℤ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i => (x i : ℝ) / 2)

/-- `e8Half` is injective. -/
theorem e8Half_injective : Function.Injective e8Half := by
  intro x y h
  funext i
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v i) h
  simp only [e8Half, PiLp.toLp_apply] at h'
  exact_mod_cast (div_left_inj' (two_ne_zero : (2 : ℝ) ≠ 0)).1 h'

/-- `‖x / 2‖² = (∑ xᵢ²) / 4`. -/
theorem norm_e8Half_sq (x : Fin 8 → ℤ) : ‖e8Half x‖ ^ 2 = ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [e8Half, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `x / 2 = √2 • (x / (2√2))`: `e8Half` is `√2` times the point `e8Point` of the kissing configuration. -/
theorem e8Half_eq_sqrt_two_smul_e8Point (x : Fin 8 → ℤ) : e8Half x = Real.sqrt 2 • e8Point x := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  ext i
  simp only [e8Half, e8Point, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- `(1/√2) • (x / 2) = e8Point x`. -/
theorem inv_sqrt_two_smul_e8Half (x : Fin 8 → ℤ) : (Real.sqrt 2)⁻¹ • e8Half x = e8Point x := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [e8Half_eq_sqrt_two_smul_e8Point, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- **The vectors of Math Inc's `E8Lattice` of norm `√2` are the 240 roots of the tree's `E8`, halved**: the set
`{v ∈ E8Lattice | ‖v‖ = √2}` is the image of `RH.GluedGenus.e8RootsDbl` under `x ↦ x / 2`. -/
theorem e8Lattice_norm_sqrt_two :
    {v : EuclideanSpace ℝ (Fin 8) | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2} =
      e8Half '' ↑RH.GluedGenus.e8RootsDbl := by
  rw [← e8Count_one_set]
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, Nat.cast_one, mul_one]
  constructor
  · rintro ⟨hv, hn⟩
    obtain ⟨x, hx, rfl⟩ := (mem_E8Lattice_iff v).1 hv
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have h := norm_e8Half_sq x
    rw [show WithLp.toLp 2 (fun i => (x i : ℝ) / 2) = e8Half x from rfl] at hn
    rw [hn, Real.sq_sqrt (by norm_num)] at h
    have h8 : ((∑ i, x i ^ 2 : ℤ) : ℝ) = ((8 : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    exact_mod_cast h8
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    refine ⟨(mem_E8Lattice_iff _).2 ⟨x, hx, rfl⟩, ?_⟩
    have h := norm_e8Half_sq x
    rw [hs] at h
    rw [← Real.sqrt_sq (norm_nonneg (e8Half x)), h]
    norm_num

/-- **The contact points of Viazovska's optimal packing**: the centers of `SPPort.E8Packing` at distance
`separation = √2` from the center `0` (the balls touching the ball at `0`) are the 240 roots of the tree's `E8`,
halved. -/
theorem e8Packing_contact_points :
    {v | v ∈ SPPort.E8Packing.centers ∧ dist v 0 = SPPort.E8Packing.separation} =
      e8Half '' ↑RH.GluedGenus.e8RootsDbl := by
  rw [← e8Lattice_norm_sqrt_two]
  ext v
  simp only [dist_zero_right]
  rfl

/-- `E8Lattice` has 240 vectors of norm `√2`. -/
theorem e8Lattice_norm_sqrt_two_ncard :
    {v : EuclideanSpace ℝ (Fin 8) | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2}.ncard = 240 := by
  rw [e8Lattice_norm_sqrt_two, Set.ncard_image_of_injective _ e8Half_injective, Set.ncard_coe_finset,
    RH.GluedGenus.e8RootsDbl_card_vendored]

/-- **The number of contact points of the `E8` packing is OpenAI's kissing number in dimension 8.** -/
theorem e8Lattice_norm_sqrt_two_ncard_eq_kissingNumber :
    ({v : EuclideanSpace ℝ (Fin 8) | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2}.ncard : ℕ∞) =
      SpherePacking.kissingNumber 8 := by
  rw [e8Lattice_norm_sqrt_two_ncard, kissingNumber_eight]
  rfl

/-- **The number of contact points of the `E8` packing counts colour-flux states**: the 24 uncharged roots plus, for
each nonzero word of the tetracode, the product of the dimensions of the colour fluxes in its four slots. -/
theorem e8Lattice_norm_sqrt_two_ncard_eq_colour_states :
    {v : EuclideanSpace ℝ (Fin 8) | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2}.ncard =
      (RH.ColourGlue.rootsOf 0).card +
        ∑ w ∈ tetracodeWords.erase 0, ∏ i, (RH.ColourGlue.colours (w i)).dim := by
  have h := e8Lattice_norm_sqrt_two_ncard_eq_kissingNumber
  rw [kissingNumber_eight_eq_colour_states] at h
  exact_mod_cast h

/-- The contact points of the `E8` packing scaled by `1/√2` to the unit sphere are the points of the kissing
configuration `e8Code`. -/
theorem e8Lattice_norm_sqrt_two_normalized :
    (fun v => (Real.sqrt 2)⁻¹ • v) ''
        {v : EuclideanSpace ℝ (Fin 8) | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2} =
      ↑e8Code.points := by
  rw [e8Lattice_norm_sqrt_two, Set.image_image]
  rw [show e8Code.points = RH.GluedGenus.e8RootsDbl.map ⟨e8Point, e8Point_injective⟩ from rfl,
    Finset.coe_map]
  ext v
  simp only [Set.mem_image, Function.Embedding.coeFn_mk, inv_sqrt_two_smul_e8Half]

end RH.PackingJoins
