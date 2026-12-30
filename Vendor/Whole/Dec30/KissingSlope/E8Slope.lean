import Vendor.Whole.Dec30.KissingSlope.DilationCharge
import Vendor.Whole.Dec24.PackingJoins.Viazovska
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.SignConditions
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.RealValued

/-!
# The slope of Viazovska's function at the kissing radius of `E₈` is the kissing number

Tom, 2026-12-30: "we don't have this?" — the dimension-8 count `240 · √2 · g′(√2) = −8`, computed on the sphere-packing
page, was not on disk as a statement (not in the port, Math Inc's corpus, the upstream project or the thesis's
`MagicSpecialValues`, which has the dimension-8 values only at `0`). Every input was; this file wires them. Then
"connect them.. they are the same thing": the identity is the `E₈` instance of the kissing law
(`RH.KissingSlope.kissing_law_profile`, `KissingLaw.lean`), whose Leech instance is `leech_euler`.

**The instance.** `E₈` has covolume 1 and minimal norm 2 (`RH.HermiteJoin.e8_norm_ge`); `g` is real with real
transform, `g ≤ 0` for `‖x‖² ≥ 2`, `𝓕g ≥ 0`, and the bound is tight, `covol · g(0) = 𝓕g(0) = 1` (**`e8_tight`**).
`tight_vanish` then gives `g = 0` on `E₈ ∖ 0` and `𝓕g = 0` on `E₈* = E₈` (**`e8_vanish`**, **`g_e8_zero`**,
**`fourier_g_e8_zero`**), and **`e8_euler`**: `240 · 4 g_u′(2) = −8` in the port's profile `g(x) = gRadial(‖x‖²)`,
the 240 being `RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard`.

So **`gRadial_slope`**: `g_u′(2) = −1/120`; **`euler_g_contact`**: each of the 240 contacts carries dilation `−1/30`;
**`kissing_slope_eight`**: along a ray, `240 · √2 · g′(√2) = −8`. The per-contact value `−1/30` is the Bernoulli number
`B₄`: `Θ_{E₈} = E₄` (`RH.HermiteJoin.twinZ_e8_eq_E4`) and `240 = −8/B₄` is `E₄`'s coefficient, so `N · B₄ = −d`.

As in dimension 24 (`aRadial_slope_value`, `bRadial_slope_value`), the eigenfunctions' slopes split out: `𝓕g` has profile
`c₁ a′ + c₂ b′` (the port's `fourier_g_eq`), its slope at the contact is `0` (**`fhatRadial8_slope`**), so
**`aRadial8_slope_value`**: `a_u′(2) = 36i/π` and **`bRadial8_slope_value`**: `b_u′(2) = −πi` (the port's sign for `b`).
Math Inc's dimension-8 corpus has no derivative of `a`, `b` or `g` at the contact radius.

The double zeros come from the signs alone: `Eg = 0` on the shells beyond the contacts and `E𝓕g = 0` on `E₈ ∖ 0` follow
from `g ≤ 0` beyond `√2`, `𝓕g ≥ 0` and the equality case, with no zero pattern computed from the modular forms.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open FourierTransform

namespace RH.KissingSlope

/-! ## 1. Viazovska's `g` on `E₈`: the hypotheses of the kissing law -/

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open SPPort.MagicFunction.g.CohnElkies

theorem fourier_g_origin : 𝓕 SPPort.g 0 = 1 := by
  rw [show 𝓕 SPPort.g = FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) SPPort.g from
    (FourierTransform.fourierCLE_apply _).symm]
  exact SPPort.fourier_g_zero

/-- Nonzero vectors of `E₈` have `‖v‖² ≥ 2` (from `RH.HermiteJoin.e8_norm_ge`). -/
theorem e8_min_sq {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) (h0 : v ≠ 0) : 2 ≤ ‖v‖ ^ 2 := by
  have h := RH.HermiteJoin.e8_norm_ge v hv h0
  nlinarith [mul_le_mul h h (Real.sqrt_nonneg 2) (norm_nonneg v), Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The Cohn–Elkies bound is tight on `E₈`: `covol(E₈) · g(0) = 𝓕g(0)` (both sides `1`). -/
theorem e8_tight : (ZLattice.covolume SPPort.E8Lattice : ℂ) * SPPort.g 0 = 𝓕 SPPort.g 0 := by
  rw [RH.HermiteJoin.e8_covolume, SPPort.g_zero, fourier_g_origin]
  simp

/-- `g = 0` on `E₈ ∖ 0` and `𝓕g = 0` on `E₈* ∖ 0`: `tight_vanish` on `E₈`. -/
theorem e8_vanish : (∀ v ∈ SPPort.E8Lattice, v ≠ 0 → SPPort.g v = 0) ∧
    (∀ w ∈ SPPort.SchwartzMap.dualLattice (d := 8) SPPort.E8Lattice, w ≠ 0 → 𝓕 SPPort.g w = 0) :=
  tight_vanish SPPort.E8Lattice SPPort.g g_real g_real_fourier (fun v hv h0 => e8_min_sq hv h0)
    g_nonpos_of_norm_sq_ge_two (fun x => fourier_g_nonneg x) e8_tight

/-- `g` vanishes at every nonzero vector of `E₈` (`tight_vanish`; before, `RH.HermiteJoin.g_re_zero_of_extremal`
through the port's equality case). -/
theorem g_e8_zero {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) (h0 : v ≠ 0) : SPPort.g v = 0 :=
  e8_vanish.1 v hv h0

/-- The contact shell of `E₈` is the set of norm-`√2` vectors. -/
theorem e8_contact_eq : {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ ^ 2 = 2} =
    {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2} := by
  ext w
  constructor
  · rintro ⟨hw, h⟩; exact ⟨hw, by rw [← h, Real.sqrt_sq (norm_nonneg w)]⟩
  · rintro ⟨hw, h⟩; exact ⟨hw, by rw [h, Real.sq_sqrt (by norm_num)]⟩

/-- 240 contacts (`RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard`). -/
theorem e8_contact_ncard : {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ ^ 2 = 2}.ncard = 240 := by
  rw [e8_contact_eq, RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard]

/-- **`𝓕g` vanishes at every nonzero vector of `E₈`** (`tight_vanish`, with `E₈* = E₈`). -/
theorem fourier_g_e8_zero {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) (h0 : v ≠ 0) : 𝓕 SPPort.g v = 0 :=
  e8_vanish.2 v (by rw [e8_dual]; exact hv) h0

/-- The dilation of `g` in its profile: `(E g)(x) = 2‖x‖² · gRadial′(‖x‖²)`. -/
theorem euler_g (x : ℝ⁸) : euler SPPort.g x = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv gRadial (‖x‖ ^ 2) :=
  euler_of_profile SPPort.g gRadial g_apply_eq_gRadial_norm_sq x

/-! ## 2. The `E₈` instance of the kissing law -/

/-- **The dilation identity on `E₈`**: `240 · 4 gRadial′(2) = −8`, the `E₈` instance of `kissing_law_profile`. -/
theorem e8_euler : (240 : ℂ) * (4 * deriv gRadial 2) = -8 := by
  have h := kissing_law_profile SPPort.E8Lattice SPPort.g g_real g_real_fourier (m := 2)
    (fun v hv h0 => e8_min_sq hv h0) g_nonpos_of_norm_sq_ge_two (fun x => fourier_g_nonneg x) e8_tight
    gRadial g_apply_eq_gRadial_norm_sq gRadial.differentiableAt
  rw [e8_contact_ncard, SPPort.g_zero] at h
  push_cast at h
  linear_combination h

/-- **`gRadial′(2) = −1/120`**, from the 240 minimal vectors of `E₈`. -/
theorem gRadial_slope : deriv gRadial 2 = -1 / 120 := by
  linear_combination e8_euler / 960

/-- **Each contact carries dilation `−1/30`**: `(E g)(v) = −1/30` for `‖v‖² = 2`, and `240 · (−1/30) = −8`. (`−1/30 = B₄`, since
`Θ_{E₈} = E₄` and `240 = −8/B₄`.) -/
theorem euler_g_contact {v : ℝ⁸} (hv : ‖v‖ ^ 2 = 2) : euler SPPort.g v = -1 / 30 := by
  rw [euler_g, hv, gRadial_slope]
  push_cast; ring

/-- **The kissing slope in dimension 8**: `240 · √2 · g′(√2) = −8`, i.e. `g′(√2) = −1/(30√2)`, where `g′` is the slope along a
ray: `g(r e) = gRadial(r²)` for a unit vector `e` (`g_apply_eq_gRadial_norm_sq`). -/
theorem kissing_slope_eight :
    (240 : ℂ) * (Real.sqrt 2 : ℂ) * deriv (fun r : ℝ => gRadial (r ^ 2)) (Real.sqrt 2) = -8 := by
  have hin : HasDerivAt (fun r : ℝ => r ^ 2) (2 * Real.sqrt 2) (Real.sqrt 2) := by
    simpa using hasDerivAt_pow 2 (Real.sqrt 2)
  have hout : HasDerivAt gRadial (deriv gRadial 2) (Real.sqrt 2 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (gRadial.differentiableAt (x := 2)).hasDerivAt
  have h3 : HasDerivAt (fun r : ℝ => gRadial (r ^ 2)) ((2 * Real.sqrt 2) • deriv gRadial 2) (Real.sqrt 2) :=
    HasDerivAt.scomp (h := fun r : ℝ => r ^ 2) (Real.sqrt 2) hout hin
  rw [h3.deriv, gRadial_slope, Complex.real_smul]
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  push_cast
  linear_combination (-4 : ℂ) * hs

/-! ## 3. The eigenfunctions' slopes at the contact radius -/

/-- The radial profile of `𝓕g` in `u = ‖x‖²`: `c₁ a′ + c₂ b′`. -/
def fhatRadial8 : 𝓢(ℝ, ℂ) :=
  (((Real.pi : ℂ) * Complex.I) / 8640) • SPPort.MagicFunction.FourierEigenfunctions.a' +
    (Complex.I / (240 * (Real.pi : ℂ))) • SPPort.MagicFunction.FourierEigenfunctions.b'

/-- `𝓕g(x) = fhatRadial8(‖x‖²)` (the port's `fourier_g_eq`). -/
theorem fourier_g_apply (x : ℝ⁸) : 𝓕 SPPort.g x = fhatRadial8 (‖x‖ ^ 2) := by
  rw [show 𝓕 SPPort.g = FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) SPPort.g from
    (FourierTransform.fourierCLE_apply _).symm, SPPort.fourier_g_eq]
  simp [fhatRadial8, SPPort.MagicFunction.FourierEigenfunctions.a, SPPort.MagicFunction.FourierEigenfunctions.b,
    SPPort.schwartzMap_multidimensional_of_schwartzMap_real, SchwartzMap.compCLM_apply]

/-- `E₈` has a vector of norm `√2`. -/
theorem exists_e8_contact : ∃ v : ℝ⁸, v ∈ SPPort.E8Lattice ∧ ‖v‖ ^ 2 = 2 := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ ^ 2 = 2})
    (by rw [e8_contact_ncard]; norm_num)
  exact ⟨v, hv⟩

/-- **`(𝓕g)_u′(2) = 0`**: `𝓕g ≥ 0` vanishes at the contacts. -/
theorem fhatRadial8_slope : deriv fhatRadial8 2 = 0 := by
  obtain ⟨v, hv, h2⟩ := exists_e8_contact
  have h0 : v ≠ 0 := by
    rintro rfl
    norm_num at h2
  have hE : euler (𝓕 SPPort.g) v = 0 := by
    apply euler_eq_zero_of_isLocalExtr _ g_real_fourier
    refine Or.inl (Filter.Eventually.of_forall fun t => ?_)
    show (𝓕 SPPort.g ((1 : ℝ) • v)).re ≤ (𝓕 SPPort.g (t • v)).re
    rw [one_smul, fourier_g_e8_zero hv h0, Complex.zero_re]
    exact fourier_g_nonneg _
  rw [euler_of_profile _ _ fourier_g_apply, h2] at hE
  push_cast at hE
  linear_combination hE / 4

theorem gRadial_deriv_split : deriv gRadial 2 =
    (((Real.pi : ℂ) * Complex.I) / 8640) * deriv SPPort.MagicFunction.FourierEigenfunctions.a' 2 -
      (Complex.I / (240 * (Real.pi : ℂ))) * deriv SPPort.MagicFunction.FourierEigenfunctions.b' 2 := by
  have ha := (SPPort.MagicFunction.FourierEigenfunctions.a'.differentiableAt (x := (2 : ℝ))).hasDerivAt
  have hb := (SPPort.MagicFunction.FourierEigenfunctions.b'.differentiableAt (x := (2 : ℝ))).hasDerivAt
  have hfun : ⇑gRadial = fun u => (((Real.pi : ℂ) * Complex.I) / 8640) * SPPort.MagicFunction.FourierEigenfunctions.a' u -
      (Complex.I / (240 * (Real.pi : ℂ))) * SPPort.MagicFunction.FourierEigenfunctions.b' u := by
    funext u
    simp [gRadial, smul_eq_mul]
  rw [hfun]
  exact ((ha.const_mul _).sub (hb.const_mul _)).deriv

theorem fhatRadial8_deriv_split : deriv fhatRadial8 2 =
    (((Real.pi : ℂ) * Complex.I) / 8640) * deriv SPPort.MagicFunction.FourierEigenfunctions.a' 2 +
      (Complex.I / (240 * (Real.pi : ℂ))) * deriv SPPort.MagicFunction.FourierEigenfunctions.b' 2 := by
  have ha := (SPPort.MagicFunction.FourierEigenfunctions.a'.differentiableAt (x := (2 : ℝ))).hasDerivAt
  have hb := (SPPort.MagicFunction.FourierEigenfunctions.b'.differentiableAt (x := (2 : ℝ))).hasDerivAt
  have hfun : ⇑fhatRadial8 = fun u => (((Real.pi : ℂ) * Complex.I) / 8640) *
      SPPort.MagicFunction.FourierEigenfunctions.a' u +
      (Complex.I / (240 * (Real.pi : ℂ))) * SPPort.MagicFunction.FourierEigenfunctions.b' u := by
    funext u
    simp [fhatRadial8, smul_eq_mul]
  rw [hfun]
  exact ((ha.const_mul _).add (hb.const_mul _)).deriv

/-- **`a_u′(2) = 36i/π`** for the `+1` eigenfunction of dimension 8, from the 240 contacts (equivalently `−a(0)/240`,
`a(0) = −8640i/π`, the counterpart of `aRadial_slope`'s `−a(0)/32760`). -/
theorem aRadial8_slope_value : deriv SPPort.MagicFunction.FourierEigenfunctions.a' 2 = 36 * Complex.I / (Real.pi : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg := gRadial_slope
  have hf := fhatRadial8_slope
  rw [gRadial_deriv_split] at hg
  rw [fhatRadial8_deriv_split] at hf
  have h1 : (((Real.pi : ℂ) * Complex.I) / 8640) * deriv SPPort.MagicFunction.FourierEigenfunctions.a' 2 = -1 / 240 := by
    linear_combination (hg + hf) / 2
  rw [eq_div_iff hπ]
  linear_combination (-8640 * Complex.I) * h1 +
    ((Real.pi : ℂ) * deriv SPPort.MagicFunction.FourierEigenfunctions.a' 2) * Complex.I_sq

/-- **`b_u′(2) = −πi`** for the `−1` eigenfunction of dimension 8 (the port's sign: `g = c₁a − c₂b`, `𝓕g = c₁a + c₂b`). -/
theorem bRadial8_slope_value : deriv SPPort.MagicFunction.FourierEigenfunctions.b' 2 = -((Real.pi : ℂ) * Complex.I) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg := gRadial_slope
  have hf := fhatRadial8_slope
  rw [gRadial_deriv_split] at hg
  rw [fhatRadial8_deriv_split] at hf
  have h2 : (Complex.I / (240 * (Real.pi : ℂ))) * deriv SPPort.MagicFunction.FourierEigenfunctions.b' 2 = 1 / 240 := by
    linear_combination (hf - hg) / 2
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hπ)] at h2
  linear_combination (-Complex.I) * h2 + deriv SPPort.MagicFunction.FourierEigenfunctions.b' 2 * Complex.I_sq

end RH.KissingSlope
