import Vendor.Whole.Dec30.KissingSlope.DilationCharge
import Vendor.Whole.Dec24.PackingJoins.Viazovska
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.SignConditions
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.RealValued

/-!
# The slope of Viazovska's function at the kissing radius of `E₈` is the kissing number

Tom, 2026-12-30: "we don't have this?" — the dimension-8 count `240 · √2 · g′(√2) = −8`, computed on the sphere-packing
page, was not on disk as a statement (not in the port, Math Inc's corpus, the upstream project or the thesis's
`MagicSpecialValues`, which has the dimension-8 values only at `0`). Every input was; this file wires them.

The argument is the one of `RH.KissingSlope.leech_euler`, in dimension 8 and on `E₈`:

1. **Zeros.** `g` vanishes at every nonzero vector of `E₈`: E₈ has covolume 1 and minimum `√2`, so the equality case of
   the Cohn–Elkies bound applies (`RH.HermiteJoin.g_re_zero_of_extremal`, with `g_real`). Then plain Poisson summation on
   the self-dual `E₈` (`e8_dual`) gives `Σ 𝓕g = Σ g = g(0) = 1 = 𝓕g(0)`, and `𝓕g ≥ 0` makes `𝓕g` vanish at every
   nonzero vector too (**`fourier_g_e8_zero`**).
2. **Which zeros are double.** A real function that vanishes at `v` and has one sign near `v` has no dilation there
   (**`euler_eq_zero_of_isLocalExtr`**). `𝓕g ≥ 0` everywhere, so `E𝓕g = 0` on `E₈ ∖ 0`; `g ≤ 0` for `‖x‖² ≥ 2`
   (`g_nonpos_of_norm_sq_ge_two`), so `Eg = 0` on every shell `‖v‖² = 2k`, `k ≥ 2`. Only the contact shell `‖v‖² = 2`
   carries dilation, `Eg(v) = 2‖v‖² g_u′(‖v‖²) = 4 g_u′(2)` in the port's profile `g(x) = gRadial(‖x‖²)`
   (**`euler_g`**).
3. **Euler–Poisson on `E₈`** (`RH.KissingSlope.euler_poisson`, covolume 1, self-dual):
   `240 · 4 g_u′(2) = −(8 𝓕g(0)) = −8` (**`e8_euler`**), the 240 being `RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard`.

So **`gRadial_slope`**: `g_u′(2) = −1/120`; **`euler_g_contact`**: each of the 240 contacts carries dilation `−1/30`;
**`kissing_slope_eight`**: along a ray, `240 · √2 · g′(√2) = −8`. With `RH.KissingSlope.leech_euler`
(`196560 · 2 f′(2) = −24`) this is one law, `N · r f′(r) = −d` at the first shell, in both dimensions where the
Cohn–Elkies bound is sharp. The per-contact value `−1/30` is the Bernoulli number `B₄`: `Θ_{E₈} = E₄`
(`RH.HermiteJoin.twinZ_e8_eq_E4`) and `240 = −8/B₄` is `E₄`'s coefficient, so `N · B₄ = −d`.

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

/-! ## 1. No dilation at a one-signed zero, in every dimension -/

section General

variable {d : ℕ}

/-- The dilation operator vanishes at the origin. -/
theorem euler_origin (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : euler h 0 = 0 := by
  rw [euler_apply, map_zero]

/-- **No dilation at a one-signed zero**: if `h` is real-valued and `t ↦ h(t v)` has a local extremum at `t = 1`, then
`(E h)(v) = 0`. -/
theorem euler_eq_zero_of_isLocalExtr (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hreal : ∀ x, ((h x).re : ℂ) = h x)
    (v : EuclideanSpace ℝ (Fin d)) (hext : IsLocalExtr (fun t : ℝ => (h (t • v)).re) 1) : euler h v = 0 := by
  have hd := euler_hasDerivAt h v
  have hre : HasDerivAt (fun t : ℝ => (h (t • v)).re) (euler h v).re 1 := by
    exact (Complex.reCLM.hasFDerivAt (x := h ((1 : ℝ) • v))).comp_hasDerivAt (1 : ℝ) hd
  have h0 : (euler h v).re = 0 := hext.hasDerivAt_eq_zero hre
  have hc : HasDerivAt (fun t : ℝ => (((h (t • v)).re : ℝ) : ℂ)) (((euler h v).re : ℝ) : ℂ) 1 := hre.ofReal_comp
  have heq : (fun t : ℝ => (((h (t • v)).re : ℝ) : ℂ)) = fun t => h (t • v) := funext fun t => hreal _
  rw [heq] at hc
  rw [hd.unique hc, h0, Complex.ofReal_zero]

/-- The dilation of a radial function with profile `p` in `u = ‖x‖²`: `(E h)(x) = 2‖x‖² p′(‖x‖²)`. -/
theorem euler_of_profile (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (p : 𝓢(ℝ, ℂ)) (hp : ∀ x, h x = p (‖x‖ ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) : euler h x = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv p (‖x‖ ^ 2) := by
  have h1 := euler_hasDerivAt h x
  have hfun : (fun t : ℝ => h (t • x)) = fun t : ℝ => p (t ^ 2 * ‖x‖ ^ 2) := by
    funext t
    rw [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hin : HasDerivAt (fun t : ℝ => t ^ 2 * ‖x‖ ^ 2) (2 * ‖x‖ ^ 2) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖x‖ ^ 2)
  have hout : HasDerivAt p (deriv p (‖x‖ ^ 2)) ((1 : ℝ) ^ 2 * ‖x‖ ^ 2) := by
    rw [one_pow, one_mul]
    exact (p.differentiableAt (x := ‖x‖ ^ 2)).hasDerivAt
  have h2 := hout.scomp (1 : ℝ) hin
  rw [hfun] at h1
  rw [h1.unique h2, Complex.real_smul]

end General

/-! ## 2. Viazovska's `g` on `E₈` -/

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open SPPort.MagicFunction.g.CohnElkies

/-- `g` vanishes at every nonzero vector of `E₈` (the equality case of Cohn–Elkies). -/
theorem g_e8_zero {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) (h0 : v ≠ 0) : SPPort.g v = 0 := by
  rw [← g_real v, RH.HermiteJoin.g_re_zero_of_extremal SPPort.E8Lattice RH.HermiteJoin.e8_covolume
    (fun w hw hw0 => RH.HermiteJoin.e8_norm_ge w hw hw0) v hv h0, Complex.ofReal_zero]

theorem fourier_g_origin : 𝓕 SPPort.g 0 = 1 := by
  rw [show 𝓕 SPPort.g = FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) SPPort.g from
    (FourierTransform.fourierCLE_apply _).symm]
  exact SPPort.fourier_g_zero

/-- The contact shell of `E₈`, summed: 240 vectors of norm `√2` (`tsum_shell_ncard` with
`RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard`). -/
theorem tsum_e8_shell (c : ℂ) :
    ∑' v : SPPort.E8Lattice, (if ‖(v : ℝ⁸)‖ ^ 2 = 2 then c else 0) = 240 * c := by
  have hS : {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ ^ 2 = 2} = {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw, h⟩; exact ⟨hw, by rw [← h, Real.sqrt_sq (norm_nonneg w)]⟩
    · rintro ⟨hw, h⟩; exact ⟨hw, by rw [h, Real.sq_sqrt (by norm_num)]⟩
  have hfin : {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ ^ 2 = 2}.Finite :=
    hS ▸ Set.finite_of_ncard_pos (by rw [RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard]; norm_num)
  rw [tsum_shell_ncard _ 2 c hfin, hS, RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard]
  norm_num

theorem tsum_e8_g : ∑' v : SPPort.E8Lattice, SPPort.g v = 1 := by
  have h : ∀ v : SPPort.E8Lattice, SPPort.g v = if (v : ℝ⁸) = 0 then 1 else 0 := by
    intro v
    by_cases hv : (v : ℝ⁸) = 0
    · rw [if_pos hv, hv]; exact SPPort.g_zero
    · rw [if_neg hv, g_e8_zero v.2 hv]
  rw [tsum_congr h, tsum_origin]

/-- `Σ_{E₈} 𝓕g = 1`, by Poisson summation on the self-dual `E₈`. -/
theorem tsum_e8_fourier_g : ∑' v : SPPort.E8Lattice, 𝓕 SPPort.g v = 1 := by
  have hP := SPPort.SchwartzMap.PoissonSummation_Lattices SPPort.E8Lattice SPPort.g 0
  have hexp : ∀ m : SPPort.SchwartzMap.dualLattice (d := 8) SPPort.E8Lattice, 𝓕 ⇑SPPort.g m *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ⁸), (m : ℝ⁸)⟫_[ℝ]) = 𝓕 SPPort.g m := by
    intro m
    rw [← SchwartzMap.fourier_coe]
    simp
  simp only [zero_add] at hP
  rw [tsum_congr hexp, RH.HermiteJoin.e8_covolume, tsum_dual_self _ e8_dual (fun x => 𝓕 SPPort.g x)] at hP
  rw [← tsum_e8_g, hP]
  simp

/-- **`𝓕g` vanishes at every nonzero vector of `E₈`**: `Σ 𝓕g = 1 = 𝓕g(0)` and `𝓕g ≥ 0`. The port has the Fourier half of
the equality case in general (`SPPort.SpherePacking.CohnElkies.tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero`,
used in dimension 24 by `Dim24/Uniqueness/Input/EqualityCase`); on the self-dual `E₈` plain Poisson summation is shorter
than its route through the scaled packing and its exponential sums. -/
theorem fourier_g_e8_zero {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) (h0 : v ≠ 0) : 𝓕 SPPort.g v = 0 := by
  classical
  set G : SPPort.E8Lattice → ℝ := fun m => -((𝓕 SPPort.g m).re - if (m : ℝ⁸) = 0 then 1 else 0) with hG
  have hsF : Summable fun m : SPPort.E8Lattice => 𝓕 SPPort.g m := by
    simpa using
      SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate SPPort.E8Lattice (𝓕 SPPort.g) 0
  have hsRe : Summable fun m : SPPort.E8Lattice => (𝓕 SPPort.g m).re := Complex.reCLM.summable hsF
  have hsI : Summable fun m : SPPort.E8Lattice => (if (m : ℝ⁸) = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm => by
      rw [Finset.mem_singleton] at hm
      rw [if_neg (by simpa using hm)]
  have hGs : Summable G := (hsRe.sub hsI).neg
  have hnp : ∀ m, G m ≤ 0 := by
    intro m
    simp only [hG]
    by_cases hm : (m : ℝ⁸) = 0
    · rw [if_pos hm, hm, fourier_g_origin]; simp
    · rw [if_neg hm]
      have := fourier_g_nonneg (m : ℝ⁸)
      linarith
  have hsum : ∑' m, G m = 0 := by
    simp only [hG]
    rw [tsum_neg, hsRe.tsum_sub hsI, ← Complex.re_tsum hsF, tsum_e8_fourier_g]
    have h1 : ∑' m : SPPort.E8Lattice, (if (m : ℝ⁸) = 0 then (1 : ℝ) else 0) = 1 := by
      simp_rw [Submodule.coe_eq_zero]
      exact tsum_ite_eq (0 : SPPort.E8Lattice) (fun _ => (1 : ℝ))
    rw [h1]
    simp
  have hz := SPPort.SpherePacking.CohnElkies.term_eq_zero_of_tsum_eq_zero_of_nonpos hGs hnp ⟨v, hv⟩ hsum
  have hre : (𝓕 SPPort.g v).re = 0 := by
    simp only [hG, if_neg h0] at hz
    linarith
  rw [← g_real_fourier v, hre, Complex.ofReal_zero]

/-- The dilation of `g` in its profile: `(E g)(x) = 2‖x‖² · gRadial′(‖x‖²)`. -/
theorem euler_g (x : ℝ⁸) : euler SPPort.g x = ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv gRadial (‖x‖ ^ 2) :=
  euler_of_profile SPPort.g gRadial g_apply_eq_gRadial_norm_sq x

/-- `E g` on `E₈`: `4 gRadial′(2)` on the contact shell, `0` elsewhere. -/
theorem e8_euler_term {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) :
    euler SPPort.g v = if ‖v‖ ^ 2 = 2 then 4 * deriv gRadial 2 else 0 := by
  by_cases h0 : v = 0
  · subst h0
    rw [if_neg (by simp), euler_origin]
  by_cases h2 : ‖v‖ ^ 2 = 2
  · rw [if_pos h2, euler_g, h2]
    push_cast; ring
  rw [if_neg h2]
  obtain ⟨n, hn⟩ := RH.HermiteJoin.e8_even v hv
  have h4 : (4 : ℝ) ≤ ‖v‖ ^ 2 := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply h0
      rw [Nat.cast_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hn
      exact hn
    have hn1 : n ≠ 1 := by
      rintro rfl
      exact h2 (by rw [hn]; norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    rw [hn]; linarith
  apply euler_eq_zero_of_isLocalExtr _ g_real v
  refine Or.inr ?_
  filter_upwards [Ioi_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num)] with t ht
  show (SPPort.g (t • v)).re ≤ (SPPort.g ((1 : ℝ) • v)).re
  rw [one_smul, g_e8_zero hv h0, Complex.zero_re]
  apply g_nonpos_of_norm_sq_ge_two
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have ht' : (81 / 100 : ℝ) ≤ t ^ 2 := by
    have ht0 : (9 / 10 : ℝ) < t := ht
    nlinarith
  nlinarith

/-- The dual side on `E₈`: `8 𝓕g + E𝓕g` is `8` at the origin and `0` elsewhere. -/
theorem e8_dual_term {v : ℝ⁸} (hv : v ∈ SPPort.E8Lattice) :
    (8 : ℂ) * 𝓕 SPPort.g v + euler (𝓕 SPPort.g) v = if v = 0 then 8 else 0 := by
  by_cases h0 : v = 0
  · subst h0
    rw [if_pos rfl, euler_origin, fourier_g_origin]
    ring
  rw [if_neg h0, fourier_g_e8_zero hv h0, mul_zero, zero_add]
  apply euler_eq_zero_of_isLocalExtr _ g_real_fourier v
  refine Or.inl ?_
  refine Filter.Eventually.of_forall fun t => ?_
  show (𝓕 SPPort.g ((1 : ℝ) • v)).re ≤ (𝓕 SPPort.g (t • v)).re
  rw [one_smul, fourier_g_e8_zero hv h0, Complex.zero_re]
  exact fourier_g_nonneg _

/-- **The dilation identity on `E₈`**: `240 · 4 gRadial′(2) = −8`, the kissing number times the dilation at one contact
is minus the dimension. -/
theorem e8_euler : (240 : ℂ) * (4 * deriv gRadial 2) = -8 := by
  have hP := euler_poisson SPPort.E8Lattice SPPort.g
  rw [RH.HermiteJoin.e8_covolume,
    tsum_dual_self _ e8_dual (fun x => ((8 : ℕ) : ℂ) * 𝓕 SPPort.g x + euler (𝓕 SPPort.g) x),
    tsum_congr fun v : SPPort.E8Lattice => e8_euler_term v.2, tsum_e8_shell] at hP
  have hR : ∑' v : SPPort.E8Lattice, (((8 : ℕ) : ℂ) * 𝓕 SPPort.g v + euler (𝓕 SPPort.g) v) = 8 := by
    rw [tsum_congr fun v : SPPort.E8Lattice => by push_cast; exact e8_dual_term v.2]
    simp_rw [Submodule.coe_eq_zero]
    exact tsum_ite_eq (0 : SPPort.E8Lattice) (fun _ => (8 : ℂ))
  rw [hR] at hP
  push_cast at hP
  linear_combination hP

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
  obtain ⟨v, hv, hn⟩ := Set.nonempty_of_ncard_ne_zero
    (s := {v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2})
    (by rw [RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard]; norm_num)
  exact ⟨v, hv, by rw [hn, Real.sq_sqrt (by norm_num)]⟩

/-- **`(𝓕g)_u′(2) = 0`**: `𝓕g ≥ 0` vanishes at the contacts. -/
theorem fhatRadial8_slope : deriv fhatRadial8 2 = 0 := by
  obtain ⟨v, hv, h2⟩ := exists_e8_contact
  have h0 : v ≠ 0 := by
    rintro rfl
    norm_num at h2
  have hE := e8_dual_term hv
  rw [if_neg h0, fourier_g_e8_zero hv h0, mul_zero, zero_add, euler_of_profile _ _ fourier_g_apply, h2] at hE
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
