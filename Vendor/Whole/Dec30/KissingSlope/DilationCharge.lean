import Mathlib
import Vendor.Whole.Dec30.KissingSlope.Leech
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.ThetaTransform
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.DualCovolume
import Vendor.Whole.Dec24.WittSixteen.SP8.DualSelf
import Vendor.Whole.Dec30.HermiteJoin.E8Unique

/-!
# Zero dilation charge on a self-dual lattice

Tom, 2026-12-30: "Zero dilation charge / Prove it for Fourier-even functions on self-dual lattices, with the d/4 law and
a's identity".

The dilation flow `x ↦ t x` has generator `D = E + d/2`, `E = x · ∇` (`euler_hasDerivAt`), and the Fourier transform
turns compression into dilation: `𝓕(E g) = −(d 𝓕g + E 𝓕g)` (`RH.KissingSlope.fourier_euler_apply`), i.e. `𝓕 D = −D 𝓕`.
Summed over a lattice and its dual this is `RH.KissingSlope.euler_poisson`. On a self-dual lattice (which has covolume
1, **`covolume_eq_one_of_dual`**) both sides are sums over the same points, so for a `+1` Fourier eigenfunction `g`
(`𝓕g = g`) the sum vanishes:

`Σ_{v ∈ Λ} (E g)(v) + (d/2) Σ_{v ∈ Λ} g(v) = 0`   (**`dilation_charge_zero`**).

Equivalently `s^{d/2} Σ_Λ g(s v)` is unchanged by `s ↦ 1/s`, so its slope at the self-dual point `s = 1` is zero.

* **`quarter_law`**: for the Gaussian `e^{−π‖x‖²}` (its own Fourier transform, Mathlib's
  `fourier_gaussian_innerProductSpace`), `Σ π‖v‖² e^{−π‖v‖²} = (d/4) Σ e^{−π‖v‖²}` on every self-dual lattice.
  **`quarter_law_leech`**: `= 6 · Ẑ_Λ(1)`; **`quarter_law_e8`**: `= 2 · Ẑ_{E₈}(1)`, with **`e8_dual`** (E₈ is its own
  dual in `ℝ⁸`; before this file the step was only inline in `RH.HermiteJoin.isEvenUnimodular_ofE`). This is the crossing
  equation `Ẑ(1/β) = β^{d/2} Ẑ(β)` (`RH.HermiteJoin.twinZ_leech_crossing`, `RH.HermiteJoin.twinZ_e8_crossing`; in rank
  `n` the theta law `SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaSeries_transform_S`) in infinitesimal
  form at its fixed point `β = 1`: `e^{dx/2} Ẑ(e^{2x})` is even in `x`, and its derivative at `0` is the law. It is proved
  here from Euler–Poisson, with no termwise differentiation of `Ẑ`. On the throat's Gaussian
  (`RH.Thesis.Throat.xi`, flowed by `RH.Thesis.Throat.dilateN`; `ξ_d = 2^{d/4} · gaussianS`) it says that the lattice sum
  of the flowed Gaussian is stationary at unit scale.
* **`a_dilation_charge`**: for the `+1` eigenfunction `a` of Cohn–Kumar–Miller–Radchenko–Viazovska in dimension 24
  (`𝓕a = a`, Math Inc's `eig_a`) on the Leech lattice, only the origin and the contact shell survive:
  `N · 2 a′(2) + 12 a(0) = 0`, `N = r_Λ(2)`. With `N = 196560`, **`aRadial_slope`**: `a′(2) = −a(0)/32760`. `a`'s zeros
  and zero slopes on Leech come from the kissing law through `f + 𝓕f = 2c₁ a` (**`two_c1_a`**, `a_term`,
  `a_euler_term`).
* **`slope_via_even_part`**: the slope of the auxiliary function `f = c₁ a − c₂ b` from the even half and the sign of
  `𝓕f`: `(𝓕f)′(2) = 0` (from `𝓕f ≥ 0`) gives `f′(2) = 2 c₁ a′(2)`, and `c₁ a(0) = 1` (from `f(0) = 𝓕f(0) = 1` and
  `f + 𝓕f = 2c₁ a`) gives `f′(2) = −1/16380`.
* **`aRadial_slope_value`**, **`bRadial_slope_value`**: Math Inc's two slopes, `a′(2) = −3456 i/π` and `b′(2) = −8π i`
  (their `aRadial_hasDerivAt_two`, `bRadial_hasDerivAt_two`, computed from contour integrals), follow from `N = 196560`,
  `f(0) = 1` and `𝓕f ≥ 0`.

**Not circular, checked by Lean.** `#assert_not_uses` (section 4) walks the whole dependency cone of `aRadial_slope`,
`slope_via_even_part`, `aRadial_slope_value` and `bRadial_slope_value` and finds none of Math Inc's derivative values at
`2` (`aRadial_hasDerivAt_two`, `aProfile_hasDerivAt_two`, `bRadial_hasDerivAt_two`, `bProfile_hasDerivAt_two`,
`fRadial_hasDerivAt_two`, `fhatRadial_hasDerivAt_two`); a `#guard_msgs` test shows the check does see such a use in
`RH.KissingSlope.kissing_from_slope`. Further checks: `a_dilation_charge`, `aRadial_slope`, `fhatRadial_deriv_two`,
`tau_two_relation_of` and `leech_euler` use none of the port's zero lemmas for `a` and `b`, neither the wrappers
(`a_zero_of_norm_sq_eq_two_mul`, `b_zero_of_norm_sq_eq_two_mul`, the double-zero lemmas) nor the profile-level ones
(`aProfile_four`, `aRadial_two`, `bRadial_two`, `bProfile_two`, `bProfile_four`, `bProfile_eq_zero_of`,
`bProfile_two_mul_nat`, the profile double zeros).

For `𝓕g = −g` the same step gives only `d · Σ_Λ g = 0`, which is plain Poisson summation; the odd eigenfunction `b`
enters the slope through the sign of `𝓕f`, not through a dilation identity of its own.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open FourierTransform

namespace RH.KissingSlope

/-! ## 1. Zero dilation charge, in every dimension -/

section General

variable {d : ℕ}

/-- A sum over the dual of a self-dual lattice is a sum over the lattice. -/
theorem tsum_dual_self (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (h : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∑' m : SPPort.SchwartzMap.dualLattice (d := d) Λ, g m = ∑' v : Λ, g v := by
  let e : Λ ≃ SPPort.SchwartzMap.dualLattice (d := d) Λ := Equiv.subtypeEquivRight (fun x => by rw [h])
  exact (e.tsum_eq (fun m => g m)).symm

/-- **A self-dual lattice has covolume 1**: its discriminant group `Λ*/Λ` is trivial and has order `covol(Λ)²`
(`card_discriminantGroup_eq_covolume_sq`). -/
theorem covolume_eq_one_of_dual (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hdual : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ) : ZLattice.covolume Λ = 1 := by
  open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify in
  have hD : DualLattice Λ = Λ := hdual
  have h := card_discriminantGroup_eq_covolume_sq Λ hD.ge
  have h1 : Nat.card (DiscriminantGroup Λ) = 1 := by
    rw [← relIndex_eq_card_discriminantGroup, hD, AddSubgroup.relIndex_self]
  rw [h1, Nat.cast_one] at h
  have hpos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ _
  nlinarith

/-- **Zero dilation charge**: on a self-dual lattice, a `+1` Fourier eigenfunction (`𝓕g = g`) satisfies
`Σ (E g)(v) + (d/2) Σ g(v) = 0`, i.e. the lattice sum of `D g = (x · ∇ + d/2) g` vanishes. -/
theorem dilation_charge_zero (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hdual : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hg : 𝓕 g = g) :
    ∑' v : Λ, euler g v + ((d : ℂ) / 2) * ∑' v : Λ, g v = 0 := by
  have hP := euler_poisson Λ g
  rw [covolume_eq_one_of_dual Λ hdual,
    tsum_dual_self Λ hdual (fun x => (d : ℂ) * 𝓕 g x + euler (𝓕 g) x), hg] at hP
  have hs1 : Summable fun v : Λ => g v := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate Λ g 0
  have hs2 : Summable fun v : Λ => euler g v := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate Λ (euler g) 0
  rw [(hs1.mul_left (d : ℂ)).tsum_add hs2, tsum_mul_left] at hP
  push_cast at hP
  linear_combination hP / 2

/-! ## 2. The Gaussian and the `d/4` law -/

theorem I_im_pos : 0 < Complex.I.im := by rw [Complex.I_im]; exact one_pos

/-- The Gaussian `e^{−π‖x‖²}` as a Schwartz function (the tree's `thetaKernel` at `τ = i`). -/
abbrev gaussianS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel (n := d) Complex.I I_im_pos

theorem gaussianS_apply (x : EuclideanSpace ℝ (Fin d)) :
    gaussianS x = Complex.exp (-(Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  unfold gaussianS
  rw [SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel_apply]
  congr 1
  linear_combination ((Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) * Complex.I_sq

theorem gaussianS_apply_real (x : EuclideanSpace ℝ (Fin d)) :
    gaussianS x = ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [gaussianS_apply, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **The Gaussian is its own Fourier transform** (Mathlib's `fourier_gaussian_innerProductSpace` at `b = π`). -/
theorem fourier_gaussianS : 𝓕 (gaussianS (d := d)) = gaussianS := by
  ext ξ
  have hfun : ⇑(gaussianS (d := d)) = fun v => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    funext v
    rw [gaussianS_apply]
    push_cast
    ring_nf
  have hb : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  show (⇑(𝓕 (gaussianS (d := d)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) ξ = gaussianS ξ
  rw [SchwartzMap.fourier_coe, hfun, fourier_gaussian_innerProductSpace hb, div_self hπ, Complex.one_cpow, one_mul]
  show Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi : ℂ)) =
    Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2)
  congr 1
  rw [div_eq_iff hπ]
  ring

/-- `(E G)(x) = −2π‖x‖² G(x)` for the Gaussian. -/
theorem euler_gaussianS (x : EuclideanSpace ℝ (Fin d)) :
    euler gaussianS x = ((-2 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) * gaussianS x := by
  have hfun : (fun t : ℝ => (gaussianS (d := d)) (t • x)) =
      fun t : ℝ => Complex.exp (-(Real.pi : ℂ) * (((t ^ 2 * ‖x‖ ^ 2 : ℝ)) : ℂ)) := by
    funext t
    rw [gaussianS_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖x‖ ^ 2) (2 * ‖x‖ ^ 2) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖x‖ ^ 2)
  have h2 := ((h1.ofReal_comp).const_mul (-(Real.pi : ℂ))).cexp
  have h3 := euler_hasDerivAt (gaussianS (d := d)) x
  rw [hfun] at h3
  rw [h3.unique h2, gaussianS_apply]
  push_cast
  ring_nf

/-- **The `d/4` law**: on every self-dual lattice, `Σ π‖v‖² e^{−π‖v‖²} = (d/4) Σ e^{−π‖v‖²}`. -/
theorem quarter_law (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hdual : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ) :
    ∑' v : Λ, Real.pi * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
        Real.exp (-Real.pi * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      ((d : ℝ) / 4) * ∑' v : Λ, Real.exp (-Real.pi * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
  have h := dilation_charge_zero Λ hdual gaussianS fourier_gaussianS
  set A := ∑' v : Λ, Real.pi * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
    Real.exp (-Real.pi * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) with hA
  set B := ∑' v : Λ, Real.exp (-Real.pi * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) with hB
  have hE : ∑' v : Λ, euler gaussianS (v : EuclideanSpace ℝ (Fin d)) = ((-2 * A : ℝ) : ℂ) := by
    rw [hA, ← tsum_mul_left, Complex.ofReal_tsum]
    refine tsum_congr fun v => ?_
    rw [euler_gaussianS, gaussianS_apply_real]
    push_cast; ring
  have hG : ∑' v : Λ, gaussianS (v : EuclideanSpace ℝ (Fin d)) = ((B : ℝ) : ℂ) := by
    rw [hB, Complex.ofReal_tsum]
    exact tsum_congr fun v => gaussianS_apply_real _
  rw [hE, hG] at h
  have h' : ((-2 * A + (d : ℝ) / 2 * B : ℝ) : ℂ) = 0 := by
    push_cast at h ⊢; linear_combination h
  have h'' := Complex.ofReal_eq_zero.1 h'
  linarith

end General

/-- **The `d/4` law on the Leech lattice**: `Σ π‖v‖² e^{−π‖v‖²} = 6 · Ẑ_Λ(1)`. -/
theorem quarter_law_leech :
    ∑' v : SPPort.SpherePacking.Dim24.LeechLattice, Real.pi * ‖(v : EuclideanSpace ℝ (Fin 24))‖ ^ 2 *
        Real.exp (-Real.pi * ‖(v : EuclideanSpace ℝ (Fin 24))‖ ^ 2) =
      6 * RH.HermiteJoin.twinZ SPPort.SpherePacking.Dim24.LeechLattice 1 := by
  rw [quarter_law _ RH.EnergyLP.leech_dual, RH.HermiteJoin.twinZ_eq]
  norm_num

/-- `E₈` is its own dual. -/
theorem e8_dual : SPPort.SchwartzMap.dualLattice (d := 8) SPPort.E8Lattice = SPPort.E8Lattice :=
  SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify.dualLattice_eq_of_integral_unimodular SPPort.E8Lattice
    (SPPort.SpherePacking.Rank8.integral_of_evenNormSq _ RH.HermiteJoin.e8_even) RH.HermiteJoin.e8_covolume

/-- **The `d/4` law on `E₈`**: `Σ π‖v‖² e^{−π‖v‖²} = 2 · Ẑ_{E₈}(1)`. -/
theorem quarter_law_e8 :
    ∑' v : SPPort.E8Lattice, Real.pi * ‖(v : EuclideanSpace ℝ (Fin 8))‖ ^ 2 *
        Real.exp (-Real.pi * ‖(v : EuclideanSpace ℝ (Fin 8))‖ ^ 2) =
      2 * RH.HermiteJoin.twinZ SPPort.E8Lattice 1 := by
  rw [quarter_law _ e8_dual, RH.HermiteJoin.twinZ_eq]
  norm_num

/-! ## 3. The even eigenfunction `a` of dimension 24 on the Leech lattice -/

open SPPort.SpherePacking.Dim24

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

theorem fourier_a : 𝓕 a = a := by
  rw [fourier_eq_FT]; exact eig_a

theorem radial_differentiableAt (g : 𝓢(ℝ²⁴, ℂ)) (r : ℝ) : DifferentiableAt ℝ (fun r : ℝ => g (axisVec r)) r := by
  have hax : Differentiable ℝ fun r : ℝ => axisVec r := by
    simp_rw [axisVec_eq]; fun_prop
  exact g.differentiableAt.comp r (hax r)

theorem euler_a (x : ℝ²⁴) : euler a x = (‖x‖ : ℂ) * deriv aRadial ‖x‖ :=
  euler_radial a a_radial x

/-- `2c₁ ≠ 0`. -/
theorem c1_two_ne_zero : (2 * (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ))) ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hπ Complex.I_ne_zero)) (by norm_num))

/-- **The even part**: `f + 𝓕f = 2c₁ a` (`f = c₁ a − c₂ b`, `𝓕f = c₁ a + c₂ b`). -/
theorem two_c1_a (x : ℝ²⁴) : 2 * (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * a x = f x + 𝓕 f x := by
  rw [fhat_apply]
  simp only [f, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- `E a` on the Leech lattice: `2 a′(2)` on the contact shell, `0` elsewhere. Beyond the contact shell
`2c₁ Ea = Ef + E𝓕f = 0` (`euler_lin`, `leech_euler_vanish`): no zero of `a` computed from the modular forms is used. -/
theorem a_euler_term (v : ℝ²⁴) (hv : v ∈ LeechLattice) :
    euler a v = if ‖v‖ ^ 2 = 2 * (2 : ℕ) then 2 * deriv aRadial 2 else 0 := by
  by_cases h0 : v = 0
  · subst h0
    rw [euler_a]
    simp
  · obtain ⟨k, hk, hk'⟩ := RH.EnergyLP.leech_norm_sq hv h0
    rcases Nat.lt_or_ge 2 k with h3 | h2
    · rw [if_neg (shell_ne hk' (by omega))]
      have hgt : 2 * ((2 : ℕ) : ℝ) < ‖v‖ ^ 2 := by
        rw [hk']
        have : (2 : ℝ) < k := by exact_mod_cast h3
        push_cast; linarith
      have hE := euler_lin a f (𝓕 f) _ two_c1_a v
      rw [leech_euler_vanish.1 v hv h0 hgt,
        leech_euler_vanish.2 v (by rw [RH.EnergyLP.leech_dual]; exact hv) h0, add_zero] at hE
      exact (mul_eq_zero.1 hE).resolve_left c1_two_ne_zero
    · have hk2 : k = 2 := le_antisymm h2 hk
      subst hk2
      have hn : ‖v‖ = 2 := by rw [norm_eq_sqrt hk', sqrt_two_mul_two]
      rw [euler_a, if_pos hk', hn]
      push_cast; ring

/-- `a` on the Leech lattice: `a(0)` at the origin, `0` elsewhere (`2c₁ a = f + 𝓕f`, `leech_vanish`). -/
theorem a_term (v : ℝ²⁴) (hv : v ∈ LeechLattice) : a v = if v = 0 then a 0 else 0 := by
  by_cases h0 : v = 0
  · subst h0; simp
  · rw [if_neg h0]
    have h := two_c1_a v
    rw [leech_vanish.1 v hv h0, leech_vanish.2 v (by rw [RH.EnergyLP.leech_dual]; exact hv) h0, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left c1_two_ne_zero

/-- **The even eigenfunction's dilation charge on Leech is zero**: `N · 2 a′(2) + 12 a(0) = 0`, `N = r_Λ(2)`. -/
theorem a_dilation_charge : (RH.PlaneJoins.rR LeechLattice 2 : ℂ) * (2 * deriv aRadial 2) + 12 * a 0 = 0 := by
  have h := dilation_charge_zero LeechLattice RH.EnergyLP.leech_dual a fourier_a
  rw [tsum_congr fun v : LeechLattice => a_euler_term v v.2, tsum_shell,
    tsum_congr fun v : LeechLattice => a_term v v.2, tsum_origin] at h
  push_cast at h
  linear_combination h

/-- **`a′(2) = −a(0)/32760`**, from the `196560` minimal vectors. -/
theorem aRadial_slope : deriv aRadial 2 = -(a 0) / 32760 := by
  have h := a_dilation_charge
  rw [show RH.PlaneJoins.rR LeechLattice 2 = 196560 from RH.ThroatNodes.leech_shells.2.2] at h
  push_cast at h
  linear_combination h / 393120

/-- `c₁ a(0) = 1`, from `f + 𝓕f = 2c₁ a` at `0` and `f(0) = 𝓕f(0) = 1`. -/
theorem c1_a_origin : (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * a 0 = 1 := by
  have h := two_c1_a 0
  rw [f_zero, fhat_zero] at h
  linear_combination h / 2

/-- `f′(2) = c₁ a′(2) − c₂ b′(2)`. -/
theorem fRadial_deriv_split : deriv fRadial 2 = (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * deriv aRadial 2 -
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * deriv bRadial 2 := by
  have ha : HasDerivAt aRadial (deriv aRadial 2) 2 := (radial_differentiableAt a 2).hasDerivAt
  have hb : HasDerivAt bRadial (deriv bRadial 2) 2 := (radial_differentiableAt b 2).hasDerivAt
  rw [show fRadial = fun r => (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * aRadial r -
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * bRadial r from funext fRadial_eq]
  exact ((ha.const_mul _).sub (hb.const_mul _)).deriv

/-- `(𝓕f)′(2) = c₁ a′(2) + c₂ b′(2) = 0`, from `𝓕f ≥ 0` (`fhatRadial_deriv_two`). -/
theorem fhat_deriv_split : (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * deriv aRadial 2 +
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * deriv bRadial 2 = 0 := by
  have ha : HasDerivAt aRadial (deriv aRadial 2) 2 := (radial_differentiableAt a 2).hasDerivAt
  have hb : HasDerivAt bRadial (deriv bRadial 2) 2 := (radial_differentiableAt b 2).hasDerivAt
  have hdh : HasDerivAt (fun r => (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * aRadial r +
      (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * bRadial r)
      ((-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * deriv aRadial 2 +
        (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * deriv bRadial 2) 2 :=
    (ha.const_mul _).add (hb.const_mul _)
  have h := fhatRadial_deriv_two
  rw [show fhatRadial = fun r => (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * aRadial r +
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * bRadial r from funext fhatRadial_eq, hdh.deriv] at h
  exact h

/-- **The slope from the even half and the sign of `𝓕f`**: `(𝓕f)′(2) = 0` (from `𝓕f ≥ 0`) gives
`f′(2) = 2 c₁ a′(2)`, and the even eigenfunction's zero dilation charge with `c₁ a(0) = 1` gives `f′(2) = −1/16380`. -/
theorem slope_via_even_part : deriv fRadial 2 = -1 / 16380 := by
  have hfh := fhat_deriv_split
  have hs := aRadial_slope
  have h1 := c1_a_origin
  rw [fRadial_deriv_split]
  linear_combination (-1 : ℂ) * hfh + 2 * (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * hs -
    (2 / 32760 : ℂ) * h1

/-- **Math Inc's `a′(2) = −3456 i/π`, from the minimal vectors**: `a′(2) = −a(0)/32760` and `c₁ a(0) = 1`
(the value of their `aRadial_hasDerivAt_two`, there computed from contour integrals). -/
theorem aRadial_slope_value : deriv aRadial 2 = (-3456 : ℂ) * Complex.I / (Real.pi : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [eq_div_iff hπ, aRadial_slope]
  linear_combination (-3456 * Complex.I) * c1_a_origin + (-(Real.pi : ℂ) * a 0 / 32760) * Complex.I_sq

/-- **Math Inc's `b′(2) = −8π i`, from the minimal vectors and the sign of `𝓕f`**: `(𝓕f)′(2) = 0` and
`c₁ a′(2) = −1/32760` (the value of their `bRadial_hasDerivAt_two`). -/
theorem bRadial_slope_value : deriv bRadial 2 = (-8 : ℂ) * (Real.pi : ℂ) * Complex.I := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA : deriv aRadial 2 * (Real.pi : ℂ) = -3456 * Complex.I := by
    rw [aRadial_slope_value]; field_simp
  have hc1A : (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * deriv aRadial 2 = -1 / 32760 := by
    linear_combination (-Complex.I / 113218560) * hA + (1 / 32760 : ℂ) * Complex.I_sq
  have hc2B : (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * deriv bRadial 2 = 1 / 32760 := by
    linear_combination fhat_deriv_split - hc1A
  have hIB : Complex.I * deriv bRadial 2 = 8 * (Real.pi : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hπ)] at hc2B
    linear_combination hc2B
  linear_combination (-Complex.I) * hIB + deriv bRadial 2 * Complex.I_sq

/-! ## 4. The slopes do not use Math Inc's derivative values at `2`: a dependency check -/

open Lean Elab Command in
/-- `#assert_not_uses thm [c₁, …]` fails unless no constant `cᵢ` occurs in the transitive dependency cone of `thm`
(every constant reachable from `thm`'s type and value). -/
elab "#assert_not_uses " thm:ident " [" bad:ident,* "]" : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverload thm
  let mut badNames : Array Name := #[]
  for b in bad.getElems do
    badNames := badNames.push (← liftCoreM <| realizeGlobalConstNoOverload b)
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if badNames.contains n then
      throwError m!"{root} uses {n}"
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet do
        unless seen.contains m do stack := stack.push m
  logInfo m!"{root}: none of {badNames.size} constants in a cone of {seen.size}"

#assert_not_uses aRadial_slope [SPPort.SpherePacking.Dim24.aRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesDerivTwo.aProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two, SPPort.SpherePacking.Dim24.fhatRadial_hasDerivAt_two]

#assert_not_uses slope_via_even_part [SPPort.SpherePacking.Dim24.aRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesDerivTwo.aProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two, SPPort.SpherePacking.Dim24.fhatRadial_hasDerivAt_two]

#assert_not_uses aRadial_slope_value [SPPort.SpherePacking.Dim24.aRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesDerivTwo.aProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two, SPPort.SpherePacking.Dim24.fhatRadial_hasDerivAt_two]

#assert_not_uses bRadial_slope_value [SPPort.SpherePacking.Dim24.aRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesDerivTwo.aProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two, SPPort.SpherePacking.Dim24.fhatRadial_hasDerivAt_two]

/-- error: RH.KissingSlope.kissing_from_slope uses SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two -/
#guard_msgs in
#assert_not_uses kissing_from_slope [SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two]

-- a's identity, the double zero of `𝓕f` at `2` and the `τ(2)` relation use none of the port's zero lemmas for `a` and `b`,
-- wrappers or profile-level: the zeros come from the kissing law (`leech_vanish`, `leech_euler_vanish`,
-- `leech_shell_exists`).
#assert_not_uses a_dilation_charge [SPPort.SpherePacking.Dim24.ZerosAux.a_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.b_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.ZerosAux.aRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_four, SPPort.SpherePacking.Dim24.aProfile_four,
  SPPort.SpherePacking.Dim24.aRadial_two, SPPort.SpherePacking.Dim24.bRadial_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_two, SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_four,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_eq_zero_of,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_two_mul_nat,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_hasDerivAt_zero_two_mul_nat_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_hasDerivAt_zero_two_mul_nat_of_two_lt]

#assert_not_uses aRadial_slope [SPPort.SpherePacking.Dim24.ZerosAux.a_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.b_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.ZerosAux.aRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_four, SPPort.SpherePacking.Dim24.aProfile_four,
  SPPort.SpherePacking.Dim24.aRadial_two, SPPort.SpherePacking.Dim24.bRadial_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_two, SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_four,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_eq_zero_of,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_two_mul_nat,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_hasDerivAt_zero_two_mul_nat_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_hasDerivAt_zero_two_mul_nat_of_two_lt]

#assert_not_uses fhatRadial_deriv_two [SPPort.SpherePacking.Dim24.ZerosAux.a_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.b_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.ZerosAux.aRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_four, SPPort.SpherePacking.Dim24.aProfile_four,
  SPPort.SpherePacking.Dim24.aRadial_two, SPPort.SpherePacking.Dim24.bRadial_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_two, SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_four,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_eq_zero_of,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_two_mul_nat,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_hasDerivAt_zero_two_mul_nat_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_hasDerivAt_zero_two_mul_nat_of_two_lt]

#assert_not_uses tau_two_relation_of [SPPort.SpherePacking.Dim24.ZerosAux.a_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.b_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.ZerosAux.aRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_four, SPPort.SpherePacking.Dim24.aProfile_four,
  SPPort.SpherePacking.Dim24.aRadial_two, SPPort.SpherePacking.Dim24.bRadial_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_two, SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_four,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_eq_zero_of,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_two_mul_nat,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_hasDerivAt_zero_two_mul_nat_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_hasDerivAt_zero_two_mul_nat_of_two_lt]

-- The Leech instance of the kissing law (`leech_euler`, `KissingLaw.lean`) uses no zero of `f`, `𝓕f`, `a` or `b`, single
-- or double, and not Math Inc's slopes at `2`: `kissing_law` derives the zeros from the signs and tightness.
#assert_not_uses leech_euler [RH.KissingSlope.fRadial_deriv_zero, RH.KissingSlope.fhatRadial_deriv_zero,
  RH.KissingSlope.fhatRadial_deriv_two, RH.KissingSlope.fhat_zero_shell, RH.KissingSlope.f_zero_shell,
  SPPort.SpherePacking.Dim24.ZerosAux.a_zero_of_norm_sq_eq_two_mul, SPPort.SpherePacking.Dim24.b_zero_of_norm_sq_eq_two_mul,
  SPPort.SpherePacking.Dim24.ZerosAux.aRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.bRadial_hasDerivAt_zero_of_two_lt,
  SPPort.SpherePacking.Dim24.fRadial_hasDerivAt_two, SPPort.SpherePacking.Dim24.fhatRadial_hasDerivAt_two,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_four, SPPort.SpherePacking.Dim24.aProfile_four,
  SPPort.SpherePacking.Dim24.aRadial_two, SPPort.SpherePacking.Dim24.bRadial_two,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_two, SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_four,
  SPPort.SpherePacking.Dim24.SpecialValuesAux.bProfile_eq_zero_of,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_two_mul_nat,
  SPPort.SpherePacking.Dim24.ZerosAux.aProfile_hasDerivAt_zero_two_mul_nat_of_two_lt,
  SPPort.SpherePacking.Dim24.ZerosAuxB.bProfile_hasDerivAt_zero_two_mul_nat_of_two_lt]

end RH.KissingSlope
