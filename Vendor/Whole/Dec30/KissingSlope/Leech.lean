import Mathlib
import Vendor.Whole.Dec30.KissingSlope.KissingLaw
import Vendor.Whole.Dec30.KissingSlope.LeechShells
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.SpecialValues
-- `DoubleZeros` for `ZerosAux.a_apply` (`a` as a radial profile) only; `B.Zeros` so that `DilationCharge.lean` can name
-- the port's zero lemmas in its `#assert_not_uses` checks. No zero lemma is used.
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Zeros.DoubleZeros
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Zeros
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Sign.SignConditions
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.RealValued
import Vendor.Whole.Dec30.EnergyLP.Universal
import Vendor.Whole.Dec29.ThroatNodes.LeechThroat
import Vendor.Whole.Dec24.NiemeierClasses.ClassA4_6

/-!
# The magic function's slope at the kissing shell is the number of minimal vectors

Tom, 2026-12-30: "Port the 4 unported files, prove Euler–Poisson, derive f′(2) and the τ(2) relation".

The dimension-24 auxiliary function `f` of Cohn–Kumar–Miller–Radchenko–Viazovska (Math Inc's Lean, ported) is radial,
with `f(0) = 𝓕f(0) = 1` and `𝓕f ≥ 0` (`f_cohnElkies₂`). The Cohn–Elkies bound is tight on Leech (`leech_tight`), so
the kissing law (`KissingLaw.lean`) gives `f = 0` and `𝓕f = 0` at every nonzero Leech vector and double zeros beyond
the kissing shell (**`leech_vanish`**, **`leech_euler_vanish`**); since Leech has a vector of every norm `2k ≥ 4`
(`leech_shell_exists`), they hold at every point of the radii `√(2k)`, `k ≥ 2` (**`f_zero_shell`**, **`fhat_zero_shell`**,
**`fRadial_deriv_zero`**, **`fhatRadial_deriv_zero`**). None of the port's zero lemmas for `a` and `b`
(`DoubleZeros.lean`, `B/Zeros.lean`, `BProfileZeros.lean`) is used; `DilationCharge.lean` checks this by
`#assert_not_uses`. The zero of `𝓕f` at the kissing radius `2` is double too, because `𝓕f ≥ 0` there
(**`fhatRadial_deriv_two`**). Poisson summation for the
dilation operator (`RH.KissingSlope.euler_poisson`) over the Leech lattice then sees one shell only: `(E f)(v) =
‖v‖ f′(‖v‖)` (**`euler_radial`**) vanishes off the kissing shell, and `d·𝓕f + E𝓕f` vanishes off the origin, so

`N · 2 · f′(2) = −24`,   `N = r_Λ(2)`, the number of minimal vectors of the Leech lattice   (**`leech_euler`**).

* **`slope_from_kissing`**: with `N = 196560` (`RH.ThroatNodes.leech_shells`, a Golay count), `f′(2) = −1/16380`. This is
  the value Math Inc computed from the modular forms (`fRadial_hasDerivAt_two`), here forced by the minimal vectors, the
  signs of `f` and `𝓕f` and `f(0) = 𝓕f(0) = 1` (the kissing law), without the derivatives `a′(2)`, `b′(2)`.
* **`kissing_from_slope`**: conversely, from Math Inc's `f′(2) = −1/16380`, the Leech lattice has `196560` minimal
  vectors: the magic function measures them through its slope.

The other lattices of the genus test the magic function at the missing root shell `√2`. On every even unimodular `L` of
`ℝ²⁴` with roots, `r_L(2) = r_Λ(2) + r_L(1) τ(2)` (`RH.PlaneJoins.lattice_count`), and the same two identities give:

* **`phantom_eq_of`** (plain Poisson): `f(√2) = 𝓕f(√2)`;
* **`tau_two_relation_of`** (dilation): `√2 f′(√2) + √2 (𝓕f)′(√2) + 24·𝓕f(√2) + 2 τ(2) f′(2) = 0`, with `τ(2)` the
  `q²`-coefficient of `Δ` kept as a symbol;
* **`tau_two_from_magic`**: with Math Inc's three values at `√2` (`f′(√2) = −146√2/4095`, `(𝓕f)′(√2) = −5√2/117`,
  `𝓕f(√2) = 1/156`) and `f′(2) = −1/16380` from the minimal vectors, `τ(2) = −24`: Ramanujan's value, read off the
  magic function.

The lattice with roots used for the unconditional statements is `A₄⁶`, `120` roots (`RH.NiemeierClasses.latA4_6`; that
its root system is `A₄⁶` was read off outside Lean, the count `120` is proved). What is not forced by these identities:
the value `f(√2) = 1/156` itself, and one of the two derivatives at `√2`.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open FourierTransform

namespace RH.KissingSlope

open SPPort.SpherePacking.Dim24

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ## 1. Radial functions -/

theorem axisVec_eq (r : ℝ) : axisVec r = r • EuclideanSpace.single (0 : Fin 24) (1 : ℝ) := by
  ext i
  simp [axisVec]

theorem norm_axisVec (r : ℝ) : ‖axisVec r‖ = |r| := by
  simp [axisVec, Real.norm_eq_abs]

/-- **The dilation operator on a radial function**: `(E g)(x) = ‖x‖ g′(‖x‖)`. -/
theorem euler_radial (g : 𝓢(ℝ²⁴, ℂ)) (hrad : ∀ x y : ℝ²⁴, ‖x‖ = ‖y‖ → g x = g y) (x : ℝ²⁴) :
    euler g x = (‖x‖ : ℂ) * deriv (fun r : ℝ => g (axisVec r)) ‖x‖ := by
  rw [euler_apply]
  set R := ‖x‖ with hR
  set φ : ℝ → ℂ := fun r => g (axisVec r) with hφ
  have hφd : DifferentiableAt ℝ φ R := by
    have hax : Differentiable ℝ fun r : ℝ => axisVec r := by
      simp_rw [axisVec_eq]; fun_prop
    exact g.differentiableAt.comp R (hax R)
  have h1 : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g x x) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h := (g.differentiableAt (x := (1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hl
    simpa using! h
  have h2 : HasDerivAt (fun t : ℝ => φ (t * R)) (R • deriv φ R) 1 := by
    have hm : HasDerivAt (fun t : ℝ => t * R) R 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const R
    have hφ' : HasDerivAt φ (deriv φ R) ((fun t : ℝ => t * R) 1) := by
      simpa using hφd.hasDerivAt
    exact hφ'.scomp (1 : ℝ) hm
  have heq : (fun t : ℝ => g (t • x)) =ᶠ[nhds 1] fun t => φ (t * R) := by
    filter_upwards [Ioi_mem_nhds one_pos] with t ht
    apply hrad
    rw [norm_axisVec, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (abs_of_nonneg (mul_nonneg (le_of_lt ht) (norm_nonneg x))).symm
  have hu := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [hu, Complex.real_smul]

/-! ## 2. The magic function `f` and its Fourier transform -/

theorem fourier_eq_FT (g : 𝓢(ℝ²⁴, ℂ)) : 𝓕 g = FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) g :=
  (FourierTransform.fourierCLE_apply g).symm

theorem a_radial (x y : ℝ²⁴) (h : ‖x‖ = ‖y‖) : a x = a y := by
  rw [ZerosAux.a_apply, ZerosAux.a_apply, h]

theorem b_radial (x y : ℝ²⁴) (h : ‖x‖ = ‖y‖) : b x = b y := by
  rw [SpecialValuesAux.b_apply, SpecialValuesAux.b_apply, h]

theorem f_radial (x y : ℝ²⁴) (h : ‖x‖ = ‖y‖) : f x = f y := by
  simp only [f, sub_apply, smul_apply, a_radial x y h, b_radial x y h]

theorem fhat_apply (x : ℝ²⁴) :
    𝓕 f x = (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * a x +
      (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * b x := by
  rw [fourier_eq_FT, fourier_f]
  simp [smul_eq_mul]

theorem fhat_radial (x y : ℝ²⁴) (h : ‖x‖ = ‖y‖) : 𝓕 f x = 𝓕 f y := by
  rw [fhat_apply, fhat_apply, a_radial x y h, b_radial x y h]

theorem fRadial_eq (r : ℝ) : fRadial r = (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * aRadial r -
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * bRadial r := by
  simp [fRadial, aRadial, bRadial, f, smul_eq_mul]

theorem fhatRadial_eq_fourier : fhatRadial = fun r : ℝ => 𝓕 f (axisVec r) := by
  funext r
  rw [fhatRadial, fourier_eq_FT]

theorem fhatRadial_eq (r : ℝ) : fhatRadial r = (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) * aRadial r +
    (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) * bRadial r := by
  rw [fhatRadial_eq_fourier]
  simp only [fhat_apply, aRadial, bRadial]

theorem f_eq_fRadial (x : ℝ²⁴) : f x = fRadial ‖x‖ := by
  rw [fRadial]
  exact f_radial _ _ (by rw [norm_axisVec, abs_norm])

theorem fhat_eq_fhatRadial (x : ℝ²⁴) : 𝓕 f x = fhatRadial ‖x‖ := by
  rw [fhatRadial_eq_fourier]
  exact fhat_radial _ _ (by rw [norm_axisVec, abs_norm])

theorem euler_f (x : ℝ²⁴) : euler f x = (‖x‖ : ℂ) * deriv fRadial ‖x‖ :=
  euler_radial f f_radial x

theorem euler_fhat (x : ℝ²⁴) : euler (𝓕 f) x = (‖x‖ : ℂ) * deriv fhatRadial ‖x‖ := by
  rw [euler_radial (𝓕 f) fhat_radial x, fhatRadial_eq_fourier]

theorem norm_eq_sqrt {x : ℝ²⁴} {k : ℕ} (hx : ‖x‖ ^ 2 = 2 * k) : ‖x‖ = Real.sqrt (2 * k) := by
  rw [← hx, Real.sqrt_sq (norm_nonneg x)]

theorem shell_ne {v : ℝ²⁴} {a b : ℕ} (ha : ‖v‖ ^ 2 = 2 * a) (hab : a ≠ b) : ¬ ‖v‖ ^ 2 = 2 * (b : ℝ) := by
  intro hb; rw [ha] at hb; exact hab (by exact_mod_cast (by linarith : (a : ℝ) = b))

theorem fhat_zero : 𝓕 f 0 = 1 := by
  rw [fourier_eq_FT]; exact fourier_f_zero

theorem sqrt_two_mul_two : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt_two' : Real.sqrt (2 * ((1 : ℕ) : ℝ)) = Real.sqrt 2 := by norm_num

/-! ### The Cohn–Elkies bound is tight on Leech: the law's hypotheses, and the zeros it gives -/

theorem leech_fhat_real (x : ℝ²⁴) : ((𝓕 f x).re : ℂ) = 𝓕 f x := by
  rw [fourier_eq_FT]; exact f_real_fourier x

theorem leech_fhat_nonneg (x : ℝ²⁴) : 0 ≤ (𝓕 f x).re := by
  rw [fourier_eq_FT]; exact f_cohnElkies₂ x

/-- Nonzero Leech vectors have norm at least `4`. -/
theorem leech_min_norm : ∀ v ∈ LeechLattice, v ≠ 0 → 2 * ((2 : ℕ) : ℝ) ≤ ‖v‖ ^ 2 := by
  intro v hv h0
  obtain ⟨k, hk, hk'⟩ := RH.EnergyLP.leech_norm_sq hv h0
  rw [hk']
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast; linarith

/-- `f ≤ 0` from norm `4` on (`f_cohnElkies₁`). -/
theorem f_nonpos_beyond : ∀ x : ℝ²⁴, 2 * ((2 : ℕ) : ℝ) ≤ ‖x‖ ^ 2 → (f x).re ≤ 0 := by
  intro x hx
  apply f_cohnElkies₁
  push_cast at hx
  nlinarith [norm_nonneg x]

/-- The bound is tight on Leech: `covol · f(0) = 𝓕f(0)` (both `1`). -/
theorem leech_tight : (ZLattice.covolume LeechLattice : ℂ) * f 0 = 𝓕 f 0 := by
  rw [leech_covolume, f_zero, fhat_zero]
  simp

/-- `f = 0` on `Λ ∖ 0` and `𝓕f = 0` on `Λ* ∖ 0`, from `tight_vanish`. -/
theorem leech_vanish : (∀ v ∈ LeechLattice, v ≠ 0 → f v = 0) ∧
    (∀ w ∈ SPPort.SchwartzMap.dualLattice (d := 24) LeechLattice, w ≠ 0 → 𝓕 f w = 0) :=
  tight_vanish LeechLattice f f_real leech_fhat_real leech_min_norm f_nonpos_beyond leech_fhat_nonneg leech_tight

/-- `Ef = 0` at Leech vectors beyond norm `4`, `E𝓕f = 0` at nonzero dual vectors, from `tight_euler_vanish`. -/
theorem leech_euler_vanish : (∀ v ∈ LeechLattice, v ≠ 0 → 2 * ((2 : ℕ) : ℝ) < ‖v‖ ^ 2 → euler f v = 0) ∧
    (∀ w ∈ SPPort.SchwartzMap.dualLattice (d := 24) LeechLattice, w ≠ 0 → euler (𝓕 f) w = 0) :=
  tight_euler_vanish LeechLattice f f_real leech_fhat_real leech_min_norm f_nonpos_beyond leech_fhat_nonneg
    leech_tight

theorem ne_zero_of_norm_sq {v : ℝ²⁴} {k : ℕ} (hk : 2 ≤ k) (hv : ‖v‖ ^ 2 = 2 * k) : v ≠ 0 := by
  intro h
  rw [h, norm_zero] at hv
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **`f` and `𝓕f` vanish at every point of the radius `√(2k)`, `k ≥ 2`**: the kissing law's zeros at the Leech vectors
(`leech_vanish`), moved by radiality to the whole sphere through a Leech vector of that norm (`leech_shell_exists`).
No zero computed from the modular forms is used. -/
theorem f_zero_shell {k : ℕ} (hk : 2 ≤ k) {x : ℝ²⁴} (hx : ‖x‖ ^ 2 = 2 * k) : f x = 0 := by
  obtain ⟨v, hv, hv2⟩ := leech_shell_exists hk
  rw [f_radial x v (by rw [norm_eq_sqrt hx, norm_eq_sqrt hv2])]
  exact leech_vanish.1 v hv (ne_zero_of_norm_sq hk hv2)

theorem fhat_zero_shell {k : ℕ} (hk : 2 ≤ k) {x : ℝ²⁴} (hx : ‖x‖ ^ 2 = 2 * k) : 𝓕 f x = 0 := by
  obtain ⟨v, hv, hv2⟩ := leech_shell_exists hk
  rw [fhat_radial x v (by rw [norm_eq_sqrt hx, norm_eq_sqrt hv2])]
  exact leech_vanish.2 v (by rw [RH.EnergyLP.leech_dual]; exact hv) (ne_zero_of_norm_sq hk hv2)

/-- **Double zeros of `f` and `𝓕f` beyond the kissing shell**, from `leech_euler_vanish` at a Leech vector of the
radius. -/
theorem fRadial_deriv_zero {k : ℕ} (hk : 2 < k) : deriv fRadial (Real.sqrt (2 * k)) = 0 := by
  obtain ⟨v, hv, hv2⟩ := leech_shell_exists hk.le
  have hgt : 2 * ((2 : ℕ) : ℝ) < ‖v‖ ^ 2 := by
    rw [hv2]
    have : (2 : ℝ) < k := by exact_mod_cast hk
    push_cast; linarith
  have hE := leech_euler_vanish.1 v hv (ne_zero_of_norm_sq hk.le hv2) hgt
  rw [euler_f, norm_eq_sqrt hv2] at hE
  have hs : (Real.sqrt (2 * k) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * k := by
      have : (2 : ℝ) < k := by exact_mod_cast hk
      linarith
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  exact (mul_eq_zero.1 hE).resolve_left hs

theorem fhatRadial_deriv_zero {k : ℕ} (hk : 2 < k) : deriv fhatRadial (Real.sqrt (2 * k)) = 0 := by
  obtain ⟨v, hv, hv2⟩ := leech_shell_exists hk.le
  have hE := leech_euler_vanish.2 v (by rw [RH.EnergyLP.leech_dual]; exact hv) (ne_zero_of_norm_sq hk.le hv2)
  rw [euler_fhat, norm_eq_sqrt hv2] at hE
  have hs : (Real.sqrt (2 * k) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * k := by
      have : (2 : ℝ) < k := by exact_mod_cast hk
      linarith
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  exact (mul_eq_zero.1 hE).resolve_left hs

/-! ## 3. Shell sums -/

/-- A shell indicator summed over a lattice counts the shell (`tsum_shell_ncard`, with `r_L(m)`). -/
theorem tsum_shell (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] (m : ℕ) (c : ℂ) :
    ∑' v : L, (if ‖(v : ℝ²⁴)‖ ^ 2 = 2 * m then c else 0) = (RH.PlaneJoins.rR L m : ℂ) * c := by
  rw [tsum_shell_ncard L (2 * m) c (SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.finite_thetaShell L m)]
  rfl

theorem summable_shell (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] (m : ℕ) (c : ℂ) :
    Summable fun v : L => (if ‖(v : ℝ²⁴)‖ ^ 2 = 2 * m then c else 0) := by
  classical
  set S : Set ℝ²⁴ := {v : ℝ²⁴ | v ∈ L ∧ ‖v‖ ^ 2 = (2 : ℝ) * m}
  have hfin : S.Finite := SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.finite_thetaShell L m
  have hTfin : {v : L | ‖(v : ℝ²⁴)‖ ^ 2 = 2 * m}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun v hv => ⟨v.2, hv⟩
  exact summable_of_ne_finset_zero (s := hTfin.toFinset) fun v hv => by
    rw [Set.Finite.mem_toFinset] at hv
    exact if_neg hv

/-- A sum over the dual of a self-dual lattice is a sum over the lattice. -/
theorem tsum_dual_eq (L : Submodule ℤ ℝ²⁴) (h : SPPort.SchwartzMap.dualLattice (d := 24) L = L) (g : ℝ²⁴ → ℂ) :
    ∑' m : SPPort.SchwartzMap.dualLattice (d := 24) L, g m = ∑' v : L, g v := by
  let e : L ≃ SPPort.SchwartzMap.dualLattice (d := 24) L := Equiv.subtypeEquivRight (fun x => by rw [h])
  exact (e.tsum_eq (fun m => g m)).symm

/-! ## 4. The double zero of `𝓕f` at the kissing radius, from the sign of `𝓕f` -/

theorem fhatRadial_differentiableAt (r : ℝ) : DifferentiableAt ℝ fhatRadial r := by
  rw [fhatRadial_eq_fourier]
  have hax : Differentiable ℝ fun r : ℝ => axisVec r := by
    simp_rw [axisVec_eq]; fun_prop
  exact (𝓕 f).differentiableAt.comp r (hax r)

/-- **`(𝓕f)′(2) = 0` from `𝓕f ≥ 0`**: `𝓕f` is real, nonnegative (`f_cohnElkies₂`) and vanishes at the kissing radius, so
`r = 2` is a minimum of its radial profile. -/
theorem fhatRadial_deriv_two : deriv fhatRadial 2 = 0 := by
  have hreal : ∀ r, ((fhatRadial r).re : ℂ) = fhatRadial r := fun r => f_real_fourier (axisVec r)
  have hnn : ∀ r, 0 ≤ (fhatRadial r).re := fun r => f_cohnElkies₂ (axisVec r)
  have h2 : fhatRadial 2 = 0 := by
    rw [fhatRadial_eq_fourier]
    refine fhat_zero_shell (k := 2) le_rfl ?_
    rw [norm_axisVec, sq_abs]; norm_num
  have hmin : IsLocalMin (fun r => (fhatRadial r).re) 2 :=
    Filter.Eventually.of_forall fun r => by
      show (fhatRadial 2).re ≤ (fhatRadial r).re
      rw [h2, Complex.zero_re]; exact hnn r
  have hg : DifferentiableAt ℝ (fun r => (fhatRadial r).re) 2 :=
    Complex.reCLM.differentiableAt.comp 2 (fhatRadial_differentiableAt 2)
  have hd : HasDerivAt (fun r => (((fhatRadial r).re : ℝ) : ℂ))
      ((deriv (fun r => (fhatRadial r).re) 2 : ℝ) : ℂ) 2 := hg.hasDerivAt.ofReal_comp
  have hfun : fhatRadial = fun r => (((fhatRadial r).re : ℝ) : ℂ) := funext fun r => (hreal r).symm
  rw [hfun, hd.deriv, hmin.deriv_eq_zero, Complex.ofReal_zero]

/-! ## 5. The Leech lattice: the slope and the minimal vectors -/

/-- **The dilation identity on the Leech lattice**: `N · 2 f′(2) = −24`, `N = r_Λ(2)` the number of minimal vectors. It
is the Leech instance of `kissing_law` (`KissingLaw.lean`): it uses the signs of `f` and `𝓕f`, their realness,
`f(0) = 𝓕f(0) = 1` and the norms of Leech, and no zero of `f` or `𝓕f` (those `kissing_law` derives; the check
`#assert_not_uses leech_euler` is in `DilationCharge.lean`). -/
theorem leech_euler : (RH.PlaneJoins.rR LeechLattice 2 : ℂ) * (2 * deriv fRadial 2) = -24 := by
  have h := kissing_law LeechLattice f f_real leech_fhat_real leech_min_norm f_nonpos_beyond leech_fhat_nonneg
    leech_tight
  have hshell : ∀ v : LeechLattice, (if ‖(v : ℝ²⁴)‖ ^ 2 = 2 * ((2 : ℕ) : ℝ) then euler f v else 0) =
      (if ‖(v : ℝ²⁴)‖ ^ 2 = 2 * ((2 : ℕ) : ℝ) then 2 * deriv fRadial 2 else 0) := by
    intro v
    by_cases hs : ‖(v : ℝ²⁴)‖ ^ 2 = 2 * ((2 : ℕ) : ℝ)
    · rw [if_pos hs, if_pos hs, euler_f, show ‖(v : ℝ²⁴)‖ = 2 by rw [norm_eq_sqrt hs, sqrt_two_mul_two]]
      push_cast; ring
    · rw [if_neg hs, if_neg hs]
  rw [tsum_congr hshell, tsum_shell, f_zero] at h
  push_cast at h
  linear_combination h

/-- **The slope from the minimal vectors**: `f′(2) = −1/16380`, forced by the `196560` minimal vectors of the Leech
lattice, the signs of `f` and `𝓕f` and `f(0) = 𝓕f(0) = 1` (`kissing_law`; not by Math Inc's `a′(2)`, `b′(2)`). -/
theorem slope_from_kissing : deriv fRadial 2 = -1 / 16380 := by
  have h := leech_euler
  rw [show RH.PlaneJoins.rR LeechLattice 2 = 196560 from RH.ThroatNodes.leech_shells.2.2] at h
  push_cast at h
  linear_combination h / 393120

/-- **The minimal vectors from the slope**: from Math Inc's `f′(2) = −1/16380`, the Leech lattice has `196560` minimal
vectors. -/
theorem kissing_from_slope : RH.PlaneJoins.rR LeechLattice 2 = 196560 := by
  have h := leech_euler
  rw [fRadial_hasDerivAt_two.deriv] at h
  have h' : (RH.PlaneJoins.rR LeechLattice 2 : ℂ) = 196560 := by
    push_cast at h
    linear_combination (-8190 : ℂ) * h
  exact_mod_cast h'

/-! ## 6. Every even unimodular lattice with roots: the missing shell `√2` and `τ(2)` -/

/-- An even unimodular lattice of `ℝ²⁴` is its own dual. -/
theorem dual_of (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (hU : SPPort.SpherePacking.Dim24.Unimodular L) :
    SPPort.SchwartzMap.dualLattice (d := 24) L = L :=
  SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.dualLattice_eq_of_integral_unimodular L
    (SPPort.SpherePacking.Dim24.integral_of_evenNormSq _ hE) hU

/-- `r_L(2) = r_Λ(2) + r_L(1) τ(2)` for every even unimodular `L` of `ℝ²⁴`. -/
theorem shell_two_of (L : Submodule ℤ ℝ²⁴) (hE : SPPort.SpherePacking.Dim24.EvenNormSq L)
    (hU : SPPort.SpherePacking.Dim24.Unimodular L) : (RH.PlaneJoins.rR L 2 : ℂ) =
    RH.PlaneJoins.rR LeechLattice 2 + (RH.PlaneJoins.rR L 1 : ℂ) * RH.LeechLock.tau 2 := by
  have hL := RH.PlaneJoins.lattice_count (L := LeechLattice) SPPort.SpherePacking.Dim24.leech_evenNormSq
    SPPort.SpherePacking.Dim24.leech_unimodular 2
  have hN := RH.PlaneJoins.lattice_count (L := L) hE hU 2
  rw [RH.PlaneJoins.rR_leech_one] at hL
  rw [hN, hL]
  push_cast
  ring

theorem norm_eq_sqrt_two {x : ℝ²⁴} (hx : ‖x‖ ^ 2 = 2 * (1 : ℕ)) : ‖x‖ = Real.sqrt 2 := by
  rw [norm_eq_sqrt hx, sqrt_two']

theorem norm_eq_two {x : ℝ²⁴} (hx : ‖x‖ ^ 2 = 2 * (2 : ℕ)) : ‖x‖ = 2 := by
  rw [norm_eq_sqrt hx, sqrt_two_mul_two]

/-- Shell bookkeeping on an even lattice: `‖v‖² = 2n` with `n = 0`, `1`, `2` or `n ≥ 3`. -/
theorem shell_cases {L : Submodule ℤ ℝ²⁴} (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) {v : ℝ²⁴} (hv : v ∈ L) :
    v = 0 ∨ ‖v‖ ^ 2 = 2 * (1 : ℕ) ∨ ‖v‖ ^ 2 = 2 * (2 : ℕ) ∨ ∃ k : ℕ, 2 < k ∧ ‖v‖ ^ 2 = 2 * k := by
  obtain ⟨n, hn⟩ := hE v hv
  rcases Nat.lt_or_ge 2 n with h3 | h2
  · exact Or.inr (Or.inr (Or.inr ⟨n, h3, hn⟩))
  · interval_cases n
    · left; simpa using hn
    · right; left; simpa using hn
    · right; right; left; simpa using hn

theorem f_term {L : Submodule ℤ ℝ²⁴} (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (v : ℝ²⁴) (hv : v ∈ L) :
    f v = (if v = 0 then 1 else 0) + (if ‖v‖ ^ 2 = 2 * (1 : ℕ) then fRadial (Real.sqrt 2) else 0) := by
  rcases shell_cases hE hv with h0 | h1 | h2 | ⟨k, hk, hk'⟩
  · subst h0; simp [f_zero]
  · have hv0 : v ≠ 0 := by rintro rfl; simp at h1
    rw [if_neg hv0, if_pos h1, f_eq_fRadial, norm_eq_sqrt_two h1, zero_add]
  · have hv0 : v ≠ 0 := by rintro rfl; simp at h2
    rw [if_neg hv0, if_neg (shell_ne h2 (by norm_num)), f_zero_shell le_rfl h2]; ring
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hk'; omega
    rw [if_neg hv0, if_neg (shell_ne hk' (by omega)), f_zero_shell hk.le hk']; ring

theorem fhat_term {L : Submodule ℤ ℝ²⁴} (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (v : ℝ²⁴) (hv : v ∈ L) :
    𝓕 f v = (if v = 0 then 1 else 0) + (if ‖v‖ ^ 2 = 2 * (1 : ℕ) then fhatRadial (Real.sqrt 2) else 0) := by
  rcases shell_cases hE hv with h0 | h1 | h2 | ⟨k, hk, hk'⟩
  · subst h0; simp [fhat_zero]
  · have hv0 : v ≠ 0 := by rintro rfl; simp at h1
    rw [if_neg hv0, if_pos h1, fhat_eq_fhatRadial, norm_eq_sqrt_two h1, zero_add]
  · have hv0 : v ≠ 0 := by rintro rfl; simp at h2
    rw [if_neg hv0, if_neg (shell_ne h2 (by norm_num)), fhat_zero_shell le_rfl h2]; ring
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hk'; omega
    rw [if_neg hv0, if_neg (shell_ne hk' (by omega)), fhat_zero_shell hk.le hk']; ring

theorem euler_term {L : Submodule ℤ ℝ²⁴} (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (v : ℝ²⁴) (hv : v ∈ L) :
    euler f v = (if ‖v‖ ^ 2 = 2 * (1 : ℕ) then (Real.sqrt 2 : ℂ) * deriv fRadial (Real.sqrt 2) else 0) +
      (if ‖v‖ ^ 2 = 2 * (2 : ℕ) then 2 * deriv fRadial 2 else 0) := by
  rw [euler_f]
  rcases shell_cases hE hv with h0 | h1 | h2 | ⟨k, hk, hk'⟩
  · subst h0; simp
  · rw [if_pos h1, if_neg (shell_ne h1 (by norm_num)), norm_eq_sqrt_two h1, add_zero]
  · rw [if_neg (shell_ne h2 (by norm_num)), if_pos h2, norm_eq_two h2, zero_add]; push_cast; ring
  · rw [if_neg (shell_ne hk' (by omega)), if_neg (shell_ne hk' (by omega)), norm_eq_sqrt hk',
      fRadial_deriv_zero hk]; ring

theorem dual_term {L : Submodule ℤ ℝ²⁴} (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (m : ℝ²⁴) (hm : m ∈ L) :
    (24 : ℂ) * 𝓕 f m + euler (𝓕 f) m = (if m = 0 then 24 else 0) +
      (if ‖m‖ ^ 2 = 2 * (1 : ℕ) then 24 * fhatRadial (Real.sqrt 2) +
        (Real.sqrt 2 : ℂ) * deriv fhatRadial (Real.sqrt 2) else 0) := by
  rw [euler_fhat]
  rcases shell_cases hE hm with h0 | h1 | h2 | ⟨k, hk, hk'⟩
  · subst h0
    simp [fhat_zero]
  · have hm0 : m ≠ 0 := by rintro rfl; simp at h1
    rw [if_neg hm0, if_pos h1, fhat_eq_fhatRadial, norm_eq_sqrt_two h1, zero_add]
  · have hm0 : m ≠ 0 := by rintro rfl; simp at h2
    rw [if_neg hm0, if_neg (shell_ne h2 (by norm_num)), fhat_zero_shell le_rfl h2, norm_eq_two h2,
      fhatRadial_deriv_two]; ring
  · have hm0 : m ≠ 0 := by rintro rfl; simp at hk'; omega
    rw [if_neg hm0, if_neg (shell_ne hk' (by omega)), fhat_zero_shell hk.le hk', norm_eq_sqrt hk',
      fhatRadial_deriv_zero hk]; ring

/-- **The missing root shell, by Poisson summation**: on every even unimodular lattice of `ℝ²⁴` with roots,
`f(√2) = 𝓕f(√2)`. -/
theorem phantom_eq_of (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (hU : SPPort.SpherePacking.Dim24.Unimodular L)
    (hr : RH.PlaneJoins.rR L 1 ≠ 0) : fRadial (Real.sqrt 2) = fhatRadial (Real.sqrt 2) := by
  have hcov : ZLattice.covolume L = 1 := hU
  have hP := SPPort.SchwartzMap.PoissonSummation_Lattices L f 0
  have hexp : ∀ m : SPPort.SchwartzMap.dualLattice (d := 24) L, 𝓕 ⇑f m *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ²⁴), (m : ℝ²⁴)⟫_[ℝ]) = 𝓕 f m := by
    intro m; rw [← SchwartzMap.fourier_coe]; simp
  simp only [zero_add] at hP
  rw [tsum_congr hexp, tsum_dual_eq L (dual_of L hE hU) (fun x => 𝓕 f x), hcov] at hP
  rw [tsum_congr fun v : L => f_term hE v v.2, tsum_congr fun v : L => fhat_term hE v v.2,
    (summable_origin L 1).tsum_add (summable_shell L 1 (fRadial (Real.sqrt 2))),
    (summable_origin L 1).tsum_add (summable_shell L 1 (fhatRadial (Real.sqrt 2)))] at hP
  simp only [tsum_origin, tsum_shell] at hP
  have hr' : (RH.PlaneJoins.rR L 1 : ℂ) ≠ 0 := by exact_mod_cast hr
  apply mul_left_cancel₀ hr'
  push_cast at hP
  linear_combination hP

/-- **The dilation identity on every even unimodular lattice of `ℝ²⁴` with roots gives the `τ(2)` relation**:
`√2 f′(√2) + √2 (𝓕f)′(√2) + 24·𝓕f(√2) + 2 τ(2) f′(2) = 0`. -/
theorem tau_two_relation_of (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (hU : SPPort.SpherePacking.Dim24.Unimodular L)
    (hr : RH.PlaneJoins.rR L 1 ≠ 0) :
    (Real.sqrt 2 : ℂ) * deriv fRadial (Real.sqrt 2) + (Real.sqrt 2 : ℂ) * deriv fhatRadial (Real.sqrt 2) +
      24 * fhatRadial (Real.sqrt 2) + 2 * (RH.LeechLock.tau 2 : ℂ) * deriv fRadial 2 = 0 := by
  have hcov : ZLattice.covolume L = 1 := hU
  have hP := euler_poisson L f
  simp only [Nat.cast_ofNat] at hP
  rw [tsum_congr fun v : L => euler_term hE v v.2,
    (summable_shell L 1 ((Real.sqrt 2 : ℂ) * deriv fRadial (Real.sqrt 2))).tsum_add
      (summable_shell L 2 (2 * deriv fRadial 2)), hcov,
    tsum_dual_eq L (dual_of L hE hU) (fun x => (24 : ℂ) * 𝓕 f x + euler (𝓕 f) x),
    tsum_congr fun m : L => dual_term hE m m.2,
    (summable_origin L 24).tsum_add (summable_shell L 1 (24 * fhatRadial (Real.sqrt 2) +
      (Real.sqrt 2 : ℂ) * deriv fhatRadial (Real.sqrt 2)))] at hP
  simp only [tsum_origin, tsum_shell] at hP
  rw [shell_two_of L hE hU] at hP
  have hL := leech_euler
  have hr' : (RH.PlaneJoins.rR L 1 : ℂ) ≠ 0 := by exact_mod_cast hr
  apply mul_left_cancel₀ hr'
  push_cast at hP hL ⊢
  linear_combination hP - hL

/-! ## 7. On `A₄⁶`, and Ramanujan's `τ(2)` from the magic function -/

/-- `A₄⁶`: a Niemeier lattice with `120` roots (`RH.NiemeierClasses.latA4_6`; the count is proved, the name of its root
system was read off outside Lean). -/
abbrev latticeA46 : Submodule ℤ ℝ²⁴ := RH.NiemeierClasses.latR RH.NiemeierClasses.latA4_6

instance : DiscreteTopology latticeA46 :=
  RH.NiemeierClasses.discreteTopology_latR RH.NiemeierClasses.latA4_6_good
instance : IsZLattice ℝ latticeA46 := RH.NiemeierClasses.isZLattice_latR RH.NiemeierClasses.latA4_6_good

theorem latticeA46_roots : RH.PlaneJoins.rR latticeA46 1 = 120 := by
  rw [RH.NiemeierClasses.rR_latR, RH.NiemeierClasses.latA4_6_roots]

/-- **`f(√2) = 𝓕f(√2)`**, from Poisson summation on `A₄⁶`. -/
theorem phantom_eq : fRadial (Real.sqrt 2) = fhatRadial (Real.sqrt 2) :=
  phantom_eq_of latticeA46 (RH.NiemeierClasses.evenNormSq_latR RH.NiemeierClasses.latA4_6_good)
    (RH.NiemeierClasses.unimodular_latR RH.NiemeierClasses.latA4_6_good) (by rw [latticeA46_roots]; norm_num)

/-- **The `τ(2)` relation**, from the dilation identity on `A₄⁶`. -/
theorem tau_two_relation :
    (Real.sqrt 2 : ℂ) * deriv fRadial (Real.sqrt 2) + (Real.sqrt 2 : ℂ) * deriv fhatRadial (Real.sqrt 2) +
      24 * fhatRadial (Real.sqrt 2) + 2 * (RH.LeechLock.tau 2 : ℂ) * deriv fRadial 2 = 0 :=
  tau_two_relation_of latticeA46 (RH.NiemeierClasses.evenNormSq_latR RH.NiemeierClasses.latA4_6_good)
    (RH.NiemeierClasses.unimodular_latR RH.NiemeierClasses.latA4_6_good) (by rw [latticeA46_roots]; norm_num)

/-- **Ramanujan's `τ(2) = −24` from the magic function**: Math Inc's three values at `√2`
(`f′(√2) = −146√2/4095`, `(𝓕f)′(√2) = −5√2/117`, `𝓕f(√2) = 1/156`), the slope `f′(2) = −1/16380` from the minimal
vectors, and the `τ(2)` relation give the `q²`-coefficient of `Δ`. -/
theorem tau_two_from_magic : (RH.LeechLock.tau 2 : ℂ) = -24 := by
  have h := tau_two_relation
  rw [fRadial_hasDerivAt_sqrtTwo.deriv, fhatRadial_hasDerivAt_sqrtTwo.deriv, fhatRadial_sqrtTwo,
    slope_from_kissing] at h
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast at h
  linear_combination (-8190 : ℂ) * h - 642 * hs

end RH.KissingSlope
