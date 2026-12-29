import Vendor.Whole.Dec29.ThroatNodes.LatticeLevels
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta

/-!
# LeechThroat: the throat over the Leech lattice

Tom 2026-12-29: "Leech lattice. Put the throat over Leech via its theta E4^3 − 720Δ, with 0 roots and 196560".

The Leech lattice is not Construction A of a binary code, so `LatticeLevels` did not reach it. Here it is the port's Leech lattice `Λ ⊂ ℝ²⁴`
(`RH.LeechLattice.Λ`, even and unimodular: `leech_evenNormSq`, `leech_unimodular`), and the throat's integrand `(U_a ξ₂₄)(U_b ξ₂₄)` is summed over its
points. With `s = e^{2a} + e^{2b}`:

* **`leech_throat_theta`**: the Leech throat is `K²⁴ Θ_Λ(i s)`, `K = √2 e^{(a+b)/2}`.
* **`leech_throat_poisson`**: it is `cosh(a − b)^{−12} Θ_Leech(i/s)`, and `Θ_Leech = E₄³ − 720 Δ`: the integral throat times the Leech theta function at
  the dual point. Poisson is the port's `thetaSeries_transform_S_of_even_unimodular` (Poisson summation for lattices of `ℝ²⁴`, used by name); the
  theta function is the tree's `theta_leechQ` and `lattice_theta`.
* **`leech_throat_shells`**: shell by shell, `Σ_m r_Λ(m) cosh(a − b)^{−12} e^{−2πm/s}`; **`leech_shells`**: `r_Λ = 1, 0, 196560, …`: the zero shell is
  the integral throat, there is no correction at `m = 1` (no roots), and the first correction is `196560 cosh(a − b)^{−12} e^{−4π/s}`.
* **`leech_throat_levels`**: for `a ≠ b`, level by level, `Σ_{k, m} 2¹² C(−12, k) e^{−(12 + 2k)|a − b|} · r_Λ(m) e^{−2πm/s}`.
* **`code_minus_leech`**: for every Type II code of length 24, the throat over its lattice exceeds the Leech throat by exactly
  `cosh(a − b)^{−12} r(1) Δ(i/s)`, from `theta_twentyfour` (`Θ_L = Θ_Leech + r_L(1) Δ`); **`golay_minus_leech`**: for the Golay code it is
  `48 cosh(a − b)^{−12} Δ(i/s)`.

**What it teaches.** At rank 24 every even unimodular lattice's throat is the Leech throat plus its root count times one universal correction,
`cosh(a − b)^{−12} Δ(i/s)`. The Leech lattice is the one with no roots: its throat departs from the integral throat only at the second shell, and
`196560` is how strongly. The rank enters three times as one number: the throat's exponent `12 = n/2`, the weight `12` of `E₄³ − 720Δ`, and the
weight of `Δ`.

**What it does not say.** That `Δ(i/s) > 0`, which would make the Leech throat the smallest of the rank-24 lattice throats, is not proved here. The
Golay comparison uses `golayLeech`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology Complex RH.CodeLadder RH.Thesis.Throat RH.ThroatLattice RH.LeechLattice
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular leech_evenNormSq leech_unimodular)
open scoped MatrixGroups ModularForm

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

instance leech_discrete : DiscreteTopology Λ := RH.PlaneJoins.discrete_of_even leech_evenNormSq

instance leech_zlattice : IsZLattice ℝ Λ := IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := Λ) leech_unimodular

/-- The throat's one-coordinate integrand at a real point: `(U_a ξ)(t) (U_b ξ)(t) = K e^{−π s t²}`. -/
theorem pair_eq (a b t : ℝ) : dilate a RH.Thesis.Throat.xi t * dilate b RH.Thesis.Throat.xi t = latK a b * Real.exp (-(π * latS a b) * t ^ 2) := by
  unfold dilate RH.Thesis.Throat.xi latK latS
  have e1 : -π * (Real.exp a * t) ^ 2 + -π * (Real.exp b * t) ^ 2 = -(π * (Real.exp a ^ 2 + Real.exp b ^ 2)) * t ^ 2 := by ring
  rw [← e1, Real.exp_add]
  ring

/-- **The throat's integrand at a point of `ℝ²⁴`**: `K²⁴ e^{−π s ‖z‖²}`. -/
theorem leech_integrand_eq (a b : ℝ) (z : ℝ²⁴) :
    dilateN 24 a (fun i => z i) * dilateN 24 b (fun i => z i) = latK a b ^ 24 * Real.exp (-(π * latS a b) * ‖z‖ ^ 2) := by
  unfold dilateN
  rw [← Finset.prod_mul_distrib]
  simp only [pair_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]

/-- The throat over the Leech lattice. -/
def leechThroat (a b : ℝ) : ℝ := ∑' z : Λ, dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i)

theorem thetaTerm_throat (a b : ℝ) (z : Λ) :
    thetaTerm Λ (I * (latS a b : ℂ)) z = ((Real.exp (-(π * latS a b) * ‖(z : ℝ²⁴)‖ ^ 2) : ℝ) : ℂ) := by
  rw [thetaTerm, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * (latS a b : ℂ) * ((‖(z : ℝ²⁴)‖ : ℂ) ^ 2)) * Complex.I_sq

/-- **The Leech throat is `K²⁴ Θ_Λ(i s)`.** -/
theorem leech_throat_theta (a b : ℝ) :
    HasSum (fun z : Λ => ((dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i) : ℝ) : ℂ))
      ((latK a b : ℂ) ^ 24 * thetaSeries Λ (I * (latS a b : ℂ))) := by
  have hτ : 0 < (I * (latS a b : ℂ)).im := by simpa using latS_pos a b
  refine ((summable_thetaTerm Λ hτ).hasSum.mul_left ((latK a b : ℂ) ^ 24)).congr_fun fun z => ?_
  rw [leech_integrand_eq, thetaTerm_throat]
  push_cast; ring

theorem dual_im_pos (a b : ℝ) : 0 < (I / (latS a b : ℂ)).im := by
  rw [Complex.div_ofReal_im, Complex.I_im]; exact div_pos one_pos (latS_pos a b)

/-- The dual point `i/s` of the upper half plane. -/
def dualPt (a b : ℝ) : UpperHalfPlane := ⟨I / (latS a b : ℂ), dual_im_pos a b⟩

theorem dualPt_coe (a b : ℝ) : ((dualPt a b : UpperHalfPlane) : ℂ) = I / (latS a b : ℂ) := rfl

/-- **Poisson on `Λ`**: `Θ_Λ(i s) = s^{−12} Θ_Λ(i/s)`, from the port's `S` law. -/
theorem leech_S (a b : ℝ) :
    thetaSeries Λ (I * (latS a b : ℂ)) = (((1 / latS a b) ^ 12 : ℝ) : ℂ) * thetaSeries Λ (I / (latS a b : ℂ)) := by
  have hs : (latS a b : ℂ) ≠ 0 := by exact_mod_cast (latS_pos a b).ne'
  have h := thetaSeries_transform_S_of_even_unimodular Λ leech_evenNormSq leech_unimodular (dual_im_pos a b)
  have e1 : -1 / (I / (latS a b : ℂ)) = I * (latS a b : ℂ) := by
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  have e2 : -(I / (latS a b : ℂ) * I) = ((1 / latS a b : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [e1, e2, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at h
  rw [h]
  push_cast
  ring

/-- **`Θ_Λ = Θ_Leech = E₄³ − 720 Δ`** at the dual point. -/
theorem leech_theta_dual (a b : ℝ) :
    thetaSeries Λ (I / (latS a b : ℂ)) = RH.LeechLock.ThetaLeech (dualPt a b) ∧
      thetaSeries Λ (I / (latS a b : ℂ)) =
        ModularForm.E₄ (dualPt a b) ^ 3 - 720 * ModularForm.discriminant (dualPt a b) := by
  have h1 : thetaSeries Λ (I / (latS a b : ℂ)) = RH.LeechLock.ThetaLeech (dualPt a b) := by
    have := RH.PlaneJoins.lattice_theta leech_evenNormSq leech_unimodular (dualPt a b)
    rw [RH.PlaneJoins.rR_leech_one] at this
    simpa [thetaSeriesUHP, dualPt_coe] using this
  refine ⟨h1, ?_⟩
  rw [h1, ← (RH.PlaneJoins.theta_leechQ (dualPt a b)).1]
  exact (RH.PlaneJoins.theta_leechQ (dualPt a b)).2

/-- **The Leech throat is the integral throat `cosh(a − b)^{−12}` times `Θ_Leech(i/s) = (E₄³ − 720Δ)(i/s)`.** -/
theorem leech_throat_poisson (a b : ℝ) :
    HasSum (fun z : Λ => ((dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i) : ℝ) : ℂ))
      ((((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) *
        (ModularForm.E₄ (dualPt a b) ^ 3 - 720 * ModularForm.discriminant (dualPt a b))) := by
  have hv : (latK a b : ℂ) ^ 24 * thetaSeries Λ (I * (latS a b : ℂ)) =
      (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) * thetaSeries Λ (I / (latS a b : ℂ)) := by
    rw [leech_S, ← mul_assoc]
    congr 1
    rw [← latK_sq_div, div_pow, show (24 : ℕ) = 2 * 12 by norm_num, pow_mul]
    push_cast
    ring
  rw [← (leech_theta_dual a b).2, ← hv]
  exact leech_throat_theta a b

/-! ## Shell by shell -/

/-- **The Leech shells**: `1, 0, 196560`. -/
theorem leech_shells : RH.PlaneJoins.rR Λ 0 = 1 ∧ RH.PlaneJoins.rR Λ 1 = 0 ∧ RH.PlaneJoins.rR Λ 2 = 196560 :=
  ⟨RH.PlaneJoins.rR_zero leech_evenNormSq, RH.PlaneJoins.rR_leech_one, by
    rw [← RH.PlaneJoins.rL_leechQ_eq, RH.PlaneJoins.leechQ_shell_two]⟩

/-- **Shell by shell**: the throat over `Λ` sums, and its value is `Σ_m r_Λ(m) cosh(a − b)^{−12} e^{−2πm/s}`. -/
theorem leech_throat_shells (a b : ℝ) :
    HasSum (fun z : Λ => dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i)) (leechThroat a b) ∧
      HasSum (fun m : ℕ => (Real.cosh (a - b))⁻¹ ^ 12 * ((RH.PlaneJoins.rR Λ m : ℝ) * Real.exp (-2 * π * m / latS a b)))
        (leechThroat a b) := by
  set C : ℝ := (Real.cosh (a - b))⁻¹ ^ 12 with hC
  have hq := (RH.PlaneJoins.hasSum_theta_real leech_evenNormSq leech_unimodular (dualPt a b)).mul_left (C : ℂ)
  have hq' : HasSum (fun m : ℕ => ((C * ((RH.PlaneJoins.rR Λ m : ℝ) * Real.exp (-2 * π * m / latS a b)) : ℝ) : ℂ))
      ((C : ℂ) * thetaSeries Λ (I / (latS a b : ℂ))) := by
    refine hq.congr_fun fun m => ?_
    rw [smul_eq_mul, dualPt_coe, qParam_dual]
    push_cast; ring
  obtain ⟨X, hX⟩ := Complex.summable_ofReal.1 hq'.summable
  have hXv : (X : ℂ) = (C : ℂ) * thetaSeries Λ (I / (latS a b : ℂ)) := (Complex.hasSum_ofReal.2 hX).unique hq'
  have ht : HasSum (fun z : Λ => ((dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i) : ℝ) : ℂ)) (X : ℂ) := by
    rw [hXv]
    have := leech_throat_theta a b
    rwa [leech_S, ← mul_assoc, show (latK a b : ℂ) ^ 24 * (((1 / latS a b) ^ 12 : ℝ) : ℂ) = (C : ℂ) by
      rw [hC, ← latK_sq_div, div_pow, show (24 : ℕ) = 2 * 12 by norm_num, pow_mul]; push_cast; ring] at this
  have htr := Complex.hasSum_ofReal.1 ht
  have hval : leechThroat a b = X := htr.tsum_eq
  rw [hval]
  exact ⟨htr, hX⟩

/-- **Level by level**: for `a ≠ b`, the Leech throat is `Σ_{k, m} 2¹² C(−12, k) e^{−(12 + 2k)|a − b|} · r_Λ(m) e^{−2πm/s}`. -/
theorem leech_throat_levels {a b : ℝ} (hab : a ≠ b) :
    HasSum (fun p : ℕ × ℕ =>
        (2 ^ ((12 : ℕ) : ℝ) * Ring.choose (-((12 : ℕ) : ℝ)) p.1 * Real.exp (-(((12 : ℕ) : ℝ) + 2 * p.1) * |a - b|)) *
          ((RH.PlaneJoins.rR Λ p.2 : ℝ) * Real.exp (-2 * π * p.2 / latS a b)))
      (leechThroat a b) := by
  set A : ℝ := ((12 : ℕ) : ℝ) with hA
  have hx : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hf := throat_levels_real (a := A) hx
  have hcosh : Real.cosh |a - b| ^ (-A) = (Real.cosh (a - b))⁻¹ ^ 12 := by
    rw [Real.cosh_abs, Real.rpow_neg (Real.cosh_pos _).le, hA, Real.rpow_natCast, inv_pow]
  rw [hcosh] at hf
  set C : ℝ := (Real.cosh (a - b))⁻¹ ^ 12 with hC
  have hC0 : C ≠ 0 := by rw [hC]; exact pow_ne_zero _ (inv_ne_zero (Real.cosh_pos _).ne')
  set g : ℕ → ℝ := fun m => (RH.PlaneJoins.rR Λ m : ℝ) * Real.exp (-2 * π * m / latS a b) with hg
  have hS := (leech_throat_shells a b).2
  have hgs : Summable g := by
    have := hS.summable.mul_left C⁻¹
    refine this.congr fun m => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
  have hL : leechThroat a b = C * ∑' m, g m := hS.unique (hgs.hasSum.mul_left C)
  rw [hL]
  have hg0 : ∀ m, 0 ≤ g m := fun m => by rw [hg]; positivity
  have hgn : Summable fun m => ‖g m‖ := hgs.congr fun m => by rw [Real.norm_of_nonneg (hg0 m)]
  have hu0 : 0 ≤ Real.exp (-2 * |a - b|) := (Real.exp_pos _).le
  have hu1 : Real.exp (-2 * |a - b|) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hfn : Summable fun k : ℕ => ‖2 ^ A * Ring.choose (-A) k * Real.exp (-(A + 2 * k) * |a - b|)‖ := by
    refine ((abs_binomial_summable (A := -A) hu0 hu1).mul_left ‖2 ^ A * Real.exp (-A * |a - b|)‖).congr fun k => ?_
    have e : Real.exp (-(A + 2 * k) * |a - b|) = Real.exp (-A * |a - b|) * Real.exp (-2 * |a - b|) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [e, ← norm_mul]
    congr 1; ring
  exact hf.mul hgs.hasSum (summable_mul_of_summable_norm hfn hgn)

/-! ## Every rank-24 code lattice against Leech -/

/-- **Every Type II code of length 24 against Leech**: its lattice throat exceeds the Leech throat by `cosh(a − b)^{−12} r(1) Δ(i/s)`. -/
theorem code_minus_leech {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)} (h : RH.PlaneJoins.TypeII gen 3) (a b : ℝ) :
    ((wEnum gen (thrQ a b 0) (thrQ a b 1) : ℝ) : ℂ) - (leechThroat a b : ℂ) =
      (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) * (RH.PlaneJoins.rA gen 1 : ℂ) * ModularForm.discriminant (dualPt a b) := by
  obtain ⟨R, hR⟩ := h.rinv
  have hcode : (((Real.cosh (a - b))⁻¹ ^ (4 * 3) : ℝ) : ℂ) * RH.PlaneJoins.thetaA gen (I / (latS a b : ℂ)) =
      ((wEnum gen (thrQ a b 0) (thrQ a b 1) : ℝ) : ℂ) :=
    (lattice_throat_poisson h a b).unique (Complex.hasSum_ofReal.2 (throat_lattice gen R hR a b))
  have hleech : (leechThroat a b : ℂ) = (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) *
      (ModularForm.E₄ (dualPt a b) ^ 3 - 720 * ModularForm.discriminant (dualPt a b)) :=
    (Complex.hasSum_ofReal.2 (leech_throat_shells a b).1).unique (leech_throat_poisson a b)
  have h24 := RH.PlaneJoins.theta_twentyfour h (dualPt a b)
  rw [← (leech_theta_dual a b).1, (leech_theta_dual a b).2] at h24
  rw [← hcode, hleech, show (4 * 3 : ℕ) = 12 by norm_num, ← dualPt_coe, h24]
  ring

/-- **Golay against Leech**: `48 cosh(a − b)^{−12} Δ(i/s)`, the 48 roots. -/
theorem golay_minus_leech (a b : ℝ) :
    ((wEnum golayLeech (thrQ a b 0) (thrQ a b 1) : ℝ) : ℂ) - (leechThroat a b : ℂ) =
      (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) * 48 * ModularForm.discriminant (dualPt a b) := by
  rw [code_minus_leech RH.PlaneJoins.typeII_golay, RH.PlaneJoins.roots_twentyfour.1]
  push_cast; ring

end RH.ThroatNodes
