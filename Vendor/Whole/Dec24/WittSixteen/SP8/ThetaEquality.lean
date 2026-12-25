-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaEquality.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITT8: rank-8 copy of the `SP16/` file of the same name (`ℝ¹⁶ → ℝ⁸`, namespace `Dim16 → Rank8`, weight `8 → 4`), for `Vendor/Whole/Dec24/WittSixteen/ThetaEight.lean`; the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.SP8.ThetaMF  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ThetaMF`
import Vendor.Whole.Dec24.WittSixteen.SP8.LatticeInvariants  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.LatticeInvariants`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.Delta.ImagAxis  -- PORT: was `public import SpherePacking.ModularForms.Delta.ImagAxis`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.DimensionFormulas  -- PORT: was `public import SpherePacking.ModularForms.DimensionFormulas`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.QExpansionLemmas.QExpansionAlgebra  -- PORT: was `public import SpherePacking.ModularForms.QExpansionLemmas.QExpansionAlgebra`
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic`
import Mathlib.MeasureTheory.Integral.DominatedConvergence  -- PORT: was `public import Mathlib.MeasureTheory.Integral.DominatedConvergence`
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus  -- PORT: was `public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
import Mathlib.Topology.Order.Compact  -- PORT: was `public import Mathlib.Topology.Order.Compact`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# `q`-expansion coefficients of the theta series, rank 8

WITT16: the integral machinery of the dimension-24 file (`qParamPowInvMulThetaTerm`, the term-by-term integrals, the
constant term `qExpansion_coeff_zero_thetaSeries`), at rank 8 and weight 4. The Leech and rootless sections of the
original are not copied.
-/


namespace SpherePacking.Rank8.Uniqueness.RigidityClassify
noncomputable section

open scoped RealInnerProductSpace

open Complex UpperHalfPlane _root_.Complex _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

namespace NiemeierRootless

open MeasureTheory
open TopologicalSpace
open scoped CongruenceSubgroup MatrixGroups ModularForm _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped BigOperators
open ModularFormClass

variable (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The real number `1` is a strict period for the level-1 congruence subgroup. -/
lemma one_mem_strictPeriods_Gamma1 :  -- PORT: dropped `public`
    (1 : ℝ) ∈ (Γ(1) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

/-- Convenience lemma: `0 < (1 : ℝ)`. -/
lemma zero_lt_one_real : (0 : ℝ) < (1 : ℝ) := by norm_num  -- PORT: dropped `public`

/-- The point `u + I` lies in the upper half-plane for all real `u`. -/
lemma im_add_I_pos (u : ℝ) : 0 < ((u + (Complex.I : ℂ)) : ℂ).im := by simp  -- PORT: dropped `public`

/-- The `q`-parameter on the horizontal line `u + I` has constant norm `exp (-2π)`. -/
lemma norm_qParam_add_I (u : ℝ) :  -- PORT: dropped `public`
    ‖Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I)‖ = Real.exp (-2 * Real.pi) := by
  simp [Function.Periodic.norm_qParam]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Along the line `u + I`, the norm of `thetaTerm` depends only on the imaginary part. -/
lemma norm_thetaTerm_add_I (u : ℝ) (z : L) :  -- PORT: dropped `public`
    ‖thetaTerm L ((u : ℂ) + Complex.I) z‖ = ‖thetaTerm L (Complex.I : ℂ) z‖ := by
  simp [norm_thetaTerm]

/-- Continuity of `qParam` on the line `u + I`. -/
lemma continuous_qParam_add_I :  -- PORT: dropped `public`
    Continuous fun u : ℝ => Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) := by
  dsimp [Function.Periodic.qParam]
  fun_prop

/-- The `q`-parameter does not vanish on the line `u + I`. -/
lemma qParam_ne_zero_add_I (u : ℝ) :  -- PORT: dropped `public`
    Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ≠ 0 := by
  simp [Function.Periodic.qParam]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Continuity of `thetaTerm` on the line `u + I`. -/
lemma continuous_thetaTerm_add_I (z : L) :  -- PORT: dropped `public`
    Continuous fun u : ℝ => thetaTerm L ((u : ℂ) + Complex.I) z := by
  dsimp [thetaTerm]
  fun_prop

/-- The continuous integrand `u ↦ q(u+I)^{-n} * thetaTerm L (u+I) z`. -/
abbrev qParamPowInvMulThetaTerm (n : ℕ) (z : L) : C(ℝ, ℂ) :=  -- PORT: dropped `public`
  ContinuousMap.mk
    (fun u : ℝ =>
      (Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹ *
        thetaTerm L ((u : ℂ) + Complex.I) z)
    (by
      have hne_pow :
          ∀ u : ℝ,
            Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n ≠ 0 := by
        intro u
        exact pow_ne_zero n (qParam_ne_zero_add_I (u := u))
      have hcont_pow :
          Continuous fun u : ℝ =>
            Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n :=
        (continuous_qParam_add_I.pow _)
      have hcont_inv :
          Continuous fun u : ℝ =>
            (Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹ :=
        hcont_pow.inv₀ hne_pow
      have hcont_theta : Continuous fun u : ℝ => thetaTerm L ((u : ℂ) + Complex.I) z :=
        continuous_thetaTerm_add_I (L := L) z
      exact hcont_inv.mul hcont_theta)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Evaluation lemma for `qParamPowInvMulThetaTerm`. -/
@[simp]
lemma qParamPowInvMulThetaTerm_apply (n : ℕ) (z : L) (u : ℝ) :  -- PORT: dropped `public`
    qParamPowInvMulThetaTerm (L := L) n z u =
      (Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹ *
        thetaTerm L ((u : ℂ) + Complex.I) z :=
  rfl

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Rewrite `qParam^{-n} * thetaTerm` as a single complex exponential under `‖z‖^2 = 2m`. -/
lemma qParamPowInvMulThetaTerm_fun_eq_exp (n : ℕ) (z : L) (m : ℕ)  -- PORT: dropped `public`
    (hm : ‖(z : ℝ⁸)‖ ^ 2 = (2 : ℝ) * m) :
    (fun u : ℝ =>
        (Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹ *
          thetaTerm L ((u : ℂ) + Complex.I) z) =
      fun u : ℝ =>
        Complex.exp
          ((((m : ℂ) - n) * ((2 * (Real.pi : ℝ)) * Complex.I)) * ((u : ℂ) + Complex.I)) := by
  funext u
  set ξ : ℂ := (u : ℂ) + Complex.I
  have hmC : ((‖(z : ℝ⁸)‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) * (m : ℂ) := by
    exact_mod_cast hm
  let T : ℂ := ((2 * (Real.pi : ℝ)) * Complex.I)
  have hq : Function.Periodic.qParam (1 : ℝ) ξ = Complex.exp (T * ξ) := by
    simp [Function.Periodic.qParam, T, ξ, mul_assoc, div_one]
  have hqpow : Function.Periodic.qParam (1 : ℝ) ξ ^ n = Complex.exp ((n : ℕ) * (T * ξ)) := by
    calc
      Function.Periodic.qParam (1 : ℝ) ξ ^ n = (Complex.exp (T * ξ)) ^ n := by simp [hq]
      _ = Complex.exp ((n : ℕ) * (T * ξ)) := by
        simpa using (Complex.exp_nat_mul (T * ξ) n).symm
  have hqinv :
      (Function.Periodic.qParam (1 : ℝ) ξ ^ n)⁻¹ = Complex.exp (-((n : ℕ) * (T * ξ))) := by
    rw [hqpow]
    simpa using (Complex.exp_neg ((n : ℕ) * (T * ξ))).symm
  have hθ : thetaTerm L ξ z = Complex.exp ((m : ℂ) * T * ξ) := by
    dsimp [thetaTerm, T]
    simp [hmC, ξ, mul_assoc, mul_left_comm, mul_comm]
  calc
    (Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹ *
        thetaTerm L ((u : ℂ) + Complex.I) z
        =
        (Function.Periodic.qParam (1 : ℝ) ξ ^ n)⁻¹ * thetaTerm L ξ z := by
          simp [ξ]
    _ = Complex.exp (-((n : ℕ) * (T * ξ))) * Complex.exp ((m : ℂ) * T * ξ) := by
          simp [hqinv, hθ]
    _ = Complex.exp (-((n : ℕ) * (T * ξ)) + (m : ℂ) * T * ξ) := by
          simpa using
            (Complex.exp_add (-((n : ℕ) * (T * ξ))) ((m : ℂ) * T * ξ)).symm
    _ = Complex.exp (((m : ℂ) - n) * T * ξ) := by
          congr 1
          ring
    _ = Complex.exp
          ((((m : ℂ) - n) * ((2 * (Real.pi : ℝ)) * Complex.I)) * ((u : ℂ) + Complex.I)) := by
          simp [ξ, T, mul_assoc]

/-- Summability of the restricted sup norms of `qParamPowInvMulThetaTerm` on `[0,1]`. -/
lemma summable_norm_restrict_qParamPowInvMulThetaTerm (n : ℕ) :  -- PORT: dropped `public`
    Summable fun z : L =>
      ‖(qParamPowInvMulThetaTerm (L := L) n z).restrict
          (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : Compacts ℝ)‖ := by
  have hS : Summable fun z : L => thetaTerm L (Complex.I : ℂ) z :=
    summable_thetaTerm (L := L) (τ := (Complex.I : ℂ)) (by simp)
  have hSn : Summable fun z : L => ‖thetaTerm L (Complex.I : ℂ) z‖ := hS.norm
  have hSnC :
      Summable fun z : L =>
        (Real.exp (2 * (n : ℝ) * Real.pi) : ℝ) * ‖thetaTerm L (Complex.I : ℂ) z‖ :=
    hSn.mul_left (Real.exp (2 * (n : ℝ) * Real.pi) : ℝ)
  refine hSnC.of_nonneg_of_le (fun _ => by positivity) ?_
  intro z
  have hbound :
      ‖(qParamPowInvMulThetaTerm (L := L) n z).restrict
          (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : Compacts ℝ)‖
        ≤ (Real.exp (2 * (n : ℝ) * Real.pi) : ℝ) * ‖thetaTerm L (Complex.I : ℂ) z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro u
    have hq :
        ‖(Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹‖ =
          (Real.exp (2 * (n : ℝ) * Real.pi) : ℝ) := by
      have hq0 :
          ‖Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I)‖ = Real.exp (-2 * Real.pi) := by
        simpa using (norm_qParam_add_I (u := (u : ℝ)))
      have hpow :
          (Real.exp (-2 * Real.pi) : ℝ) ^ n = Real.exp ((n : ℝ) * (-2 * Real.pi)) := by
        simpa using (Real.exp_nat_mul (-2 * Real.pi) n).symm
      calc
        ‖(Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ n)⁻¹‖
            = (‖Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I)‖ ^ n)⁻¹ := by
                simp [norm_pow]
        _ = ((Real.exp (-2 * Real.pi)) ^ n)⁻¹ := by simp [hq0]
        _ = (Real.exp ((n : ℝ) * (-2 * Real.pi)))⁻¹ := by
            simpa using congrArg Inv.inv hpow
        _ = Real.exp (-((n : ℝ) * (-2 * Real.pi))) := by simp [Real.exp_neg]
        _ = (Real.exp (2 * (n : ℝ) * Real.pi) : ℝ) := by
            congr 1
            ring
    simp_all
  exact hbound

/-- Swap `tsum` and interval integral for the family `qParamPowInvMulThetaTerm`. -/
lemma intervalIntegral_tsum_intervalIntegral_qParamPowInvMulThetaTerm_eq (n : ℕ) :  -- PORT: dropped `public`
    (∫ u : ℝ in (0 : ℝ)..1, ∑' z : L, qParamPowInvMulThetaTerm (L := L) n z u) =
      ∑' z : L, ∫ u : ℝ in (0 : ℝ)..1, qParamPowInvMulThetaTerm (L := L) n z u := by
  let K : Compacts ℝ := ⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩
  let fz : L → C(ℝ, ℂ) := fun z => qParamPowInvMulThetaTerm (L := L) n z
  have hsum : Summable fun z : L => ‖(fz z).restrict K‖ := by
    simpa [fz, K] using (summable_norm_restrict_qParamPowInvMulThetaTerm (L := L) (n := n))
  exact Eq.symm (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum)

/-- The integral of `u ↦ exp(2π i k u)` over `[0,1]` is `1` if `k = 0` and `0` otherwise. -/
lemma intervalIntegral_cexp_two_pi_mul_I_int (k : ℤ) :  -- PORT: dropped `public`
    (∫ u : ℝ in (0 : ℝ)..1,
        Complex.exp (((k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)) * u)) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · let c : ℂ := (k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)
    have hc : c ≠ 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : ((2 * (Real.pi : ℝ)) : ℂ) ≠ 0 := by
        norm_cast
        nlinarith [Real.pi_pos]
      have hI : (Complex.I : ℂ) ≠ 0 := by
        exact Complex.I_ne_zero
      exact mul_ne_zero hk' (mul_ne_zero hpi hI)
    have hInt := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) (c := c) hc
    have hper : Complex.exp c = 1 :=
      exp_int_mul_two_pi_mul_I k
    have : (∫ u : ℝ in (0 : ℝ)..1, Complex.exp (c * u)) = 0 := by
      simp [hInt, hper, c]
    simpa [c, hk, if_neg hk] using this

/-- Special case of `intervalIntegral_cexp_two_pi_mul_I_int` when `k ≠ 0`. -/
lemma intervalIntegral_cexp_two_pi_mul_I_int_eq_zero_of_ne_zero {k : ℤ} (hk : k ≠ 0) :  -- PORT: dropped `public`
    (∫ u : ℝ in (0 : ℝ)..1,
        Complex.exp (((k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)) * u)) = 0 := by
  simpa [if_neg hk] using (intervalIntegral_cexp_two_pi_mul_I_int (k := k))

/-- Split `exp (A * (u + I))` as `exp (A*u) * exp (A*I)`. -/
lemma exp_mul_add_I_split (A : ℂ) :  -- PORT: dropped `public`
    (fun u : ℝ => Complex.exp (A * ((u : ℂ) + Complex.I))) =
      fun u : ℝ => Complex.exp (A * (u : ℂ)) * Complex.exp (A * Complex.I) := by
  funext u
  simp [mul_add, Complex.exp_add]

/-- If `k ≠ 0`, then integrating `exp(2π i k (u + I))` over `u ∈ [0,1]` gives `0`. -/
lemma intervalIntegral_cexp_two_pi_mul_I_int_mul_add_I_eq_zero_of_ne_zero {k : ℤ}  -- PORT: dropped `public`
    (hk : k ≠ 0) :
    (∫ u : ℝ in (0 : ℝ)..1,
        Complex.exp
          (((k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)) * ((u : ℂ) + Complex.I))) = 0 := by
  let A : ℂ := (k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)
  have hint0 :
      (∫ u : ℝ in (0 : ℝ)..1,
          Complex.exp (((k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)) * u)) = 0 :=
    intervalIntegral_cexp_two_pi_mul_I_int_eq_zero_of_ne_zero (k := k) hk
  rw [exp_mul_add_I_split (A := A)]
  calc
    (∫ u : ℝ in (0 : ℝ)..1, Complex.exp (A * (u : ℂ)) * Complex.exp (A * Complex.I)) =
        (∫ u : ℝ in (0 : ℝ)..1,
            Complex.exp (((k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)) * u)) *
          Complex.exp (A * Complex.I) := by
          simp [intervalIntegral.integral_mul_const, A, mul_assoc]
    _ = 0 := by simp [hint0]

/-- The constant term of the theta series (as a modular form) is `1`. -/
lemma qExpansion_coeff_zero_thetaSeries  -- PORT: dropped `public`
    (hEven : EvenNormSq L)
    (f : ModularForm Γ(1) (4 : ℤ)) (hf : ∀ z : ℍ, f z = thetaSeriesUHP L z) :
    (qExpansion (1 : ℝ) f).coeff 0 = (1 : ℂ) := by
  have hper := one_mem_strictPeriods_Gamma1
  have h01 := zero_lt_one_real
  have hcoeff0 :=
    ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := f) (h := (1 : ℝ)) h01 hper 0 h01
  have hcoeff := by simpa using hcoeff0
  have hτpos : ∀ u : ℝ, 0 < (u + (Complex.I : ℂ)).im := im_add_I_pos
  have hrewrite :
      (fun u : ℝ => f ⟨u + (Complex.I : ℂ), hτpos u⟩) =
        fun u : ℝ => ∑' z : L, thetaTerm L (u + (Complex.I : ℂ)) z := by
    funext u
    simp [hf, thetaSeriesUHP, thetaSeries]
  let K : Compacts ℝ := ⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩
  let fz : L → C(ℝ, ℂ) := fun z =>
    ContinuousMap.mk (fun u : ℝ => thetaTerm L (u + (Complex.I : ℂ)) z) (by
      dsimp [thetaTerm]; fun_prop)
  have hsum :
      Summable fun z : L =>
        ‖(fz z).restrict K‖ := by
    have hS : Summable fun z : L => thetaTerm L (Complex.I : ℂ) z :=
      summable_thetaTerm (L := L) (τ := (Complex.I : ℂ)) (by simp)
    have hSn : Summable fun z : L => ‖thetaTerm L (Complex.I : ℂ) z‖ := hS.norm
    refine hSn.of_nonneg_of_le (fun _ => by positivity) ?_
    intro z
    have hbound :
        ‖(fz z).restrict K‖
          ≤ ‖thetaTerm L (Complex.I : ℂ) z‖ := by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro u
      have hnorm :
          ‖thetaTerm L ((u : ℝ) + (Complex.I : ℂ)) z‖ = ‖thetaTerm L (Complex.I : ℂ) z‖ := by
        simp [norm_thetaTerm]
      have hrestrict : ‖(fz z).restrict K u‖ = ‖thetaTerm L ((u : ℝ) + (Complex.I : ℂ)) z‖ := by
        simp [fz, K]
      exact le_of_eq (hrestrict.trans hnorm)
    exact hbound
  have hswap :
      (∫ u : ℝ in (0 : ℝ)..1, ∑' z : L, thetaTerm L (u + (Complex.I : ℂ)) z) =
        ∑' z : L, ∫ u : ℝ in (0 : ℝ)..1, thetaTerm L (u + (Complex.I : ℂ)) z := by
    simpa [fz, K] using
      (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (a := (0 : ℝ)) (b := 1)
        (f := fz) hsum).symm
  have : (qExpansion (1 : ℝ) f).coeff 0 =
      ∑' z : L, ∫ u : ℝ in (0 : ℝ)..1, thetaTerm L (u + (Complex.I : ℂ)) z := by
    simpa [hrewrite, hswap] using hcoeff
  have hterm0 :
      (∫ u : ℝ in (0 : ℝ)..1, thetaTerm L (u + (Complex.I : ℂ)) (0 : L)) = (1 : ℂ) := by
    simp [thetaTerm]
  have hterm_ne (z : L) (hz : z ≠ 0) :
      (∫ u : ℝ in (0 : ℝ)..1, thetaTerm L (u + (Complex.I : ℂ)) z) = 0 := by
    rcases hEven (z : ℝ⁸) z.property with ⟨m, hm⟩
    have hm0 : m ≠ 0 := by
      intro hm0'
      have : ‖(z : ℝ⁸)‖ ^ 2 = 0 := by simpa [hm0'] using hm
      have : ‖(z : ℝ⁸)‖ = 0 := by nlinarith [this]
      exact hz (Subtype.ext (by simpa using (norm_eq_zero.mp this)))
    have hrewrite_z :
        (fun u : ℝ => thetaTerm L (u + (Complex.I : ℂ)) z) =
          fun u : ℝ =>
            Complex.exp ((m : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I) * ((u : ℂ) + Complex.I)) := by
      -- Specialize the shared rewrite lemma to `n = 0` (i.e. no `qParam` factor).
      simpa [sub_zero, pow_zero, mul_assoc] using
        (qParamPowInvMulThetaTerm_fun_eq_exp (L := L) (n := 0) (z := z) (m := m) hm)
    have :
        (∫ u : ℝ in (0 : ℝ)..1,
            Complex.exp
              ((m : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I) * ((u : ℂ) + Complex.I))) = 0 := by
      have hm0Z : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
      simpa [mul_assoc] using
        (intervalIntegral_cexp_two_pi_mul_I_int_mul_add_I_eq_zero_of_ne_zero (k := (m : ℤ)) hm0Z)
    simpa [hrewrite_z] using this
  have htsum :
      (∑' z : L, ∫ u : ℝ in (0 : ℝ)..1, thetaTerm L (u + (Complex.I : ℂ)) z) = (1 : ℂ) := by
    simpa [hterm0] using
      (tsum_eq_single (0 : L) (fun z hz => hterm_ne z hz))
  simpa [htsum] using this

end NiemeierRootless

end

end SpherePacking.Rank8.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
