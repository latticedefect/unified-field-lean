-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/SignConditions.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.BackportCancelDenoms  -- PORT: was `import SpherePacking.ForMathlib.BackportCancelDenoms`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.Defs  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IntegralA  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralA`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IntegralB  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralB`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IneqA  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqA`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IneqB  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqB`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Cohn-Elkies sign conditions for `g`

This file proves the sign conditions for `g` and its Fourier transform needed for the
Cohn-Elkies LP bound in dimension 8. These correspond to the conditions (g1) and (g2) in the
blueprint theorem `thm:g1`.

## Main statements
* `MagicFunction.g.CohnElkies.g_nonpos_of_norm_sq_ge_two`
* `MagicFunction.g.CohnElkies.fourier_g_nonneg`
-/

namespace MagicFunction.g.CohnElkies

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MeasureTheory Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

private lemma integral_Ioi_ofReal_mul_exp (u : ℝ) (f : ℝ → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Real.exp (-π * u * t)) =
      ((∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-π * u * t) : ℝ) : ℂ) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  change (∫ t : ℝ, (f t : ℂ) * Real.exp (-π * u * t) ∂ μ) =
    ((∫ t : ℝ, f t * Real.exp (-π * u * t) ∂ μ : ℝ) : ℂ)
  simpa [Complex.ofReal_mul, mul_left_comm, mul_comm, mul_assoc] using
    (integral_ofReal (μ := μ) (𝕜 := ℂ) (f := fun t : ℝ => f t * Real.exp (-π * u * t)))

lemma gRadial_re_nonpos_of_two_lt {u : ℝ} (hu : 2 < u) : (gRadial u).re ≤ 0 := by
  have hEq := gRadial_eq_integral_A (u := u) hu
  set IA : ℝ := ∫ t in Set.Ioi (0 : ℝ), A t * Real.exp (-π * u * t) with hIA
  have hIntA :
      (∫ t in Set.Ioi (0 : ℝ), (A t : ℂ) * Real.exp (-π * u * t)) = (IA : ℂ) :=
    integral_Ioi_ofReal_mul_exp u A
  have hEq' : gRadial u =
      (π / 2160 : ℂ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * (IA : ℂ) := by
    exact Eq.symm (SpherePacking.Backport.CancelDenoms.derive_trans (id (Eq.symm hIntA)) (id (Eq.symm hEq)))
  have hEqReal : gRadial u =
      (((π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IA : ℝ) : ℂ) := by
    have hcoef : (π / 2160 : ℂ) = ((π / 2160 : ℝ) : ℂ) := by
      simp
    have hEq'' := hEq'
    rw [hcoef] at hEq''
    rw [(Complex.ofReal_pow (Real.sin (π * u / 2)) (2 : ℕ)).symm] at hEq''
    rw [(Complex.ofReal_mul (π / 2160 : ℝ) ((Real.sin (π * u / 2)) ^ (2 : ℕ))).symm] at hEq''
    rw [(Complex.ofReal_mul ((π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ)) IA).symm] at hEq''
    exact hEq''
  have hRe :
      (gRadial u).re =
        (π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IA := by
    have hRe0 := congrArg Complex.re hEqReal
    assumption
  have hIntegral :
      IA ≤ 0 := by
    refine MeasureTheory.setIntegral_nonpos (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi ?_
    intro t ht
    have hA : A t ≤ 0 := le_of_lt (A_neg (t := t) ht)
    have hExp : 0 ≤ Real.exp (-π * u * t) := le_of_lt (Real.exp_pos _)
    exact mul_nonpos_of_nonpos_of_nonneg hA hExp
  -- Multiply by the nonnegative prefactor.
  have hPref :
      0 ≤ (π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) := by
    positivity
  have hProd : (π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IA ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hPref hIntegral
  exact le_of_eq_of_le hRe hProd

lemma gRadial_re_nonpos_of_two_le {u : ℝ} (hu : 2 ≤ u) : (gRadial u).re ≤ 0 := by
  have hclosed : IsClosed {u : ℝ | (gRadial u).re ≤ 0} :=
    isClosed_Iic.preimage (Complex.continuous_re.comp (SchwartzMap.continuous gRadial))
  have hsubset : Set.Ioi (2 : ℝ) ⊆ {u : ℝ | (gRadial u).re ≤ 0} :=
    fun u hu' => gRadial_re_nonpos_of_two_lt (u := u) hu'
  have : u ∈ closure (Set.Ioi (2 : ℝ)) := by simpa [closure_Ioi] using hu
  exact (hclosed.closure_subset_iff.2 hsubset) this

/-- If `‖x‖ ^ 2 ≥ 2`, then the real part of `g x` is nonpositive. -/
theorem g_nonpos_of_norm_sq_ge_two (x : ℝ⁸) (hx : 2 ≤ ‖x‖ ^ 2) : (g x).re ≤ 0 := by  -- PORT: dropped `public`
  simpa [g_apply_eq_gRadial_norm_sq] using gRadial_re_nonpos_of_two_le (u := ‖x‖ ^ 2) hx

/-- The real part of the Fourier transform `𝓕 g` is nonnegative. -/
theorem fourier_g_nonneg : ∀ x : ℝ⁸, (𝓕 g x).re ≥ 0 := by  -- PORT: dropped `public`
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : (𝓕 g (0 : ℝ⁸)) = (1 : ℂ) := by
      simpa [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe] using
        (fourier_g_zero : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g 0 = 1)
    simp [h0]
  · have hx' : 0 < ‖x‖ ^ 2 := by positivity
    set u : ℝ := ‖x‖ ^ 2 with hu
    have hEq := fourier_g_eq_integral_B (x := x) hx'
    set IB : ℝ := ∫ t in Set.Ioi (0 : ℝ), B t * Real.exp (-π * u * t) with hIB
    have hIntB :
        (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * u * t)) = (IB : ℂ) :=
      integral_Ioi_ofReal_mul_exp u B
    set s : ℝ := (π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ)
    have hEqReal : (𝓕 g x) = ((s * IB : ℝ) : ℂ) := by
      have hEq' := hEq
      rw [← hu] at hEq'
      rw [hIntB] at hEq'
      have hcoef : (π / 2160 : ℂ) = ((π / 2160 : ℝ) : ℂ) := by simp
      have hEq'' := hEq'
      rw [hcoef] at hEq''
      rw [(Complex.ofReal_pow (Real.sin (π * u / 2)) (2 : ℕ)).symm] at hEq''
      rw [(Complex.ofReal_mul (π / 2160 : ℝ) ((Real.sin (π * u / 2)) ^ (2 : ℕ))).symm] at hEq''
      simpa
    have hRe : (𝓕 g x).re = s * IB := by
      have hRe0 := congrArg Complex.re hEqReal
      assumption
    have hIntegral :
        0 ≤ IB := by
      refine MeasureTheory.setIntegral_nonneg (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi ?_
      intro t ht
      have hB : 0 ≤ B t := le_of_lt (B_pos (t := t) ht)
      have hExp : 0 ≤ Real.exp (-π * u * t) := le_of_lt (Real.exp_pos _)
      exact mul_nonneg hB hExp
    have hs : 0 ≤ s := by
      dsimp [s]
      positivity
    have hProd : 0 ≤ s * IB := mul_nonneg hs hIntegral
    exact le_of_le_of_eq hProd (id (Eq.symm hRe))

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
