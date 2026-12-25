-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/b/Eigenfunction/PermJ12Regularity.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ2  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ2`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12Defs  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.Domains.WedgeSet  -- PORT: was `public import SpherePacking.Basic.Domains.WedgeSet`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.PsiBounds  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.PsiBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.PermJ12Tendsto  -- PORT: was `import SpherePacking.Contour.PermJ12Tendsto`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Regularity and contour deformation for `perm_J₁_J₂`

This file packages the analytic input for the Poincare-lemma based contour deformation used in
the `b`-side permutation argument: holomorphicity of `ψT'` and `Ψ₁'`, and vanishing of `Ψ₁'` at the
cusp `1` within `closure wedgeSet`.

## Main statements
* `differentiableOn_ψT'_upper`
* `differentiableOn_Ψ₁'_upper`
* `tendsto_Ψ₁'_one_within_closure_wedgeSet`
-/

namespace MagicFunction.b.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology

open MagicFunction.b.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open SpherePacking

section Integral_Permutations

open scoped Real

open Set Complex Real MeasureTheory MagicFunction.Parametrisations intervalIntegral _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)


section PermJ12

open MeasureTheory Set Complex Real _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open Filter _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval

open scoped ModularForm _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)


/-- Holomorphicity of `ψT` when viewed as a complex function on the upper half-plane. -/
lemma differentiableOn_ψT_ofComplex :  -- PORT: dropped `public`
    DifferentiableOn ℂ (fun z : ℂ => ψT (UpperHalfPlane.ofComplex z))
      UpperHalfPlane.upperHalfPlaneSet := by
  -- Get differentiability of `H₂,H₃,H₄` from their manifold differentiability.
  have hH2 :
      DifferentiableOn ℂ (fun z : ℂ => H₂ (UpperHalfPlane.ofComplex z))
        UpperHalfPlane.upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff (f := H₂)).1 mdifferentiable_H₂
  have hH3 :
      DifferentiableOn ℂ (fun z : ℂ => H₃ (UpperHalfPlane.ofComplex z))
        UpperHalfPlane.upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff (f := H₃)).1 mdifferentiable_H₃
  have hH4 :
      DifferentiableOn ℂ (fun z : ℂ => H₄ (UpperHalfPlane.ofComplex z))
        UpperHalfPlane.upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff (f := H₄)).1 mdifferentiable_H₄
  have hterm1 :
      DifferentiableOn ℂ
        (fun z : ℂ =>
          (H₃ (UpperHalfPlane.ofComplex z) + H₄ (UpperHalfPlane.ofComplex z)) /
            (H₂ (UpperHalfPlane.ofComplex z)) ^ (2 : ℕ))
        UpperHalfPlane.upperHalfPlaneSet :=
    (hH3.add hH4).div (hH2.pow 2) fun z _ => pow_ne_zero 2 (H₂_ne_zero (UpperHalfPlane.ofComplex z))
  have hterm2 :
      DifferentiableOn ℂ
        (fun z : ℂ =>
          (H₂ (UpperHalfPlane.ofComplex z) + H₃ (UpperHalfPlane.ofComplex z)) /
            (H₄ (UpperHalfPlane.ofComplex z)) ^ (2 : ℕ))
        UpperHalfPlane.upperHalfPlaneSet :=
    (hH2.add hH3).div (hH4.pow 2) fun z _ => pow_ne_zero 2 (H₄_ne_zero (UpperHalfPlane.ofComplex z))
  have hExpr :
      DifferentiableOn ℂ
        (fun z : ℂ =>
          (128 : ℂ) *
            (((H₃ (UpperHalfPlane.ofComplex z) + H₄ (UpperHalfPlane.ofComplex z)) /
                    (H₂ (UpperHalfPlane.ofComplex z)) ^ (2 : ℕ)) +
              ((H₂ (UpperHalfPlane.ofComplex z) + H₃ (UpperHalfPlane.ofComplex z)) /
                    (H₄ (UpperHalfPlane.ofComplex z)) ^ (2 : ℕ))))
        UpperHalfPlane.upperHalfPlaneSet := by
    simpa [mul_assoc] using (DifferentiableOn.const_mul (hterm1.add hterm2) (128 : ℂ))
  refine hExpr.congr ?_
  intro z hz
  have hψ :=
    congrArg (fun f : UpperHalfPlane → ℂ => f (UpperHalfPlane.ofComplex z)) ψT_eq
  assumption

/-- Holomorphicity of `ψT'` on the upper half-plane. -/
lemma differentiableOn_ψT'_upper :  -- PORT: dropped `public`
    DifferentiableOn ℂ ψT' UpperHalfPlane.upperHalfPlaneSet := by
  refine (differentiableOn_ψT_ofComplex).congr fun z hz => ?_
  have hz' : 0 < z.im := by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz
  simp [ψT', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- Holomorphicity of `Ψ₁' r` on the upper half-plane. -/
lemma differentiableOn_Ψ₁'_upper (r : ℝ) :  -- PORT: dropped `public`
    DifferentiableOn ℂ (Ψ₁' r) UpperHalfPlane.upperHalfPlaneSet := by
  simpa [Ψ₁'] using! SpherePacking.Contour.differentiableOn_mul_cexp_pi_I_mul_real
    (s := UpperHalfPlane.upperHalfPlaneSet) (ψ := ψT') (hψ := differentiableOn_ψT'_upper) (r := r)

open UpperHalfPlane Complex ModularGroup MatrixGroups SlashAction Matrix _root_.UpperHalfPlane _root_.Complex _root_.ModularGroup _root_.Matrix  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm hiding E₄ E₆  -- PORT: was `open ModularForm hiding E₄ E₆`; Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`
open ModularForm  -- PORT: and the port's own `ModularForm`
open scoped Real ModularForm MatrixGroups _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- `Ψ₁' r` tends to `0` at the cusp `1` when restricted to `closure wedgeSet`. -/
lemma tendsto_Ψ₁'_one_within_closure_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    Tendsto (Ψ₁' r) (𝓝[closure wedgeSet] (1 : ℂ)) (𝓝 0) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ModularGroup.S * ModularGroup.T * ModularGroup.S
  let gAct : UpperHalfPlane → UpperHalfPlane :=
    fun zH =>
      HSMul.hSMul (α := Matrix.SpecialLinearGroup (Fin 2) ℤ) (β := UpperHalfPlane)
        (γ := UpperHalfPlane) g zH
  have hg :
      g =
        ⟨!![-1, 0; 1, -1], by
          norm_num [Matrix.det_fin_two_of]⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hgAct_im :
      ∀ {z : ℂ} (hz : 0 < z.im),
        (gAct (⟨z, hz⟩ : UpperHalfPlane)).im = z.im / Complex.normSq (z - 1) := by
    intro z hz
    let zH : UpperHalfPlane := ⟨z, hz⟩
    have him :
        (gAct zH).im = z.im / Complex.normSq (UpperHalfPlane.denom g zH) := by
      simpa [gAct, zH] using (ModularGroup.im_smul_eq_div_normSq (g := g) (z := zH))
    have hdenom : UpperHalfPlane.denom g zH = (z : ℂ) - 1 := by
      have hcalc : UpperHalfPlane.denom g zH = (z : ℂ) + (-1 : ℂ) := by
        have hgm : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 1, -1] := congrArg Subtype.val hg
        rw [ModularGroup.denom_apply, hgm]
        simp [zH]
      simpa [sub_eq_add_neg] using hcalc
    simpa [hdenom] using him
  have hψT' :
      ∀ {z : ℂ} (hz : 0 < z.im),
        ψT' z = -ψS (gAct (⟨z, hz⟩ : UpperHalfPlane)) * (z - 1) ^ (2 : ℕ) := by
    intro z hz
    let zH : UpperHalfPlane := ⟨z, hz⟩
    have hrel0 := congrArg (fun F : UpperHalfPlane → ℂ => F zH) ψS_slash_STS
    have hrel : (ψS ∣[(-2 : ℤ)] g) zH = -ψT zH := by
      simpa [g] using hrel0
    have hdenom : UpperHalfPlane.denom g zH = (z : ℂ) - 1 := by
      have hcalc : UpperHalfPlane.denom g zH = (z : ℂ) + (-1 : ℂ) := by
        have hgm : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 1, -1] := congrArg Subtype.val hg
        rw [ModularGroup.denom_apply, hgm]
        simp [zH]
      simpa [sub_eq_add_neg] using hcalc
    have h1 :
        ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (2 : ℤ) = -ψT zH := by
      simpa [ModularForm.SL_slash_apply, gAct] using hrel
    have h2 : ψT zH = -ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (2 : ℤ) := by
      simpa [neg_mul, mul_assoc] using (congrArg Neg.neg h1).symm
    calc
      ψT' z = ψT zH := by simp [ψT', hz, zH]
      _ = -ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (2 : ℤ) := h2
      _ = -ψS (gAct zH) * ((z : ℂ) - 1) ^ (2 : ℤ) := by
            simp [hdenom]
      _ = -ψS (gAct zH) * (z - 1) ^ (2 : ℕ) := by
            simpa using
              congrArg (fun t : ℂ => -ψS (gAct zH) * t) (zpow_ofNat (z - 1) 2)
  simpa using
    (SpherePacking.Contour.tendsto_Ψ₁'_one_within_closure_wedgeSet_of
      (h := ({
        hk := by decide
        Ψ₁'_eq := by intro r z; rfl
        ψT'_one := by simp [ψT']
        tendsto_ψS_atImInfty := MagicFunction.b.PsiBounds.tendsto_ψS_atImInfty
        gAct_im := hgAct_im
        ψT'_eq_neg_ψS_mul := hψT'
        mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one :=
          mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one
        closure_wedgeSet_subset_abs_re_sub_one_le_im := by
          intro z hz
          simpa using (closure_wedgeSet_subset_abs_re_sub_one_le_im (a := z) hz)
      } : SpherePacking.Contour.TendstoPsiOneHypotheses wedgeSet ψS ψT' Ψ₁' gAct 2))
      (r := r))

end Integral_Permutations.PermJ12
end

end MagicFunction.b.Fourier

end SPPort  -- PORT: see the namespace line
