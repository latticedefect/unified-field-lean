-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/B/Eigen/PermJ12Regularity.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Eigen.Prelude  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.Eigen.Prelude`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.Domains.WedgeSet  -- PORT: was `public import SpherePacking.Basic.Domains.WedgeSet`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Defs.PsiSlash  -- PORT: was `import SpherePacking.Dim24.MagicFunction.B.Defs.PsiSlash`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.PermJ12Tendsto  -- PORT: was `import SpherePacking.Contour.PermJ12Tendsto`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Regularity for the contour deformation of `perm_J₁_J₂`

We follow the Poincaré-lemma based contour deformation from the dim-8 argument. The key analytic
input is that `Ψ₁' r` is holomorphic on the upper half-plane and tends to `0` at the cusp `1`
within `closure wedgeSet`.

## Main statements
* `differentiableOn_Ψ₁'_upper`
* `tendsto_Ψ₁'_one_within_closure_wedgeSet`
-/

namespace SpherePacking.Dim24.BFourier
open Filter _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Topology UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section


section PermJ12

/-- Holomorphy of `Ψ₁' r` on the upper half-plane. -/
lemma differentiableOn_Ψ₁'_upper (r : ℝ) :  -- PORT: dropped `public`
    DifferentiableOn ℂ (Ψ₁' r) UpperHalfPlane.upperHalfPlaneSet := by
  simpa [Ψ₁'] using!  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
    (SpherePacking.Contour.differentiableOn_mul_cexp_pi_I_mul_real
      (s := UpperHalfPlane.upperHalfPlaneSet) (ψ := ψT')
      (hψ := SpherePacking.Dim24.differentiableOn_ψT'_upper) (r := r))

open UpperHalfPlane Complex ModularGroup MatrixGroups ModularForm SlashAction Matrix _root_.UpperHalfPlane _root_.Complex _root_.ModularGroup _root_.ModularForm _root_.Matrix  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Real ModularForm MatrixGroups _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

lemma ψS_slash_STS :
    (ψS ∣[-10] (ModularGroup.S * ModularGroup.T * ModularGroup.S)) = -ψT := by
  have hmul :
      (ψS ∣[-10] (ModularGroup.S * ModularGroup.T * ModularGroup.S)) =
        (ψS ∣[-10] (ModularGroup.S * ModularGroup.T)) ∣[-10] ModularGroup.S := by
    simpa [mul_assoc] using
      (SlashAction.slash_mul (-10 : ℤ) (ModularGroup.S * ModularGroup.T) ModularGroup.S ψS)
  calc
    (ψS ∣[-10] (ModularGroup.S * ModularGroup.T * ModularGroup.S))
        = (ψS ∣[-10] (ModularGroup.S * ModularGroup.T)) ∣[-10] ModularGroup.S := hmul
    _ = (ψT ∣[-10] ModularGroup.S) := by
        simpa using congrArg (fun f : ℍ → ℂ => f ∣[-10] ModularGroup.S) PsiSlash.ψS_slash_ST
    _ = -ψT := by
        simpa using (SpherePacking.Dim24.ψT_S_action)

/-- `Ψ₁' r` tends to `0` at the cusp `1` within `closure wedgeSet`. -/
lemma tendsto_Ψ₁'_one_within_closure_wedgeSet (r : ℝ) :  -- PORT: dropped `public`
    Tendsto (Ψ₁' r) (𝓝[closure wedgeSet] (1 : ℂ)) (𝓝 0) := by
  -- This is a special case of the common ForMathlib lemma.
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ModularGroup.S * ModularGroup.T * ModularGroup.S
  -- Define the action explicitly with a fixed codomain.
  let gAct : ℍ → ℍ :=
    fun zH =>
      HSMul.hSMul (α := Matrix.SpecialLinearGroup (Fin 2) ℤ) (β := ℍ) (γ := ℍ) g zH
  have hg :
      g =
        ⟨!![-1, 0; 1, -1], by
          norm_num [Matrix.det_fin_two_of]⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl  -- PORT: was `simp [g, ModularGroup.S, ModularGroup.T]`, which no longer multiplies the matrices (v4.33.1)
  have hψT' :
      ∀ {z : ℂ} (hz : 0 < z.im),
        ψT' z =
          -ψS (gAct (⟨z, hz⟩ : ℍ)) * (z - 1) ^ (10 : ℕ) := by
    intro z hz
    let zH : ℍ := ⟨z, hz⟩
    have hrel0 := congrArg (fun F : ℍ → ℂ => F zH) ψS_slash_STS
    have hrel : (ψS ∣[(-10 : ℤ)] g) zH = -ψT zH := by
      simpa [g] using hrel0
    have hdenom : UpperHalfPlane.denom g zH = (z : ℂ) - 1 := by
      have hcalc : UpperHalfPlane.denom g zH = (z : ℂ) + (-1 : ℂ) := by
        rw [ModularGroup.denom_apply, hg]; simp [zH]  -- PORT: was `simp [UpperHalfPlane.denom, hg, zH]` (the `SpecialLinearGroup.map` coercion no longer simplifies)
      simpa [sub_eq_add_neg] using hcalc
    have h1 :
        ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (10 : ℤ) = -ψT zH := by
      simpa [ModularForm.SL_slash_apply, gAct] using hrel
    have h2 : ψT zH = -ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (10 : ℤ) := by
      simpa [neg_mul, mul_assoc] using (congrArg Neg.neg h1).symm
    calc
      ψT' z = ψT zH := by simp [ψT', hz, zH]
      _ = -ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (10 : ℤ) := h2
      _ = -ψS (gAct zH) * ((z : ℂ) - 1) ^ (10 : ℤ) := by
            simp [hdenom]
      _ = -ψS (gAct zH) * (z - 1) ^ (10 : ℕ) := by
            simpa using
              congrArg (fun t : ℂ => -ψS (gAct zH) * t) (zpow_ofNat (z - 1) 10)
  have hgAct_im :
      ∀ {z : ℂ} (hz : 0 < z.im),
        (gAct (⟨z, hz⟩ : ℍ)).im = z.im / Complex.normSq (z - 1) := by
    intro z hz
    let zH : ℍ := ⟨z, hz⟩
    have hdenom : UpperHalfPlane.denom g zH = (z : ℂ) - 1 := by
      have hcalc : UpperHalfPlane.denom g zH = (z : ℂ) + (-1 : ℂ) := by
        rw [ModularGroup.denom_apply, hg]; simp [zH]  -- PORT: was `simp [UpperHalfPlane.denom, hg, zH]` (the `SpecialLinearGroup.map` coercion no longer simplifies)
      simpa [sub_eq_add_neg] using hcalc
    have him :
        (gAct zH).im = z.im / Complex.normSq (UpperHalfPlane.denom g zH) := by
      simpa [gAct] using! (ModularGroup.im_smul_eq_div_normSq (g := g) (z := zH))  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
    simpa [hdenom] using him
  simpa using
    (SpherePacking.Contour.tendsto_Ψ₁'_one_within_closure_wedgeSet_of
      (h := ({
        hk := by decide
        Ψ₁'_eq := by intro r z; simp [Ψ₁']
        ψT'_one := by simp [ψT']
        tendsto_ψS_atImInfty := tendsto_ψS_atImInfty
        gAct_im := hgAct_im
        ψT'_eq_neg_ψS_mul := hψT'
        mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one :=
          mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one
        closure_wedgeSet_subset_abs_re_sub_one_le_im := by
          intro z hz
          simpa using (closure_wedgeSet_subset_abs_re_sub_one_le_im hz)
      } : SpherePacking.Contour.TendstoPsiOneHypotheses wedgeSet ψS ψT' Ψ₁' gAct 10))
      (r := r))


end PermJ12


end
end SpherePacking.Dim24.BFourier

end SPPort  -- PORT: see the namespace line
