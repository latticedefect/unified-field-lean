import Vendor.Whole.Dec22.YangMillsTheta.GenusGlue

/-!
# A row of the cylinder is a disc

`YMCentre.Toy2D.rowKernel m β g W = ∫ ∏ₓ w(Zₓ) g(hol Z · W) dZ` integrates `m` plaquette weights against a function of
their ordered product; `RH.YangMillsTheta.disc β n` glues `n + 1` plaquettes one link at a time.

* `rowKernel_eq_disc`: `rowKernel (m + 1) β g W = ∫ disc β m U · g(U W) dU` for continuous `g` and `β > 0`.

Why it is here: the row kernel is what one time step of the Wilson cylinder integrates to (`YMCentre.Toy2D.integral_row`),
and the disc is the piece from which `RH.YangMillsTheta.surface` builds the surfaces of every genus, so the cylinder's
rows and the glued surfaces are one object.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoDTransfer

open MeasureTheory StatementsV3 YMCentre.Toy2D

/-- **A row of `m + 1` plaquettes is the disc of `m + 1` plaquettes**: `rowKernel (m + 1) β g W = ∫ disc β m U · g(U W)`. -/
theorem rowKernel_eq_disc {β : ℝ} (hβ : 0 < β) :
    ∀ (m : ℕ) {g : SUN 2 → ℝ} (_ : Continuous g) (W : SUN 2),
      rowKernel (m + 1) β g W = ∫ U, RH.YangMillsTheta.disc β m U * g (U * W) ∂sunHaar 2
  | 0, g, hg, W => by
    have hF : Continuous fun Z : Fin 1 → SUN 2 => (∏ x, plaqWeight β (Z x)) * g (holonomy Z * W) :=
      (continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp (continuous_apply x)).mul
        (hg.comp ((continuous_holonomy 1).mul continuous_const))
    rw [rowKernel, integral_pi_succ _ hF]
    have h : ∀ t : Fin 0 → SUN 2, ∫ a, (∏ x, plaqWeight β ((Fin.cons a t : Fin 1 → SUN 2) x)) *
        g (holonomy (Fin.cons a t : Fin 1 → SUN 2) * W) ∂sunHaar 2 =
          ∫ U, RH.YangMillsTheta.disc β 0 U * g (U * W) ∂sunHaar 2 := fun t => by
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      have hh : holonomy (Fin.cons a t : Fin 1 → SUN 2) = a := by
        rw [holonomy_succ]
        simp [holonomy]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.cons_zero, hh]
      rfl
    simp only [h, integral_const, probReal_univ, one_smul]
  | m + 1, g, hg, W => by
    have hF : Continuous fun Z : Fin (m + 2) → SUN 2 => (∏ x, plaqWeight β (Z x)) * g (holonomy Z * W) :=
      (continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp (continuous_apply x)).mul
        (hg.comp ((continuous_holonomy (m + 2)).mul continuous_const))
    have hGc : Continuous fun V : SUN 2 => ∫ a, plaqWeight β a * g (V * a * W) ∂sunHaar 2 := by
      have h := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (s := Set.univ)
        (f := fun (V a : SUN 2) => plaqWeight β a * g (V * a * W))
        (((continuous_plaqWeight β).comp continuous_snd).mul
          (hg.comp ((continuous_fst.mul continuous_snd).mul continuous_const))) isCompact_univ
      simpa using h
    have hD := (RH.YangMillsTheta.disc_series hβ m).continuous
    -- integrate the last plaquette
    have h1 : rowKernel (m + 2) β g W =
        rowKernel (m + 1) β (fun V => ∫ a, plaqWeight β a * g (V * a * W) ∂sunHaar 2) 1 := by
      rw [rowKernel, integral_pi_snoc _ hF, rowKernel]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      dsimp only
      rw [Fin.prod_univ_castSucc, holonomy_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc, mul_one]
      ring
    -- the last plaquette glued to the disc along one link
    have h2 : ∀ U : SUN 2, ∫ a, plaqWeight β a * g (U * 1 * a * W) ∂sunHaar 2 =
        ∫ V, plaqWeight β (U⁻¹ * V) * g (V * W) ∂sunHaar 2 := fun U => by
      rw [← integral_mul_left_eq_self (μ := sunHaar 2) (fun V => plaqWeight β (U⁻¹ * V) * g (V * W)) U]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      simp only [inv_mul_cancel_left, mul_one]
    have hc : Continuous fun p : SUN 2 × SUN 2 =>
        RH.YangMillsTheta.disc β m p.1 * (plaqWeight β (p.1⁻¹ * p.2) * g (p.2 * W)) :=
      (hD.comp continuous_fst).mul (((continuous_plaqWeight β).comp (continuous_fst.inv.mul continuous_snd)).mul
        (hg.comp (continuous_snd.mul continuous_const)))
    have hint : Integrable (Function.uncurry fun U V : SUN 2 =>
        RH.YangMillsTheta.disc β m U * (plaqWeight β (U⁻¹ * V) * g (V * W))) ((sunHaar 2).prod (sunHaar 2)) :=
      integrable_of_continuous_of_compact _ hc
    rw [h1, rowKernel_eq_disc hβ m hGc 1]
    simp only [h2]
    calc ∫ U, RH.YangMillsTheta.disc β m U * ∫ V, plaqWeight β (U⁻¹ * V) * g (V * W) ∂sunHaar 2 ∂sunHaar 2
        = ∫ U, ∫ V, RH.YangMillsTheta.disc β m U * (plaqWeight β (U⁻¹ * V) * g (V * W)) ∂sunHaar 2 ∂sunHaar 2 := by
          simp only [integral_const_mul]
      _ = ∫ V, ∫ U, RH.YangMillsTheta.disc β m U * (plaqWeight β (U⁻¹ * V) * g (V * W)) ∂sunHaar 2 ∂sunHaar 2 :=
          integral_integral_swap hint
      _ = ∫ V, RH.YangMillsTheta.disc β (m + 1) V * g (V * W) ∂sunHaar 2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
          show _ = (∫ U, RH.YangMillsTheta.disc β m U * plaqWeight β (U⁻¹ * V) ∂sunHaar 2) * g (V * W)
          rw [← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)

end RH.TwoDTransfer
