import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CylinderRow
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharStatements

/-!
# Spectrum of the row kernel and the bottom slice (`YMCentre/Toy2D/RowKernel.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §1.2 links N8, P2.

* `rowKernel_chiK` (uses (S) through `step_eigen`): `K_m χ_k = (κ_k Z_β)^m χ_k` — peel one
  coordinate (`measurePreserving_piFinSuccAbove … 0`) and use the one-plaquette eigen-identity.
* `integral_holonomy` (native): the holonomy of an independent Haar row is Haar distributed
  (`m ≥ 1`; right invariance in the first coordinate).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory

/-- Peel coordinate `0`: `∫ F dpi = ∫∫ F (Fin.cons a t) da dt`. -/
theorem integral_pi_succ {m : ℕ} (F : (Fin (m + 1) → SUN 2) → ℝ) (hF : Continuous F) :
    ∫ Z, F Z ∂(Measure.pi fun _ => sunHaar 2) =
      ∫ t : Fin m → SUN 2, ∫ a, F (Fin.cons a t) ∂(sunHaar 2)
        ∂(Measure.pi fun _ => sunHaar 2) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => sunHaar 2) 0).symm
  rw [← e.integral_comp' F]
  have hsymm : ∀ p : SUN 2 × (Fin m → SUN 2),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SUN 2) 0).symm p = Fin.cons p.1 p.2 :=
    fun p => Fin.insertNth_zero' p.1 p.2
  simp_rw [hsymm]
  have hc : Continuous fun p : SUN 2 × (Fin m → SUN 2) => F (Fin.cons p.1 p.2) :=
    hF.comp (Continuous.finCons (A := fun _ => SUN 2) continuous_fst continuous_snd)
  exact integral_prod_symm _ (integrable_of_continuous_of_compact _ hc)

variable (H : OpenSU2CharacterStatements)
include H

/-- **Row-kernel eigen-identity.** `K_m χ_k = (κ_k Z_β)^m χ_k`. -/
theorem rowKernel_chiK (β : ℝ) (k : ℕ) :
    ∀ (m : ℕ) (W : SUN 2), rowKernel m β (chiK k) W = (kappa β k * Zβ β) ^ m * chiK k W
  | 0, W => by
    simp [rowKernel, holonomy]
  | m + 1, W => by
    have hF : Continuous fun Z : Fin (m + 1) → SUN 2 =>
        (∏ x, plaqWeight β (Z x)) * chiK k (holonomy Z * W) :=
      (continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp (continuous_apply x)).mul
        ((continuous_chiK k).comp ((continuous_holonomy (m + 1)).mul continuous_const))
    rw [rowKernel, integral_pi_succ _ hF]
    have hin : ∀ t : Fin m → SUN 2,
        ∫ a, (∏ x, plaqWeight β ((Fin.cons a t : Fin (m + 1) → SUN 2) x)) *
          chiK k (holonomy (Fin.cons a t : Fin (m + 1) → SUN 2) * W) ∂(sunHaar 2) =
        (∏ x, plaqWeight β (t x)) * (kappa β k * Zβ β * chiK k (holonomy t * W)) := by
      intro t
      have e1 : ∀ a : SUN 2, (∏ x, plaqWeight β ((Fin.cons a t : Fin (m + 1) → SUN 2) x)) *
          chiK k (holonomy (Fin.cons a t : Fin (m + 1) → SUN 2) * W) =
          (∏ x, plaqWeight β (t x)) * (plaqWeight β a * chiK k (a * (holonomy t * W))) := by
        intro a
        rw [Fin.prod_univ_succ, holonomy_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [mul_assoc a]
        ring
      simp_rw [e1]
      rw [integral_const_mul, step_eigen H β k (holonomy t * W)]
    simp_rw [hin]
    have hrec := rowKernel_chiK β k m W
    rw [rowKernel] at hrec
    rw [show (fun t : Fin m → SUN 2 => (∏ x, plaqWeight β (t x)) *
        (kappa β k * Zβ β * chiK k (holonomy t * W))) = fun t =>
        (kappa β k * Zβ β) * ((∏ x, plaqWeight β (t x)) * chiK k (holonomy t * W)) by
      funext t; ring, integral_const_mul, hrec]
    ring

omit H in
/-- **Bottom slice (native).** The holonomy of a Haar row is Haar distributed. -/
theorem integral_holonomy {m : ℕ} (φ : SUN 2 → ℝ) (hφ : Continuous φ) :
    ∫ s : Fin (m + 1) → SUN 2, φ (holonomy s) ∂(Measure.pi fun _ => sunHaar 2) =
      ∫ U, φ U ∂(sunHaar 2) := by
  rw [integral_pi_succ (fun s => φ (holonomy s)) (hφ.comp (continuous_holonomy (m + 1)))]
  simp only [holonomy_succ, Fin.cons_zero, Fin.cons_succ]
  have h : ∀ t : Fin m → SUN 2, ∫ a, φ (a * holonomy t) ∂(sunHaar 2) = ∫ U, φ U ∂(sunHaar 2) :=
    fun t => integral_mul_right_eq_self φ (holonomy t)
  simp_rw [h]
  simp

end YMCentre.Toy2D
