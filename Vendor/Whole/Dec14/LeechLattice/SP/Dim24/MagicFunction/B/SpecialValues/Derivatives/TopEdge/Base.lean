-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/B/SpecialValues/Derivatives/TopEdge/Base.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.EvenU.BProfileZeros  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.EvenU.BProfileZeros`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.Derivatives.Rectangle  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.Derivatives.Rectangle`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.Derivatives.TopEdge.J6  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.Derivatives.TopEdge.J6`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Defs.PsiSPrelims  -- PORT: was `import SpherePacking.Dim24.MagicFunction.B.Defs.PsiSPrelims`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Top-edge integrals for `Bfun` and `TopEdge`

This file defines the auxiliary quantities `Bfun u` and `TopEdge u T` used in the derivative
special-value computations for `bProfile`. It also proves the rectangle identity relating `TopEdge`
to a vertical integral of `ψS'` and records the limits needed to pass to `T → ∞`.

## Main definitions
* `Bfun`
* `TopEdge`

## Main statements
* `TopEdge_sub_bottom_eq_vertical`
* `tendsto_vertical_intervalIntegral`
* `HS_eq_twoI_V`
-/

open scoped Real
open scoped Topology
open scoped UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

namespace SpherePacking.Dim24

noncomputable section

namespace SpecialValuesAux

section EvenU

open Filter intervalIntegral _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open RealIntegrals
open scoped Interval

namespace Deriv

/-- Evaluate `ψI'` on the upper half-plane by coercing to `ℍ`. -/
lemma ψI'_eq_of_im_pos (z : ℂ) (hz : 0 < z.im) :  -- PORT: dropped `public`
    ψI' z = ψI (UpperHalfPlane.mk z hz) := by
  unfold ψI'
  simp [hz]

/-- The auxiliary function `Bfun u` appearing in the special-value computations for `bProfile`. -/
def Bfun (u : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (∫ t in (0 : ℝ)..1, ψT' ((t : ℂ) + Complex.I) * expU u ((t : ℂ) + Complex.I)) +
    (Complex.I •
      ∫ (t : ℝ) in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I))

/-- Integral of `ψI' z * expU u z` along the top edge of the rectangle of height `T`. -/
def TopEdge (u T : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∫ x in (0 : ℝ)..1,
    ψI' ((x : ℂ) + (T : ℂ) * Complex.I) * expU u ((x : ℂ) + (T : ℂ) * Complex.I)

/-- Rewrite `TopEdge u T` in terms of the bottom edge and a vertical integral of `ψS'`. -/
lemma TopEdge_sub_bottom_eq_vertical (u T : ℝ) (hu : expU u 1 = 1) (hT : (1 : ℝ) ≤ T) :  -- PORT: dropped `public`
    (∫ x in (0 : ℝ)..1, ψI' ((x : ℂ) + Complex.I) * expU u ((x : ℂ) + Complex.I)) - TopEdge u T =
      (Complex.I : ℂ) • ∫ t in (1 : ℝ)..T, ψS' (t * Complex.I) * expU u (t * Complex.I) := by
  simpa [TopEdge] using (ψI_rect_integral_eq_top_sub_vertical (u := u) hu (T := T) hT)

lemma integrableOn_vertical_mul_expU (u : ℝ) (hu0 : 0 ≤ u) :
    MeasureTheory.IntegrableOn (fun t : ℝ => ψS' (t * Complex.I) * expU u (t * Complex.I))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  exact integrableOn_ψS'_mul_expU_vertical_left u hu0

/-- Limit of the vertical interval integral as `T → ∞`. -/
lemma tendsto_vertical_intervalIntegral (u : ℝ) (hu0 : 0 ≤ u) :  -- PORT: dropped `public`
    Tendsto (fun T : ℝ => ∫ t in (1 : ℝ)..T, ψS' (t * Complex.I) * expU u (t * Complex.I))
      atTop
        (𝓝
          (∫ (t : ℝ) in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I))) := by
  simpa using
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (μ := MeasureTheory.volume)
      (a := (1 : ℝ))
      (f := fun t : ℝ => ψS' (t * Complex.I) * expU u (t * Complex.I))
      (integrableOn_vertical_mul_expU (u := u) hu0)
      (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop))

/-- Relate the horizontal integral of `ψS'` on `Im z = 1` to the vertical integral on the
imaginary axis. -/
lemma HS_eq_twoI_V (u : ℝ) (hu : expU u 1 = 1) (hu0 : 0 ≤ u) :  -- PORT: dropped `public`
    (∫ t in (0 : ℝ)..1, ψS' ((t : ℂ) + Complex.I) * expU u ((t : ℂ) + Complex.I)) =
      (2 : ℂ) *
        (Complex.I •
          ∫ (t : ℝ) in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I)) := by
  have hsum : J₂' u + J₄' u + J₆' u = 0 := J₂'_J₄'_J₆'_zero_sum_of (u := u) hu hu0
  have hJ24 : J₂' u + J₄' u =
      ∫ t in (0 : ℝ)..1, ψS' ((t : ℂ) + Complex.I) * expU u ((t : ℂ) + Complex.I) :=
    J₂'_J₄_as_ψS_horizontal_of (u := u) hu
  have hJ6 : J₆' u =
      (-2 : ℂ) *
        (Complex.I •
          ∫ (t : ℝ) in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I)) :=
    J₆'_eq_vertical_Ioi (u := u)
  have hHSJ6 :
      (∫ t in (0 : ℝ)..1, ψS' ((t : ℂ) + Complex.I) * expU u ((t : ℂ) + Complex.I)) +
          J₆' u =
        0 := by
    simpa [hJ24, add_assoc] using hsum
  have hHS :
      (∫ t in (0 : ℝ)..1, ψS' ((t : ℂ) + Complex.I) * expU u ((t : ℂ) + Complex.I)) = -J₆' u :=
    eq_neg_of_add_eq_zero_left hHSJ6
  calc
    (∫ t in (0 : ℝ)..1, ψS' ((t : ℂ) + Complex.I) * expU u ((t : ℂ) + Complex.I)) = -J₆' u := hHS
    _ =
        -((-2 : ℂ) *
            (Complex.I •
              ∫ (t : ℝ) in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I))) := by
          simp [hJ6]
    _ =
        (2 : ℂ) *
          (Complex.I •
            ∫ (t : ℝ) in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I)) := by
          ring

end SpecialValuesAux.EvenU.Deriv
end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
