import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceErasures
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceRemOff
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalFace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalOperator
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalRemOff

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink R35 R35.Face
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L] {β p : ℝ} {μ ν : Fin 4}

-- Same updated link, background and coupling on both sides. The denominator
-- in the constant is the one-group integral.
example (hL : 2 ≤ L) (hβ : 0 ≤ β) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (ρ : Fin 4) (g : SUN 2) :
    Real.exp (-wilsonAction 2 L β (linkUpdate U x ρ g)) ≤
      Real.exp (6 * β) / (∫ V, Real.exp (6 * β * halfReTr V) ∂sunHaar 2) *
        ∫ v, Real.exp (-wilsonAction 2 L β (linkUpdate U x ρ v)) ∂sunHaar 2 :=
  wilson_link_density_le hL hβ U x ρ g

example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hμν : μ ≠ ν)
    (U : LatticeConfig 2 L) :
    let f := R35.Face.density β x μ ν
    f U - erase x μ f U - erase x ν f U + erase x μ (erase x ν f) U =
      Real.exp (β * halfReTr (plaquetteHolonomy U x μ ν)) / Zβ β - 1 :=
  mixed_density hL β x hμν U

-- The raw and vacuum-subtracted readings are different. Only the fourth
-- cell can be nonzero after subtraction for this test.
example (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (p : ℝ) :
    let r := readings β x μ ν p
    r.q0 = ⟨0,0,0,0⟩ ∧ r.q12 = ⟨0,0,0,wilsonMode β 1 ^ 2⟩ ∧
    r.q2 = ⟨0,0,0,wilsonMode β 2 ^ 2⟩ ∧ r.qg = ⟨0,0,0,
      lowEnergy (sGross p) (wilsonMode β 1) (wilsonMode β 2) +
        ∑' n : ℕ, polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2⟩ :=
  cells_eq hL hβ x hμν p

example (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν)
    (hp : p = 3 ∨ p = 4) :
    let f := mixed x μ ν (R35.Face.density β x μ ν)
    Integrable (fun U => |f U| ^ p) (latticeHaar 2 L) ∧
      (∫ U, |f U| ^ p ∂latticeHaar 2 L) ^ (1 / p) ≤ (readings β x μ ν p).remOff p :=
  haar_remOff hL hβ hp x hμν

-- Integrability of the original numerator is separate from the local comparison.
example (hL : 2 ≤ L) (β : ℝ) (hp : 0 ≤ p) (x : LatticeSite L) (hμν : μ ≠ ν) :
    Integrable (fun U => |mixed x μ ν (R35.Face.density β x μ ν) U| ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) :=
  wilson_mixed_integrable hL β hp x hμν

example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L) (hμν : μ ≠ ν) :
    let f := mixed x μ ν (R35.Face.density β x μ ν)
    let r := readings β x μ ν p
    wilsonExpectation 2 L β (fun U => |f U| ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) *
        lp1c p (sGross p) 0 r.q12.off r.q2.off (r.qg.off - r.q0.off) ^ p :=
  wilson_local_remOff hL hβ hp x hμν

-- Separate operator test. The cost B must work for every background.
example (hL : 2 ≤ L) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L) (ρ : Fin 4)
    {T : LatticeConfig 2 L → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)}
    {G : LatticeConfig 2 L → GraphReadings} {a r : LatticeConfig 2 L → SUN 2 → ℝ} {B : ℝ}
    (hc : Continuous (fun W => ‖T W‖))
    (ha : ∀ W, OneCycleInput (sunHaar 2) p (sGross p)
      (G W).q0.a (G W).q12.a (G W).q2.a (G W).qg.a (a W))
    (hr : ∀ W, OneCycleInput (sunHaar 2) p (sGross p)
      0 (G W).q12.off (G W).q2.off ((G W).qg.off - (G W).q0.off) (r W))
    (hs : ∀ W, ∀ᵐ g ∂sunHaar 2, OperatorSplit (T (linkUpdate W x ρ g)) (a W g)
      (Real.sqrt (G W).q0.b) (Real.sqrt (G W).q0.c) (Real.sqrt (G W).q0.d) (r W g))
    (hB : ∀ W, ((G W).mainLp p + (G W).remOff p) ^ p ≤ B) :
    wilsonExpectation 2 L β (fun W => ‖T W‖ ^ p) ≤ Real.exp (6 * β) / Zβ (6 * β) * B :=
  wilson_link_mainOff_le hL hβ hp x ρ hc ha hr hs hB

-- Named source declarations
#print axioms R35.Face.erase
#print axioms R35.Face.mixed
#print axioms R35.Face.density
#print axioms R35.Face.mode
#print axioms R35.Face.mode_hasSum
#print axioms R35.Face.erase_plaquette
#print axioms R35.Face.erase_mode
#print axioms R35.Face.mixed_density
#print axioms R35.Face.mixed_abs_eq
#print axioms R35.Face.energy
#print axioms R35.Face.slice
#print axioms R35.Face.energy_mode
#print axioms R35.Face.slice_eq
#print axioms R35.Face.readings
#print axioms R35.Face.budget
#print axioms R35.Face.weighted_series
#print axioms R35.Face.readings_eq
#print axioms R35.Face.cells_eq
#print axioms R35.Face.remOff_eq
#print axioms R35.Face.haar_remOff
#print axioms R35.Face.wilson_cubic_remOff
#print axioms R35.exp_div_Zβ_mono
#print axioms R35.wilson_link_density_le
#print axioms R35.wilson_link_upper
#print axioms R35.link_moment_pow_le
#print axioms R35.wilson_face_integrable
#print axioms R35.wilson_face_local_moment
#print axioms R35.wilson_link_mainOff_le
#print axioms R35.Face.wilson_mixed_integrable
#print axioms R35.Face.wilson_local_remOff
