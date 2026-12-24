import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairNorm
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairEnergy
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairReadings
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairScalar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairApplication

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D R35 R35.Pair

variable {L : ℕ} [NeZero L] {β p : ℝ} {μ ν ρ : Fin 4}

-- All spins on the second face remain in the zero-mode subtraction on the first.
example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (U : LatticeConfig 2 L) :
    let A := R35.Face.density β x μ ν
    let B := R35.Face.density β x ρ ν
    A U * B U - R35.Face.erase x μ (fun W => A W * B W) U = (A U - 1) * B U :=
  residual_eq hL β x hμν hμρ U

example (hβ : 0 < β) :
    1 < ∫ V, (plaqWeight β V / Zβ β) ^ 2 ∂sunHaar 2 :=
  one_lt_M hβ

example (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (k : ℕ) :
    let c : ℝ := if k = 0 then 1 else 0
    let m := ((k + 1 : ℝ) * cHat β k) ^ 2
    R35.Pair.slice β x μ ν ρ k = ⟨M β * m, c, m, M β * c⟩ :=
  slice_eq hL hβ x hμν hμρ hρν k

-- A new Haar value on the second private link defines the inner norm.
example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (U : LatticeConfig 2 L) :
    Real.sqrt (∫ g, residual β x μ ν ρ (YMIRBasin.ConcreteLink.linkUpdate U x ρ g) ^ 2
      ∂sunHaar 2) =
      Real.sqrt (M β) * |plaqWeight β (plaquetteHolonomy U x μ ν) / Zβ β - 1| :=
  mixedNorm_eq hL β x hμν hμρ hρν U

-- The comparison with an exterior-dependent bound retains the same Wilson law.
example (hL : 2 ≤ L) (hβ : 0 ≤ β) (x : LatticeSite L) (μ : Fin 4)
    {F B : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) (hn : ∀ U, 0 ≤ F U) (hB : Continuous B)
    (he : ∀ U g, B (YMIRBasin.ConcreteLink.linkUpdate U x μ g) = B U)
    (hh : ∀ U, (∫ g, F (YMIRBasin.ConcreteLink.linkUpdate U x μ g) ∂sunHaar 2) ≤ B U) :
    wilsonExpectation 2 L β F ≤
      Real.exp (6 * β) / Zβ (6 * β) * wilsonExpectation 2 L β B :=
  wilson_link_exterior_le hL hβ x μ hF hn hB he hh

-- The spin-zero off-corner amount is strictly positive and is removed once.
example (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (p : ℝ) :
    let g := readings β x μ ν ρ p
    g.q0.off = M β - 1 ∧ 0 < g.q0.off ∧
    g.q12.off = M β * wilsonMode β 1 ^ 2 ∧
    g.q2.off = M β * wilsonMode β 2 ^ 2 ∧
    g.qg.off - g.q0.off = M β * (lowEnergy (sGross p) (wilsonMode β 1) (wilsonMode β 2) +
      ∑' n : ℕ, polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) :=
  signed_off hL hβ x hμν hμρ hρν p

example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    let g := readings β x μ ν ρ p
    lp1c p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) =
      Real.sqrt (M β) * wilsonLp1c β p :=
  remOff_eq hL hβ hp x hμν hμρ hρν

-- First target, inner Haar square mean then outer Wilson moment.
example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    let f := fun U => Real.sqrt
      (R35.Face.erase x ρ (fun W => residual β x μ ν ρ W ^ 2) U)
    Integrable (fun U => f U ^ p * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun U => f U ^ p) ≤
        Real.exp (6 * β) / Zβ (6 * β) * (readings β x μ ν ρ p).remOff p ^ p :=
  wilson_mixed_remOff hL hβ hp x hμν hμρ hρν

-- Second target, both faces on the original configuration.
example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) :
    let f := residual β x μ ν ρ
    Integrable (fun U => |f U| ^ p * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun U => |f U| ^ p) ≤
        Real.exp (6 * β) / Zβ (6 * β) * wilsonLp1c β p ^ p *
          wilsonExpectation 2 L β (fun U => R35.Face.density β x ρ ν U ^ p) :=
  wilson_scalar_exterior hL hβ hp x hμν hμρ

example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    let f := R35.Pair.product β x μ ν ρ
    wilsonExpectation 2 L β (fun U => |f U - R35.Face.erase x μ f U| ^ p) ≤
      (Real.exp (6 * β) / Zβ (6 * β)) ^ 2 * wilsonLp1c β p ^ p *
        (1 + wilsonLp1c β p) ^ p :=
  wilson_scalar_moment hL hβ hp x hμν hμρ hρν

example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    Integrable (fun U => mixedNorm β x μ ν ρ U ^ p) (latticeHaar 2 L) ∧
      (∫ U, mixedNorm β x μ ν ρ U ^ p ∂latticeHaar 2 L) ^ (1 / p) ≤
        (readings β x μ ν ρ p).remOff p :=
  haar_mixed_remOff hL hβ hp x hμν hμρ hρν

-- The scalar estimate incurs a second local density comparison and removes
-- the inner norm factor from the measured reading.
example (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    let g := readings β x μ ν ρ p
    let a := lp1c p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) /
      Real.sqrt (∫ V, (plaqWeight β V / Zβ β) ^ 2 ∂sunHaar 2)
    wilsonExpectation 2 L β (fun U => |residual β x μ ν ρ U| ^ p) ≤
      (Real.exp (6 * β) / Zβ (6 * β)) ^ 2 * a ^ p * (1 + a) ^ p :=
  wilson_scalar_remOff hL hβ hp x hμν hμρ hρν

-- Named source declarations
#print axioms R35.Pair.M
#print axioms R35.Pair.normalized_mean
#print axioms R35.Pair.one_lt_M
#print axioms R35.Pair.private_link
#print axioms R35.Pair.density_update
#print axioms R35.Pair.erase_density
#print axioms R35.Pair.product
#print axioms R35.Pair.residual
#print axioms R35.Pair.residual_eq
#print axioms R35.Pair.mixedNorm
#print axioms R35.Pair.mixedNorm_eq
#print axioms R35.Pair.mode
#print axioms R35.Pair.mode_hasSum
#print axioms R35.Pair.residual_hasSum
#print axioms R35.Pair.erase_mode
#print axioms R35.Pair.slice
#print axioms R35.Pair.energy_density
#print axioms R35.Pair.energy_mode
#print axioms R35.Pair.slice_eq
#print axioms R35.Pair.readings
#print axioms R35.Pair.weighted_series
#print axioms R35.Pair.readings_eq
#print axioms R35.Pair.cells_eq
#print axioms R35.Pair.signed_off
#print axioms R35.Pair.remOff_explicit
#print axioms R35.lp1c_scale
#print axioms R35.wilson_link_exterior_le
#print axioms R35.wilson_density_moment
#print axioms R35.Pair.wilson_scalar_exterior
#print axioms R35.Pair.wilson_scalar_moment
#print axioms R35.Pair.remOff_eq
#print axioms R35.Pair.haar_mixed_remOff
#print axioms R35.Pair.wilson_mixed_remOff
#print axioms R35.Pair.wilson_scalar_remOff
