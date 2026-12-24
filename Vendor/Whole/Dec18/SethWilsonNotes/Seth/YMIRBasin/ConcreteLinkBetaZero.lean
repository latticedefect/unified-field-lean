import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2

/-!
# One plaquette under product Haar

PORT: rebuilt here. Seth Wilson's `YMIRBasin/ConcreteLinkBetaZero.lean` is not on disk; the names and
statements below are the ones the `AsterismR35*` modules apply, and the proofs were written for this tree.

On a periodic lattice of side at least two, the base link of a plaquette occurs in it exactly once, so
under product Haar the plaquette holonomy is Haar distributed, and it is independent of every plaquette
that does not contain that link. The one-face moments under the Wilson law (`R35.wilson_face_haar_lp1c`)
and the pair energies (`R35.Pair.energy_mode`) start from this.
-/

set_option autoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteLink

open MeasureTheory StatementsV3

variable {L : ℕ}

theorem one_ne_zero_zmod (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  haveI : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

theorem latticeShift_ne_self (hL : 2 ≤ L) (x : LatticeSite L) (μ : Fin 4) :
    latticeShift x μ ≠ x := by
  intro h
  apply one_ne_zero_zmod hL
  simpa [latticeShift] using congrFun h μ

/-- The four links of the plaquette at `x` in directions `μ, ν`. -/
def plaqLinks (x : LatticeSite L) (μ ν : Fin 4) : Finset (LatticeSite L × Fin 4) :=
  {(x, μ), (latticeShift x μ, ν), (latticeShift x ν, μ), (x, ν)}

/-- The last three factors of the plaquette holonomy. -/
def plaqRest {N : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) : SUN N :=
  U (latticeShift x μ) ν * (U (latticeShift x ν) μ)⁻¹ * (U x ν)⁻¹

theorem plaquetteHolonomy_linkUpdate_base {N : ℕ} (hL : 2 ≤ L) (U : LatticeConfig N L)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) (V : SUN N) :
    plaquetteHolonomy (linkUpdate U x μ V) x μ ν = V * plaqRest U x μ ν := by
  unfold plaquetteHolonomy plaqRest
  rw [linkUpdate_same, linkUpdate_of_ne U V (by simp [Prod.ext_iff, hμν.symm]),
    linkUpdate_of_ne U V (by simp [Prod.ext_iff, latticeShift_ne_self hL x ν]),
    linkUpdate_of_ne U V (by simp [Prod.ext_iff, hμν.symm])]
  simp only [mul_assoc]

theorem plaquetteHolonomy_linkUpdate_of_notMem {N : ℕ} (U : LatticeConfig N L)
    {x y : LatticeSite L} {μ ν ρ : Fin 4} (V : SUN N) (h : (y, ρ) ∉ plaqLinks x μ ν) :
    plaquetteHolonomy (linkUpdate U y ρ V) x μ ν = plaquetteHolonomy U x μ ν := by
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold plaquetteHolonomy
  rw [linkUpdate_of_ne U V (Ne.symm h1), linkUpdate_of_ne U V (Ne.symm h2),
    linkUpdate_of_ne U V (Ne.symm h3), linkUpdate_of_ne U V (Ne.symm h4)]

variable [NeZero L]

/-- A plaquette factors out of any second plaquette that does not contain its base link. -/
theorem integral_plaquette_mul (hL : 2 ≤ L) (a b : SUN 2 → ℝ) (ha : Continuous a)
    (hb : Continuous b) (x y : LatticeSite L) {μ ν ρ σ : Fin 4} (hμν : μ ≠ ν)
    (h : (x, μ) ∉ plaqLinks y ρ σ) :
    (∫ U, a (plaquetteHolonomy U x μ ν) * b (plaquetteHolonomy U y ρ σ) ∂(latticeHaar 2 L)) =
      (∫ V, a V ∂(sunHaar 2)) * ∫ U, b (plaquetteHolonomy U y ρ σ) ∂(latticeHaar 2 L) := by
  rw [integral_linkUpdate _ (integrable_config_of_continuous
    ((ha.comp (plaquetteHolonomy_continuous x μ ν)).mul
      (hb.comp (plaquetteHolonomy_continuous y ρ σ)))) x μ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [plaquetteHolonomy_linkUpdate_base hL U x hμν,
    plaquetteHolonomy_linkUpdate_of_notMem U _ h, integral_mul_const]
  rw [integral_mul_right_eq_self (μ := sunHaar 2) a]

/-- Under product Haar the holonomy of one plaquette is Haar distributed. -/
theorem integral_plaquette (hL : 2 ≤ L) (g : SUN 2 → ℝ) (hg : Continuous g)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (∫ U, g (plaquetteHolonomy U x μ ν) ∂(latticeHaar 2 L)) = ∫ V, g V ∂(sunHaar 2) := by
  rw [integral_linkUpdate _ (integrable_config_of_continuous
    (hg.comp (plaquetteHolonomy_continuous x μ ν))) x μ]
  simp only [plaquetteHolonomy_linkUpdate_base hL _ x hμν]
  simp_rw [integral_mul_right_eq_self (μ := sunHaar 2) g]
  simp

end YMIRBasin.ConcreteLink
