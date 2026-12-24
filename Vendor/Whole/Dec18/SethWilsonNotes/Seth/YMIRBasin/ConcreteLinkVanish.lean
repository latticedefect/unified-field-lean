import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2

/-!
# Concrete lattice bricks, part 2: unpaired links and plaquette geometry

TASK-011 Stage 2a (seam `O-IR`) on `StatementsV3.latticeHaar 2 L` (`Statements.lean:274`) and
`StatementsV3.plaquetteHolonomy` (`:258`), using `integral_linkUpdate` (part 1) and the Stage 1
first moments (`YMIRBasin.ConcreteHaar.integral_entry`, `integral_eq_zero_of_left_mul`).

* `integral_entry_mul_eq_zero`: if `G` does not depend on the link `(x, μ)`, then
  `∫ (U x μ)_ij · G(U) d(latticeHaar 2 L) = 0` (a link carried once integrates to zero).
* `integral_eq_zero_of_link_odd`: if replacing the link `(x, μ)` by `-V` flips the sign of `F`,
  then `∫ F = 0` (`negOne * V` is `-V`, `coe_negOne_mul`).
* Plaquette geometry: `plaqLinks x μ ν` (the four links of the plaquette), `latticeShift_ne_self`
  (needs `2 ≤ L`: at `L = 1`, `e_ν = 0` and opposite links coincide), `plaqRest`, and
  `plaquetteHolonomy_linkUpdate_base`: replacing the base link `(x, μ)` by `V` gives
  `U_p = V · plaqRest U x μ ν`; `plaquetteHolonomy_linkUpdate_of_notMem`: a link outside the
  plaquette does not change it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteLink

open StatementsV3 MeasureTheory YMIRBasin.ConcreteHaar

/-! ## 1. Unpaired-link vanishing -/

/-- **Unpaired link, entry form.** If `G` is unchanged by replacing the link `(x, μ)`, then
`∫ (U x μ)_ij · G(U) d(latticeHaar 2 L) = 0`. -/
theorem integral_entry_mul_eq_zero {L : ℕ} [NeZero L] (x : LatticeSite L) (μ : Fin 4)
    (i j : Fin 2) (G : LatticeConfig 2 L → ℂ) (hG : Integrable G (latticeHaar 2 L))
    (hind : ∀ U V, G (linkUpdate U x μ V) = G U) :
    ∫ U, ((U x μ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) i j * G U ∂(latticeHaar 2 L) = 0 := by
  have hcont : Continuous
      (fun U : LatticeConfig 2 L => ((U x μ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
    (continuous_subtype_val.matrix_elem i j).comp ((continuous_apply μ).comp (continuous_apply x))
  have hF : Integrable (fun U : LatticeConfig 2 L =>
      ((U x μ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) i j * G U) (latticeHaar 2 L) :=
    hG.bdd_mul hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => entry_norm_bound_of_unitary (U x μ).2.1 i j)
  rw [integral_linkUpdate _ hF x μ]
  simp_rw [linkUpdate_same, hind, integral_mul_const, integral_entry, zero_mul, integral_zero]

/-- **Unpaired link, odd form.** If replacing the link `(x, μ)` by `-V` (`= negOne * V`) flips
the sign of `F`, then `∫ F d(latticeHaar 2 L) = 0`. -/
theorem integral_eq_zero_of_link_odd {L : ℕ} [NeZero L] {𝕜 : Type*} [RCLike 𝕜]
    (x : LatticeSite L) (μ : Fin 4) (F : LatticeConfig 2 L → 𝕜)
    (hF : Integrable F (latticeHaar 2 L))
    (hodd : ∀ U V, F (linkUpdate U x μ (negOne * V)) = -F (linkUpdate U x μ V)) :
    ∫ U, F U ∂(latticeHaar 2 L) = 0 := by
  rw [integral_linkUpdate F hF x μ]
  have h0 : ∀ U, ∫ V, F (linkUpdate U x μ V) ∂(sunHaar 2) = 0 := fun U =>
    integral_eq_zero_of_left_mul negOne (-1) (by norm_num) fun V => by rw [hodd, neg_one_mul]
  simp_rw [h0, integral_zero]

/-! ## 2. Plaquette geometry -/

theorem one_ne_zero_zmod {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

/-- For `2 ≤ L`, `x + e_ν ≠ x`. -/
theorem latticeShift_ne_self {L : ℕ} (hL : 2 ≤ L) (x : LatticeSite L) (ν : Fin 4) :
    latticeShift x ν ≠ x := by
  intro h
  apply one_ne_zero_zmod hL
  have h2 : x + Pi.single ν (1 : ZMod L) = x + 0 := by
    rw [add_zero]
    exact h
  have h3 := congrFun (add_left_cancel h2) ν
  simpa using h3

/-- The four links of the plaquette `(x, μ, ν)`. -/
def plaqLinks {L : ℕ} (x : LatticeSite L) (μ ν : Fin 4) : Finset (Link L) :=
  {(x, μ), (latticeShift x μ, ν), (latticeShift x ν, μ), (x, ν)}

theorem base_mem_plaqLinks {L : ℕ} (x : LatticeSite L) (μ ν : Fin 4) :
    (x, μ) ∈ plaqLinks x μ ν := by
  simp [plaqLinks]

/-- The plaquette holonomy with its base link removed. -/
def plaqRest {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) : SUN N :=
  U (latticeShift x μ) ν * (U (latticeShift x ν) μ)⁻¹ * (U x ν)⁻¹

/-- Replacing the base link `(x, μ)` by `V`: `U_p = V · plaqRest U x μ ν` (`μ ≠ ν`, `2 ≤ L`). -/
theorem plaquetteHolonomy_linkUpdate_base {N L : ℕ} (hL : 2 ≤ L) (U : LatticeConfig N L)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) (V : SUN N) :
    plaquetteHolonomy (linkUpdate U x μ V) x μ ν = V * plaqRest U x μ ν := by
  have h1 : (latticeShift x μ, ν) ≠ (x, μ) := fun h => hμν (Prod.ext_iff.mp h).2.symm
  have h2 : (latticeShift x ν, μ) ≠ (x, μ) := fun h =>
    latticeShift_ne_self hL x ν (Prod.ext_iff.mp h).1
  have h3 : (x, ν) ≠ (x, μ) := fun h => hμν (Prod.ext_iff.mp h).2.symm
  unfold plaquetteHolonomy plaqRest
  rw [linkUpdate_same, linkUpdate_of_ne U V h1, linkUpdate_of_ne U V h2,
    linkUpdate_of_ne U V h3]
  simp only [mul_assoc]

/-- A link outside the plaquette does not change its holonomy. -/
theorem plaquetteHolonomy_linkUpdate_of_notMem {N L : ℕ} (U : LatticeConfig N L)
    {x y : LatticeSite L} {μ ρ σ : Fin 4} (V : SUN N) (h : (x, μ) ∉ plaqLinks y ρ σ) :
    plaquetteHolonomy (linkUpdate U x μ V) y ρ σ = plaquetteHolonomy U y ρ σ := by
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold plaquetteHolonomy
  rw [linkUpdate_of_ne U V (Ne.symm h1), linkUpdate_of_ne U V (Ne.symm h2),
    linkUpdate_of_ne U V (Ne.symm h3), linkUpdate_of_ne U V (Ne.symm h4)]

end YMIRBasin.ConcreteLink
