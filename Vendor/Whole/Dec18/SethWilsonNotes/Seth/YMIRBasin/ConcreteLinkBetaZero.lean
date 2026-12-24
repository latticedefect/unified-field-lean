import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkVanish
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2Moments

/-!
# Concrete lattice bricks, part 4: the plaquette law and pair independence at `β = 0`

TASK-011 Stage 2a (seam `O-IR`) on `StatementsV3.latticeHaar` (`Statements.lean:274`),
`plaquetteHolonomy` (`:258`) and `wilsonExpectation` (`:288`, at `β = 0` it is the
`latticeHaar` integral, `wilsonExpectation_zero`, `:456`). Hypothesis `2 ≤ L` throughout: at
`L = 1`, `e_ν = 0` in `ZMod 1`, the two `μ`-links of a plaquette coincide, and the holonomy is a
commutator, not Haar distributed.

* `integral_plaquette`: for `μ ≠ ν`, the plaquette holonomy of independent Haar links is Haar
  distributed: `∫ g(U_p) d(latticeHaar N L) = ∫ g d(sunHaar N)` (integrate out the base link,
  then right invariance).
* `integral_plaquette_mul`: if the base link `(x, μ)` of `p` is not a link of `q`, then
  `∫ g₁(U_p) g₂(U_q) = (∫ g₁ d(sunHaar N)) · ∫ g₂(U_q)`; `integral_plaquette_mul_of_disjoint`.
* At `β = 0` on `SU(2)`: `⟨Re tr U_p⟩ = 0`, `⟨(Re tr U_p)²⟩ = 1`, and the covariance of
  `Re tr U_p`, `Re tr U_q` vanishes when `p`, `q` share no link.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteLink

open StatementsV3 MeasureTheory YMIRBasin.ConcreteHaar

/-! ## 1. The plaquette holonomy is Haar distributed -/

/-- **The plaquette law.** For `μ ≠ ν` and `2 ≤ L`, `U_p` is `sunHaar N`-distributed under
`latticeHaar N L`. -/
theorem integral_plaquette {N L : ℕ} [NeZero L] (hL : 2 ≤ L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : SUN N → E) (hg : Continuous g)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ∫ U, g (plaquetteHolonomy U x μ ν) ∂(latticeHaar N L) = ∫ V, g V ∂(sunHaar N) := by
  rw [integral_linkUpdate (fun U => g (plaquetteHolonomy U x μ ν))
    (integrable_config_of_continuous (hg.comp (plaquetteHolonomy_continuous x μ ν))) x μ]
  have hb : ∀ (U : LatticeConfig N L) (V : SUN N),
      plaquetteHolonomy (linkUpdate U x μ V) x μ ν = V * plaqRest U x μ ν :=
    fun U V => plaquetteHolonomy_linkUpdate_base hL U x hμν V
  simp_rw [hb, integral_mul_right_eq_self (μ := sunHaar N) g]
  rw [integral_const, probReal_univ, one_smul]

/-- **Pair factorization.** If the base link `(x, μ)` of `p` is not a link of `q`, then
`∫ g₁(U_p) g₂(U_q) = (∫ g₁ d(sunHaar N)) · ∫ g₂(U_q)`. -/
theorem integral_plaquette_mul {N L : ℕ} [NeZero L] (hL : 2 ≤ L) (g₁ g₂ : SUN N → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (x y : LatticeSite L) {μ ν ρ σ : Fin 4}
    (hμν : μ ≠ ν) (hx : (x, μ) ∉ plaqLinks y ρ σ) :
    ∫ U, g₁ (plaquetteHolonomy U x μ ν) * g₂ (plaquetteHolonomy U y ρ σ) ∂(latticeHaar N L) =
      (∫ V, g₁ V ∂(sunHaar N)) * ∫ U, g₂ (plaquetteHolonomy U y ρ σ) ∂(latticeHaar N L) := by
  have hc : Continuous (fun U : LatticeConfig N L =>
      g₁ (plaquetteHolonomy U x μ ν) * g₂ (plaquetteHolonomy U y ρ σ)) :=
    (hg₁.comp (plaquetteHolonomy_continuous x μ ν)).mul
      (hg₂.comp (plaquetteHolonomy_continuous y ρ σ))
  rw [integral_linkUpdate _ (integrable_config_of_continuous hc) x μ]
  have hb : ∀ (U : LatticeConfig N L) (V : SUN N),
      plaquetteHolonomy (linkUpdate U x μ V) x μ ν = V * plaqRest U x μ ν :=
    fun U V => plaquetteHolonomy_linkUpdate_base hL U x hμν V
  have hq : ∀ (U : LatticeConfig N L) (V : SUN N),
      plaquetteHolonomy (linkUpdate U x μ V) y ρ σ = plaquetteHolonomy U y ρ σ :=
    fun U V => plaquetteHolonomy_linkUpdate_of_notMem U V hx
  simp_rw [hb, hq, integral_mul_const, integral_mul_right_eq_self (μ := sunHaar N) g₁]
  rw [integral_const_mul]

/-- Two plaquettes sharing no link are independent at `β = 0`. -/
theorem integral_plaquette_mul_of_disjoint {N L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (g₁ g₂ : SUN N → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (x y : LatticeSite L)
    {μ ν ρ σ : Fin 4} (hμν : μ ≠ ν)
    (hdisj : Disjoint (plaqLinks x μ ν) (plaqLinks y ρ σ)) :
    ∫ U, g₁ (plaquetteHolonomy U x μ ν) * g₂ (plaquetteHolonomy U y ρ σ) ∂(latticeHaar N L) =
      (∫ U, g₁ (plaquetteHolonomy U x μ ν) ∂(latticeHaar N L)) *
        ∫ U, g₂ (plaquetteHolonomy U y ρ σ) ∂(latticeHaar N L) := by
  rw [integral_plaquette_mul hL g₁ g₂ hg₁ hg₂ x y hμν
    (Finset.disjoint_left.mp hdisj (base_mem_plaqLinks x μ ν)), integral_plaquette hL g₁ hg₁ x hμν]

/-! ## 2. Base facts at `β = 0` on `SU(2)` -/

theorem continuous_re_trace : Continuous (fun V : SUN 2 =>
    (Matrix.trace (V : Matrix (Fin 2) (Fin 2) ℂ)).re) :=
  Complex.continuous_re.comp continuous_subtype_val.matrix_trace

/-- `⟨Re tr U_p⟩_{β=0} = 0`. -/
theorem wilsonExpectation_zero_re_trace_plaquette {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    wilsonExpectation 2 L 0 (fun U =>
      (Matrix.trace (plaquetteHolonomy U x μ ν : Matrix (Fin 2) (Fin 2) ℂ)).re) = 0 := by
  rw [wilsonExpectation_zero, integral_plaquette hL _ continuous_re_trace x hμν]
  exact integral_re_trace

/-- `⟨(Re tr U_p)²⟩_{β=0} = 1`. -/
theorem wilsonExpectation_zero_re_trace_plaquette_sq {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    wilsonExpectation 2 L 0 (fun U =>
      (Matrix.trace (plaquetteHolonomy U x μ ν : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2) = 1 := by
  rw [wilsonExpectation_zero, integral_plaquette hL (fun V : SUN 2 =>
    (Matrix.trace (V : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2) (continuous_re_trace.pow 2) x hμν]
  exact integral_re_trace_sq

/-- **Zero covariance at `β = 0`.** For plaquettes `p`, `q` sharing no link,
`⟨Re tr U_p · Re tr U_q⟩ - ⟨Re tr U_p⟩⟨Re tr U_q⟩ = 0` (indeed both terms vanish). -/
theorem wilsonExpectation_zero_cov_eq_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (x y : LatticeSite L) {μ ν ρ σ : Fin 4} (hμν : μ ≠ ν)
    (hdisj : Disjoint (plaqLinks x μ ν) (plaqLinks y ρ σ)) :
    wilsonExpectation 2 L 0 (fun U =>
      (Matrix.trace (plaquetteHolonomy U x μ ν : Matrix (Fin 2) (Fin 2) ℂ)).re *
        (Matrix.trace (plaquetteHolonomy U y ρ σ : Matrix (Fin 2) (Fin 2) ℂ)).re) -
    wilsonExpectation 2 L 0 (fun U =>
      (Matrix.trace (plaquetteHolonomy U x μ ν : Matrix (Fin 2) (Fin 2) ℂ)).re) *
    wilsonExpectation 2 L 0 (fun U =>
      (Matrix.trace (plaquetteHolonomy U y ρ σ : Matrix (Fin 2) (Fin 2) ℂ)).re) = 0 := by
  rw [wilsonExpectation_zero, wilsonExpectation_zero, wilsonExpectation_zero,
    integral_plaquette_mul_of_disjoint hL _ _ continuous_re_trace continuous_re_trace x y hμν hdisj]
  ring

end YMIRBasin.ConcreteLink
