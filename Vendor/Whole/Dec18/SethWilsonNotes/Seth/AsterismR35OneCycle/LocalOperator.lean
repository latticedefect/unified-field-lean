import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalFace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35

variable {L : ℕ} [NeZero L] {p β B : ℝ}
  {𝕜 E F U V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
  {T : LatticeConfig 2 L → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}
  {G : LatticeConfig 2 L → GraphReadings} {a r : LatticeConfig 2 L → SUN 2 → ℝ}

/-- Apply the two one-cycle estimates on each Haar link separately. The readings,
amplitudes and split may vary with the frozen exterior. A common bound on the
resulting unrooted budgets gives a bound for the original Wilson moment. -/
theorem wilson_link_mainOff_le (hL : 2 ≤ L) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (ρ : Fin 4) (hc : Continuous (fun W => ‖T W‖))
    (ha : ∀ W, OneCycleInput (sunHaar 2) p (sGross p)
      (G W).q0.a (G W).q12.a (G W).q2.a (G W).qg.a (a W))
    (hr : ∀ W, OneCycleInput (sunHaar 2) p (sGross p)
      0 (G W).q12.off (G W).q2.off ((G W).qg.off - (G W).q0.off) (r W))
    (hs : ∀ W, ∀ᵐ g ∂sunHaar 2, OperatorSplit (T (linkUpdate W x ρ g)) (a W g)
      (Real.sqrt (G W).q0.b) (Real.sqrt (G W).q0.c) (Real.sqrt (G W).q0.d) (r W g))
    (hB : ∀ W, ((G W).mainLp p + (G W).remOff p) ^ p ≤ B) :
    wilsonExpectation 2 L β (fun W => ‖T W‖ ^ p) ≤ Real.exp (6 * β) / Zβ (6 * β) * B := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  refine wilson_link_upper hL hβ x ρ (hc.rpow_const (fun _ => Or.inr hp0.le))
    (fun _ => Real.rpow_nonneg (norm_nonneg _) p) ?_
  intro W
  have hu : Continuous (linkUpdate W x ρ) := by
    unfold linkUpdate
    exact continuous_const.update x (continuous_const.update ρ continuous_id)
  have h := operator_mainOff_le (g := G W) (T := fun g => T (linkUpdate W x ρ g))
    hp (ha W) (hr W) (hc.comp hu).aestronglyMeasurable (hs W)
  exact (link_moment_pow_le hp0 (fun _ => norm_nonneg _) h.2).trans (hB W)

end R35
