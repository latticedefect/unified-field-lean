import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCMask

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Block
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def refresh (A : Finset (Link L)) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun x => ∫ u, F (splice A x u) ∂H, by
    have hc : Continuous (Function.uncurry (fun x u => F (splice A x u))) :=
      F.continuous.comp (exchange_cont A).fst
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := H) hc isCompact_univ)⟩

/-- The complementary coordinates of a second Haar configuration integrate to one. -/
theorem refresh_haar (A : Finset (Link L)) (F : C(Ω, ℝ)) :
    (∫ x, refresh A F x ∂H) = ∫ x, F x ∂H := by
  let f := fun p : Pair L => F p.1
  have hf : Continuous f := F.continuous.comp continuous_fst
  have hi {g : Pair L → ℝ} (hg : Continuous g) : Integrable g (pairHaar L) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := exchange_integral A f hf
  have hc : Continuous (fun p => f (exchange A p)) := hf.comp (exchange_cont A)
  rw [integral_prod _ (hi hc), integral_prod _ (hi hf)] at he
  simpa only [refresh, ContinuousMap.coe_mk, f, exchange, integral_const, probReal_univ, one_smul] using he

theorem refresh_support (A : Finset (Link L)) (F : C(Ω, ℝ)) :
    Supports Aᶜ (refresh A F) := by
  intro x y h
  have he (u : Ω) : splice A x u = splice A y u := by
    funext z d
    by_cases h₀ : (z,d) ∈ A
    · simp [splice, h₀]
    · simp only [splice, if_neg h₀]
      exact h (z,d) (Finset.mem_compl.mpr h₀)
  change (∫ u, F (splice A x u) ∂H) = ∫ u, F (splice A y u) ∂H
  simp_rw [he]

theorem unchanged {A : Finset (Link L)} {J : Ω → ℝ} (hj : Supports Aᶜ J) (x u : Ω) :
    J (splice A x u) = J x := by
  apply hj
  exact fun k hk => if_neg (Finset.mem_compl.mp hk)

theorem refresh_mul (A : Finset (Link L)) (J F : C(Ω, ℝ)) (hj : Supports Aᶜ J) :
    (∫ x, J x * F x ∂H) = ∫ x, J x * refresh A F x ∂H := by
  change (∫ x, (J * F) x ∂H) = _
  rw [← refresh_haar A]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ u, J (splice A x u) * F (splice A x u) ∂H) =
    J x * ∫ u, F (splice A x u) ∂H
  simp_rw [unchanged hj x]
  exact integral_const_mul _ _

end R35.Block
