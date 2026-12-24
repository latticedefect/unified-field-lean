import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMMean

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem haar_union (A B : Finset (Link L)) (F : C(Ω, ℝ)) :
    refresh A (refresh B F) = refresh (A ∪ B) F := by
  ext x
  let f := fun p : Pair L => pin (A ∪ B) x F p.1
  have hf : Continuous f := (pin (A ∪ B) x F).continuous.comp continuous_fst
  have hi {g : Pair L → ℝ} (hg : Continuous g) : Integrable g (pairHaar L) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := exchange_integral B f hf
  have hc : Continuous (fun p => f (exchange B p)) := hf.comp (exchange_cont B)
  rw [integral_prod _ (hi hc), integral_prod _ (hi hf)] at he
  have hs (u v : Ω) :
      splice (A ∪ B) x (splice B u v) = splice B (splice A x u) v := by
    funext z d
    by_cases ha : (z,d) ∈ A <;> by_cases hb : (z,d) ∈ B <;> simp [splice, ha, hb]
  change (∫ u, ∫ v, F (splice B (splice A x u) v) ∂H ∂H) =
    ∫ u, F (splice (A ∪ B) x u) ∂H
  simpa only [f, pin, ContinuousMap.coe_mk, exchange, hs, integral_const,
    probReal_univ, one_smul] using he

theorem haar_keep (A : Finset (Link L)) (F : C(Ω, ℝ)) (hf : Supports Aᶜ F) :
    refresh A F = F := by
  ext x
  change (∫ u, F (splice A x u) ∂H) = F x
  simp only [unchanged hf x, integral_const, probReal_univ, one_smul]

theorem haar_positive (A : Finset (Link L)) (F : C(Ω, ℝ)) (hf : ∀ u, 0 ≤ F u) :
    ∀ u, 0 ≤ refresh A F u :=
  fun u => integral_nonneg (fun v => hf (splice A u v))

theorem haar_coin_identity (β : ℝ) (S : Finset (Link L)) (x : Ω) (e : Link L) (he : e ∈ S)
    (J : C(Ω, ℝ)) (hj : J * mass β = floorRatio β • refresh {e} (mass β))
    (F : C(Ω, ℝ)) :
    total β S x (J * F) = floorRatio β * total β S x (refresh {e} F) := by
  have hu : S ∪ {e} = S := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr he)
  have hr (G K : C(Ω, ℝ)) :
      refresh S (refresh {e} G * K) = refresh S (refresh {e} G * refresh {e} K) := by
    rw [← pull {e} _ K (refresh_support {e} G), haar_union, hu]
  have hswap : refresh S (refresh {e} (mass β) * F) = refresh S (refresh {e} F * mass β) := by
    rw [hr (mass β) F, hr F (mass β), mul_comm (refresh {e} (mass β))]
  change refresh S (J * F * mass β) x = floorRatio β * refresh S (refresh {e} F * mass β) x
  rw [mul_right_comm J F (mass β), hj, smul_mul_assoc, ← hswap]
  let G := refresh {e} (mass β) * F
  change (∫ u, floorRatio β * G (splice S x u) ∂H) =
    floorRatio β * ∫ u, G (splice S x u) ∂H
  exact integral_const_mul _ _

end R35.Twist
