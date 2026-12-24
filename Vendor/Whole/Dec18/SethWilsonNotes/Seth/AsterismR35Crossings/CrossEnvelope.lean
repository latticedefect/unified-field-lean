import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossMeans
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeafBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEdgeControl

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

namespace R35.Cross

noncomputable section

local notation "G" => SUN 2

def uniform (β : ℝ) : Prop := ∀ P : Pattern, Bounded β (41/50) P (fun _ => 1/40)

variable {β p : ℝ}

/-- Two direct checks, first with every edge, then with degree one and two removed. -/
theorem coarse_uniform (hβ : 0 ≤ β) (h : β ≤ 1/1000) : uniform β := by
  intro P S hm z
  exact (coarse_bound P (by norm_num) (edge_control1000 hβ h) S hm z).trans (coarse_threshold _)

theorem cubic_uniform (hβ : 0 ≤ β) (h : β ≤ 1/32) : uniform β :=
  fun P => cubic_bound P (edge_control32 hβ h)

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L]

def atConfig {Ω : Type} [TopologicalSpace Ω] (β p : ℝ) (P : Pattern)
    (Z : C(Ω × X × Y, E → G)) (U : Ω) : ℝ :=
  mass μ ν β (41/50) p P Z U ^ (1/p)

def wilsonValue (β p : ℝ) (P : Pattern) (Z : C(LatticeConfig 2 L × X × Y, E → G)) : ℝ :=
  (wilsonExpectation 2 L β (mass μ ν β (41/50) p P Z)) ^ (1/p)

theorem config_le {Ω : Type} [TopologicalSpace Ω] (hb : uniform β) (hp : p = 3 ∨ p = 4)
    (P : Pattern) (Z : C(Ω × X × Y, E → G)) (U : Ω) :
    atConfig μ ν β p P Z U ≤ 1/25 := by
  have hp0 := exponent_pos hp
  exact (Real.rpow_le_rpow (mass_nonneg μ ν β (41/50) p P Z U)
    (mass_le μ ν Z hp0.le (hb P) U) (by positivity : 0 ≤ 1/p)).trans (budget_root_le P hp)

theorem wilson_le (hb : uniform β) (hp : p = 3 ∨ p = 4) (P : Pattern)
    (Z : C(LatticeConfig 2 L × X × Y, E → G)) : wilsonValue μ ν β p P Z ≤ 1/25 :=
  (wilson_moment_le μ ν Z (exponent_pos hp) (hb P)).trans (budget_root_le P hp)

/-- Arbitrary joint probes. The p-sum already includes every mask before taking the
Wilson expectation. The pointwise inequality holds on each individual configuration. -/
theorem response_pair (hb : uniform β) (hp : p = 3 ∨ p = 4) (P : Pattern)
    (Z : C(LatticeConfig 2 L × X × Y, E → G)) (j : Fin 4) :
    let d := dst (din P.m j)
    (∀ U, atConfig μ ν β p P Z U ≤ 16/25 * d) ∧ wilsonValue μ ν β p P Z ≤ 16/25 * d := by
  have hd := dst_lower (six_le_din P.m j)
  have ht : (1:ℝ)/25 ≤ 16/25 * dst (din P.m j) := by linarith only [hd]
  exact ⟨fun U => (config_le μ ν hb hp P Z U).trans ht, (wilson_le μ ν hb hp P Z).trans ht⟩

/-- Each of the 384 draws may use its own boundary probe. Every mask of
a given draw uses the same probe. The Wilson law remains common throughout. -/
theorem profile_pair (hb : uniform β) (m j : Fin 4)
    (Z : Pattern → C(LatticeConfig 2 L × X × Y, E → G)) :
    let p := exponent j
    let d := dst (din m j)
    (∀ U, profileValue m (fun P => atConfig μ ν β p P (Z P) U) / d ≤ 16/25) ∧
      profileValue m (fun P => wilsonValue μ ν β p P (Z P)) / d ≤ 16/25 := by
  exact ⟨fun U => profile_ratio m j _ (fun P _ =>
    config_le μ ν hb (exponent_cases j) P (Z P) U), profile_ratio m j _ (fun P _ =>
      wilson_le μ ν hb (exponent_cases j) P (Z P))⟩

end

end R35.Cross
