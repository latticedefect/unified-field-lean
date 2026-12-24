import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEnvelope
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleBound

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

namespace R35.Cross

noncomputable section

local notation "G" => SUN 2

theorem triangle_uniform {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) : uniform β :=
  fun P => triangle_bound P (edge_control50 hβ h)

/-- Maximize over all four values each of k₂=m and k₄=j for triangle placements. -/
def maxRatio (value : Fin 4 → Fin 4 → Pattern → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun mj : Fin 4 × Fin 4 =>
    profileValue mj.1 (value mj.1 mj.2) / dst (din mj.1 mj.2)

theorem maxRatio_le {value : Fin 4 → Fin 4 → Pattern → ℝ}
    (h : ∀ m j, profileValue m (value m j) / dst (din m j) ≤ 16/25) :
    maxRatio value ≤ 16/25 :=
  Finset.sup'_le _ _ (fun mj _ => h mj.1 mj.2)

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L] {β : ℝ}

/-- The same contraction factor controls the pointwise p-sum and its full Wilson moment.
The numerator is integrable and uses no independence of the plaquette variables. -/
theorem uniform_response (hβ : 0 ≤ β) (h : β ≤ 3/50) (P : Pattern) (j : Fin 4)
    (Z : C(LatticeConfig 2 L × X × Y, E → G)) :
    let p := exponent j
    let d := dst (din P.m j)
    let f := mass μ ν β (41/50) p P Z
    Integrable (fun U => f U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
    (∀ U, f U ^ (1/p) ≤ 16/25 * d) ∧
      (wilsonExpectation 2 L β f) ^ (1/p) ≤ 16/25 * d := by
  have ht := triangle_uniform hβ h
  exact ⟨(wilson_mass_le μ ν Z (exponent_pos (exponent_cases j)).le (ht P)).1,
    response_pair μ ν ht (exponent_cases j) P Z j⟩

theorem uniform_profiles (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (Z : Fin 4 → Fin 4 → Pattern → C(LatticeConfig 2 L × X × Y, E → G)) :
    (∀ U, maxRatio (fun m j P => atConfig μ ν β (exponent j) P (Z m j P) U) ≤ 16/25) ∧
      maxRatio (fun m j P => wilsonValue μ ν β (exponent j) P (Z m j P)) ≤ 16/25 := by
  have hp (m j : Fin 4) := profile_pair μ ν (triangle_uniform hβ h) m j (Z m j)
  exact ⟨fun U => maxRatio_le (fun m j => (hp m j).1 U), maxRatio_le (fun m j => (hp m j).2)⟩

/-- One shared Wilson configuration supplies every plaquette in every draw.
The two profile maxima place the Wilson integral on the indicated side of the p-root. -/
theorem plaquette_contraction (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : Fin 4 → Fin 4 → Pattern → E → LatticeSite L)
    (i j : Fin 4 → Fin 4 → Pattern → E → Fin 4)
    (a b : Fin 4 → Fin 4 → Pattern → C(X × Y, E → G)) :
    let Z := fun m n P => plaquettes (x m n P) (i m n P) (j m n P) (a m n P) (b m n P)
    (∀ U, maxRatio (fun m n P => atConfig μ ν β (exponent n) P (Z m n P) U) ≤ 16/25) ∧
      maxRatio (fun m n P => wilsonValue μ ν β (exponent n) P (Z m n P)) ≤ 16/25 ∧
      (16:ℝ)/25 < 1 := by
  intro Z
  have he := uniform_profiles μ ν hβ h Z
  exact ⟨he.1, he.2, by norm_num⟩

end

end R35.Cross
