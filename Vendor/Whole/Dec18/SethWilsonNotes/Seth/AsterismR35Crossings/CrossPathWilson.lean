import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPath
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleBound

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
  (P : Fin n → Pattern) (j : Fin n → Fin 4) {β p : ℝ}

def depths (i : Fin n) : ℕ := din (P i).m (j i)

private theorem depths_ge (i : Fin n) : 6 ≤ depths P j i :=
  (profile (P i).m (j i)).2.2.1

private theorem take_root {r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h : r ≤ (((16:ℝ)/25)^n)^p) : r ^ (1/p) ≤ ((16:ℝ)/25)^n := by
  have ht := Real.rpow_le_rpow hr h (by positivity : 0 ≤ 1/p)
  rw [one_div]
  rwa [one_div, Real.rpow_rpow_inv (by positivity) hp.ne'] at ht

section Pointwise

variable {Ω : Type} [TopologicalSpace Ω] (Z : Fin n → C(Ω × X × X, E → G))

theorem path_contraction (hβ : 0 ≤ β) (h : β ≤ 3/50) {s : Fin n → Finset E}
    (hs : s ∈ choices P) (U : Ω) :
    ‖path μ P (depths P j) Z β (41/50) s U‖ ≤ ((2:ℝ)/5)^n :=
  path_le μ P _ Z (depths_ge P j) (fun _ => triangle_bound _ (edge_control50 hβ h)) hs U

theorem path_powers (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : p = 3 ∨ p = 4) (U : Ω) :
    pathMass μ P (depths P j) Z β (41/50) p U ≤ (((16:ℝ)/25)^n)^p :=
  pathMass_le μ P _ Z (depths_ge P j) (fun _ => triangle_bound _ (edge_control50 hβ h)) hp U

theorem paths_contraction (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : p = 3 ∨ p = 4) (U : Ω) :
    (pathMass μ P (depths P j) Z β (41/50) p U) ^ (1/p) ≤ ((16:ℝ)/25)^n :=
  take_root (exponent_pos hp)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (path_powers μ P j Z hβ h hp U)

end Pointwise

/-- All normalized mask paths in a single Wilson expectation, with an
arbitrary continuous joint probe at each step. Paths share the same state U. -/
theorem wilson_paths_contraction {L : ℕ} [NeZero L]
    (Z : Fin n → C(LatticeConfig 2 L × X × X, E → G))
    (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : p = 3 ∨ p = 4) :
    let F := pathMass μ P (depths P j) Z β (41/50) p
    Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β F) ^ (1/p) ≤ ((16:ℝ)/25)^n := by
  intro F
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  have hp0 := exponent_pos hp
  have hF : Continuous F :=
    continuous_finsetSum _ fun s _ =>
      (continuous_path μ P (depths P j) Z β (41/50) s).norm.rpow_const (fun _ => Or.inr hp0.le)
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi := integrable_config_of_continuous (hF.mul hw)
  have hn (U : LatticeConfig 2 L) : 0 ≤ F U :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hz := wilsonPartitionFunction_pos 2 L β
  have hu : 0 ≤ wilsonExpectation 2 L β F :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (hn U) (Real.exp_pos _).le) hz.le
  refine ⟨hi, take_root hp0 hu ((div_le_iff₀ hz).mpr ?_)⟩
  change (∫ U, F U * w U ∂(latticeHaar 2 L)) ≤
    (((16:ℝ)/25)^n)^p * ∫ U, w U ∂(latticeHaar 2 L)
  rw [← integral_const_mul]
  exact integral_mono hi ((integrable_config_of_continuous hw).const_mul _)
    (fun U => mul_le_mul_of_nonneg_right (path_powers μ P j Z hβ h hp U) (Real.exp_pos _).le)

end R35.Cross
