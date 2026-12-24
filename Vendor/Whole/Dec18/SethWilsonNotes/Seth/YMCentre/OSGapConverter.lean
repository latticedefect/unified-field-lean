import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.OSSpectralBridge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.LogConvexSemigroup

/-!
# Converter on the OS reconstruction (`YMCentre/OSGapConverter.lean`), PATH_PLAN T2

Pinned objects (HEAD `2e51242`):
* `YMSpec.OSHilbertReconstruction` (`YMSpec/OSSpectralBridge.lean:47`), the gap-free OS
  reconstruction: Hilbert space `HilbertState` (`:48`, real, `:50`), vacuum `vacuum` (`:52`),
  semigroup `T` (`:54`, fields `T_zero :55`, `T_add :56`, `T_vacuum :57`, `T_selfAdjoint :58`),
  positive-time states `osState` (`:68`, `osState_zero :69`), `os_span_dense` (`:89`).
* `YMSpec.OSSpectralGapTransferLeaf.semigroup_mass_gap` (`YMSpec/OSSpectralBridge.lean:142`).
* Time reflection and translation enter through `R`'s own fields only: `os_inner_product`
  (`:71`, `StatementsV3.timeReflect`, `Statements.lean:101`) and `osState_time_shift` (`:80`,
  `StatementsV3.euclideanTimePoint`, `Statements.lean:93`).

`ContinuumOneSidedDecay R Δ` is the one-sided window bound on the vacuum-subtracted (connected)
Gram value of each single positive-time OS state. `continuumOneSided_iff` proves it is EQUIVALENT
to the `semigroup_mass_gap` shape: the converter loses nothing, and the decisive inequality is
exactly as hard as the gap.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.OSGapConverter

open StatementsV3 YMSpec YMCentre.LogConvexGap

variable {N : ℕ} {os : EuclideanOSPackage N}

/-- The positive-time OS states (the generating set of `os_span_dense`, OSB:89-94). -/
def osGenerators (R : OSHilbertReconstruction N os) : Set R.HilbertState :=
  { ψ | ∃ (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
      Function.Injective xs ∧ (∀ (i : Fin r), 0 < xs i 0) ∧ ψ = R.osState r ops xs }

/-- Connected OS Gram value `⟨ψ, T(t) ψ⟩ − ⟨Ω, ψ⟩²` (PATH_PLAN §1.2 `rpGram`, continuum side). -/
def connectedGram (R : OSHilbertReconstruction N os) (ψ : R.HilbertState) (t : ℝ) : ℝ :=
  inner ℝ ψ (R.T t ψ) - inner ℝ R.vacuum ψ ^ 2

/-- One-sided decay of the connected Gram value of every single positive-time OS state, on
windows `[T₁, 2T₁]` of arbitrarily large `T₁`, with a state-dependent `K` and a `δ`-loss. -/
def ContinuumOneSidedDecay (R : OSHilbertReconstruction N os) (Δ : ℝ) : Prop :=
  ∀ (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
    Function.Injective xs → (∀ (i : Fin r), 0 < xs i 0) →
    ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Set.Icc T₁ (2 * T₁),
      connectedGram R (R.osState r ops xs) t ≤ K * Real.exp (-((Δ - δ) * t))

/-- Vacuum subtraction `ψ ↦ ψ − ⟨Ω, ψ⟩ Ω`. -/
def vacPerp (R : OSHilbertReconstruction N os) : R.HilbertState →L[ℝ] R.HilbertState :=
  ContinuousLinearMap.id ℝ R.HilbertState - (innerSL ℝ R.vacuum).smulRight R.vacuum

lemma vacPerp_apply (R : OSHilbertReconstruction N os) (ψ : R.HilbertState) :
    vacPerp R ψ = ψ - inner ℝ R.vacuum ψ • R.vacuum := by
  simp [vacPerp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma inner_vacuum_self (R : OSHilbertReconstruction N os) :
    inner ℝ R.vacuum R.vacuum = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, R.vacuum_normalized]; norm_num

lemma vacPerp_of_perp (R : OSHilbertReconstruction N os) {φ : R.HilbertState}
    (h : inner ℝ R.vacuum φ = 0) : vacPerp R φ = φ := by
  rw [vacPerp_apply, h, zero_smul, sub_zero]

lemma inner_vacuum_vacPerp (R : OSHilbertReconstruction N os) (ψ : R.HilbertState) :
    inner ℝ R.vacuum (vacPerp R ψ) = 0 := by
  rw [vacPerp_apply, inner_sub_right, real_inner_smul_right, inner_vacuum_self, mul_one, sub_self]

/-- `⟨Pψ, T(t) Pψ⟩` is the connected Gram value (uses `T_vacuum`, `T_selfAdjoint`, `‖Ω‖ = 1`). -/
lemma inner_vacPerp_T (R : OSHilbertReconstruction N os) (ψ : R.HilbertState) {t : ℝ}
    (ht : 0 ≤ t) : inner ℝ (vacPerp R ψ) (R.T t (vacPerp R ψ)) = connectedGram R ψ t := by
  have hΩT : inner ℝ R.vacuum (R.T t ψ) = inner ℝ R.vacuum ψ := by
    rw [← R.T_selfAdjoint t _ _ ht, R.T_vacuum t ht]
  have hψΩ : inner ℝ ψ R.vacuum = inner ℝ R.vacuum ψ := real_inner_comm _ _
  rw [vacPerp_apply, map_sub, map_smul, R.T_vacuum t ht, connectedGram]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hΩT,
    hψΩ, inner_vacuum_self]
  ring

/-- `Ω^⊥ ⊆ closure (span (P '' osGenerators))`, from `os_span_dense`. -/
lemma perp_mem_closure_span (R : OSHilbertReconstruction N os) {φ : R.HilbertState}
    (hφ : inner ℝ R.vacuum φ = 0) :
    φ ∈ closure (Submodule.span ℝ (vacPerp R '' osGenerators R) : Set R.HilbertState) := by
  have hsub : vacPerp R '' (Submodule.span ℝ (osGenerators R) : Set R.HilbertState) ⊆
      (Submodule.span ℝ (vacPerp R '' osGenerators R) : Set R.HilbertState) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := Submodule.apply_mem_span_image_of_mem_span
      (vacPerp R : R.HilbertState →ₗ[ℝ] R.HilbertState) hx
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [SetLike.mem_coe]
    exact h
  have hmem : φ ∈ closure (Submodule.span ℝ (osGenerators R) : Set R.HilbertState) :=
    R.os_span_dense φ
  have h1 : vacPerp R φ ∈ closure (vacPerp R '' (Submodule.span ℝ (osGenerators R) :
      Set R.HilbertState)) :=
    image_closure_subset_closure_image (vacPerp R).continuous (Set.mem_image_of_mem _ hmem)
  rw [vacPerp_of_perp R hφ] at h1
  exact closure_mono hsub h1

/-- **T2 corollary.** `ContinuumOneSidedDecay R Δ` gives the `semigroup_mass_gap` shape. -/
theorem semigroup_mass_gap_of_oneSided (R : OSHilbertReconstruction N os) {Δ : ℝ}
    (h : ContinuumOneSidedDecay R Δ) :
    ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ := by
  refine semigroup_gap_of_windows R.T R.T_zero R.T_add
    (fun t x y ht => R.T_selfAdjoint t x y ht) R.vacuum (vacPerp R '' osGenerators R)
    (fun φ hφ => perp_mem_closure_span R hφ) ?_
  rintro _ ⟨g, ⟨r, ops, xs, hinj, hpos, rfl⟩, rfl⟩ δ hδ
  obtain ⟨K, hK⟩ := h r ops xs hinj hpos δ hδ
  refine ⟨K, fun T₀ => ?_⟩
  obtain ⟨T₁, hT₁, hwin⟩ := hK (max T₀ 0)
  refine ⟨T₁, (le_max_left _ _).trans hT₁, fun t ht => ?_⟩
  rw [inner_vacPerp_T R _ (((le_max_right _ _).trans hT₁).trans ht.1)]
  exact hwin t ht

/-- **Converse (nothing is lost).** The gap gives `ContinuumOneSidedDecay` with `K = ‖Pψ‖²`. -/
theorem oneSided_of_semigroup_mass_gap (R : OSHilbertReconstruction N os) {Δ : ℝ}
    (hgap : ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖) :
    ContinuumOneSidedDecay R Δ := by
  intro r ops xs _ _ δ hδ
  set ψ := R.osState r ops xs
  refine ⟨‖vacPerp R ψ‖ ^ 2, fun T₀ => ⟨max T₀ 0, le_max_left _ _, fun t ht => ?_⟩⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.1
  rw [← inner_vacPerp_T R ψ ht0]
  calc inner ℝ (vacPerp R ψ) (R.T t (vacPerp R ψ))
      ≤ ‖vacPerp R ψ‖ * ‖R.T t (vacPerp R ψ)‖ := real_inner_le_norm _ _
    _ ≤ ‖vacPerp R ψ‖ * (Real.exp (-Δ * t) * ‖vacPerp R ψ‖) :=
        mul_le_mul_of_nonneg_left (hgap t _ ht0 (inner_vacuum_vacPerp R ψ)) (norm_nonneg _)
    _ = ‖vacPerp R ψ‖ ^ 2 * Real.exp (-Δ * t) := by ring
    _ ≤ ‖vacPerp R ψ‖ ^ 2 * Real.exp (-((Δ - δ) * t)) := by
        gcongr
        nlinarith

/-- `ContinuumOneSidedDecay R Δ` is equivalent to the `semigroup_mass_gap` shape. -/
theorem continuumOneSided_iff (R : OSHilbertReconstruction N os) (Δ : ℝ) :
    ContinuumOneSidedDecay R Δ ↔ ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t →
      inner ℝ R.vacuum ψ = 0 → ‖R.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ :=
  ⟨semigroup_mass_gap_of_oneSided R, oneSided_of_semigroup_mass_gap R⟩

/-- The gap leaf from the one-sided decay plus the separate Poincaré mass-shell field. -/
theorem gapTransferLeaf_of_oneSided {D : ContinuumSchwingerData N} {hN : IsNonAbelianSUN N}
    (R : OSHilbertReconstruction N (D.toEuclideanOSPackage hN))
    (h : ContinuumOneSidedDecay R D.Δ)
    (hP : ∀ (ψ : R.core), inner ℝ R.vacuum ψ.1 = 0 →
      (D.Δ ^ 2) * ‖ψ.1‖ ^ 2 + ∑ j : Fin 3, ‖R.D_space j ψ‖ ^ 2 ≤ ‖R.H ψ‖ ^ 2) :
    OSSpectralGapTransferLeaf D hN R :=
  ⟨semigroup_mass_gap_of_oneSided R h, hP⟩

end YMCentre.OSGapConverter
