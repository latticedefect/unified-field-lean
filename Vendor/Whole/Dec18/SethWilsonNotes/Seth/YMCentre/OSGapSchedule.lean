import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.OSGapConverter

/-!
# The one-sided inequality on the Wilson schedule (`YMCentre/OSGapSchedule.lean`), PATH_PLAN T2

`ScheduleOneSidedRPDecay os Δ` states PATH_PLAN §1.2's one-sided RP decay on the objects that the
OS package actually carries, along its own schedule `(L_k, a_k, β_k)` (`Statements.lean:533-543`):
* expectation: `StatementsV3.wilsonExpectation` (`Statements.lean:288`);
* observables: `os.latObs` (`Statements.lean:545`), one positive-time product `∏ latObs`;
* reflection Θ: `os.obsReflect` (`Statements.lean:518`) on labels and `timeReflect`
  (`Statements.lean:101`) on points, exactly as in `os2_reflection_positivity` (`:612`);
* translation τ_t: `· + euclideanTimePoint t` (`Statements.lean:93`) before `continuumToLattice`
  (`Statements.lean:464`).
The bound is required at each window time eventually in `k`, uniformly in nothing else.

`scheduleOneSided_iff`: for every OS reconstruction `R` of `os`, it is EQUIVALENT to
`ContinuumOneSidedDecay R Δ`, hence (`continuumOneSided_iff`) to the `semigroup_mass_gap` shape.
The proof uses `schwinger_from_wilson` (`Statements.lean:580`), `os_inner_product`,
`osState_time_shift`, `osState_zero` and `V3Content.append_reflect_injective`. No lattice
transfer matrix or lattice Hilbert space is used or constructed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.OSGapSchedule

open StatementsV3 YMSpec YMCentre.OSGapConverter Filter

variable {N : ℕ}

/-- Stage-`k` Wilson value of `⟨Θ(∏ O_i(x_i)) · ∏ O_i(x_i + t e₀)⟩`. -/
def latGram (os : EuclideanOSPackage N) (k : ℕ) {r : ℕ} (ops : Fin r → os.Obs)
    (xs : Fin r → Spacetime4D) (t : ℝ) : ℝ :=
  @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
    (fun U => ∏ i : Fin (r + r),
      os.latObs k (Fin.append (os.obsReflect ∘ ops) ops i)
        (continuumToLattice (os.L_k k) (os.a_k k)
          (Fin.append (timeReflect ∘ xs) (fun j => xs j + euclideanTimePoint t) i)) U)

/-- Stage-`k` Wilson value of `⟨∏ O_i(x_i)⟩`. -/
def latOne (os : EuclideanOSPackage N) (k : ℕ) {r : ℕ} (ops : Fin r → os.Obs)
    (xs : Fin r → Spacetime4D) : ℝ :=
  @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
    (fun U => ∏ i : Fin r, os.latObs k (ops i) (continuumToLattice (os.L_k k) (os.a_k k) (xs i)) U)

/-- **The decisive one-sided inequality on the schedule.** For every positive-time product
observable, every `δ > 0`, some `K` and windows `[T₁, 2T₁]` of arbitrarily large `T₁`: at each
window time the stage-`k` connected RP Gram value is eventually `≤ K e^{-(Δ-δ)t}`. -/
def ScheduleOneSidedRPDecay (os : EuclideanOSPackage N) (Δ : ℝ) : Prop :=
  ∀ (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
    Function.Injective xs → (∀ (i : Fin r), 0 < xs i 0) →
    ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Set.Icc T₁ (2 * T₁),
      ∀ᶠ k in atTop, latGram os k ops xs t - latOne os k ops xs ^ 2 ≤
        K * Real.exp (-((Δ - δ) * t))

variable {os : EuclideanOSPackage N}

lemma inner_vacuum_osState (R : OSHilbertReconstruction N os) {r : ℕ} (ops : Fin r → os.Obs)
    (xs : Fin r → Spacetime4D) (h : Function.Injective xs) (hp : ∀ i, 0 < xs i 0) :
    inner ℝ R.vacuum (R.osState r ops xs) = os.schwingerN r ops xs := by
  rw [← R.osState_zero Fin.elim0 Fin.elim0,
    R.os_inner_product 0 r Fin.elim0 ops Fin.elim0 xs (fun a => a.elim0) (fun i => i.elim0) h hp,
    Fin.append_left_nil _ _ rfl, Fin.append_left_nil _ _ rfl]
  have key : ∀ (n : ℕ) (hn : n = r),
      os.schwingerN n (ops ∘ Fin.cast hn) (xs ∘ Fin.cast hn) = os.schwingerN r ops xs := by
    intro n hn; subst hn; rfl
  exact key _ _

lemma tendsto_latOne (R : OSHilbertReconstruction N os) {r : ℕ} (ops : Fin r → os.Obs)
    (xs : Fin r → Spacetime4D) (h : Function.Injective xs) (hp : ∀ i, 0 < xs i 0) :
    Tendsto (fun k => latOne os k ops xs) atTop
      (nhds (inner ℝ R.vacuum (R.osState r ops xs))) := by
  rw [inner_vacuum_osState R ops xs h hp]
  exact os.schwinger_from_wilson r ops xs h

lemma tendsto_latGram (R : OSHilbertReconstruction N os) {r : ℕ} (ops : Fin r → os.Obs)
    (xs : Fin r → Spacetime4D) (h : Function.Injective xs) (hp : ∀ i, 0 < xs i 0) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun k => latGram os k ops xs t) atTop
      (nhds (inner ℝ (R.osState r ops xs) (R.T t (R.osState r ops xs)))) := by
  have h' : Function.Injective (fun j => xs j + euclideanTimePoint t) :=
    fun a b hab => h (add_right_cancel hab)
  have hp' : ∀ j, 0 < (xs j + euclideanTimePoint t) 0 := by
    intro j; simp only [Pi.add_apply, euclideanTimePoint, Pi.single_eq_same]; linarith [hp j]
  rw [R.osState_time_shift t ht r ops xs h hp, R.os_inner_product r r ops ops xs _ h hp h' hp']
  exact os.schwinger_from_wilson _ _ _ (V3Content.append_reflect_injective xs _ h hp h' hp')

lemma tendsto_latConnected (R : OSHilbertReconstruction N os) {r : ℕ} (ops : Fin r → os.Obs)
    (xs : Fin r → Spacetime4D) (h : Function.Injective xs) (hp : ∀ i, 0 < xs i 0) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun k => latGram os k ops xs t - latOne os k ops xs ^ 2) atTop
      (nhds (connectedGram R (R.osState r ops xs) t)) :=
  (tendsto_latGram R ops xs h hp ht).sub ((tendsto_latOne R ops xs h hp).pow 2)

/-- **Schedule form ⟺ continuum form**, for every OS reconstruction `R` of `os`. -/
theorem scheduleOneSided_iff (R : OSHilbertReconstruction N os) (Δ : ℝ) :
    ScheduleOneSidedRPDecay os Δ ↔ ContinuumOneSidedDecay R Δ := by
  constructor
  · intro hS r ops xs h hp δ hδ
    obtain ⟨K, hK⟩ := hS r ops xs h hp δ hδ
    refine ⟨K, fun T₀ => ?_⟩
    obtain ⟨T₁, hT₁, hwin⟩ := hK (max T₀ 0)
    refine ⟨T₁, (le_max_left _ _).trans hT₁, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := ((le_max_right _ _).trans hT₁).trans ht.1
    exact le_of_tendsto (tendsto_latConnected R ops xs h hp ht0) (hwin t ht)
  · intro hC r ops xs h hp δ hδ
    have hgap := (continuumOneSided_iff R Δ).mp hC
    obtain ⟨K, hK⟩ := oneSided_of_semigroup_mass_gap R hgap r ops xs h hp δ hδ
    refine ⟨K + 1, fun T₀ => ?_⟩
    obtain ⟨T₁, hT₁, hwin⟩ := hK (max T₀ 0)
    refine ⟨T₁, (le_max_left _ _).trans hT₁, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := ((le_max_right _ _).trans hT₁).trans ht.1
    have hlt : connectedGram R (R.osState r ops xs) t < (K + 1) * Real.exp (-((Δ - δ) * t)) := by
      have := hwin t ht
      have he := Real.exp_pos (-((Δ - δ) * t))
      nlinarith
    exact (tendsto_latConnected R ops xs h hp ht0).eventually (eventually_le_nhds hlt)

/-- **T2 end to end.** The schedule one-sided inequality gives `semigroup_mass_gap`. -/
theorem semigroup_mass_gap_of_schedule (R : OSHilbertReconstruction N os) {Δ : ℝ}
    (h : ScheduleOneSidedRPDecay os Δ) :
    ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ :=
  semigroup_mass_gap_of_oneSided R ((scheduleOneSided_iff R Δ).mp h)

/-- The gap leaf from the schedule inequality plus the separate Poincaré mass-shell field. -/
theorem gapTransferLeaf_of_schedule {D : ContinuumSchwingerData N} {hN : IsNonAbelianSUN N}
    (R : OSHilbertReconstruction N (D.toEuclideanOSPackage hN))
    (h : ScheduleOneSidedRPDecay (D.toEuclideanOSPackage hN) D.Δ)
    (hP : ∀ (ψ : R.core), inner ℝ R.vacuum ψ.1 = 0 →
      (D.Δ ^ 2) * ‖ψ.1‖ ^ 2 + ∑ j : Fin 3, ‖R.D_space j ψ‖ ^ 2 ≤ ‖R.H ψ‖ ^ 2) :
    OSSpectralGapTransferLeaf D hN R :=
  gapTransferLeaf_of_oneSided R ((scheduleOneSided_iff R D.Δ).mp h) hP

end YMCentre.OSGapSchedule
