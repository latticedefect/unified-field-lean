import Vendor.Whole.Dec25.RootIILimit.TimesEnergy
import Vendor.Whole.Dec25.RootIILimit.TimesSmooth

/-!
# The limit field of the lattices: with nothing assumed for a frozen coupling, and for the Gowdy couplings from the bound of the commutator

* **`exists_isLimit_static`**: when the coupling of neighbouring points does not depend on the time, along every sequence of lattices a subsequence of the correlations of all
  products of insertions, at all times, converges to those of a `GowdyField` with the nine clauses `LimitClauses`. Nothing is assumed about the interacting theory:
  `UniformTimes` is a theorem (`uniformTimes_static`).
* **`frozen_gowdy_limit`**: in particular for the Gowdy lattices with the coupling frozen at its value at any time `σ`, any lapse `c(τ)`, any bounded renormalisation, and observables that
  distinguish the points of the table; the lattice evolutions are constructed.
* `rateBound_gowdy`: the rate of the Gowdy lattices is at most a multiple of `n + 1` when `Z ħ n` is bounded in `n`.
* **`exists_isLimit_gowdy_of_speed`**, `exists_isLimit_gowdy_of_energy`: for the couplings `gRen Z ħ`, `cCl ħ` themselves the limit field follows from `UniformSpeed`, or from
  `UniformEnergy`. **These two are conditional**: neither proposition is proved for a coupling that depends on the time.

What `LimitClauses` does not say: that the limit is not trivial. With `Z = 1` and insertions that are not rescaled the smeared fields may become numbers in the limit
(`notes/Root.verify.md`, item 2), and nothing here excludes it.

Used by name: `uniformTimes_static`, `uniformTimes_of_speed`, `uniformTimes_of_energy` (`TimesEnergy.lean`), `exists_isLimit`, `exists_isLimit_gowdy` (`Existence.lean`), `gRen_data`,
`gRen_rate`, `gRen_sq`, `exists_latticeFlow` (`Root/`), `exists_separating_slope` (`TimesSmooth.lean`). New: the joins above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. Couplings that do not depend on the time -/

/-- **The limit field, with nothing assumed, when the coupling of neighbouring points does not depend on the time.** -/
theorem exists_isLimit_static {g : ℕ → ℝ} {c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs} (hL : 0 < L)
    (hr : ∀ n, Continuous (rate L (fun n _ => g n) c n)) (hM : RateBound L (fun n _ => g n) c) (hV : ∀ n, IsLatticeFlow T L (fun n _ => g n) c n (V n))
    (hA : ∀ v, ∃ C, ∀ n, ‖(B n v).1‖ ≤ C) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v)) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (fun n _ => g n) (fun _ => B) V (p ∘ q) ∧ LimitClauses Q :=
  exists_isLimit T hL (ε' := fun _ _ => 0) (fun n τ => eps_static n τ) (fun _ => continuous_const) hr hV (fun _ => hA)
    (uniformTimes_static T hr hV hB hL hM) hp

/-- The rate with the coupling frozen at the time `σ` and the lapse `c`. -/
theorem rate_frozen {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (σ : ℝ) (c : ℝ → ℝ) (τ : ℝ) :
    rate L (fun n _ => gRen Z ħ n σ) (fun _ => c) n τ = c τ * (ħ * Z ħ n * Real.exp σ * ((n : ℝ) + 1) / (2 * L)) := by
  rw [rate, scaleL, gRen_sq n hn.le, Real.coe_toNNReal _ (by positivity)]

/-- **The Gowdy lattices with the coupling frozen at its value at the time `σ` have a limit field, with nothing assumed**: observables that distinguish the points of the table,
evolutions of the lattices, and along every sequence of lattices a subsequence whose correlations at all times converge to those of a field with `LimitClauses`. The lapse
`c = e^{−σ}` gives the rate of the Gowdy lattices. -/
theorem frozen_gowdy_limit {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) {z : ℝ} (hz : ∀ n, Z ħ n ≤ z) (hL : 0 < L) (σ : ℝ) {c : ℝ → ℝ}
    (hc : Continuous c) : ∃ (f : ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧
      (∀ n, IsLatticeFlow T L (fun n _ => gRen Z ħ n σ) (fun _ => c) n (V n)) ∧
      UniformTimes L (fun _ _ => f) V (vac0 T fun n _ => gRen Z ħ n σ) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L,
        Q.IsLimit T (fun n _ => gRen Z ħ n σ) (fun _ _ => f) V (p ∘ q) ∧ LimitClauses Q := by
  have hn : ∀ n, 0 < ħ * Z ħ n := fun n => mul_pos hħ (hZ n)
  have hr : ∀ n, Continuous (rate L (fun n _ => gRen Z ħ n σ) (fun _ => c) n) := fun n => by
    rw [funext (rate_frozen n (hn n) hL σ c)]
    exact hc.mul continuous_const
  have hM : RateBound L (fun n _ => gRen Z ħ n σ) (fun _ => c) := fun R => by
    obtain ⟨M, hM0, hM⟩ := exists_bound_Icc hc R
    have hz0 : 0 < z := (hZ 0).trans_le (hz 0)
    refine ⟨M * (ħ * z * Real.exp σ / (2 * L)), by positivity, fun n r hrR => ?_⟩
    have hn' := hn n
    rw [rate_frozen n (hn n) hL, abs_mul, abs_of_nonneg (show 0 ≤ ħ * Z ħ n * Real.exp σ * ((n : ℝ) + 1) / (2 * L) by positivity)]
    have k1 := hM r hrR
    rw [Real.norm_eq_abs] at k1
    have k2 : ħ * Z ħ n * Real.exp σ * ((n : ℝ) + 1) / (2 * L) ≤ ħ * z * Real.exp σ * ((n : ℝ) + 1) / (2 * L) := by
      have := hz n; gcongr
    refine (mul_le_mul k1 k2 (by positivity) hM0).trans (le_of_eq ?_)
    ring
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  choose V hV using fun n => exists_latticeFlow T L (fun n _ => gRen Z ħ n σ) (fun _ => c) n (ε' := fun _ => 0) (eps_static (g := fun n => gRen Z ħ n σ) n)
    continuous_const (hr n)
  have hB : ∀ v, ∃ C, ∀ _ : ℕ, Slope C (f v) := fun v => (hs v).imp fun _ h _ => h
  exact ⟨f, V, hf, hV, uniformTimes_static T (B := fun _ => f) hr hV hB hL hM, fun p hp =>
    exists_isLimit_static T (B := fun _ => f) hL hr hM hV (fun v => ⟨_, fun _ => le_rfl⟩) hB hp⟩

/-! ## 2. The Gowdy couplings -/

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L)
include hħ hZ hL

/-- The rate of the Gowdy lattices is at most a multiple of the number of points. -/
theorem rateBound_gowdy {z : ℝ} (hz : ∀ n, Z ħ n ≤ z) : RateBound L (gRen Z ħ) (cCl ħ) := fun _ => by
  have hz0 : 0 < z := (hZ 0).trans_le (hz 0)
  refine ⟨ħ * z / (2 * L), by positivity, fun n r _ => ?_⟩
  have h1 := hZ n
  rw [gRen_rate n (mul_pos hħ h1) hL, abs_of_nonneg (by positivity)]
  have k2 : ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) ≤ ħ * z * ((n : ℝ) + 1) / (2 * L) := by
    have := hz n; gcongr
  refine k2.trans (le_of_eq ?_)
  ring

variable {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
include hV

/-- **`UniformTimes` for the Gowdy couplings from the bound of the commutator.** Conditional on `UniformSpeed`. -/
theorem uniformTimes_gowdy_of_speed (hB : ∀ n v, ∃ C, Slope C (A n v))
    (HS : UniformSpeed L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ))) : UniformTimes L (fun _ => A) V (vac0 T (gRen Z ħ)) :=
  uniformTimes_of_speed T (fun n => ⟨_, (gRen_data n (mul_pos hħ (hZ n)) hL).1, (gRen_data n (mul_pos hħ (hZ n)) hL).2.1⟩)
    (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV (fun _ _ => (norm_vac _ _ _).le) hB HS

/-- `UniformTimes` for the Gowdy couplings from the energy above the lowest one. Conditional on `UniformEnergy`. -/
theorem uniformTimes_gowdy_of_energy {z : ℝ} (hz : ∀ n, Z ħ n ≤ z) (hB : ∀ v, ∃ C, ∀ n, Slope C (A n v))
    (HE : UniformEnergy T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ))) : UniformTimes L (fun _ => A) V (vac0 T (gRen Z ħ)) :=
  uniformTimes_of_energy T (fun n => ⟨_, (gRen_data n (mul_pos hħ (hZ n)) hL).1, (gRen_data n (mul_pos hħ (hZ n)) hL).2.1⟩)
    (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV (fun _ _ => (norm_vac _ _ _).le) hL (rateBound_gowdy hħ hZ hL hz) hB HE

/-- **The limit field of the Gowdy lattices from the bound of the commutator.** Conditional on `UniformSpeed`. -/
theorem exists_isLimit_gowdy_of_speed (hA : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) (hB : ∀ n v, ∃ C, Slope C (A n v))
    (HS : UniformSpeed L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ))) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) (fun _ => A) V (p ∘ q) ∧ LimitClauses Q :=
  exists_isLimit_gowdy T hħ hZ hL hV hA (uniformTimes_gowdy_of_speed T hħ hZ hL hV hB HS) hp

/-- The limit field of the Gowdy lattices from the energy above the lowest one. Conditional on `UniformEnergy`. -/
theorem exists_isLimit_gowdy_of_energy {z : ℝ} (hz : ∀ n, Z ħ n ≤ z) (hA : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) (hB : ∀ v, ∃ C, ∀ n, Slope C (A n v))
    (HE : UniformEnergy T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ))) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) (fun _ => A) V (p ∘ q) ∧ LimitClauses Q :=
  exists_isLimit_gowdy T hħ hZ hL hV hA (uniformTimes_gowdy_of_energy T hħ hZ hL hV hz hB HE) hp

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_static
#print axioms RH.GravityLaw.RootIILimit.frozen_gowdy_limit
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_gowdy_of_speed
#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_gowdy_of_speed
#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_gowdy_of_energy
