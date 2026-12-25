import Vendor.Whole.Dec25.HurwitzGauge.HurwitzFourD

/-!
# The 4D gap for the steps of any non-central points of `SU(2)`

`HurwitzFourD.hurwitz_fourD_gap` gives a volume-uniform gap for the 4D theory whose plaquette weight is the density of `k ≥ k₀(p)`
steps of the Hurwitz quaternions of norm `p`. **The arithmetic does no work in it.** Here the theorem is stated as what it is:

* `stepWeight`: the weight `dens_k/(1 + ε)` for any finite nonempty set of points with `(½ tr)² ≤ 1 - σ²`, `σ > 0`.
* **`steps_fourD_gap`**: for every such set there is `k₀` such that for all `k ≥ k₀` the 4D theory has a volume-uniform gap.
* `one_point_fourD_gap`: the steps of one arbitrary non-central element of `SU(2)` are enough.
* **`hurwitz_fourD_gap_of_steps`**: the gap of the Hurwitz weight is the instance `u = hurwitzPoint p` of `steps_fourD_gap`. What it
  uses of the quaternions is `4p - (tr x)² ≥ 3`, that is, that none is central.

Used by name: `dens`, `continuous_dens`, `dens_conj`, `dens_inv`, `abs_dens_sub_one_le`, `abs_coef_le_gap` (`ClassStep.lean`),
`uniformGapW_of_lo` (`WeightGap.lean`), `hurwitzPoint_off_centre`, `hurwitzKappa` (`HurwitzPlaquette.lean`). New: the generic
statement in the tree, first compiled by two independent checkers of this folder.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D
open RH.DLadder.Four RH.HurwitzWalk
open YMCentre.Compactified (halfReTr)

variable {ι : Type*} {s : Finset ι} {u : ι → SUN 2}

/-- **The plaquette weight of `k ≥ 4` class steps** `dens_k/(1 + ε)`, for any bound `ε < 1` of `|dens_k - 1|`. -/
def stepWeight (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ} (hk : 4 ≤ k)
    {ε : ℝ} (hε1 : ε < 1) (hε : ∀ U, |dens s u k U - 1| ≤ ε) : PlaqWeight 2 where
  w U := dens s u k U / (1 + ε)
  cont := (continuous_dens hs hσ h hk).div_const _
  conj g h := by rw [dens_conj]
  inv g := by rw [dens_inv]
  c := (1 - ε) / (1 + ε)
  c_pos := div_pos (by linarith) (by linarith [(abs_nonneg _).trans (hε 1)])
  lo U := div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hε U)).1]) (by linarith [(abs_nonneg _).trans (hε 1)])
  hi U := by
    rw [div_le_one (by linarith [(abs_nonneg _).trans (hε 1)])]
    linarith [(abs_le.1 (hε U)).2]

theorem stepWeight_gap (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) {ε : ℝ} (hε1 : ε < 1) (hε : ∀ U, |dens s u k U - 1| ≤ ε) (h160 : 160 * ε < 1) :
    UniformGapW (stepWeight hs hσ h hk hε1 hε) := by
  have h0 := (abs_nonneg _).trans (hε 1)
  refine uniformGapW_of_lo _ ?_
  show 40 * (1 - ((1 - ε) / (1 + ε)) ^ 2) < 1
  have e : 1 - ((1 - ε) / (1 + ε)) ^ 2 = 4 * ε / (1 + ε) ^ 2 := by
    have : (1 : ℝ) + ε ≠ 0 := by linarith
    field_simp; ring
  rw [e]
  have h1 : 4 * ε / (1 + ε) ^ 2 ≤ 4 * ε := div_le_self (by linarith) (by nlinarith)
  linarith

/-- **The 4D gap for the steps of any finite nonempty set of non-central points of `SU(2)`.** No quaternion, no prime and no Hecke
operator enters. -/
theorem steps_fourD_gap (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) :
    ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∃ (ω : PlaqWeight 2) (ε : ℝ), 0 ≤ ε ∧ 160 * ε < 1 ∧
      (∀ U, ω.w U = dens s u k U / (1 + ε)) ∧ UniformGapW ω := by
  have hr0 := (gapR_pos σ).le
  have ht : Tendsto (fun j : ℕ => gapR σ ^ j / σ ^ 4) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (gapR_lt_one hσ)).div_const (σ ^ 4)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 160 by norm_num)))
  refine ⟨J + 4, by omega, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hlt := hJ (k - 4) (by omega)
  have hε := abs_dens_sub_one_le hs hσ h hk4 hr0 fun n hn => abs_coef_le_gap hs hσ h hn
  have h160 : 160 * (gapR σ ^ (k - 4) / σ ^ 4) < 1 := by linarith
  have hε1 : gapR σ ^ (k - 4) / σ ^ 4 < 1 := by linarith
  exact ⟨stepWeight hs hσ h hk4 hε1 hε, _, (abs_nonneg _).trans (hε 1), h160, fun U => rfl,
    stepWeight_gap hs hσ h hk4 hε1 hε h160⟩

/-- **One arbitrary non-central element of `SU(2)` is enough.** -/
theorem one_point_fourD_gap (g : SUN 2) (hg : halfReTr g ^ 2 < 1) :
    ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∃ (ω : PlaqWeight 2) (ε : ℝ), 0 ≤ ε ∧ 160 * ε < 1 ∧
      (∀ U, ω.w U = dens ({()} : Finset Unit) (fun _ => g) k U / (1 + ε)) ∧ UniformGapW ω :=
  steps_fourD_gap ⟨(), by simp⟩ (Real.sqrt_pos.2 (sub_pos.2 hg)) fun _ _ => by
    rw [Real.sq_sqrt (sub_pos.2 hg).le]; linarith

/-- **`hurwitz_fourD_gap` is an instance of `steps_fourD_gap`**: only `hurwitzPoint_off_centre` is used. -/
theorem hurwitz_fourD_gap_of_steps {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∃ (ω : PlaqWeight 2) (ε : ℝ), 0 ≤ ε ∧ 160 * ε < 1 ∧
      (∀ U, ω.w U = dens (S p) (hurwitzPoint p) k U / (1 + ε)) ∧
      (∀ n : ℕ, ∫ U, ω.w U * chiK n U ∂(sunHaar 2) = ((n : ℝ) + 1) * hurwitzKappa p n ^ k / (1 + ε)) ∧
      UniformGapW ω := by
  obtain ⟨k₀, h4, h⟩ := steps_fourD_gap (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp)
  refine ⟨k₀, h4, fun k hk => ?_⟩
  obtain ⟨ω, ε, h0, h1, h2, h3⟩ := h k hk
  refine ⟨ω, ε, h0, h1, h2, fun n => ?_, h3⟩
  have e : ∀ U, ω.w U * chiK n U = dens (S p) (hurwitzPoint p) k U * chiK n U / (1 + ε) := fun U => by rw [h2]; ring
  simp only [e]
  rw [integral_div, integral_dens_mul_chiK (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp)
    (h4.trans hk), coef_eq_hurwitzKappa hp.pos]

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.steps_fourD_gap
#print axioms RH.HurwitzGauge.one_point_fourD_gap
#print axioms RH.HurwitzGauge.hurwitz_fourD_gap_of_steps
