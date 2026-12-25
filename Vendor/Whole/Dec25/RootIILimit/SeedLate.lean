import Vendor.Whole.Dec25.RootIILimit.SeedCollapse

/-!
# A gap at weak coupling of neighbours would exclude the evolution clause for every renormalisation that is bounded below

The coupling of neighbouring points at the time `τ` is `ε = e^{−2τ}/(ħZ)²`, so at late times it is as small as one likes, uniformly in `n`, when `Z` is bounded below.

* `WeakGap T` (a named proposition here; **proved** the same day as `weakGap` in `FlipGap.lean`, from `CircleBox.exists_uniform_gap`): for some `ε₀, γ > 0` the gap of the Hamiltonian of `n + 1` points is at least `γ` for all `n` and all `ε ≤ ε₀`. At `ε = 0` it is
  `gap_zero`; for `ε ≤ c/(n + 1)` it is `gap_lower`. The range `c/(n + 1) < ε ≤ ε₀` is covered by `weakGap`.
* **`no_field_of_weakGap`**: under `WeakGap`, with `Z ħ n ≥ z > 0` and insertions of a slope bounded in `n`, no field has both the clause on the evolution and `GowdyField.Clauses`.
* **`renormalised_no_field`**: so with `Renormalised`, the condition of `RootII'`, there is `δ > 0` such that this holds for all `ħ < δ`.

So a proof of `WeakGap` would show that `GowdyExistenceWith Renormalised` cannot be reached with such insertions, and a proof of `GowdyCore'` with them needs its negation. Conditional: nothing
here decides `WeakGap`.

Used by name: `not_signal_of_gap` (`SeedCollapse.lean`), `gRen_eps` (`Root/Lattice.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-- **A gap uniform in the number of points at weak coupling of neighbours.** A hypothesis in this file; a theorem of the tree
(`weakGap`, `FlipGap.lean`). -/
def WeakGap : Prop := ∃ ε₀ γ : ℝ, 0 < ε₀ ∧ 0 < γ ∧ ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → γ ≤ gapN T n ε

variable {T}

/-- **Under `WeakGap` no field has the clause on the evolution and the clauses of the field**, for a renormalisation bounded below. -/
theorem no_field_of_weakGap (hG : WeakGap T) {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hħ : 0 < ħ) (hz0 : 0 < z) (hz : ∀ n, z ≤ Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v))
    {r : ℕ → ℕ} (hr : StrictMono r) {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {Ω : ∀ τ, Q.H τ} (H : EvolutionClause T (gRen Z ħ) (fun _ => A) V r θ Q Ω) : ¬ Q.Clauses := fun h => by
  obtain ⟨ε₀, γ, h0, hγ, hg⟩ := hG
  have ht : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / (ħ * z) ^ 2) atTop (𝓝 (0 / (ħ * z) ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_le_const h0).exists
  have k1 : ∀ n, γ ≤ gapN T n (eps (gRen Z ħ) n τ) := fun n => hg n _ (eps_nonneg _ _ _) (by
    have hn : 0 ≤ ħ * Z ħ n := (mul_pos hħ (hz0.trans_le (hz n))).le
    rw [gRen_eps n hn]
    refine le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_) hτ
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hz n) hħ.le) 2)
  have k2 : Tendsto (fun n => ((r n : ℝ) + 1) * gapN T (r n) (eps (gRen Z ħ) (r n) τ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (k1 (r n)) (by positivity)) (Tendsto.atTop_mul_const hγ ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop)
  exact not_signal_of_gap (τ := τ) hL (laws_of_flow hV) hA k2 h.evolution_refl H h

/-- **With the renormalisation of `RootII'`**: under `WeakGap` no field has both, for all small `ħ`. -/
theorem renormalised_no_field (hG : WeakGap T) (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} (hR : Renormalised Z A f)
    {V : ℝ → ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n))
    (hA : ∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, Slope C (A ħ n v)) : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ r : ℕ → ℕ, StrictMono r → ∀ (θ : ℕ → ℝ → ℝ)
      (Q : GowdyField L) (Ω : ∀ τ, Q.H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) r θ Q Ω → ¬ Q.Clauses := by
  obtain ⟨δ, h1, h2⟩ := hR.Z_classical (1 / 2) (by norm_num)
  refine ⟨δ, h1, fun ħ hħ hδ r hr θ Q Ω H => no_field_of_weakGap hG hħ (z := 1 / 2) (by norm_num) (fun n => ?_) hL (hV ħ hħ) (hA ħ hħ) hr H⟩
  have := (abs_lt.1 (h2 ħ hħ hδ n)).1
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.no_field_of_weakGap
#print axioms RH.GravityLaw.RootIILimit.renormalised_no_field
