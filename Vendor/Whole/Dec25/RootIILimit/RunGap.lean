import Vendor.Whole.Dec25.RootIILimit.SeedCollapse

/-!
# The gap of the lattice against the size of the insertions

`gap_closes` (`SeedCollapse.lean`) bounds `(n + 1) · gapN` for insertions whose slope is bounded in the number of points. Here the slope may grow: at most `C · S n`, with any positive
numbers `S n`, for any couplings `g`. The bound becomes `(n + 1) · gapN ≤ C · S n ^ 2`.

* `line_of_near`, `commute_of_near`, `not_signal_of_near`: if every state made at one time `τ` tends to a multiple of the lowest state of that time, then in a limit field with the clause on the
  evolution the space of that time is one line, all unitary operators of the space of the time `0` commute, and `GowdyField.Clauses` fails.
* `made_near_line_scaled`: `made_near_line` with slopes `C · S n`.
* `HasFields T L g A V`: every sequence of lattices has a further subsequence with a limit field that has the clauses and the clause on the evolution. It is what the last conjunct of
  `GowdyExistenceWith` gives at one `ħ` (`hasFields_of_root`) and what `CoreInputs'` gives (`hasFields_of_core`).
* **`gap_le_scale`**: `HasFields` and slopes `C · S n` at the time `τ` give one `C` with `(n + 1) · gapN T n (eps g n τ) ≤ C · S n ^ 2` for every `n`. `gap_le_scale_of_core`: from `CoreInputs'`.
  The last `example` recovers the statement of `gap_closes`.

**These are necessary conditions.** No instance of `CoreInputs'` is known in the tree, and neither `HasFields` nor `RootIIWindow` is known to be satisfiable. For insertions that grow with the
number of points the field `tests` of `CoreInputs'` is not known either: `uniformTests_seed` (`SliceTests.lean`) is for insertions bounded in the sup norm, and `not_uniformTests_unbounded`
shows that it can fail for others.

**What is special here and what is not.** `gap_le_scale` is a statement at one time: it uses the evolution only through `V τ τ = 1`, the energy an insertion costs
(`insertion_near_line`), and one pair of fields that do not commute (`signal`). Nothing about the billiard table or about the Gowdy couplings enters it. The table enters only where
`weakGap` is used and the Gowdy couplings only through `gRen_rate` (`RunPhysical.lean`).

Used by name: `insertion_near_line`, `gapN`, `gapN_pos` (`SeedGap.lean`), `exists_subseq_atTop` (`SeedCollapse.lean`), `test_bound` (`TimesPhase.lean`), `latMade`, `latRef`, `EvolutionClause`, `freeRate`,
`ClassicalLimit`, `GowdyExistenceWith` (`Statement.lean`), `CoreInputs'`, `exists_field_all` (`Existence.lean`), `flow_translation`, `gRen_data` (`FlowUnique.lean`), `laws_of_flow` (`Words.lean`).
The proofs of `made_near_line_scaled` and `line_of_near` are those of `made_near_line` and `line_of_gap` (`SeedCollapse.lean`) with the scale put in and with the hypothesis on the gap
replaced by its consequence. New: the scale, the general coupling, and the form from the limit fields.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. A field whose states at one time all lie near the lowest state -/

section near

variable {T} {g : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {τ : ℝ} {Q : GowdyField L}
  {Ω : ∀ τ, Q.H τ} (hV : Laws V)
  (hnear : ∀ u : List (ℕ × Test L), ∃ c : ℕ → ℂ, Tendsto (fun n => ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖) atTop (𝓝 0))
  (hU : ∀ τ x, Q.U τ τ x = x) (H : EvolutionClause T g A V r θ Q Ω)
include hV hnear hU H

/-- **T0. The space of the time `τ` is one line.** -/
theorem line_of_near (x : Q.H τ) : ∃ c : ℂ, x = c • Ω τ := by
  have mat : ∀ u u' : List (ℕ × Test L), Tendsto (fun n => ⟪latMade T g θ A (r n) τ u, latMade T g θ A (r n) τ u'⟫_ℂ) atTop (𝓝 ⟪made Q Ω τ u, made Q Ω τ u'⟫_ℂ) :=
    fun u u' => by
      have := H.matrix τ τ u u'
      rw [hU] at this
      exact this.congr fun n => by rw [hV.1]; rfl
  have hone : ∀ u, ‖made Q Ω τ u‖ = 1 := fun u => by
    have h1 := (mat u u).norm
    have h2 := tendsto_nhds_unique (h1.congr fun n => by rw [norm_inner_self, norm_latMade, one_mul]) tendsto_const_nhds
    rw [norm_inner_self] at h2
    nlinarith [norm_nonneg (made Q Ω τ u)]
  have hO : ‖Ω τ‖ = 1 := hone []
  have hO0 : Ω τ ≠ 0 := fun h => by rw [h, norm_zero] at hO; exact zero_ne_one hO
  have key : ∀ u, made Q Ω τ u ∈ Submodule.span ℂ {Ω τ} := fun u => by
    obtain ⟨c, hc⟩ := hnear u
    have h1 : 1 ≤ ‖⟪Ω τ, made Q Ω τ u⟫_ℂ‖ := by
      have h2 := (mat [] u).norm
      have h3 : Tendsto (fun n => 1 - 2 * ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖) atTop (𝓝 (1 - 2 * 0)) := (hc.const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at h3
      refine le_of_tendsto_of_tendsto' h3 h2 fun n => ?_
      set x := latMade T g θ A (r n) τ u with hx
      set y := latRef T g θ (r n) τ with hy
      have ny : ‖y‖ = 1 := norm_latRef T g θ (r n) τ
      have nx : ‖x‖ = 1 := norm_latMade T g θ A (r n) τ u
      show _ ≤ ‖⟪y, x⟫_ℂ‖
      have a1 : ⟪y, x⟫_ℂ = c n + ⟪y, x - c n • y⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ny]; simp
      have a2 : ‖⟪y, x - c n • y⟫_ℂ‖ ≤ ‖x - c n • y‖ := (norm_inner_le_norm _ _).trans (by rw [ny, one_mul])
      have a3 : 1 - ‖x - c n • y‖ ≤ ‖c n‖ := by
        have := norm_sub_norm_le x (c n • y)
        rw [norm_smul, ny, nx, mul_one] at this
        linarith
      have a4 := norm_sub_le (⟪y, x⟫_ℂ) (⟪y, x - c n • y⟫_ℂ)
      rw [show ⟪y, x⟫_ℂ - ⟪y, x - c n • y⟫_ℂ = c n by rw [a1]; ring] at a4
      linarith
    have h4 : ‖⟪Ω τ, made Q Ω τ u⟫_ℂ‖ = ‖Ω τ‖ * ‖made Q Ω τ u‖ :=
      le_antisymm (norm_inner_le_norm _ _) (by rw [hO, hone, one_mul]; exact h1)
    have hm0 : made Q Ω τ u ≠ 0 := fun h => by have := hone u; rw [h, norm_zero] at this; exact zero_ne_one this
    obtain ⟨d, -, hd⟩ := (norm_inner_eq_norm_iff hO0 hm0).1 h4
    exact Submodule.mem_span_singleton.2 ⟨d, hd.symm⟩
  have hle : Submodule.span ℂ (range (made Q Ω τ)) ≤ Submodule.span ℂ {Ω τ} := Submodule.span_le.2 (by rintro _ ⟨u, rfl⟩; exact key u)
  have hx : x ∈ closure (Submodule.span ℂ {Ω τ} : Set (Q.H τ)) := (H.cyclic τ).mono hle x
  rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨c, hc.symm⟩

/-- **All the fields of all times commute.** -/
theorem commute_of_near (S S' : Q.H 0 ≃ₗᵢ[ℂ] Q.H 0) : Commute S S' := by
  have h1 : ∀ x : Q.H 0, ∃ c : ℂ, x = c • Q.U 0 τ (Ω τ) := fun x => by
    obtain ⟨c, hc⟩ := line_of_near hV hnear hU H ((Q.U 0 τ).symm x)
    exact ⟨c, by rw [← map_smul, ← hc, LinearIsometryEquiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ := h1 (S (Q.U 0 τ (Ω τ)))
  obtain ⟨b, hb⟩ := h1 (S' (Q.U 0 τ (Ω τ)))
  refine LinearIsometryEquiv.ext fun x => ?_
  obtain ⟨c, rfl⟩ := h1 x
  show S (S' _) = S' (S _)
  rw [map_smul, map_smul, map_smul, map_smul, hb, ha, map_smul, map_smul, hb, ha, smul_comm a b]

/-- **The clauses of the field fail**, because `signal` asks for two fields that do not commute. -/
theorem not_signal_of_near : ¬ Q.Clauses := fun h => by
  obtain ⟨v, u, h', k, τ', σ, -, hn⟩ := h.signal (1 / 2) (by norm_num) (by norm_num)
  exact hn (commute_of_near hV hnear hU H _ _)

end near

/-! ## 2. The states made at one time, with a scale -/

/-- **T1, `made_near_line` with a scale.** The slopes are at most `C · S n`; where `(n + 1) · gapN / S²` tends to infinity at the time `τ` the states made at that time are
multiples of the lowest state of that time, in the limit. The proof is that of `made_near_line` with the slope `C · S (r n)` in `insertion_near_line`. -/
theorem made_near_line_scaled {g : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {r : ℕ → ℕ} {τ : ℝ} {S : ℕ → ℝ} (hS : ∀ n, 0 < S n) (hL : 0 < L)
    (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A τ n v))
    (hg : Tendsto (fun n => ((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ) / S (r n) ^ 2) atTop atTop)
    (u : List (ℕ × Test L)) : ∃ c : ℕ → ℂ, Tendsto (fun n => ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖) atTop (𝓝 0) := by
  induction u with
  | nil => exact ⟨fun _ => 1, by simp [latMade]⟩
  | cons a u ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨C, hC⟩ := hA a.1
    obtain ⟨b, -, hb⟩ := test_bound hL a.2
    set f : ℕ → ℂ := fun n => ⟪vac T (r n + 1) (eps_nonneg g (r n) τ), phaseU (smear L (A τ) (r n) a.1 a.2) (vac T (r n + 1) (eps_nonneg g (r n) τ))⟫_ℂ with hf
    set D : ℕ → ℝ := fun n => ‖phaseU (smear L (A τ) (r n) a.1 a.2) (vac T (r n + 1) (eps_nonneg g (r n) τ)) - f n • vac T (r n + 1) (eps_nonneg g (r n) τ)‖ with hD
    have hD2 : Tendsto (fun n => D n ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 4 * C ^ 2 * (L ^ 2 * b ^ 2) / (((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ) / S (r n) ^ 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h1
      have hp : 0 < ((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ) := mul_pos (by positivity) (gapN_pos T (r n) (eps_nonneg g (r n) τ))
      have hs : 0 < S (r n) ^ 2 := pow_pos (hS _) 2
      have k := insertion_near_line T (r n) (hC (r n)) a.2 hb (eps_nonneg g (r n) τ)
      rw [le_div_iff₀ (div_pos hp hs), ← mul_div_assoc, div_le_iff₀ hs]
      calc D n ^ 2 * (((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ)) = ((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ) * D n ^ 2 := mul_comm _ _
        _ ≤ 4 * (C * S (r n)) ^ 2 * (L ^ 2 * b ^ 2) := k
        _ = 4 * C ^ 2 * (L ^ 2 * b ^ 2) * S (r n) ^ 2 := by ring
    have hD1 : Tendsto D atTop (𝓝 0) := by
      have := hD2.sqrt
      rw [Real.sqrt_zero] at this
      exact this.congr fun n => Real.sqrt_sq (norm_nonneg _)
    refine ⟨fun n => c n * f n, ?_⟩
    have hcb : ∀ n, ‖c n‖ ≤ 1 + ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖ := fun n => by
      have := norm_sub_norm_le (c n • latRef T g θ (r n) τ) (latMade T g θ A (r n) τ u)
      rw [norm_smul, norm_latRef, norm_latMade, mul_one, norm_sub_rev] at this
      linarith
    have lim : Tendsto (fun n => ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖ +
        (1 + ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖) * D n) atTop (𝓝 0) := by
      have := hc.add ((hc.const_add 1).mul hD1)
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) lim
    set P := phaseU (smear L (A τ) (r n) a.1 a.2)
    set x := latMade T g θ A (r n) τ u
    set y := latRef T g θ (r n) τ with hy
    have e1 : P y - f n • y = Complex.exp ((θ (r n) τ : ℂ) * Complex.I) • (P (vac T (r n + 1) (eps_nonneg g (r n) τ)) - f n • vac T (r n + 1) (eps_nonneg g (r n) τ)) := by
      rw [hy, latRef, map_smul, smul_sub, smul_comm (f n)]
    have e2 : ‖P y - f n • y‖ = D n := by rw [e1, norm_smul, norm_phase, one_mul]
    have e3 : P x - (c n * f n) • y = P (x - c n • y) + c n • (P y - f n • y) := by
      rw [map_sub, map_smul, smul_sub, smul_smul]; abel
    show ‖P x - (c n * f n) • y‖ ≤ _
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_smul, e2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcb n) (norm_nonneg _))

/-! ## 3. The bound -/

variable (L) in
/-- **Every sequence of lattices has a further subsequence with a limit field** that has the clauses of a Gowdy field and the clause on the evolution. Not known to hold for any choice of
couplings and insertions. -/
def HasFields (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.Clauses ∧
    ∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, Q.H τ), EvolutionClause T g A V (p ∘ q) θ Q Ω

variable {T}

/-- **T2. The gap of the lattice is at most `C · S² /(n + 1)`** at the time `τ`, if the lattices have limit fields and the slopes of the insertions at that time are at most `C · S n`. -/
theorem gap_le_scale {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L) (hV : Laws V) {S : ℕ → ℝ} (hS : ∀ n, 0 < S n) {τ : ℝ}
    (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A τ n v))
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.Clauses ∧
      ∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, Q.H τ), EvolutionClause T g A V (p ∘ q) θ Q Ω) :
    ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps g n τ) ≤ C * S n ^ 2 := by
  have key : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps g n τ) / S n ^ 2 ≤ C := by
    by_contra h
    obtain ⟨p, hp, h1⟩ := exists_subseq_atTop h
    obtain ⟨q, hq, Q, h2, θ, Ω, h3⟩ := H p hp
    exact not_signal_of_near (τ := τ) hV (made_near_line_scaled T hS hL hA (h1.comp hq.tendsto_atTop)) h2.evolution_refl h3 h2
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun n => (div_le_iff₀ (pow_pos (hS n) 2)).1 (hC n)⟩

/-- `CoreInputs'` gives the limit fields, for couplings with the flow data. -/
theorem hasFields_of_core {g c : ℕ → ℝ → ℝ} {ε' : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L)
    (hd : ∀ n τ, HasDerivAt (eps g n) (ε' n τ) τ) (hc : ∀ n, Continuous (ε' n)) (hr : ∀ n, Continuous (rate L g c n)) (hV : ∀ n, IsLatticeFlow T L g c n (V n))
    {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L g A V ρ θ) : HasFields T L g A V := fun p hp => by
  obtain ⟨q, hq, Q, -, h2, ⟨Ω, h3⟩, -⟩ := exists_field_all hL (laws_of_flow hV) (fun n => flow_translation T (hd n) (hc n) (hr n) (hV n)) I hp
  exact ⟨q, hq, Q, h2, θ, Ω, h3⟩

/-- The same for the Gowdy couplings with any renormalisation `Z > 0`: the flow data is `gRen_data`. -/
theorem hasFields_of_core_gRen {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) A V ρ θ) : HasFields T L (gRen Z ħ) A V :=
  hasFields_of_core hL (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).1) (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.1)
    (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV I

/-- **The last conjunct of `GowdyExistenceWith`** gives the limit fields at every `ħ > 0`. -/
theorem hasFields_of_root {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimit L f Q) {ħ : ℝ} (hħ : 0 < ħ) :
    HasFields T L (gRen Z ħ) (fun _ => A ħ) (V ħ) := fun p hp => by
  obtain ⟨Q, h1, -⟩ := H p hp
  obtain ⟨q, hq, -, b, c, -⟩ := h1 ħ hħ
  exact ⟨q, hq, Q ħ, b, c⟩

/-- **T3. The same bound from `CoreInputs'`**, for any couplings `g`, `c` with the flow data. -/
theorem gap_le_scale_of_core {g c : ℕ → ℝ → ℝ} {ε' : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L)
    (hd : ∀ n τ, HasDerivAt (eps g n) (ε' n τ) τ) (hc : ∀ n, Continuous (ε' n)) (hr : ∀ n, Continuous (rate L g c n)) (hV : ∀ n, IsLatticeFlow T L g c n (V n))
    {S : ℕ → ℝ} (hS : ∀ n, 0 < S n) {τ : ℝ} (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A τ n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L g A V ρ θ) :
    ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps g n τ) ≤ C * S n ^ 2 :=
  gap_le_scale hL (laws_of_flow hV) hS hA (hasFields_of_core hL hd hc hr hV I)

/-- Nothing was lost: the statement of `gap_closes` is the case `S = 1`, `g = gRen Z ħ`, `A` constant in time. -/
example {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ) (τ : ℝ) : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ) ≤ C := by
  have d := fun n => gRen_data (Z := Z) n (mul_pos hħ (hZ n)) hL
  simpa using gap_le_scale_of_core (S := fun _ => 1) (τ := τ) hL (fun n => (d n).1) (fun n => (d n).2.1) (fun n => (d n).2.2) hV (fun _ => one_pos)
    (by simpa using hA) I

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.line_of_near
#print axioms RH.GravityLaw.RootIILimit.commute_of_near
#print axioms RH.GravityLaw.RootIILimit.not_signal_of_near
#print axioms RH.GravityLaw.RootIILimit.made_near_line_scaled
#print axioms RH.GravityLaw.RootIILimit.gap_le_scale
#print axioms RH.GravityLaw.RootIILimit.hasFields_of_core
#print axioms RH.GravityLaw.RootIILimit.hasFields_of_core_gRen
#print axioms RH.GravityLaw.RootIILimit.hasFields_of_root
#print axioms RH.GravityLaw.RootIILimit.gap_le_scale_of_core
