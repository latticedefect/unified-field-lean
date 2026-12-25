import Vendor.Whole.Dec25.RootIILimit.SeedGap

/-!
# The evolution clause forces the gap of the lattice Hamiltonian to close like `1/n`, at every time

`EvolutionClause` asks that at every time `τ` the fields of that time make a dense set of states from the lowest state of that time. Here is what this costs.

* `made_near_line`: where `(n + 1) · gapN → ∞` along the lattices at one time `τ`, every state made at the time `τ` from the lowest state of the time `τ` tends to a multiple of it.
* **`line_of_gap`**: so in any field with the clause the space `H τ` is one line; **`not_signal_of_gap`**: all the fields commute, and the clause `signal` of `GowdyField.Clauses` fails.
* **`gap_closes`**: so `CoreInputs'`, for the Gowdy couplings, any renormalisation `Z > 0`, any phases `θ`, any lattice evolutions and insertions with a slope bounded in `n`,
  gives at every time `τ` a bound `(n + 1)(λ_1 − λ_0)(ε_n(τ)) ≤ C(τ)` for all `n`. The gap of the Hamiltonian in units of the lattice has to close like `1/n`.
* **`renormalisation_small`**: and so `(ħ Z ħ n)²/(n + 1) → 0`: a renormalisation of the size `√n` or more is excluded.

These are necessary conditions. For `Z` bounded below the gap does not close at late times (`weakGap`, `FlipGap.lean`), so `CoreInputs'` fails there:
`core_Z_zero`, `no_core_one` (`SeedRun.lean`).

Used by name: `insertion_near_line`, `gap_lower` (`SeedGap.lean`), `latMade`, `EvolutionClause` (`Statement.lean`), `exists_field_all`, `CoreInputs'` (`Existence.lean`),
`flow_translation`, `gRen_data` (`FlowUnique.lean`). `RH.GravityLaw.CircleBox.ym_uniformTime_trivial` is the same exclusion for the Yang–Mills lattice (a uniform gap in lattice units
against a limit with something in it); its proof is not used. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. The states made at one time -/

/-- **Where the gap is large against `1/n` the states made at one time are multiples of the lowest state of that time.** -/
theorem made_near_line {g : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {r : ℕ → ℕ} {τ : ℝ} (hL : 0 < L)
    (hA : ∀ v, ∃ C, ∀ n, Slope C (A τ n v)) (hg : Tendsto (fun n => ((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ)) atTop atTop)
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
      have h1 : Tendsto (fun n => 4 * C ^ 2 * (L ^ 2 * b ^ 2) / (((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h1
      have hp : 0 < ((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ) := mul_pos (by positivity) (gapN_pos T (r n) (eps_nonneg g (r n) τ))
      rw [le_div_iff₀ hp, mul_comm]
      exact insertion_near_line T (r n) (hC (r n)) a.2 hb (eps_nonneg g (r n) τ)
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

/-! ## 2. The field -/

section field

variable {T} {g : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {τ : ℝ} {Q : GowdyField L}
  {Ω : ∀ τ, Q.H τ} (hL : 0 < L) (hV : Laws V) (hA : ∀ v, ∃ C, ∀ n, Slope C (A τ n v))
  (hg : Tendsto (fun n => ((r n : ℝ) + 1) * gapN T (r n) (eps g (r n) τ)) atTop atTop) (hU : ∀ τ x, Q.U τ τ x = x) (H : EvolutionClause T g A V r θ Q Ω)
include hL hV hA hg hU H

/-- **The space of the time `τ` is one line.** -/
theorem line_of_gap (x : Q.H τ) : ∃ c : ℂ, x = c • Ω τ := by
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
    obtain ⟨c, hc⟩ := made_near_line T (θ := θ) hL hA hg u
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
theorem commute_of_gap (S S' : Q.H 0 ≃ₗᵢ[ℂ] Q.H 0) : Commute S S' := by
  have h1 : ∀ x : Q.H 0, ∃ c : ℂ, x = c • Q.U 0 τ (Ω τ) := fun x => by
    obtain ⟨c, hc⟩ := line_of_gap hL hV hA hg hU H ((Q.U 0 τ).symm x)
    exact ⟨c, by rw [← map_smul, ← hc, LinearIsometryEquiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ := h1 (S (Q.U 0 τ (Ω τ)))
  obtain ⟨b, hb⟩ := h1 (S' (Q.U 0 τ (Ω τ)))
  refine LinearIsometryEquiv.ext fun x => ?_
  obtain ⟨c, rfl⟩ := h1 x
  show S (S' _) = S' (S _)
  rw [map_smul, map_smul, map_smul, map_smul, hb, ha, map_smul, map_smul, hb, ha, smul_comm a b]

/-- **The clause `signal` fails**: a field with the clause on the evolution and with the light cones of the Gowdy metric needs the gap to close at every time. -/
theorem not_signal_of_gap : ¬ Q.Clauses := fun h => by
  obtain ⟨v, u, h', k, τ', σ, -, hn⟩ := h.signal (1 / 2) (by norm_num) (by norm_num)
  exact hn (commute_of_gap hL hV hA hg hU H _ _)

end field

/-! ## 3. What `CoreInputs'` needs -/

/-- A sequence with no upper bound tends to infinity along a subsequence. -/
theorem exists_subseq_atTop {f : ℕ → ℝ} (h : ¬ ∃ C, ∀ n, f n ≤ C) : ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (f ∘ p) atTop atTop := by
  push Not at h
  obtain ⟨p, hp, h1⟩ := extraction_forall_of_frequently (P := fun m k => (m : ℝ) ≤ f k) fun m => by
    refine frequently_atTop.2 fun a => ?_
    obtain ⟨k, hk⟩ := h (m + ∑ i ∈ Finset.range a, |f i|)
    have h0 : 0 ≤ ∑ i ∈ Finset.range a, |f i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨k, ?_, by linarith⟩
    by_contra hlt
    push Not at hlt
    have := Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hlt)
    have h2 := le_abs_self (f k)
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    beta_reduce at this
    linarith
  exact ⟨p, hp, tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop⟩

section core

variable {T} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ)
include hħ hZ hL hV hA I

/-- **The gap of the lattice Hamiltonian closes like `1/n` at every time**, if the properties `CoreInputs'` hold. -/
theorem gap_closes (τ : ℝ) : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ) ≤ C := by
  by_contra h
  obtain ⟨p, hp, h1⟩ := exists_subseq_atTop h
  obtain ⟨q, hq, Q, -, h2, ⟨Ω, h3⟩, -⟩ := exists_field_all hL (laws_of_flow hV) (fun n => by
    have d := gRen_data n (mul_pos hħ (hZ n)) hL
    exact flow_translation T d.1 d.2.1 d.2.2 (hV n)) I hp
  exact not_signal_of_gap (τ := τ) hL (laws_of_flow hV) hA (h1.comp hq.tendsto_atTop) h2.evolution_refl h3 h2

/-- **The renormalisation of the coupling is `o(√n)`**, if the properties `CoreInputs'` hold. -/
theorem renormalisation_small : Tendsto (fun n : ℕ => (ħ * Z ħ n) ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hlow⟩ := gap_lower T
  set e := lamN T 1 0 0 / π ^ 2 with he
  have he0 : 0 ≤ e := div_nonneg (ManyPoints.lam_nonneg T le_rfl) (by positivity)
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  -- a late time
  have ht : Tendsto (fun τ : ℝ => 2 * e / γ * Real.exp (-2 * τ)) atTop (𝓝 (2 * e / γ * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul _
  rw [mul_zero] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_lt_const hη).exists
  obtain ⟨C, hC⟩ := gap_closes hħ hZ hL hV hA I τ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / γ)
  refine ⟨M, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp := mul_pos hħ (hZ n)
  set x := (ħ * Z ħ n) ^ 2 with hx
  have hx0 : 0 < x := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hx0 hn1)]
  refine lt_of_le_of_lt ?_ hτ
  have k1 := hlow n _ (eps_nonneg (gRen Z ħ) n τ)
  have k2 := mul_le_mul_of_nonneg_left k1 hn1.le
  have k3 := k2.trans (hC n)
  rw [gRen_eps n hp.le] at k3
  have k4 : C < ((n : ℝ) + 1) * γ / 2 := by
    have : (M : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 2 * C / γ < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hγ] at h1
    linarith
  have k5 : ((n : ℝ) + 1) * (γ / 2) < ((n : ℝ) + 1) * (Real.exp (-2 * τ) / x * (((n : ℝ) + 1) * e)) := by nlinarith
  have k6 := lt_of_mul_lt_mul_left k5 hn1.le
  rw [div_mul_eq_mul_div, lt_div_iff₀ hx0] at k6
  rw [div_le_iff₀ hn1, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hγ]
  nlinarith

end core

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.made_near_line
#print axioms RH.GravityLaw.RootIILimit.line_of_gap
#print axioms RH.GravityLaw.RootIILimit.not_signal_of_gap
#print axioms RH.GravityLaw.RootIILimit.gap_closes
#print axioms RH.GravityLaw.RootIILimit.renormalisation_small
