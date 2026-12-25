import Vendor.Whole.Dec25.RootIILimit.FlipLaw
import Vendor.Whole.Dec25.RootIILimit.SeedLate
import Vendor.Whole.Dec25.CircleBox.SpaceGap

/-!
# Where the lattice has a gap, a uniformly bounded heat means that nothing flips

The heat, with the rate `ρ = ħZ(n+1)/2L` of the Gowdy lattice, is at least `ρ · gap · flipProb`. At weak coupling of neighbours the gap has a lower bound that does not depend on the
number of points (`CircleBox.exists_uniform_gap`), and the coupling `e^(−2τ)/(ħZ)²` is weak at late times when `Z` is bounded below. So one flip costs a heat of the size `n`.

* **`weakGap`**: `WeakGap T` (`SeedLate.lean`, there a named proposition) holds: it is `exists_uniform_gap`. So `no_field_of_weakGap`, `renormalised_no_field` hold with nothing assumed:
  `renormalised_no_field'`.
* **`flips_vanish`**: with `Z` bounded below, under `UniformEnergy` (`TimesEnergy.lean`) the probability that a state made by insertions has flipped tends to `0` as `n → ∞`, at every late
  time.
* **`collapse_of_uniformEnergy`**: so any two states made by insertions become the same state up to a phase: `‖⟪state w, state w'⟫‖ → 1`.
* **`no_field_of_uniformEnergy`**: so no field that is a limit of these lattices has the clauses of `GowdyField.Clauses`. `heat_unbounded_of_field`: if there is such a field the heat of the
  states made by insertions is not bounded uniformly in the number of points.

What this does to the open input: with `Z` bounded below `UniformEnergy` is not the thing to prove for a field with light cones. The growth of the heat with the number of points is needed for the
field to be there at all. Not decided: whether `UniformEnergy` holds. In the analogue with a mass (computed, floating point, `16` to `256` points) it does, with `flipProb` of the size `1/n`:
that is the collapse. Insertions here are any observables; no slope is asked except in `renormalised_no_field'`.

Used by name: `CircleBox.exists_uniform_gap` (`CircleBox/SpaceGap.lean`), `gap_flip_le_heat`, `off_line` (`FlipHeat.lean`), `UniformEnergy` (`TimesEnergy.lean`), `WeakGap`,
`renormalised_no_field` (`SeedLate.lean`), `latState_eq_act`, `norm_act` (`Words.lean`), `gRen_eps`, `gRen_rate`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-- **The gap at weak coupling is uniform in the number of points.** -/
theorem weakGap : WeakGap T := by
  obtain ⟨ε₀, γ, h0, hγ, h⟩ := CircleBox.exists_uniform_gap T
  exact ⟨ε₀, γ, h0, hγ, fun n ε hε h1 => h ε hε h1 (n + 1)⟩

variable {T}

/-- `renormalised_no_field` with nothing assumed about the gap. -/
theorem renormalised_no_field' (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} (hR : Renormalised Z A f)
    {V : ℝ → ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n))
    (hA : ∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, Slope C (A ħ n v)) : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ r : ℕ → ℕ, StrictMono r → ∀ (θ : ℕ → ℝ → ℝ)
      (Q : GowdyField L) (Ω : ∀ τ, Q.H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) r θ Q Ω → ¬ Q.Clauses :=
  renormalised_no_field (weakGap T) hL hR hV hA

/-- Two states that are both near one line are near each other up to a phase. -/
theorem overlap_of_flips {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {u v : HN (n + 1)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    √(1 - flipProb T n hε u) * √(1 - flipProb T n hε v) - √(flipProb T n hε u) * √(flipProb T n hε v) ≤ ‖⟪u, v⟫_ℂ‖ := by
  set e := vac T (n + 1) hε with he
  have ne : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_vac]; simp
  have a1 : ∀ {x : HN (n + 1)}, ‖⟪e, x⟫_ℂ‖ = √(1 - flipProb T n hε x) := fun {x} => by
    rw [flipProb, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  have a2 : ∀ {x : HN (n + 1)}, ‖x‖ = 1 → ‖x - ⟪e, x⟫_ℂ • e‖ = √(flipProb T n hε x) := fun {x} hx => by
    rw [← off_line T hε hx, Real.sqrt_sq (norm_nonneg _)]
  have h : conj ⟪e, u⟫_ℂ * ⟪e, v⟫_ℂ = ⟪u, v⟫_ℂ - ⟪u - ⟪e, u⟫_ℂ • e, v - ⟪e, v⟫_ℂ • e⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ne]
    rw [← inner_conj_symm u e]
    ring
  have h1 := congrArg norm h
  rw [norm_mul, RCLike.norm_conj, a1, a1] at h1
  have h2 := norm_sub_le (⟪u, v⟫_ℂ) (⟪u - ⟪e, u⟫_ℂ • e, v - ⟪e, v⟫_ℂ • e⟫_ℂ)
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (u - ⟪e, u⟫_ℂ • e) (v - ⟪e, v⟫_ℂ • e)
  rw [a2 hu, a2 hv] at h3
  linarith

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hħ : 0 < ħ) (hz0 : 0 < z) (hz : ∀ n, z ≤ Z ħ n) (hL : 0 < L) {A : ℝ → ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
include hħ hz0 hz hL

/-- **Bounded heat, no flips**: at every late time the states made by insertions stay, in the limit, in the lowest state of that time. -/
theorem flips_vanish (HE : UniformEnergy T L (gRen Z ħ) (cCl ħ) A V (vac0 T (gRen Z ħ))) : ∃ T0 : ℝ, ∀ τ, T0 ≤ τ → ∀ w : List (Insertion L),
    Tendsto (fun n => flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V n τ 0 (act n A (V n) (vac0 T (gRen Z ħ) n ()) w))) atTop (𝓝 0) := by
  obtain ⟨ε₀, γ, h0, hγ, hg⟩ := weakGap T
  have ht : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / (ħ * z) ^ 2) atTop (𝓝 (0 / (ħ * z) ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at ht
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (ht.eventually_le_const h0)
  refine ⟨T0, fun τ hτ w => ?_⟩
  obtain ⟨E, hE⟩ := HE () w |τ|
  have hlim : Tendsto (fun n : ℕ => |E| / (ħ * z / (2 * L) * γ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have nx : ∀ n, ‖V n τ 0 (act n A (V n) (vac0 T (gRen Z ħ) n ()) w)‖ = 1 := fun n => by
    rw [LinearIsometryEquiv.norm_map, norm_act]; exact norm_vac _ _ _
  refine squeeze_zero' (Eventually.of_forall fun n => flipProb_nonneg T _ (nx n)) ?_ hlim
  filter_upwards [hE] with n hn
  obtain ⟨q, h1, h2⟩ := hn τ (abs_le.1 le_rfl)
  have hp : 0 < ħ * Z ħ n := mul_pos hħ (hz0.trans_le (hz n))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have k1 := gap_flip_le_heat T (eps_nonneg (gRen Z ħ) n τ) (q := q) (by rw [h1]; exact nx n)
  rw [h1] at k1
  set P := flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V n τ 0 (act n A (V n) (vac0 T (gRen Z ħ) n ()) w)) with hP
  have hP0 : 0 ≤ P := flipProb_nonneg T _ (nx n)
  have k2 : γ ≤ gapN T n (eps (gRen Z ħ) n τ) := hg n _ (eps_nonneg _ _ _) (by
    rw [gRen_eps n hp.le]
    refine le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_) (hT0 τ hτ)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hz n) hħ.le) 2)
  have k3 : γ * P ≤ enN T n (eps (gRen Z ħ) n τ) q := (mul_le_mul_of_nonneg_right k2 hP0).trans k1
  rw [gRen_rate n hp hL, abs_of_pos (by positivity)] at h2
  have k4 : ħ * z / (2 * L) * ((n : ℝ) + 1) ≤ ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := by
    rw [div_mul_eq_mul_div]
    have := hz n
    gcongr
  have k5 : ħ * z / (2 * L) * ((n : ℝ) + 1) * (γ * P) ≤ |E| :=
    ((mul_le_mul k4 k3 (by positivity) (by positivity)).trans h2).trans (le_abs_self E)
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Under `UniformEnergy` all the states made by insertions become one state up to a phase.** -/
theorem collapse_of_uniformEnergy (HE : UniformEnergy T L (gRen Z ħ) (cCl ħ) A V (vac0 T (gRen Z ħ))) (w w' : List (Insertion L)) :
    Tendsto (fun n => ‖⟪latState T L (gRen Z ħ) n A (V n) w, latState T L (gRen Z ħ) n A (V n) w'⟫_ℂ‖) atTop (𝓝 1) := by
  obtain ⟨T0, h⟩ := flips_vanish hħ hz0 hz hL HE
  have h1 := h T0 le_rfl w
  have h2 := h T0 le_rfl w'
  have nx : ∀ n (w : List (Insertion L)), ‖act n A (V n) (vac0 T (gRen Z ħ) n ()) w‖ = 1 := fun n w => by rw [norm_act]; exact norm_vac _ _ _
  have hlim := (((h1.const_sub 1).sqrt).mul ((h2.const_sub 1).sqrt)).sub (h1.sqrt.mul h2.sqrt)
  simp only [sub_zero, Real.sqrt_one, mul_one, Real.sqrt_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have k := overlap_of_flips (T := T) (eps_nonneg (gRen Z ħ) n T0) (u := V n T0 0 (act n A (V n) (vac0 T (gRen Z ħ) n ()) w))
      (v := V n T0 0 (act n A (V n) (vac0 T (gRen Z ħ) n ()) w')) (by rw [LinearIsometryEquiv.norm_map, nx]) (by rw [LinearIsometryEquiv.norm_map, nx])
    rw [LinearIsometryEquiv.inner_map_map] at k
    beta_reduce
    rw [latState_eq_act, latState_eq_act]
    exact k
  · beta_reduce
    rw [latState_eq_act, latState_eq_act]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    have a := nx n w
    have b := nx n w'
    unfold vac0 at a b
    rw [a, b, one_mul]

/-- **Under `UniformEnergy`, with a renormalisation bounded below, no limit of the lattices has the clauses of the field.** -/
theorem no_field_of_uniformEnergy (HE : UniformEnergy T L (gRen Z ħ) (cCl ħ) A V (vac0 T (gRen Z ħ))) {r : ℕ → ℕ} (hr : StrictMono r) {Q : GowdyField L}
    (hQ : Q.IsLimit T (gRen Z ħ) A V r) : ¬ Q.Clauses := fun hc => by
  have one : ∀ w w', ‖⟪Q.state w, Q.state w'⟫_ℂ‖ = 1 := fun w w' =>
    tendsto_nhds_unique (hQ w w').norm ((collapse_of_uniformEnergy hħ hz0 hz hL HE w w').comp hr.tendsto_atTop)
  have nw : ∀ w, ‖Q.state w‖ = 1 := fun w => by
    have := one w w
    rw [norm_inner_self] at this
    nlinarith [norm_nonneg (Q.state w)]
  have ne0 : ∀ w, Q.state w ≠ 0 := fun w h => by have := nw w; rw [h, norm_zero] at this; exact zero_ne_one this
  have key : ∀ w, Q.state w ∈ Submodule.span ℂ {Q.vacuum} := fun w => by
    have h1 : ‖⟪Q.state [], Q.state w⟫_ℂ‖ = ‖Q.state []‖ * ‖Q.state w‖ := by rw [one, nw, nw, one_mul]
    obtain ⟨d, -, hd⟩ := (norm_inner_eq_norm_iff (ne0 []) (ne0 w)).1 h1
    exact Submodule.mem_span_singleton.2 ⟨d, hd.symm⟩
  have line : ∀ x : Q.H 0, ∃ c : ℂ, x = c • Q.vacuum := fun x => by
    have hle : Submodule.span ℂ (range Q.state) ≤ Submodule.span ℂ {Q.vacuum} := Submodule.span_le.2 (by rintro _ ⟨u, rfl⟩; exact key u)
    have hx : x ∈ closure (Submodule.span ℂ {Q.vacuum} : Set (Q.H 0)) := hc.cyclic.mono hle x
    rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨c, hc.symm⟩
  obtain ⟨v, u, h, k, τ, σ, -, hn⟩ := hc.signal (1 / 2) (by norm_num) (by norm_num)
  refine hn (LinearIsometryEquiv.ext fun x => ?_)
  obtain ⟨a, ha⟩ := line (Q.W τ v h Q.vacuum)
  obtain ⟨b, hb⟩ := line (Q.W σ u k Q.vacuum)
  obtain ⟨c, rfl⟩ := line x
  show Q.W τ v h (Q.W σ u k _) = Q.W σ u k (Q.W τ v h _)
  rw [map_smul, map_smul, map_smul, map_smul, hb, ha, map_smul, map_smul, hb, ha, smul_comm a b]

/-- **A field with light cones needs heat without bound**: if a limit of the lattices has the clauses, the heat of the states made by insertions is not bounded uniformly in the number of
points. -/
theorem heat_unbounded_of_field {r : ℕ → ℕ} (hr : StrictMono r) {Q : GowdyField L} (hQ : Q.IsLimit T (gRen Z ħ) A V r) (hc : Q.Clauses) :
    ¬ UniformEnergy T L (gRen Z ħ) (cCl ħ) A V (vac0 T (gRen Z ħ)) := fun HE => no_field_of_uniformEnergy hħ hz0 hz hL HE hr hQ hc

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.weakGap
#print axioms RH.GravityLaw.RootIILimit.renormalised_no_field'
#print axioms RH.GravityLaw.RootIILimit.flips_vanish
#print axioms RH.GravityLaw.RootIILimit.collapse_of_uniformEnergy
#print axioms RH.GravityLaw.RootIILimit.no_field_of_uniformEnergy
#print axioms RH.GravityLaw.RootIILimit.heat_unbounded_of_field
