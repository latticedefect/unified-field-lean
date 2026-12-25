import Vendor.Whole.Dec25.RootIILimit.RunGap
import Vendor.Whole.Dec25.RootIILimit.WindowStatement
import Vendor.Whole.Dec25.RootIILimit.SliceTests
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# What the clause `tests` forces on insertions that are scaled up with the number of points

The insertions are `ζ n · f v` with fixed observables `f v` and a factor `ζ n → ∞`, as in `renWindow_unit` (`WindowStatement.lean`), where `ζ n = 1/√(Z ħ n)` and `Z ħ n → 0`.

* `smear_constTest`: the field smeared with the constant `s` is `s · L` times the average of the observable over the points of the lattice. `smear_scaled_constTest`: the scaled insertion with the
  constant `s/ζ n` is the unscaled one with the constant `s`.
* **`tendsto_unscaled_of_uniformTests`** (N1): `UniformTests` forces the field of the **unscaled** observable, smeared with any constant, to act as the identity on every made state in the
  limit, because `s/ζ n` is a small test function for large `n`. **`tendsto_charFun_of_uniformTests`** (N1'): at the starting vectors: the characteristic function of the average of `f v` over the
  points tends to `1`, that is, for `L ≠ 0`, that average tends to `0` in probability in the state `ω n i`. (The last step, from characteristic functions to probability, is said here and not
  stated in Lean; at `L = 0` the statement is empty.)
* **`not_uniformTests_scaled`** (N2): so `UniformTests` fails when one observable is at least `c > 0`, for every lattice evolution and all starting vectors of norm one. This is the mechanism of
  `not_uniformTests_unbounded` (`SliceTests.lean`), a phase that turns too fast in the test function, applied to an observable that is not constant: the phase is not one number, but it lies in
  `[π c/M, π]` with `M` the norm of the observable, so it stays away from the multiples of `2π`.
* **`not_core_scaled`** (N3 a): `CoreInputs'` fails for the insertions `f/√Z` where `Z ħ n → 0` and one `f v₀ ≥ c > 0`. **`renWindow_not_core`** (N3 c): there are separating observables in
  `RenWindow` at the logarithmic point for which `CoreInputs'` fails for every table, length, `ħ > 0`, lattice evolution, rate and phase. So `RenWindow` admits data that the lattice
  inputs can never meet.
* **`no_field_scaled`**, **`not_hasFields_scaled`** (N4): the same exclusion from the limit fields, without `CoreInputs'`: the laws of the smeared field in the lowest state would be tight, by
  `GowdyField.Clauses.field_continuous` and Lévy's theorem, but they move off to infinity. It holds for any couplings, and along every sequence of lattices.

**What is not excluded.** This is a necessary condition on the window statement, not a refutation of it. The tree's own witness is outside N2 to N4: every `smoothObs v` (`TimesSmooth.lean`, the
observables behind `renWindow_zLog`) is `0` or a bump that vanishes somewhere on the table, so none is bounded below by a positive constant (compiled by the independent checker of this
module as `smoothObs_not_N2`, in its check file); only the shifted observables of `renWindow_ge_one` are excluded. For `smoothObs` with nothing subtracted N1 still says, on paper, that the
average of every bump tends to `0` in probability, so the fraction of the points in any fixed compact part of the table tends to `0`.
`Renormalised'` lets the insertions be `ζ · B + κ` with a constant `κ ħ n v` that may depend
on `n` at a fixed `ħ` (it has to tend to `0` as `ħ → 0` at each `n`, which a constant switched on only for `n ≥ 1/ħ` does), so insertions centred at the mean are **not** excluded by N2 to N4, which are about `ζ · f` with nothing subtracted and one observable bounded below by a positive constant.
For centred insertions `tendsto_unscaled_of_uniformTests_family` (N1 for observables `B n v` that may depend on
`n`; `ζ · f + κ` is `ζ · B` with `B = f + κ/ζ`) says what `tests` needs: the average over the lattice of the centred observable `B` tends to `0` in every made state. The clause asks more than N1
draws from it: test functions of one fixed small size, for `ζ · B`, ask that this average be sharp to the precision `1/ζ`; that is a remark on paper, not stated in Lean.
`RootIIWindow` is neither proved nor refuted here: it asks for some observables and insertions, and one may choose others.

Used by name: `UniformTests`, `latU`, `act`, `Laws`, `laws_of_flow`, `uniformTests_of_bounded` (`Words.lean`), `constObs`, `constTest` (`SliceTests.lean`; the proof of `not_uniformTests_unbounded` there
is the template), `phaseOp`, `phaseOp_ae`, `smear_apply` (`ManyPoints/Lattice.lean`), `Test.Small` (`ManyPoints/Clauses.lean`), `phaseU` (`Root/Circle.lean`), `scaleObs`, `latRef`, `norm_latRef`, `EvolutionClause`
(`Statement.lean`), `seed`, `CoreInputs'` (`Existence.lean`), `InWindow`, `zLog`, `zLog_pos`, `zLog_window`, `zLog_renormalised'` (`WindowCore.lean`), `RenWindow`, `renWindow_unit` (`WindowStatement.lean`),
`Slope` (`TimesPhase.lean`), `exists_separating_slope` (`TimesSmooth.lean`), `HasFields` (`RunGap.lean`), `GowdyField.Clauses`, `Separating` (`Root/Wave.lean`), and from Mathlib
`Complex.norm_exp_I_mul_ofReal_sub_one`, `isTightMeasureSet_of_tendsto_charFun`.
`smear_scaled_constTest` is the case of a constant test function of `smear_scale` (`BilliardClassical.lean`), with a factor that depends on `n`; it is proved again here in three lines to keep that
import out. `slope_shift` and `renWindow_ge_one` come from an independent checker's file of 2026-12-25 (`check-run-meaning/Check.lean`, on `RunGap` and `RunPhysical`), with the proofs unchanged; the argument of N1 and N2
is that checker's too, noted on paper in the docstring of `RunPhysical.lean`. New: the other statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal ENNReal

universe u

variable {L : ℝ}

/-! ## 1. Smearing with a constant -/

/-- **Smearing with the constant `s` is `s · L` times the average over the points.** -/
theorem smear_constTest (L : ℝ) (B : ℕ → ℕ → Obs) (n v : ℕ) (s : ℝ) (z : Fin (n + 1) → ℍ) :
    smear L B n v (constTest L s) z = s * L * ((∑ i, (B n v).1 (z i)) / ((n : ℝ) + 1)) := by
  rw [smear_apply]
  show ∑ i, L / ((n : ℝ) + 1) * s * (B n v).1 (z i) = _
  rw [← Finset.mul_sum]
  ring

/-- **The smearing identity**: the insertion scaled by `ζ n`, smeared with the constant `s / ζ n`, is the unscaled one smeared with the constant `s`. -/
theorem smear_scaled_constTest (L : ℝ) (B : ℕ → ℕ → Obs) {ζ : ℕ → ℝ} {n : ℕ} (hζ : ζ n ≠ 0) (v : ℕ) (s : ℝ) :
    smear L (fun n v => scaleObs (ζ n) (B n v)) n v (constTest L (s / ζ n)) = smear L B n v (constTest L s) := by
  ext z
  rw [smear_constTest, smear_constTest]
  simp only [scaleObs_apply]
  rw [← Finset.mul_sum]
  field_simp

/-- A constant test function is as small as the constant, with all its derivatives. -/
theorem small_constTest {r : ℕ} {δ a : ℝ} (h : |a| ≤ δ) : Test.Small r δ (constTest L a) := fun j _ x => by
  show |iteratedDeriv j (fun _ => a) x| ≤ δ
  rw [iteratedDeriv_const]
  split_ifs
  · exact h
  · simpa using (abs_nonneg a).trans h

/-- The average of an observable that is at least `c` is at least `c`. -/
theorem le_average {f : Obs} {c : ℝ} (hf : ∀ z, c ≤ f.1 z) (n : ℕ) (z : Fin (n + 1) → ℍ) : c ≤ (∑ i, f.1 (z i)) / ((n : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have := Finset.card_nsmul_le_sum Finset.univ (fun i => f.1 (z i)) c fun i _ => hf _
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- The average of an observable is at most its norm. -/
theorem average_le (f : Obs) (n : ℕ) (z : Fin (n + 1) → ℍ) : (∑ i, f.1 (z i)) / ((n : ℝ) + 1) ≤ ‖f.1‖ := by
  rw [div_le_iff₀ (by positivity)]
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => f.1 (z i)) ‖f.1‖ fun i _ => (le_abs_self _).trans (f.1.norm_coe_le_norm (z i))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-! ## 2. The necessary condition -/

section necessary

variable {ι : Type*} {f : ℕ → Obs} {ζ : ℕ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {ω : ∀ n, ι → HN (n + 1)}

/-- **N1 for observables `B n v` that may depend on the number of points.** Insertions `ζ · f + κ` with a constant `κ` that depends on `n` are of this form, with `B n v = f v + κ/ζ n`: so this
is what `tests` asks of centred insertions. -/
theorem tendsto_unscaled_of_uniformTests_family {B : ℕ → ℕ → Obs} (h0 : ∀ n, 0 < ζ n) (h1 : Tendsto ζ atTop atTop)
    (H : UniformTests L (fun (_ : ℝ) n v => scaleObs (ζ n) (B n v)) V ω) (i : ι) (w : List (Insertion L)) (v : ℕ) (τ s : ℝ) :
    Tendsto (fun n => ‖latU n (fun _ => B) (V n) (τ, v, constTest L s) (act n (fun (_ : ℝ) n v => scaleObs (ζ n) (B n v)) (V n) (ω n i) w) -
      act n (fun (_ : ℝ) n v => scaleObs (ζ n) (B n v)) (V n) (ω n i) w‖) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (norm_nonneg _), fun a ha => ?_⟩
  obtain ⟨r, δ, hδ, h2⟩ := H i w v τ (a / 2) (half_pos ha)
  filter_upwards [h2, h1.eventually_ge_atTop (|s| / δ)] with n h3 h4
  have h5 : |s / ζ n| ≤ δ := by
    rw [abs_div, abs_of_pos (h0 n), div_le_iff₀ (h0 n)]
    rwa [div_le_iff₀ hδ, mul_comm] at h4
  have h6 := h3 _ (small_constTest (L := L) (r := r) h5)
  have e : ∀ x, latU n (fun (_ : ℝ) n v => scaleObs (ζ n) (B n v)) (V n) (τ, v, constTest L (s / ζ n)) x = latU n (fun _ => B) (V n) (τ, v, constTest L s) x := fun x => by
    show V n 0 τ (phaseOp (smear L (fun n v => scaleObs (ζ n) (B n v)) n v (constTest L (s / ζ n))) (V n τ 0 x)) =
      V n 0 τ (phaseOp (smear L B n v (constTest L s)) (V n τ 0 x))
    rw [smear_scaled_constTest L B (h0 n).ne']
  rw [e] at h6
  exact h6.trans_lt (half_lt_self ha)

/-- **N1. The necessary condition.** With insertions scaled by `ζ n → ∞`, `UniformTests` forces the field of the **unscaled** observable, smeared with any constant, to act as
the identity on every made state in the limit. -/
theorem tendsto_unscaled_of_uniformTests (h0 : ∀ n, 0 < ζ n) (h1 : Tendsto ζ atTop atTop)
    (H : UniformTests L (fun (_ : ℝ) n v => scaleObs (ζ n) (f v)) V ω) (i : ι) (w : List (Insertion L)) (v : ℕ) (τ s : ℝ) :
    Tendsto (fun n => ‖latU n (fun _ _ v => f v) (V n) (τ, v, constTest L s) (act n (fun (_ : ℝ) n v => scaleObs (ζ n) (f v)) (V n) (ω n i) w) -
      act n (fun (_ : ℝ) n v => scaleObs (ζ n) (f v)) (V n) (ω n i) w‖) atTop (𝓝 0) :=
  tendsto_unscaled_of_uniformTests_family (B := fun _ => f) h0 h1 H i w v τ s

/-- **N1'. The same at the starting vectors, for the characteristic function.** The function smeared with `s` is `s · L` times the average of `f v` over the points (`smear_constTest`), so
this is the characteristic function, at `s · L`, of the law of that average in the state `ω n i`. That it tends to `1` for every real `s` says that the average tends to `0` in probability in
the state `ω n i`. -/
theorem tendsto_charFun_of_uniformTests (h0 : ∀ n, 0 < ζ n) (h1 : Tendsto ζ atTop atTop) (hV : Laws V) (hω : ∀ n i, ‖ω n i‖ = 1)
    (H : UniformTests L (fun (_ : ℝ) n v => scaleObs (ζ n) (f v)) V ω) (i : ι) (v : ℕ) (s : ℝ) :
    Tendsto (fun n => ⟪ω n i, phaseU (smear L (fun _ v => f v) n v (constTest L s)) (ω n i)⟫_ℂ) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_unscaled_of_uniformTests h0 h1 H i [] v 0 s)
  have e : latU n (fun _ _ v => f v) (V n) (0, v, constTest L s) (ω n i) = phaseU (smear L (fun _ v => f v) n v (constTest L s)) (ω n i) := by
    show V n 0 0 (phaseOp _ (V n 0 0 (ω n i))) = _
    rw [hV.1]
    rfl
  show _ ≤ ‖latU n (fun _ _ v => f v) (V n) (0, v, constTest L s) (ω n i) - ω n i‖
  rw [e]
  have k : (1 : ℂ) = ⟪ω n i, ω n i⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, hω]; simp
  conv_lhs => rw [k, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (by rw [hω, one_mul])

end necessary

/-! ## 3. Where it fails -/

/-- **A phase that is nowhere near a multiple of `2π` moves every vector.** -/
theorem le_norm_phaseOp_sub {N : ℕ} (s : C(Fin N → ℍ, ℝ)) {b : ℝ} (hb : 0 < b) (h : ∀ z, b ≤ ‖Complex.exp ((s z : ℂ) * Complex.I) - 1‖) (F : HN N) :
    b * ‖F‖ ≤ ‖phaseOp s F - F‖ := by
  have k : ‖F‖ ≤ b⁻¹ * ‖phaseOp s F - F‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (phaseOp s F) F, phaseOp_ae s F] with z a c
    rw [a, Pi.sub_apply, c, ← sub_one_mul, norm_mul, le_inv_mul_iff₀ hb]
    exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)
  rwa [le_inv_mul_iff₀ hb] at k

/-- **N2. Where one observable is at least `c > 0`, `UniformTests` fails** for the insertions scaled by `ζ n → ∞`, for every lattice evolution and all starting vectors of norm one. -/
theorem not_uniformTests_scaled {ι : Type*} [Nonempty ι] (hL : 0 < L) {f : ℕ → Obs} {ζ : ℕ → ℝ} (h0 : ∀ n, 0 < ζ n) (h1 : Tendsto ζ atTop atTop)
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) {ω : ∀ n, ι → HN (n + 1)} (hω : ∀ n i, ‖ω n i‖ = 1)
    {v₀ : ℕ} {c : ℝ} (hc : 0 < c) (hf : ∀ z, c ≤ (f v₀).1 z) : ¬ UniformTests L (fun (_ : ℝ) n v => scaleObs (ζ n) (f v)) V ω := fun H => by
  obtain ⟨i⟩ := ‹Nonempty ι›
  set M : ℝ := ‖(f v₀).1‖ with hM
  have hcM : c ≤ M := (hf UpperHalfPlane.I).trans ((le_abs_self _).trans ((f v₀).1.norm_coe_le_norm _))
  have hM0 : 0 < M := hc.trans_le hcM
  set q : ℝ := Real.pi * c / (2 * M) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ Real.pi / 2 := by
    rw [hq, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq0 (by linarith [Real.pi_pos])
  -- the constant `π / (L M)` turns the phase of the unscaled observable by an angle in `[2q, π]`
  have hb : ∀ n z, 2 * Real.sin q ≤ ‖Complex.exp ((smear L (fun _ v => f v) n v₀ (constTest L (Real.pi / (L * M))) z : ℂ) * Complex.I) - 1‖ := fun n z => by
    set x := smear L (fun _ v => f v) n v₀ (constTest L (Real.pi / (L * M))) z with hx
    have e : x = Real.pi / M * ((∑ i, (f v₀).1 (z i)) / ((n : ℝ) + 1)) := by
      rw [hx, smear_constTest]; field_simp
    have a1 : q ≤ x / 2 := by
      have := mul_le_mul_of_nonneg_left (le_average hf n z) (by positivity : 0 ≤ Real.pi / M)
      rw [← e] at this
      have e2 : q = Real.pi / M * c / 2 := by rw [hq]; field_simp
      linarith
    have a2 : x / 2 ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left (average_le (f v₀) n z) (by positivity : 0 ≤ Real.pi / M)
      rw [← e, ← hM, div_mul_cancel₀ _ hM0.ne'] at this
      linarith
    rw [mul_comm (x : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) a2 a1) two_pos.le
  have k := tendsto_unscaled_of_uniformTests h0 h1 H i [] v₀ 0 (Real.pi / (L * M))
  have k2 : 2 * Real.sin q ≤ 0 := by
    refine ge_of_tendsto' k fun n => ?_
    have e : latU n (fun _ _ v => f v) (V n) (0, v₀, constTest L (Real.pi / (L * M))) (ω n i) =
        phaseOp (smear L (fun _ v => f v) n v₀ (constTest L (Real.pi / (L * M)))) (ω n i) := by
      show V n 0 0 (phaseOp _ (V n 0 0 (ω n i))) = _
      rw [hV.1]
      rfl
    show _ ≤ ‖latU n (fun _ _ v => f v) (V n) (0, v₀, constTest L (Real.pi / (L * M))) (ω n i) - ω n i‖
    rw [e]
    have := le_norm_phaseOp_sub (smear L (fun _ v => f v) n v₀ (constTest L (Real.pi / (L * M)))) (by positivity) (hb n) (ω n i)
    rwa [hω, mul_one] at this
  linarith

/-! ## 4. The window statement -/

/-- The factor `1/√Z` tends to infinity where `Z` tends to `0`. -/
theorem tendsto_one_div_sqrt {Y : ℕ → ℝ} (hY : ∀ n, 0 < Y n) (h : Tendsto Y atTop (𝓝 0)) : Tendsto (fun n => 1 / √(Y n)) atTop atTop := by
  have h2 : Tendsto (fun n => √(Y n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => Real.sqrt_pos.2 (hY n)⟩
    simpa using h.sqrt
  exact (tendsto_inv_nhdsGT_zero.comp h2).congr fun n => by simp

/-- **N3 (a). `CoreInputs'` fails for the insertions `f/√Z`** where `Z ħ n → 0` and one observable is at least `c > 0`. -/
theorem not_core_scaled {κ : Type*} (T : WaveSystem κ) (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hZ : ∀ n, 0 < Z ħ n) (hZ0 : Tendsto (fun n => Z ħ n) atTop (𝓝 0))
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {f : ℕ → Obs} {v₀ : ℕ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ z, c ≤ (f v₀).1 z) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) : ¬ CoreInputs' T L (gRen Z ħ) (fun _ n v => scaleObs (1 / √(Z ħ n)) (f v)) V ρ θ := fun I =>
  not_uniformTests_scaled hL (ζ := fun n => 1 / √(Z ħ n)) (fun n => one_div_pos.2 (Real.sqrt_pos.2 (hZ n))) (tendsto_one_div_sqrt hZ hZ0) (laws_of_flow hV)
    (fun n σ => by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]) hc hf I.tests

/-- **N3 (b).** Adding a constant to an observable does not change the slope. -/
theorem slope_shift {C : ℝ} {A : Obs} (h : Slope C A) (B : Obs) (c : ℝ) (hB : ∀ z, B.1 z = A.1 z + c) : Slope C B := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨fun z => a z + c, h1.add contDiffOn_const, fun z hz => by rw [hB, ← h2 z hz], fun z => ?_⟩
  rw [show fderiv ℝ (fun z => a z + c) (z : ℂ) = fderiv ℝ a z from fderiv_add_const c]
  exact h3 z

/-- **N3 (b).** Data in `RenWindow` at the logarithmic point with every observable at least `1`. -/
theorem renWindow_ge_one : ∃ f : ℕ → Obs, Separating f ∧ (∀ v z, 1 ≤ (f v).1 z) ∧ RenWindow zLog (fun ħ n v => scaleObs (1 / √(zLog ħ n)) (f v)) f := by
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  let F : ℕ → Obs := fun v => ⟨(f v).1 + BoundedContinuousFunction.const ℍ (‖(f v).1‖ + 1), fun g z => by
    show (f v).1 (g • z) + _ = (f v).1 z + _
    rw [(f v).2]; rfl⟩
  have e : ∀ v z, (F v).1 z = (f v).1 z + (‖(f v).1‖ + 1) := fun _ _ => rfl
  refine ⟨F, fun z hz w hw h => ?_, fun v z => ?_, renWindow_unit (fun _ hħ n => zLog_pos hħ n) (zLog_renormalised' F).Z_classical zLog_window fun v => ?_⟩
  · obtain ⟨v, hv⟩ := hf z hz w hw h
    exact ⟨v, fun h' => hv (by rw [e, e] at h'; exact add_right_cancel h')⟩
  · have := (abs_le.1 (by simpa using (f v).1.norm_coe_le_norm z : |(f v).1 z| ≤ ‖(f v).1‖)).1
    rw [e]; linarith
  · obtain ⟨C, hC⟩ := hs v
    exact ⟨C, slope_shift hC _ _ (e v)⟩

/-- **N3 (c). The condition `RenWindow` admits data that the lattice inputs can never meet**: separating observables, in the window at the logarithmic point, for which `CoreInputs'` fails for
every table, every length, every `ħ > 0`, every lattice evolution, and all rates and phases. -/
theorem renWindow_not_core : ∃ f : ℕ → Obs, Separating f ∧ RenWindow zLog (fun ħ n v => scaleObs (1 / √(zLog ħ n)) (f v)) f ∧
    ∀ (κ : Type u) (T : WaveSystem κ) (L : ℝ), 0 < L → ∀ ħ : ℝ, 0 < ħ → ∀ V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1),
      (∀ n, IsLatticeFlow T L (gRen zLog ħ) (cCl ħ) n (V n)) → ∀ (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ),
        ¬ CoreInputs' T L (gRen zLog ħ) (fun _ n v => scaleObs (1 / √(zLog ħ n)) (f v)) V ρ θ := by
  obtain ⟨f, h1, h2, h3⟩ := renWindow_ge_one
  exact ⟨f, h1, h3, fun κ T L hL ħ hħ V hV ρ θ => not_core_scaled T hL (fun n => zLog_pos hħ n) (zLog_window ħ hħ).1 hV one_pos (h2 0) ρ θ⟩

/-! ## 5. The same exclusion from the limit fields -/

/-- **The law of a function of the configuration in a unit vector**: a probability measure on the line whose characteristic function is `⟪F, e^{i t s} F⟫`, with no mass where `s` has no
values. -/
theorem exists_law {N : ℕ} (s : C(Fin N → ℍ, ℝ)) {F : HN N} (hF : ‖F‖ = 1) : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ t : ℝ, charFun μ t = ⟪F, phaseOp (t • s) F⟫_ℂ) ∧ ∀ K : Set ℝ, MeasurableSet K → (∀ z, s z ∉ K) → μ K = 0 := by
  have hm : Measurable fun z => ‖F z‖₊ ^ 2 := (Lp.stronglyMeasurable F).measurable.nnnorm.pow_const 2
  have hs : Measurable s := s.continuous.measurable
  set ν : Measure (Fin N → ℍ) := (muN N).withDensity fun z => ((‖F z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) with hν
  have h1 : ν univ = 1 := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have k := eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := muN N) (p := 2) two_ne_zero
    have k2 : eLpNorm F ((2 : ℝ≥0) : ℝ≥0∞) (muN N) = 1 := by
      have : ‖F‖ₑ = 1 := by rw [← ofReal_norm, hF, ENNReal.ofReal_one]
      rw [← this, Lp.enorm_def]; rfl
    rw [k2, ENNReal.one_rpow] at k
    rw [k]
    refine lintegral_congr fun z => ?_
    simp [enorm_eq_nnnorm]
  have hp : IsProbabilityMeasure ν := ⟨h1⟩
  refine ⟨ν.map s, Measure.isProbabilityMeasure_map hs.aemeasurable, fun t => ?_, fun K hK h => ?_⟩
  · rw [charFun_apply_real, integral_map hs.aemeasurable (by fun_prop), hν, integral_withDensity_eq_integral_smul hm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [phaseOp_ae (t • s) F] with z a
    rw [a, RCLike.inner_apply, mul_assoc (Complex.exp _), RCLike.mul_conj, NNReal.smul_def, Complex.real_smul]
    have e : (t • s) z = t * s z := rfl
    rw [e]
    push_cast
    ring_nf
    exact mul_comm _ _
  · rw [Measure.map_apply hs hK, show s ⁻¹' K = ∅ from eq_empty_of_forall_notMem h, measure_empty]

/-- **N4. No limit fields**: for the insertions `ζ n · f` with `ζ n → ∞` and one observable at least `c > 0`, no sequence of lattices has a limit field with the clauses of a Gowdy field
and the clause on the evolution. For any couplings `g`. -/
theorem no_field_scaled {κ : Type*} (T : WaveSystem κ) (hL : 0 < L) {g : ℕ → ℝ → ℝ} {f : ℕ → Obs} {ζ : ℕ → ℝ} (h1 : Tendsto ζ atTop atTop)
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) {v₀ : ℕ} {c : ℝ} (hc : 0 < c) (hf : ∀ z, c ≤ (f v₀).1 z) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {Ω : ∀ τ, Q.H τ} (hQ : Q.Clauses) :
    ¬ EvolutionClause T g (fun (_ : ℝ) n v => scaleObs (ζ n) (f v)) V r θ Q Ω := fun H => by
  set A : ℕ → ℕ → Obs := fun n v => scaleObs (ζ n) (f v) with hA
  -- the laws, on the lattices, of the field smeared with the constant `1`
  choose μ hμ hchar hnull using fun n => exists_law (smear L A (r n) v₀ (constTest L 1)) (norm_latRef T g θ (r n) 0)
  have es : ∀ n (t : ℝ), t • smear L A (r n) v₀ (constTest L 1) = smear L A (r n) v₀ (constTest L t) := fun n t => by
    ext z
    show t * smear L A (r n) v₀ (constTest L 1) z = _
    rw [smear_constTest, smear_constTest]; ring
  set χ : ℝ → ℂ := fun t => ⟪Ω 0, Q.φ 0 v₀ (constTest L t) (Ω 0)⟫_ℂ with hχ
  -- their characteristic functions converge to that of the limit field
  have hlim : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (χ t)) := fun t => by
    have k := H.matrix 0 0 [] [(v₀, constTest L t)]
    rw [hQ.evolution_refl] at k
    refine k.congr fun n => ?_
    rw [hV.1, hchar, es]
    rfl
  -- which is continuous at `0` by the clause `field_continuous`
  have hW : ∀ h x, Q.W 0 v₀ h x = Q.φ 0 v₀ h x := fun h x => by rw [GowdyField.W_apply, hQ.evolution_refl, hQ.evolution_refl]
  have hcont : ContinuousAt χ 0 := by
    have key : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → ‖χ t - ⟪Ω 0, Ω 0⟫_ℂ‖ ≤ ‖Ω 0‖ * η := fun η hη => by
      obtain ⟨m, δ, h2, h3⟩ := hQ.field_continuous 0 v₀ (Ω 0) η hη
      refine ⟨δ, h2, fun t ht => ?_⟩
      have h4 := h3 _ (small_constTest (L := L) (r := m) ht)
      rw [hW] at h4
      rw [hχ, ← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    have e0 : χ 0 = ⟪Ω 0, Ω 0⟫_ℂ := by
      refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))
      obtain ⟨δ, h2, h3⟩ := key (η / (‖Ω 0‖ + 1)) (by positivity)
      refine (h3 0 (by simpa using h2.le)).trans ?_
      rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (Ω 0)]
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨δ, h2, h3⟩ := key (η / (‖Ω 0‖ + 1)) (by positivity)
    refine ⟨δ, h2, fun t ht => ?_⟩
    rw [dist_eq_norm, e0]
    rw [Real.dist_eq, sub_zero] at ht
    refine (h3 t ht.le).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (Ω 0)]
  -- so the laws are tight, but they move off to infinity
  obtain ⟨K, hK, h2⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (isTightMeasureSet_of_tendsto_charFun hcont hlim) (1 / 2) (by simp)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := ((h1.comp hr).eventually_gt_atTop (|R| / (L * c))).exists
  have h3 : μ n K = 0 := hnull n K hK.measurableSet fun z hz => by
    have a1 := hR hz
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, smear_constTest] at a1
    have hn0 : 0 < ζ (r n) := lt_of_le_of_lt (by positivity) hn
    have a2 : ζ (r n) * c ≤ (∑ i, (A (r n) v₀).1 (z i)) / ((r n : ℝ) + 1) :=
      le_average (f := A (r n) v₀) (fun z => mul_le_mul_of_nonneg_left (hf z) hn0.le) (r n) z
    have a3 : |R| < ζ (r n) * (L * c) := (div_lt_iff₀ (by positivity)).1 hn
    have a4 := (le_abs_self _).trans a1
    have a5 := mul_le_mul_of_nonneg_left a2 hL.le
    linarith [le_abs_self R]
  have h4 := h2 (μ n) (mem_range_self n)
  rw [measure_compl hK.measurableSet (measure_ne_top _ _), h3, measure_univ, tsub_zero] at h4
  exact absurd h4 (by norm_num)

/-- **N4 at the insertions of N3 (a)**: `HasFields` fails. With `hasFields_of_core_gRen` this gives N3 (a) again, for `ħ > 0`. -/
theorem not_hasFields_scaled {κ : Type*} (T : WaveSystem κ) (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hZ : ∀ n, 0 < Z ħ n) (hZ0 : Tendsto (fun n => Z ħ n) atTop (𝓝 0))
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {f : ℕ → Obs} {v₀ : ℕ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ z, c ≤ (f v₀).1 z) : ¬ HasFields T L (gRen Z ħ) (fun _ n v => scaleObs (1 / √(Z ħ n)) (f v)) V := fun H => by
  obtain ⟨q, hq, Q, h1, θ, Ω, h2⟩ := H id strictMono_id
  exact no_field_scaled T hL (ζ := fun n => 1 / √(Z ħ n)) (tendsto_one_div_sqrt hZ hZ0) (laws_of_flow hV) hc hf hq.tendsto_atTop h1 h2

/-! ## 6. The hypotheses can be met -/

/-- The constant observable `1` with `ζ n = n + 1` meets the hypotheses of N2, with the evolution that stands still. -/
example (hL : 0 < L) {ω : ∀ n, Unit → HN (n + 1)} (hω : ∀ n i, ‖ω n i‖ = 1) :
    ¬ UniformTests L (fun (_ : ℝ) n (_ : ℕ) => scaleObs ((n : ℝ) + 1) (constObs 1)) (fun _ _ _ => 1) ω :=
  not_uniformTests_scaled hL (f := fun _ => constObs 1) (ζ := fun n => (n : ℝ) + 1) (fun n => by positivity)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) ⟨fun _ _ => rfl, fun _ _ _ _ => one_mul _⟩ hω (v₀ := 0) one_pos fun _ => le_rfl

/-- The hypotheses of N1 can be met too: the observable `0`. -/
example (hL : 0 < L) {ω : ∀ n, Unit → HN (n + 1)} (hω : ∀ n i, ‖ω n i‖ = 1) :
    UniformTests L (fun (_ : ℝ) n (_ : ℕ) => scaleObs ((n : ℝ) + 1) (constObs 0)) (fun _ _ _ => 1) ω :=
  uniformTests_of_bounded ⟨fun _ _ => rfl, fun _ _ _ _ => one_mul _⟩ hL (fun n i => (hω n i).le) fun _ _ => ⟨0, fun n =>
    (BoundedContinuousFunction.norm_le le_rfl).2 fun z => by rw [scaleObs_apply]; simp [constObs]⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.smear_constTest
#print axioms RH.GravityLaw.RootIILimit.smear_scaled_constTest
#print axioms RH.GravityLaw.RootIILimit.tendsto_unscaled_of_uniformTests_family
#print axioms RH.GravityLaw.RootIILimit.tendsto_unscaled_of_uniformTests
#print axioms RH.GravityLaw.RootIILimit.tendsto_charFun_of_uniformTests
#print axioms RH.GravityLaw.RootIILimit.le_norm_phaseOp_sub
#print axioms RH.GravityLaw.RootIILimit.not_uniformTests_scaled
#print axioms RH.GravityLaw.RootIILimit.not_core_scaled
#print axioms RH.GravityLaw.RootIILimit.slope_shift
#print axioms RH.GravityLaw.RootIILimit.renWindow_ge_one
#print axioms RH.GravityLaw.RootIILimit.renWindow_not_core
#print axioms RH.GravityLaw.RootIILimit.exists_law
#print axioms RH.GravityLaw.RootIILimit.no_field_scaled
#print axioms RH.GravityLaw.RootIILimit.not_hasFields_scaled
