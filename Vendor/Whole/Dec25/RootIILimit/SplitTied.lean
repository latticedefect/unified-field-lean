import Vendor.Whole.Dec25.RootIILimit.SplitHeat
import Vendor.Whole.Dec25.RootIILimit.RunTests
import Vendor.Whole.Dec24.GravityLaw.Root.Theory
import Vendor.Whole.Dec24.GravityLaw.CoverPlanck
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeSpeed

/-!
# The split statement with the odd fields tied to the even ones by `1/√Z` has no data

`RootIISplit` (`SplitStatement.lean`) has two families of fields: the field `2k` stands for the observable `f k`, the field `2k + 1` for the same observable with a slope up to `C/√(ħ Z)`, smeared
with test functions of mean zero only. The larger slope is permitted there, not demanded. Section 28 of `dag/plans/2026-12-23_missing_joins.md` left two choices open: whether the odd fields should be
tied to the even ones by the factor `1/√Z`, and which fields carry the classical limit. **This module settles the first: the tied statement is false** (`not_gowdyExistenceSplitTied`, for every table
`T`; `not_rootIISplitTied`), with no hypothesis. No `ExpGap`, no bound on the heat and no slope is used.

**The argument.**
1. Under the tie the even field smeared with `h` is the odd field smeared with `√(Z ħ n) • h` (`smear_even_of_tied`).
2. In a limit with the clauses the laws of the odd field on the lattices are tight: their characteristic functions converge to a function that is continuous at `0` by the clause `field_continuous`,
   and Lévy's theorem applies. `Z ħ n → 0` is part of the condition (`InWindow`), so the even field, the odd one times `√Z`, has laws that concentrate at `0`. So for `h` of mean zero its
   exponential is the identity in the limit (`W_eq_one_of_scale`, `even_eq_one_of_tied`).
3. The classical limit is asked of the even fields. It then says that `∫ h f_k(z(τ, ·)) = 0` for every `h` of mean zero, so no observable depends on `θ` on the solution
   (`const_of_classicalLimitEven`), and with separating observables the solution itself does not (`gowdyPt_const_of_classicalLimitEven`).
4. The tree has a vacuum Gowdy metric of period `2π` in the table that does depend on `θ` (`wavy_vacuum_in_table`). The statement is asked at every length, so `2π` is enough.

**In plain words.** Once the waves are normalised so that they have a limit, the unscaled field has no waves left: its exponentials are the identity on every test
function of mean zero, so it cannot follow a classical wave that varies along the circle (solutions that do not depend on `θ`, moving in time or not, are untouched by this theorem). (The picture behind it, not a theorem: a classical wave of fixed size is a displacement of order `1/√Z → ∞` of the normalised waves.)

**What it does not say.**
* It refutes the **tied** statement only. `RootIISplit` itself, where the odd fields need not be the scaled even ones, is neither proved nor refuted; nor are `RootIIWindow` and `RootIIRen`.
* The tie is exact. A tie up to a constant added to the odd insertion that grows with `n` is not covered.
* `W_eq_one_of_scale` and `even_eq_one_of_tied` speak of limits with the clauses; that such limits exist is not known, and not claimed. The average over the circle (`h` not of mean zero) is not
  touched by `even_eq_one_of_tied`.
* The second open choice, which fields carry the classical limit, is not decided. *A reading, not a theorem:* in a repaired statement the states that follow a classical wave would have to come from
  another family of reference states than the one the normalised fields act on, or the scaled and the unscaled fields could not share one space of states.

**How thin each statement is.** `RenSplitTied`, `renSplitTied_zLog`, `smear_of_scale`, `smear_even_of_tied`: a definition, its witness, and `smear_scale` read with the tie; a few lines each.
`small_smul`, `norm_charFun_sub_one_le`, `tendsto_charFun_one_of_tight`, `inner_latField`: standard tools. `W_eq_one_of_scale` is the reusable piece: any predicate, any couplings, any factor
tending to `0`. `exists_meanZero_pairing` is the lemma of du Bois-Reymond on the circle, for continuous functions. The headline is not vacuous in its condition: `RenSplitTied` is met
(`renSplitTied_zLog`), and the solution is one that `ClassicalLimitEven` speaks of (`wavy_solvesFor`). It is not `split_no_small_heat` again (`SplitHeat.lean`): that one needs a hypothesis on the
heat and a solution moving in time, this one needs neither and uses a solution that varies along the circle.

Used by name: `RenSplit`, `splitObs`, `splitObs_even`, `splitObs_odd`, `renSplit_zLog`, `MeanZero`, `MeanZero.smul`, `integral_shift`, `Adm`, `AdmWord`, `adm_even`, `GowdyField.IsLimitOn`,
`GowdyField.ClausesOn`, `EvolutionClauseOn`, `DecouplesOn`, `ClassicalLimitEven` (`SplitStatement.lean`), `ext_denseOn` (`SplitHeat.lean`), `smear_scale`, `SolvesFor` (`BilliardClassical.lean`),
`exists_law` (`RunTests.lean`; the block on continuity and tightness follows `no_field_scaled` there), `norm_latState` (`Decouple.lean`), `Laws`, `laws_of_flow` (`Words.lean`), `scaleObs`
(`Statement.lean`), `InWindow`, `zLog` (`WindowCore.lean`), `rcf`, `iterate_D` (`ManyPoints/Compactness.lean`), `bump`, `bump_nonneg`, `bump_pos_iff` (`ManyPoints/FreeFourier.lean`), `circDist_eq`
(`ManyPoints/FreeSpeed.lean`), `exists_waveSystem` (`ManyPoints/Continuum.lean`), `continuous_gowdyPt_theta` (`CoverPlanck.lean`), `exists_wavy_in_table`, `wavy_vacuum_in_table`
(`Root/Theory.lean`), and Mathlib's `isTightMeasureSet_of_tendsto_charFun`. New: the statements here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open RH.GravityLaw.Gowdy (pt late wavyP)

open scoped Topology InnerProductSpace NNReal ENNReal

variable {L : ℝ}

/-! ## 1. The tie -/

/-- **The condition of the split statement with the tie**: `RenSplit`, and the insertion of the field `2k + 1` is that of the field `2k` divided by `√Z`. The tie adds no condition on the even insertions (they stay under `RenSplit`). -/
structure RenSplitTied (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : Prop where
  split : RenSplit Z A f
  tied : ∀ ħ, 0 < ħ → ∀ n k, A ħ n (2 * k + 1) = scaleObs (1 / √(Z ħ n)) (A ħ n (2 * k))

theorem RenSplitTied.renSplit {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (h : RenSplitTied Z A f) : RenSplit Z A f := h.split

/-- **`RenSplitTied` is not empty**: the logarithmic point with `splitObs`. -/
theorem renSplitTied_zLog : ∃ f : ℕ → Obs, Separating f ∧ RenSplitTied zLog (splitObs zLog f) f := by
  obtain ⟨f, hf, hR⟩ := renSplit_zLog
  exact ⟨f, hf, hR, fun ħ _ n k => by rw [splitObs_odd, splitObs_even]⟩

/-- The tie read the other way: the even insertion is `√Z` times the odd one. -/
theorem even_eq_scale_odd {z : ℝ} (hz : 0 < z) {B C : Obs} (h : C = scaleObs (1 / √z) B) : B = scaleObs (√z) C := by
  have hs := Real.sqrt_pos.2 hz
  refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
  rw [h, scaleObs_apply, scaleObs_apply]
  field_simp

/-- A field that is `c` times another at `n + 1` points, smeared with `h`, is the other one smeared with `c • h`. -/
theorem smear_of_scale (L : ℝ) {A : ℕ → ℕ → Obs} {c : ℝ} {n u v : ℕ} (hA : A n u = scaleObs c (A n v)) (h : Test L) :
    smear L A n u h = smear L A n v (c • h) := by
  rw [← smear_scale]
  ext z
  rw [smear_apply, smear_apply, hA]

/-- **The lattice identity.** The even field smeared with `h` is the odd field smeared with `√Z • h`. -/
theorem smear_even_of_tied (L : ℝ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {A : ℕ → ℕ → Obs} {n k : ℕ} (hZ : 0 < Z ħ n)
    (ht : A n (2 * k + 1) = scaleObs (1 / √(Z ħ n)) (A n (2 * k))) (h : Test L) :
    smear L A n (2 * k) h = smear L A n (2 * k + 1) (√(Z ħ n) • h) :=
  smear_of_scale L (even_eq_scale_odd hZ ht) h

/-! ## 2. Small multiples, and characteristic functions near zero -/

/-- A small multiple of a test function is small, with finitely many derivatives. -/
theorem small_smul (hL : 0 < L) (h : Test L) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, |c| ≤ ρ → Test.Small r δ (c • h) := by
  have : Fact (0 < L) := ⟨hL⟩
  set M : ℝ := ∑ j ∈ Finset.range (r + 1), ‖rcf ((Test.D^[j]) h)‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨δ / (M + 1), by positivity, fun c hc j hj x => ?_⟩
  have e : iteratedDeriv j (c • h).1 x = c * iteratedDeriv j h.1 x := by
    show iteratedDeriv j (c • h.1) x = _
    rw [iteratedDeriv_const_smul_field]; rfl
  have h1 : |iteratedDeriv j h.1 x| ≤ M := by
    rw [← iterate_D]
    exact ((rcf ((Test.D^[j]) h)).norm_coe_le_norm (x : AddCircle L)).trans
      (Finset.single_le_sum (f := fun j => ‖rcf ((Test.D^[j]) h)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range_succ_iff.2 hj))
  rw [e, abs_mul]
  calc _ ≤ δ / (M + 1) * M := mul_le_mul hc h1 (abs_nonneg _) (by positivity)
    _ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

/-- **A characteristic function near zero**: it is within `|s| R` plus twice the mass outside `[−R, R]` of `1`. -/
theorem norm_charFun_sub_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖charFun μ s - 1‖ ≤ |s| * R + 2 * μ.real (Metric.closedBall 0 R)ᶜ := by
  have hB : MeasurableSet (Metric.closedBall (0 : ℝ) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have i1 : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop : Continuous fun x : ℝ => Complex.exp (s * x * Complex.I)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have e : charFun μ s - 1 = ∫ x, (Complex.exp (s * x * Complex.I) - 1) ∂μ := by
    rw [integral_sub i1 (integrable_const _), charFun_apply_real]; simp
  have i2 : Integrable (fun x : ℝ => |s| * R + (Metric.closedBall (0 : ℝ) R)ᶜ.indicator (fun _ => (2 : ℝ)) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  rw [e]
  refine (norm_integral_le_of_norm_le i2 (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · have e2 : Complex.exp (s * x * Complex.I) = Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) := by push_cast; ring_nf
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
    · rw [indicator_of_notMem (notMem_compl_iff.2 hx), add_zero, e2]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · rw [indicator_of_mem (show x ∈ (Metric.closedBall (0 : ℝ) R)ᶜ from hx)]
      have h1 : ‖Complex.exp (s * x * Complex.I) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      have : 0 ≤ |s| * R := by positivity
      linarith
  · rw [integral_add (integrable_const _) ((integrable_const _).indicator hB), integral_indicator_const _ hB]
    simp [mul_comm]

/-- **A tight sequence of laws scaled by a factor tending to `0` concentrates at `0`**, said with characteristic functions. -/
theorem tendsto_charFun_one_of_tight {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] (h : IsTightMeasureSet (range μ)) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) : Tendsto (fun n => charFun (μ n) (s n)) atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨K, hK, h2⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h (ENNReal.ofReal (ε / 8)) (by simpa using hε)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have h3 : Tendsto (fun n => |s n| * |R|) atTop (𝓝 0) := by simpa using hs.abs.mul_const |R|
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually_lt_const (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h4 : (μ n).real (Metric.closedBall 0 |R|)ᶜ ≤ ε / 8 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans (h2 (μ n) (mem_range_self n)))
    exact compl_subset_compl.2 (hR.trans (Metric.closedBall_subset_closedBall (le_abs_self R)))
  have h5 := norm_charFun_sub_one_le (μ n) (s n) (abs_nonneg R)
  linarith [hN n hn]

/-! ## 3. The core: a field smaller by a factor tending to zero -/

/-- The expectation of an insertion at the time `τ` is that of its phase in the state moved to the time `τ`. -/
theorem inner_latField {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) (n : ℕ) (τ : ℝ) (v : ℕ) (h : Test L)
    (x : HN (n + 1)) : ⟪x, latField L n A (V n) (τ, v, h) x⟫_ℂ = ⟪V n τ 0 x, phaseOp (smear L (A τ) n v h) (V n τ 0 x)⟫_ℂ := by
  have e : V n 0 τ (V n τ 0 x) = x := by
    have h1 := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.2 n 0 τ 0)
    rw [hV.1] at h1
    exact h1
  rw [show latField L n A (V n) (τ, v, h) x = V n 0 τ (phaseOp (smear L (A τ) n v h) (V n τ 0 x)) from rfl]
  have h2 := LinearIsometryEquiv.inner_map_map (V n 0 τ) (V n τ 0 x) (phaseOp (smear L (A τ) n v h) (V n τ 0 x))
  rwa [e] at h2

/-- **The core.** Along the lattices `r n` let the field `u` be `c` times the field `v`, with `c → 0`. If the lattices have a limit with the clauses (only `cyclic` and `field_continuous` of the
field `v` are used), then the exponentials of the field `u` are the identity in the limit. Any predicate `P`, any couplings, any observables: the bound on the field `v` comes from Lévy's theorem. -/
theorem W_eq_one_of_scale {κ : Type*} {T : WaveSystem κ} {P : ℕ → Test L → Prop} (hL : 0 < L) {g : ℕ → ℝ → ℝ} {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) {r : ℕ → ℕ} {c : ℕ → ℝ} (hc : Tendsto (fun n => c (r n)) atTop (𝓝 0))
    {u v : ℕ} (hA : ∀ n, A n u = scaleObs (c n) (A n v)) {Q : GowdyField L}
    (hQ : Q.IsLimitOn P T g (fun _ => A) V r) (hcl : Q.ClausesOn P) {h : Test L} (hu : P u h) (hv : ∀ t : ℝ, P v (t • h)) (τ : ℝ) :
    Q.W τ u h = 1 := by
  have key : ∀ w, AdmWord P w → Q.W τ u h (Q.state w) = Q.state w := fun w hw => by
    set y := Q.state w with hy
    let x : ∀ n, HN (r n + 1) := fun n => latState T L g (r n) (fun _ => A) (V (r n)) w
    have hx : ∀ n, ‖x n‖ = 1 := fun n => norm_latState (r n) w
    have adm : ∀ (a : ℕ) (k : Test L), P a k → AdmWord P ((τ, a, k) :: w) := fun a k hk b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hk
      · exact hw b hb
    have lim : ∀ (a : ℕ) (k : Test L), P a k → Tendsto (fun n => ⟪V (r n) τ 0 (x n), phaseOp (smear L A (r n) a k) (V (r n) τ 0 (x n))⟫_ℂ) atTop
        (𝓝 ⟪y, Q.W τ a k y⟫_ℂ) := fun a k hk =>
      (hQ w ((τ, a, k) :: w) hw (adm a k hk)).congr fun n => inner_latField (A := fun _ => A) hV (r n) τ a k (x n)
    have hyy : ⟪y, y⟫_ℂ = 1 := by
      refine tendsto_nhds_unique (hQ w w hw hw) (tendsto_const_nhds.congr fun n => ?_)
      exact (inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (hx n)).symm
    have hy1 : ‖y‖ = 1 := by
      have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) y
      rw [hyy, RCLike.one_re] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).1 h1
    -- the laws of the field `v` on the lattices
    choose μ hμ hchar _hnull using fun n => exists_law (smear L A (r n) v h) (F := V (r n) τ 0 (x n)) (by rw [LinearIsometryEquiv.norm_map, hx])
    have es : ∀ n (t : ℝ), t • smear L A (r n) v h = smear L A (r n) v (t • h) := fun n t => by
      ext z
      show t * smear L A (r n) v h z = _
      rw [smear_apply, smear_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = L / _ * (t * h.1 _) * _
      ring
    have hlim : ∀ t : ℝ, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 ⟪y, Q.W τ v (t • h) y⟫_ℂ) := fun t =>
      (lim v (t • h) (hv t)).congr fun n => by rw [hchar, es]
    -- the limit is continuous at `0` by the clause `field_continuous`
    have h0 : ⟪y, Q.W τ v ((0 : ℝ) • h) y⟫_ℂ = 1 := by
      refine tendsto_nhds_unique (hlim 0) (tendsto_const_nhds.congr fun n => ?_)
      rw [charFun_zero, probReal_univ, Complex.ofReal_one]
    have hcont : ContinuousAt (fun t : ℝ => ⟪y, Q.W τ v (t • h) y⟫_ℂ) 0 := by
      rw [Metric.continuousAt_iff]
      intro η hη
      obtain ⟨m, δ, h2, h3⟩ := hcl.field_continuous τ v y (η / 2) (half_pos hη)
      obtain ⟨ρ, h4, h5⟩ := small_smul hL h m h2
      refine ⟨ρ, h4, fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero] at ht
      rw [dist_eq_norm, h0, ← hyy, ← inner_sub_right]
      refine ((norm_inner_le_norm _ _).trans ?_).trans_lt (half_lt_self hη)
      rw [hy1, one_mul]
      exact h3 _ (hv t) (h5 t ht.le)
    -- so the laws are tight, and those of the field `u` concentrate at `0`
    have h6 := tendsto_charFun_one_of_tight (isTightMeasureSet_of_tendsto_charFun hcont hlim) hc
    have h7 : ⟪y, Q.W τ u h y⟫_ℂ = 1 := by
      refine tendsto_nhds_unique (lim u h hu) (h6.congr fun n => ?_)
      rw [hchar, es, smear_of_scale L (hA (r n)) h]
    exact ((inner_eq_one_iff_of_norm_eq_one hy1 (by rw [LinearIsometryEquiv.norm_map, hy1])).1 h7).symm
  exact ext_denseOn hcl.cyclic fun w hw w' _ => by rw [key w hw]; rfl

/-! ## 4. The tied fields -/

/-- **Under the tie the even fields have no waves left.** At any `ħ > 0`, in every limit with the clauses, the exponential of an even field smeared with a test function of mean zero is the
identity. -/
theorem even_eq_one_of_tied {κ : Type*} {T : WaveSystem κ} (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (hR : RenSplitTied Z A f)
    {ħ : ℝ} (hħ : 0 < ħ) {g : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {Q : GowdyField L} (hQ : Q.IsLimitOn Adm T g (fun _ => A ħ) V r) (hcl : Q.ClausesOn Adm) (τ : ℝ) (k : ℕ) {h : Test L} (hh : MeanZero h) :
    Q.W τ (2 * k) h = 1 := by
  have h1 : Tendsto (fun n => √(Z ħ n)) atTop (𝓝 0) := by simpa using (hR.split.window ħ hħ).1.sqrt
  exact W_eq_one_of_scale hL hV (c := fun n => √(Z ħ n)) (h1.comp hr) (v := 2 * k + 1)
    (fun n => even_eq_scale_odd (hR.split.ren.Z_pos ħ hħ n) (hR.tied ħ hħ n k)) hQ hcl (adm_even (even_two_mul k) h) (fun t => Or.inr (hh.smul t)) τ

/-! ## 5. What the classical limit then allows -/

/-- **Test functions of mean zero see whether a function on the circle is constant.** -/
theorem exists_meanZero_pairing (hL : 0 < L) {G : ℝ → ℝ} (hG : Continuous G) (hp : Function.Periodic G L) {a b : ℝ} (h : G a ≠ G b) :
    ∃ k : Test L, MeanZero k ∧ ∫ θ in (0 : ℝ)..L, k.1 θ * G θ = 1 := by
  have : Fact (0 < L) := ⟨hL⟩
  set D : ℝ → ℝ := fun θ => G θ - G (θ + (b - a)) with hD
  have hDc : Continuous D := by fun_prop
  have hDp : Function.Periodic D L := fun θ => by
    show G (θ + L) - G (θ + L + (b - a)) = G θ - G (θ + (b - a))
    rw [hp, show θ + L + (b - a) = θ + (b - a) + L by ring, hp]
  have hDa : D a ≠ 0 := by
    show G a - G (a + (b - a)) ≠ 0
    rw [add_sub_cancel]; exact sub_ne_zero.2 h
  -- near `a` the difference keeps its sign
  have h1 : ∀ᶠ x in 𝓝 a, 0 < D a * D x := (continuousAt_const.mul hDc.continuousAt).eventually_const_lt (mul_self_pos.2 hDa)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set ρ := min δ (L / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (half_pos hL)
  have hpos := bump_pos_iff hL a hρ0.le (min_le_right _ _)
  set β := bump hL a ρ with hβ
  have h3 : 0 < ∫ x in (a - L / 2)..(a - L / 2 + L), β.1 x * (D a * D x) := by
    have hba : β.1 a ≠ 0 := (hpos a).2 (by rw [circDist_eq (by rw [sub_self, abs_zero]; positivity), sub_self, abs_zero]; exact hρ0)
    refine intervalIntegral.integral_pos (by linarith) ((β.2.1.continuous.mul (continuous_const.mul hDc)).continuousOn) (fun x hx => ?_)
      ⟨a, ⟨by linarith, by linarith⟩, mul_pos (lt_of_le_of_ne (bump_nonneg hL a ρ a) hba.symm) (mul_self_pos.2 hDa)⟩
    by_cases hx0 : β.1 x = 0
    · rw [hx0, zero_mul]
    · have h4 := (hpos x).1 hx0
      have h5 : |x - a| ≤ L / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [circDist_eq h5] at h4
      exact mul_nonneg (bump_nonneg hL a ρ x) (h2 (by rw [Real.dist_eq]; exact h4.trans_le (min_le_left _ _))).le
  set I := ∫ x in (0 : ℝ)..L, β.1 x * D x with hI
  have h6 : I ≠ 0 := fun h0 => by
    have h7 : Function.Periodic (fun x => β.1 x * (D a * D x)) L := fun x => by
      show β.1 (x + L) * (D a * D (x + L)) = _
      rw [β.2.2, hDp]
    have h8 := h7.intervalIntegral_add_eq (a - L / 2) 0
    rw [zero_add] at h8
    have h9 : ∫ x in (0 : ℝ)..L, β.1 x * (D a * D x) = D a * I := by
      rw [hI, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [h8, h9, h0, mul_zero] at h3
    exact lt_irrefl _ h3
  -- the bump minus its translate
  set k₀ : Test L := β + (-1 : ℝ) • Test.shift (b - a) β with hk₀
  have hm : MeanZero k₀ := by
    show ∫ θ in (0 : ℝ)..L, (β.1 θ + -1 * (Test.shift (b - a) β).1 θ) = 0
    have j1 : Continuous fun θ => -1 * (Test.shift (b - a) β).1 θ := continuous_const.mul (Test.shift (b - a) β).2.1.continuous
    rw [intervalIntegral.integral_add (β.2.1.continuous.intervalIntegrable _ _) (j1.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_shift]
    ring
  have hi : ∫ θ in (0 : ℝ)..L, k₀.1 θ * G θ = I := by
    have i1 : Continuous fun θ => β.1 θ * G θ := β.2.1.continuous.mul hG
    have i2 : Continuous fun θ => β.1 (θ - (b - a)) * G θ := (β.2.1.continuous.comp (by fun_prop)).mul hG
    have i3 : Continuous fun θ => β.1 θ * G (θ + (b - a)) := β.2.1.continuous.mul (hG.comp (by fun_prop))
    have p3 : Function.Periodic (fun θ => β.1 θ * G (θ + (b - a))) L := fun θ => by
      show β.1 (θ + L) * G (θ + L + (b - a)) = _
      rw [β.2.2, show θ + L + (b - a) = θ + (b - a) + L by ring, hp]
    have e1 : ∫ θ in (0 : ℝ)..L, β.1 (θ - (b - a)) * G θ = ∫ θ in (0 : ℝ)..L, β.1 θ * G (θ + (b - a)) := by
      have q := intervalIntegral.integral_comp_sub_right (a := 0) (b := L) (fun θ => β.1 θ * G (θ + (b - a))) (b - a)
      simp only [sub_add_cancel] at q
      have q2 := p3.intervalIntegral_add_eq (0 - (b - a)) 0
      rw [zero_add, show 0 - (b - a) + L = L - (b - a) by ring] at q2
      rw [q, q2]
    calc _ = ∫ θ in (0 : ℝ)..L, (β.1 θ * G θ - β.1 (θ - (b - a)) * G θ) := intervalIntegral.integral_congr fun θ _ => by
            show (β.1 θ + -1 * β.1 (θ - (b - a))) * G θ = _
            ring
      _ = (∫ θ in (0 : ℝ)..L, β.1 θ * G θ) - ∫ θ in (0 : ℝ)..L, β.1 θ * G (θ + (b - a)) := by
            rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _), e1]
      _ = I := by
            rw [← intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i3.intervalIntegrable _ _)]
            exact intervalIntegral.integral_congr fun θ _ => by simp only [hD]; ring
  refine ⟨I⁻¹ • k₀, hm.smul _, ?_⟩
  calc _ = ∫ θ in (0 : ℝ)..L, I⁻¹ * (k₀.1 θ * G θ) := intervalIntegral.integral_congr fun θ _ => by
          show I⁻¹ * k₀.1 θ * G θ = _
          ring
    _ = 1 := by rw [intervalIntegral.integral_const_mul, hi, inv_mul_cancel₀ h6]

/-- **What survives.** If the even fields smeared with test functions of mean zero are the identity, the classical limit can hold only for solutions on which no observable depends on `θ`. -/
theorem const_of_classicalLimitEven (hL : 0 < L) {f : ℕ → Obs} {Q : ℝ → GowdyField L}
    (H : ∀ ħ, 0 < ħ → ∀ τ k (h : Test L), MeanZero h → (Q ħ).W τ (2 * k) h = 1) (hcl : ClassicalLimitEven L f Q)
    {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (S : SolvesFor L P P' lam T0 τ₀ τ₁) :
    ∀ τ ∈ Icc τ₀ τ₁, ∀ k θ θ', (f k).1 (gowdyPt P P' (pt τ θ)) = (f k).1 (gowdyPt P P' (pt τ θ')) := fun τ hτ k θ θ' => by
  by_contra hne
  have hT : T0 < τ := S.start.trans_le hτ.1
  have hG : Continuous fun θ => (f k).1 (gowdyPt P P' (pt τ θ)) :=
    (f k).1.continuous.comp (CoverPlanck.continuous_gowdyPt_theta (fun r hr => (S.smP r hr).continuousAt) (fun r hr => (S.smP' r hr).continuousAt) hT)
  have hp : Function.Periodic (fun θ => (f k).1 (gowdyPt P P' (pt τ θ))) L := fun θ => by
    have e : gowdyPt P P' (pt τ (θ + L)) = gowdyPt P P' (pt τ θ) := by
      simp only [gowdyPt, S.perP τ θ hT, S.perP' τ θ hT]
    show (f k).1 (gowdyPt P P' (pt τ (θ + L))) = _
    rw [e]
  obtain ⟨h, hm, hi⟩ := exists_meanZero_pairing hL hG hp hne
  obtain ⟨x, hx, h2⟩ := hcl P P' lam T0 τ₀ τ₁ S.smP S.smP' S.smL S.perP S.perP' S.perL S.vacuum S.start S.table
  have l1 := h2 τ hτ k h
  rw [hi] at l1
  have l2 : Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ (2 * k) h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    rw [H ħ hħ τ k h hm]
    exact (inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (hx ħ hħ)).symm
  have h7 := congrArg Complex.im (tendsto_nhds_unique l1 l2)
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h7
  exact absurd h7 (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

/-- **With separating observables the solution itself does not depend on `θ`.** The points are in one copy `g⁻¹(tile)` of the table, and the observables do not change under `g`. -/
theorem gowdyPt_const_of_classicalLimitEven (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Q : ℝ → GowdyField L}
    (H : ∀ ħ, 0 < ħ → ∀ τ k (h : Test L), MeanZero h → (Q ħ).W τ (2 * k) h = 1) (hcl : ClassicalLimitEven L f Q)
    {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (S : SolvesFor L P P' lam T0 τ₀ τ₁) :
    ∀ τ ∈ Icc τ₀ τ₁, ∀ θ θ', gowdyPt P P' (pt τ θ) = gowdyPt P P' (pt τ θ') := fun τ hτ θ θ' => by
  obtain ⟨g, hg⟩ := S.table
  by_contra hne
  obtain ⟨k, hk⟩ := hf _ (hg τ hτ θ) _ (hg τ hτ θ') fun e => hne (smul_left_cancel g e)
  rw [(f k).2, (f k).2] at hk
  exact hk (const_of_classicalLimitEven hL H hcl S τ hτ k θ θ')

/-- The vacuum solution of the tree that depends on `θ` (`wavy_vacuum_in_table`) is one that the classical limit speaks of, at the length `2π` and the time `7`. -/
theorem wavy_solvesFor : SolvesFor (2 * Real.pi) (wavyP (-1)) (fun _ => 1 / 4) (Gowdy.wavyL (-1)) 0 7 7 := by
  have h7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  obtain ⟨a, b, c, d, e, v, t, -⟩ := wavy_vacuum_in_table 0 7 7 h7
  exact ⟨a, b, c, d, fun _ _ _ => rfl, e, v, by norm_num, t⟩

/-- **So the classical limit fails** where the even fields smeared with test functions of mean zero are the identity, at the length `2π`. -/
theorem not_classicalLimitEven_of_meanZero {f : ℕ → Obs} (hf : Separating f) {Q : ℝ → GowdyField (2 * Real.pi)}
    (H : ∀ ħ, 0 < ħ → ∀ τ k (h : Test (2 * Real.pi)), MeanZero h → (Q ħ).W τ (2 * k) h = 1) : ¬ ClassicalLimitEven (2 * Real.pi) f Q := fun hcl =>
  exists_wavy_in_table.2.2 7 (by linarith [Real.pi_lt_d2])
    (gowdyPt_const_of_classicalLimitEven Real.two_pi_pos hf H hcl wavy_solvesFor 7 ⟨le_rfl, le_rfl⟩ 0 Real.pi)

/-! ## 6. The tied statement is false -/

/-- **`GowdyExistenceSplit` with the tie**: clause for clause, with `RenSplitTied` in place of `RenSplit`. It is false (`not_gowdyExistenceSplitTied`). -/
def GowdyExistenceSplitTied {κ : Type*} (T : WaveSystem κ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ RenSplitTied Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧
        ClassicalLimitEven L f Q

/-- **`RootIISplit` with the tie.** It is false (`not_rootIISplitTied`). -/
def RootIISplitTied : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistenceSplitTied T

/-- **The tied split statement has no data**, for every table `T`. Nothing is assumed: no `ExpGap`, no bound on the heat, no slope. -/
theorem not_gowdyExistenceSplitTied {κ : Type*} (T : WaveSystem κ) : ¬ GowdyExistenceSplitTied T := fun H => by
  obtain ⟨f, Z, A, V, hf, hR, hV, h1⟩ := H (2 * Real.pi) Real.two_pi_pos
  obtain ⟨Q, h2, h3⟩ := h1 id strictMono_id
  refine not_classicalLimitEven_of_meanZero hf (fun ħ hħ τ k h hh => ?_) h3
  obtain ⟨q, hq, a, b, -, -⟩ := h2 ħ hħ
  exact even_eq_one_of_tied Real.two_pi_pos hR hħ (laws_of_flow (hV ħ hħ)) hq.tendsto_atTop a b τ k hh

/-- **`RootIISplitTied` is false**: a wave system exists (`exists_waveSystem`). -/
theorem not_rootIISplitTied : ¬ RootIISplitTied := fun H => by
  obtain ⟨T⟩ := exists_waveSystem
  exact not_gowdyExistenceSplitTied T (H T).2

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.renSplitTied_zLog
#print axioms RH.GravityLaw.RootIILimit.smear_even_of_tied
#print axioms RH.GravityLaw.RootIILimit.small_smul
#print axioms RH.GravityLaw.RootIILimit.norm_charFun_sub_one_le
#print axioms RH.GravityLaw.RootIILimit.tendsto_charFun_one_of_tight
#print axioms RH.GravityLaw.RootIILimit.inner_latField
#print axioms RH.GravityLaw.RootIILimit.W_eq_one_of_scale
#print axioms RH.GravityLaw.RootIILimit.even_eq_one_of_tied
#print axioms RH.GravityLaw.RootIILimit.exists_meanZero_pairing
#print axioms RH.GravityLaw.RootIILimit.const_of_classicalLimitEven
#print axioms RH.GravityLaw.RootIILimit.gowdyPt_const_of_classicalLimitEven
#print axioms RH.GravityLaw.RootIILimit.wavy_solvesFor
#print axioms RH.GravityLaw.RootIILimit.not_classicalLimitEven_of_meanZero
#print axioms RH.GravityLaw.RootIILimit.not_gowdyExistenceSplitTied
#print axioms RH.GravityLaw.RootIILimit.not_rootIISplitTied
