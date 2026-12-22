import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.GGLondonModel

/-!
# Strict Positivity, Continuity & Normalization of `GGLondon` (`MeasurePos.lean`)

**Status:** `[UNREFEREED — solo-driver mode]`
(`T6-1` / `T6-GGLONDON-POS`, `< 250` lines, no open goals, custom axioms or native evaluation).

Closes the measure-theoretic / non-zero-denominator foundation of `GGLondonModel.lean`:
1. `villain_summable`, `exp_le_villain`, `villain_pos`, & `villain_continuous`: proves `villain b θ`
   is unconditionally `Summable` over `ℤ` for every `0 < b`, satisfies `exp(-(b/2) θ²) ≤ villain b θ`,
   `0 < villain b θ`, and is continuous in `θ : ℝ`.
2. `eavWeight_pos` & `eavWeight_continuous`: proves `0 < eavWeight b U` and `Continuous (eavWeight b)`
   on concrete `StatementsV3.SUN 2`.
3. `instIsProbabilityMeasureGGBaseMeasure`, `ggBoltzmann_pos`, `ggBoltzmann_continuous`,
   `ggPartition_pos`, & `ggExpect_const`: proves `ggBaseMeasure L` is a Borel probability measure on
   compact `GGConfig L`, `0 < ggPartition L b` (guaranteeing `ggExpect` / `ggConn` never divide by `0`
   in `LatticePolyakovGap1`), and `ggExpect L b (fun _ => c) = c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory
open scoped Real BigOperators

/-- Geometric series `k ↦ C * r ^ k.natAbs` over `ℤ` is summable whenever `0 ≤ r < 1`. -/
lemma summable_int_geom_natAbs (C : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ => C * r ^ k.natAbs) := by
  have hnat : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [Int.natAbs_natCast] using hnat
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat

private lemma natAbs_le_sq_int (k : ℤ) : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
  have hcast : ((k.natAbs : ℤ) : ℝ) = (k.natAbs : ℝ) := Int.cast_natCast k.natAbs
  have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
    rw [← hcast]
    have habs : ((k.natAbs : ℤ) : ℝ) = |(k : ℝ)| := by exact_mod_cast Int.natCast_natAbs k
    rw [habs, sq_abs]
  rw [hsq]
  rcases k.natAbs with _ | n
  · simp
  · push_cast; nlinarith

/-- Uniform Gaussian envelope for `villain` terms on `|θ| ≤ R` (`0 < b`):
uses `(θ + 2π k)² ≥ 2π² k² - θ² ≥ 2π² |k| - R²`. -/
lemma villain_term_bound {b R : ℝ} (hb : 0 < b) {θ : ℝ} (hθ : |θ| ≤ R) (k : ℤ) :
    Real.exp (-(b / 2) * (θ + 2 * π * (k : ℝ)) ^ 2) ≤
      Real.exp ((b / 2) * R ^ 2) * (Real.exp (-b * π ^ 2)) ^ k.natAbs := by
  have hquad : 2 * π ^ 2 * (k : ℝ) ^ 2 - R ^ 2 ≤ (θ + 2 * π * (k : ℝ)) ^ 2 := by
    have hθ2 : θ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (le_trans hθ (le_abs_self R))
    nlinarith [sq_nonneg (2 * θ + 2 * π * (k : ℝ))]
  have hk_le : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := natAbs_le_sq_int k
  have hbpi_nn : 0 ≤ b * π ^ 2 := by positivity
  have hexp_le : -(b / 2) * (θ + 2 * π * (k : ℝ)) ^ 2 ≤
      (b / 2) * R ^ 2 + (k.natAbs : ℝ) * (-b * π ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hk_le hbpi_nn]
  calc
    Real.exp (-(b / 2) * (θ + 2 * π * (k : ℝ)) ^ 2)
      ≤ Real.exp ((b / 2) * R ^ 2 + (k.natAbs : ℝ) * (-b * π ^ 2)) :=
        Real.exp_le_exp.mpr hexp_le
    _ = Real.exp ((b / 2) * R ^ 2) * (Real.exp (-b * π ^ 2)) ^ k.natAbs := by
        rw [Real.exp_add, Real.exp_nat_mul]

/-- Unconditional summability of the Villain series on `ℤ` for every `0 < b` and `θ : ℝ`. -/
theorem villain_summable {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    Summable (fun k : ℤ => Real.exp (-(b / 2) * (θ + 2 * π * (k : ℝ)) ^ 2)) := by
  have hr1 : Real.exp (-b * π ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos])
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (villain_term_bound hb (le_refl |θ|))
    (summable_int_geom_natAbs (Real.exp ((b / 2) * |θ| ^ 2)) (Real.exp_pos _).le hr1)

/-- `k = 0` lower bound `exp(-(b/2) θ²) ≤ villain b θ` for `0 < b`. -/
theorem exp_le_villain {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    Real.exp (-(b / 2) * θ ^ 2) ≤ villain b θ := by
  unfold villain
  have h0 := (villain_summable hb θ).le_tsum (0 : ℤ) fun k _ => (Real.exp_pos _).le
  simpa using h0

/-- Strict positivity `0 < villain b θ` for every `0 < b` and `θ : ℝ`. -/
theorem villain_pos {b : ℝ} (hb : 0 < b) (θ : ℝ) : 0 < villain b θ :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_le_villain hb θ)

/-- Continuity of `θ ↦ villain b θ` on all of `ℝ` for `0 < b` (via Weierstrass M-test on `[-R, R]`). -/
theorem villain_continuous {b : ℝ} (hb : 0 < b) : Continuous (villain b) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  let R : ℝ := |θ₀| + 1
  have hr1 : Real.exp (-b * π ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos])
  have hcontOn : ContinuousOn (villain b) (Set.Icc (-R) R) := by
    unfold villain
    refine continuousOn_tsum (fun k => ?_)
      (summable_int_geom_natAbs (Real.exp ((b / 2) * R ^ 2)) (Real.exp_pos _).le hr1)
      (fun k θ hθ => ?_)
    · exact (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.add continuous_const).pow 2))).continuousOn
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact villain_term_bound hb (abs_le.mpr hθ) k
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le θ₀])
    (by dsimp [R]; linarith [le_abs_self θ₀]))

/-- Strict positivity `0 < eavWeight b U` on `SUN 2` for `0 < b`. -/
theorem eavWeight_pos {b : ℝ} (hb : 0 < b) (U : SUN 2) : 0 < eavWeight b U :=
  villain_pos hb (classAngle U)

/-- Continuity of `U ↦ eavWeight b U` on `SUN 2` for `0 < b`. -/
theorem eavWeight_continuous {b : ℝ} (hb : 0 < b) : Continuous (eavWeight b) := by
  have htr : Continuous halfReTr := by
    have heq : halfReTr = fun U : SUN 2 => (U.1 0 0 + U.1 1 1).re / 2 := by
      ext U; unfold halfReTr; rw [Matrix.trace_fin_two]
    rw [heq]
    have h00 : Continuous (fun U : SUN 2 => U.1 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    have h11 : Continuous (fun U : SUN 2 => U.1 1 1) :=
      (continuous_apply 1).comp ((continuous_apply 1).comp continuous_subtype_val)
    exact (Complex.continuous_re.comp (h00.add h11)).div_const 2
  have hca : Continuous classAngle := Real.continuous_arccos.comp htr
  exact (villain_continuous hb).comp hca

/-- Continuity of the `S²` adjoint orbit map `tracelessOrbitMap : SUN 2 → SUN 2`. -/
lemma tracelessOrbitMap_continuous : Continuous tracelessOrbitMap := by
  unfold tracelessOrbitMap
  exact (continuous_id.mul continuous_const).mul continuous_inv

/-- `ggBaseMeasure L` is a Borel probability measure on compact `GGConfig L`. -/
instance instIsProbabilityMeasureGGBaseMeasure (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (ggBaseMeasure L) := by
  unfold ggBaseMeasure
  have : IsProbabilityMeasure (Measure.map tracelessOrbitMap (sunHaar 2)) :=
    Measure.isProbabilityMeasure_map tracelessOrbitMap_continuous.measurable.aemeasurable
  infer_instance

/-- Strict positivity of `ggBoltzmann L b cfg` for all `0 < b`. -/
theorem ggBoltzmann_pos (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 < b) (cfg : GGConfig L) :
    0 < ggBoltzmann L b cfg := by
  unfold ggBoltzmann
  exact mul_pos
    (Finset.prod_pos fun x _ => Finset.prod_pos fun p _ => eavWeight_pos hb _)
    (Finset.prod_pos fun e _ => eavWeight_pos hb _)

/-- Continuity of `ggBoltzmann L b` on `GGConfig L` for `0 < b`. -/
theorem ggBoltzmann_continuous (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 < b) :
    Continuous (ggBoltzmann L b) := by
  have he : Continuous (eavWeight b) := eavWeight_continuous hb
  have hlink : ∀ e : Link3 L, Continuous (fun cfg : GGConfig L => cfg.1 e) :=
    fun e => (continuous_apply e).comp continuous_fst
  have hsite : ∀ x : Site3 L, Continuous (fun cfg : GGConfig L => cfg.2 x) :=
    fun x => (continuous_apply x).comp continuous_snd
  have hspat : ∀ (x : Site3 L) (j k : Fin 3),
      Continuous (fun cfg : GGConfig L => spatialPlaq cfg.1 x j k) := fun x j k =>
    (((hlink (x, j)).mul (hlink (shiftSite x j, k))).mul
      (continuous_inv.comp (hlink (shiftSite x k, j)))).mul
      (continuous_inv.comp (hlink (x, k)))
  have hplane : ∀ (x : Site3 L) (p : Fin 3),
      Continuous (fun cfg : GGConfig L => spatialPlaqPlane cfg.1 x p) := by
    intro x p
    rcases p with ⟨_ | _ | _ | n, hp⟩
    · exact hspat x 0 1
    · exact hspat x 0 2
    · exact hspat x 1 2
    · omega
  have htemp : ∀ e : Link3 L,
      Continuous (fun cfg : GGConfig L => temporalPlaq cfg.1 cfg.2 e.1 e.2) := fun e =>
    (((hlink e).mul (hsite (shiftSite e.1 e.2))).mul
      (continuous_inv.comp (hlink e))).mul
      (continuous_inv.comp (hsite e.1))
  unfold ggBoltzmann
  exact (continuous_finsetProd Finset.univ fun x _ =>
      continuous_finsetProd Finset.univ fun p _ => he.comp (hplane x p)).mul
    (continuous_finsetProd Finset.univ fun e _ => he.comp (htemp e))

/-- **Strict Positivity of `ggPartition L b` (`0 < b`):**
Rules out `0 / 0` division vacuity in `ggExpect` and `ggConn` (`LatticePolyakovGap1`). -/
theorem ggPartition_pos (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 < b) :
    0 < ggPartition L b := by
  unfold ggPartition
  have hint : Integrable (ggBoltzmann L b) (ggBaseMeasure L) :=
    (ggBoltzmann_continuous L hb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun cfg => (ggBoltzmann_pos L hb cfg).le) hint]
  have hsupp : Function.support (ggBoltzmann L b) = Set.univ :=
    Set.eq_univ_of_forall fun cfg => (ggBoltzmann_pos L hb cfg).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Exact normalization `ggExpect L b (fun _ => c) = c` for `0 < b`. -/
theorem ggExpect_const (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ggExpect L b (fun _ => c) = c := by
  unfold ggExpect
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (ggPartition_pos L hb).ne'

end YMCentre.Compactified
