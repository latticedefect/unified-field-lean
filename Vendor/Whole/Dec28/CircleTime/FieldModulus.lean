import Vendor.Whole.Dec28.CircleTime.WordEnergy
import Vendor.Whole.Dec28.CircleTime.VacuumDominates
import Vendor.Whole.Dec25.RootIILimit.KickSign

/-!
# `UniformField` for centred insertions of slope `C/g`, from the gap; and what is left of `ContinuumCore`

`WordEnergy.lean` proves `UniformTime` for insertions of slope at most `C/g n` and shows that `UniformField` can fail for them, by a constant that grows with `n`. Here the constant is taken
out.

* `centred_phase_le`: if `e^{its}` moves a unit vector `x` off its own line by at most `√K |t|` for every `t`, and the mean of `s` in `x` is `0`, then `‖e^{is} x − x‖² ≤ K`.
* `Centred T g A`: every insertion has mean `0` in the vacuum, at every point of the circle and every number of points. `centre T g A`: the insertions `A` with that mean subtracted;
  **`centred_centre`**: they are centred (one subtraction serves all points, by the translation of the circle: `vacMean_eq`), `slope_centre`: with the same slope. So centring costs nothing.
* **`vac_phase_le`**: for a centred insertion of slope `C`: `‖(e^{iΦ(h)} − 1) vac‖² ≤ 4 C² L² sup|h|² / ((n + 1) · gap)`.
* **`field_modulus`**: with the physical gap at least `γ`: `‖(e^{iΦ(h)} − 1) word w‖² ≤ (2 L (g_n C)²/γ) sup|h|²` for **every** word and every `n`.
* **`uniformField_of_gap`**: so `UniformField` holds under a uniform gap, in the sup norm of the test function (`r = 0`).
* **`bounds_centre`**: for all insertions of slope at most `C/g n` and a uniform gap, both uniform bounds of `ContinuumCore` hold after centring. No bound on the couplings.
* **`continuumCore_of_gap`**: `ContinuumCore T` follows from: on every circle, positive couplings, centred insertions of slope at most `C/g n`, the uniform gap, and in every limit `SpeedOne`
  and `Interacting`. The two bounds are no longer inputs, and `Clustering` comes from the same gap. A sufficient condition: whether anything satisfies it is not known.
* `bounds_at_weak`: the hypotheses of the two bounds are satisfiable with nothing assumed: at a constant coupling with `g⁻⁴ ≤ epsStar T` both hold for the centred insertions of bounded
  slope. That regime is not the target: there `physGap → ∞` and every limit is trivial (`factorises_of_gap_top`).

**Triviality.** `centred_phase_le` is about one unit vector and one bounded function. The lattice enters through `insertion_near_line` (the energy of one exponential against the gap) and through
`word_le_vac` (every word lies under the vacuum), which carries the bound from the vacuum to all words.

Used by name: `insertion_near_line`, `gapN`, `gapN_pos` (`SeedGap.lean`), `mulOp`, `mulOp_ae` (`CausalLocal.lean`), `test_smul_bound` (`KickSign.lean`), `slope_shift` (`RunTests.lean`), `RN_vac`,
`mp_perm`, `RN_ae` (`ManyPoints/`), `physGap`, `circleUniformGap_iff`, `clustering_of_uniformGap` (`CircleBox/Physical.lean`), `gap_small` (`SpaceGap.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal BoundedContinuousFunction

/-! ## 1. A phase with mean zero -/

section phase

variable {N : ℕ}

/-- A bounded real function of the configuration as a complex one. -/
def realFn (s : C(Fin N → ℍ, ℝ)) {M : ℝ} (hM : ∀ z, |s z| ≤ M) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (s z : ℂ)) (by fun_prop) M fun z => by
    rw [Complex.norm_real]; exact hM z

/-- **A phase with mean `0` in a unit vector that hardly leaves the line of the vector hardly moves the vector.** -/
theorem centred_phase_le {x : HN N} (hx : ‖x‖ = 1) (s : C(Fin N → ℍ, ℝ)) {M : ℝ} (hM : ∀ z, |s z| ≤ M) (h0 : ∫ z, s z * ‖x z‖ ^ 2 ∂muN N = 0)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t : ℝ, ‖phaseOp (t • s) x - ⟪x, phaseOp (t • s) x⟫_ℂ • x‖ ^ 2 ≤ K * t ^ 2) : ‖phaseOp s x - x‖ ^ 2 ≤ K := by
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hM' : ∀ z, |s z| ≤ |M| := fun z => (hM z).trans (le_abs_self M)
  set y := mulOp (realFn s hM) x with hy
  have ya : (y : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (s z : ℂ) * x z := mulOp_ae _ _
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hxy : ⟪x, y⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have e : ∫ z, ⟪x z, y z⟫_ℂ ∂muN N = ∫ z, ((s z * ‖x z‖ ^ 2 : ℝ) : ℂ) ∂muN N := by
      refine integral_congr_ae ?_
      filter_upwards [ya] with z a
      rw [a, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
      push_cast
      rfl
    rw [e, integral_complex_ofReal, h0, Complex.ofReal_zero]
  -- the first order in `t`
  have hD : ∀ t : ℝ, 0 < t → t * (|M| + 1) ≤ 1 → ‖phaseOp (t • s) x - x - ((t : ℂ) * Complex.I) • y‖ ≤ (t * |M|) ^ 2 := fun t ht ht1 => by
    have k : ‖phaseOp (t • s) x - x - ((t : ℂ) * Complex.I) • y‖ ≤ (t * |M|) ^ 2 * ‖x‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (phaseOp (t • s) x - x) (((t : ℂ) * Complex.I) • y), Lp.coeFn_sub (phaseOp (t • s) x) x, phaseOp_ae (t • s) x,
        Lp.coeFn_smul ((t : ℂ) * Complex.I) y, ya] with z a b c d e
      rw [a, Pi.sub_apply, b, Pi.sub_apply, c, d, Pi.smul_apply, e, smul_eq_mul]
      set u : ℂ := ((t • s) z : ℂ) * Complex.I with hu
      have hu1 : u = (t : ℂ) * (s z : ℂ) * Complex.I := by rw [hu]; simp
      have hun : ‖u‖ ≤ t * |M| := by
        rw [hu1, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (hM' z) ht.le
      rw [show Complex.exp u * x z - x z - (t : ℂ) * Complex.I * ((s z : ℂ) * x z) = (Complex.exp u - 1 - u) * x z by rw [hu1]; ring, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (Complex.norm_exp_sub_one_sub_id_le (hun.trans (by nlinarith))).trans (pow_le_pow_left₀ (norm_nonneg _) hun 2)
    rwa [hx, mul_one] at k
  have hy1 : ∀ t : ℝ, 0 < t → t * (|M| + 1) ≤ 1 → ‖y‖ ≤ √K + t * (2 * |M| ^ 2) := fun t ht ht1 => by
    set p := phaseOp (t • s) x with hp
    set d := p - x - ((t : ℂ) * Complex.I) • y with hd
    have e1 : ⟪x, d⟫_ℂ = ⟪x, p⟫_ℂ - 1 := by rw [hd, inner_sub_right, inner_sub_right, inner_smul_right, hxy, hxx]; ring
    have e2 : ((t : ℂ) * Complex.I) • y = (p - ⟪x, p⟫_ℂ • x) - (d - ⟪x, d⟫_ℂ • x) := by rw [e1, hd]; module
    have k1 : ‖p - ⟪x, p⟫_ℂ • x‖ ≤ √K * t := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hK0]
      exact hK t
    have k2 : ‖d - ⟪x, d⟫_ℂ • x‖ ≤ 2 * (t * |M|) ^ 2 := by
      have a := hD t ht ht1
      have b : ‖⟪x, d⟫_ℂ • x‖ ≤ ‖d‖ := by
        rw [norm_smul, hx, mul_one]
        have := norm_inner_le_norm (𝕜 := ℂ) x d
        rwa [hx, one_mul] at this
      linarith [norm_sub_le d (⟪x, d⟫_ℂ • x)]
    have k3 : t * ‖y‖ ≤ √K * t + 2 * (t * |M|) ^ 2 := by
      have a : ‖((t : ℂ) * Complex.I) • y‖ = t * ‖y‖ := by
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      rw [← a, e2]
      exact (norm_sub_le _ _).trans (add_le_add k1 k2)
    refine le_of_mul_le_mul_left ?_ ht
    linarith [k3]
  have hy2 : ‖y‖ ≤ √K := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set t := min (1 / (|M| + 1)) (η / (2 * |M| ^ 2 + 1)) with ht
    have ht0 : 0 < t := by positivity
    have h1 : t * (|M| + 1) ≤ 1 := by
      have := min_le_left (1 / (|M| + 1)) (η / (2 * |M| ^ 2 + 1))
      rwa [← ht, le_div_iff₀ (by positivity)] at this
    have h2 : t * (2 * |M| ^ 2 + 1) ≤ η := by
      have := min_le_right (1 / (|M| + 1)) (η / (2 * |M| ^ 2 + 1))
      rwa [← ht, le_div_iff₀ (by positivity)] at this
    refine (hy1 t ht0 h1).trans ?_
    linarith
  have hle : ‖phaseOp s x - x‖ ≤ ‖y‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (phaseOp s x) x, phaseOp_ae s x, ya] with z a b c
    rw [a, Pi.sub_apply, b, c, ← sub_one_mul, norm_mul, norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  calc ‖phaseOp s x - x‖ ^ 2 ≤ √K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hle.trans hy2) 2
    _ = K := Real.sq_sqrt hK0

end phase

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 2. Centred insertions -/

section centred

variable (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

/-- The mean of an observable at the point `i` in the vacuum of `n + 1` points. -/
def vacMean (n : ℕ) (f : Obs) (i : Fin (n + 1)) : ℝ := ∫ z, f.1 (z i) * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 ∂muN (n + 1)

/-- **Every insertion has mean `0` in the vacuum**, at every point and every number of points. -/
def Centred : Prop := ∀ (n v : ℕ) (i : Fin (n + 1)), vacMean T g n (A n v) i = 0

theorem integrable_vac_sq (n : ℕ) : Integrable (fun z => ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2) (muN (n + 1)) :=
  (Lp.memLp (vac T (n + 1) (epsL_nonneg g n))).integrable_norm_pow (by norm_num)

theorem integral_vac_sq (n : ℕ) : ∫ z, ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 ∂muN (n + 1) = 1 := by
  set x := vac T (n + 1) (epsL_nonneg g n) with hx
  have h1 : (⟪x, x⟫_ℂ).re = 1 := by rw [re_inner_self', hx, norm_vac, one_pow]
  have h2 : ⟪x, x⟫_ℂ = ((∫ z, ‖x z‖ ^ 2 ∂muN (n + 1) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ⟪x z, x z⟫_ℂ = ((‖x z‖ ^ 2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, Complex.ofReal_re] at h1
  exact h1

theorem integrable_mean (n : ℕ) (f : Obs) (i : Fin (n + 1)) :
    Integrable (fun z => f.1 (z i) * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2) (muN (n + 1)) :=
  (integrable_vac_sq T g n).bdd_mul (c := ‖f.1‖) (f.1.continuous.comp (continuous_apply i)).aestronglyMeasurable
    (ae_of_all _ fun z => f.1.norm_coe_le_norm (z i))

/-- **The mean is the same at every point of the circle.** -/
theorem vacMean_eq (n : ℕ) (f : Obs) (i : Fin (n + 1)) : vacMean T g n f i = vacMean T g n f 0 := by
  have step : ∀ i, vacMean T g n f (finRotate (n + 1) i) = vacMean T g n f i := fun i => by
    set σ := finRotate (n + 1) with hσ
    set x := vac T (n + 1) (epsL_nonneg g n) with hx
    obtain ⟨c, hc, hv⟩ := RN_vac T (n + 1) (epsL_nonneg g n)
    have e : ∀ᵐ z ∂muN (n + 1), ‖x (z ∘ σ)‖ = ‖x z‖ := by
      have hv' : RN σ x = c • x := hv
      have k := RN_ae σ x
      rw [hv'] at k
      filter_upwards [k, Lp.coeFn_smul c x] with z a b
      rw [← a, b, Pi.smul_apply, norm_smul, hc, one_mul]
    have hm : AEStronglyMeasurable (fun z => f.1 (z i) * ‖x z‖ ^ 2) (Measure.map (fun z : Fin (n + 1) → ℍ => z ∘ σ) (muN (n + 1))) := by
      rw [(mp_perm σ).map_eq]; exact (integrable_mean T g n f i).aestronglyMeasurable
    have k := integral_map (mp_perm σ).measurable.aemeasurable hm
    rw [(mp_perm σ).map_eq] at k
    show ∫ z, f.1 (z (σ i)) * ‖x z‖ ^ 2 ∂muN (n + 1) = ∫ z, f.1 (z i) * ‖x z‖ ^ 2 ∂muN (n + 1)
    rw [k]
    refine integral_congr_ae ?_
    filter_upwards [e] with z hz
    show f.1 (z (σ i)) * ‖x z‖ ^ 2 = f.1 ((z ∘ σ) i) * ‖x (z ∘ σ)‖ ^ 2
    rw [hz]; rfl
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have k := step i.castSucc
    rw [finRotate_apply, Fin.coeSucc_eq_succ] at k
    rw [k, ih]

/-- An observable with a number subtracted. -/
def subObs (f : Obs) (c : ℝ) : Obs := ⟨f.1 + BoundedContinuousFunction.const ℍ (-c), fun g z => by
  show f.1 (g • z) + -c = f.1 z + -c
  rw [f.2]⟩

theorem subObs_apply (f : Obs) (c : ℝ) (z : ℍ) : (subObs f c).1 z = f.1 z + -c := rfl

/-- **The insertions with their mean in the vacuum subtracted.** -/
def centre (n v : ℕ) : Obs := subObs (A n v) (vacMean T g n (A n v) 0)

theorem centred_centre : Centred T g (centre T g A) := fun n v i => by
  have e : vacMean T g n (centre T g A n v) i = vacMean T g n (A n v) i + -vacMean T g n (A n v) 0 := by
    set c := vacMean T g n (A n v) 0 with hc
    have k : ∫ z, ((A n v).1 (z i) * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 + -c * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2) ∂muN (n + 1) =
        vacMean T g n (A n v) i + -c := by
      rw [integral_add (integrable_mean T g n (A n v) i) ((integrable_vac_sq T g n).const_mul (-c)), integral_const_mul, integral_vac_sq, mul_one]
      rfl
    rw [← k]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ((A n v).1 (z i) + -c) * _ = _
    ring
  rw [e, vacMean_eq, add_neg_cancel]

theorem slope_centre {C : ℝ} {n v : ℕ} (h : Slope C (A n v)) : Slope C (centre T g A n v) :=
  slope_shift h _ (-vacMean T g n (A n v) 0) fun _ => rfl

end centred

/-! ## 3. The bound from the gap -/

section bound

variable {L : ℝ} {g : ℕ → ℝ} {A : ℕ → ℕ → Obs}

theorem smear_smul (n v : ℕ) (h : Test L) (t : ℝ) : smear L A n v (t • h) = t • smear L A n v h := by
  ext z
  rw [ContinuousMap.smul_apply, smear_apply, smear_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (t • h).1 (i * (L / (n + 1))) = t * h.1 (i * (L / (n + 1))) from rfl]
  ring

/-- The smeared field of a centred insertion has mean `0`. -/
theorem mean_smear (hc : Centred T g A) (n v : ℕ) (h : Test L) :
    ∫ z, smear L A n v h z * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 ∂muN (n + 1) = 0 := by
  have e : ∀ z : Fin (n + 1) → ℍ, smear L A n v h z * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 =
      ∑ i : Fin (n + 1), L / (n + 1) * h.1 (i * (L / (n + 1))) * ((A n v).1 (z i) * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2) := fun z => by
    rw [smear_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (integrable_mean T g n (A n v) i).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have := hc n v i
  rw [vacMean] at this
  rw [this, mul_zero]

/-- **The exponential of a centred field moves the vacuum by at most the slope over the root of the gap.** -/
theorem vac_phase_le (hL : 0 < L) (hc : Centred T g A) {n v : ℕ} {C b : ℝ} (hC : Slope C (A n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) :
    ‖phaseOp (smear L A n v h) (vac T (n + 1) (epsL_nonneg g n)) - vac T (n + 1) (epsL_nonneg g n)‖ ^ 2 ≤
      4 * C ^ 2 * (L ^ 2 * b ^ 2) / (((n : ℝ) + 1) * gapN T n (epsL g n)) := by
  have hG : 0 < ((n : ℝ) + 1) * gapN T n (epsL g n) := mul_pos (by positivity) (gapN_pos T n (epsL_nonneg g n))
  refine centred_phase_le (norm_vac _ _ _) _ (abs_smear_le hL.le A n v h hb) (mean_smear T hc n v h) (by positivity) fun t => ?_
  have k := insertion_near_line T n hC (t • h) (test_smul_bound hb t) (epsL_nonneg g n)
  rw [smear_smul] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ hG, mul_comm (‖_‖ ^ 2)]
  refine k.trans (le_of_eq ?_)
  rw [mul_pow, sq_abs]
  ring

/-- **The modulus of continuity in the test function, for every word and every number of points**: at one number of points, slope `C`, coupling `g n` and gap at least `γ`. -/
theorem field_modulus (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) {n v : ℕ} (hgap : γ ≤ physGap T L g n) (hc : Centred T g A) {C b : ℝ} (hC : Slope C (A n v)) (h : Test L)
    (hb : ∀ x, |h.1 x| ≤ b) (w : List (Letter L)) :
    ‖phaseOp (smear L A n v h) (word T L g A n w) - word T L g A n w‖ ^ 2 ≤ 2 * L * (g n * C) ^ 2 / γ * b ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (phase_word_le T L g A n (smear L A n v h) w) 2
  refine h1.trans ((vac_phase_le T hL hc hC h hb).trans ?_)
  have hgp := gapN_pos T n (epsL_nonneg g n)
  have k : 2 * L * γ ≤ g n ^ 2 * (((n : ℝ) + 1) * gapN T n (epsL g n)) := by
    have a : γ ≤ g n ^ 2 * ((n : ℝ) + 1) / (2 * L) * gapN T n (epsL g n) := by
      rwa [physGap, scaleL_eq hL] at hgap
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at a
    linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hγ]
  have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ 2 * C ^ 2 * L * b ^ 2 by positivity)
  linarith

/-- **`UniformField` holds for centred normalised insertions under a uniform gap**: slope at most `C/g n`, any positive couplings. -/
theorem uniformField_of_gap (hL : 0 < L) (h0 : ∀ n, 0 < g n) {γ : ℝ} (hγ : 0 < γ) (hgap : ∀ n, γ ≤ physGap T L g n)
    (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) (hc : Centred T g A) : UniformField T g A L := fun v w η hη => by
  obtain ⟨C, hC⟩ := hA v
  set K : ℝ := 2 * L * C ^ 2 / γ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨0, η / (√K + 1), by positivity, fun n h hh => ?_⟩
  have hb : ∀ x, |h.1 x| ≤ η / (√K + 1) := fun x => by simpa using hh 0 le_rfl x
  refine (latK_field_le T L g A n v h w).trans ?_
  have k := field_modulus T hL hγ (hgap n) hc (hC n) h hb []
  rw [mul_div_cancel₀ _ (h0 n).ne', ← hK] at k
  refine le_of_sq_le_sq (k.trans ?_) hη.le
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm K]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
  nlinarith [Real.sq_sqrt hK0, Real.sqrt_nonneg K]

/-! ## 4. `ContinuumCore` -/

/-- **Both uniform bounds of `ContinuumCore`**, for any normalised insertions once their mean in the vacuum is subtracted, under a uniform gap. -/
theorem bounds_centre (hL : 0 < L) (h0 : ∀ n, 0 < g n) (hgap : CircleUniformGap T L g) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) :
    UniformTime T g (centre T g A) L ∧ UniformField T g (centre T g A) L := by
  obtain ⟨γ, hγ, h⟩ := (circleUniformGap_iff T hL h0).1 hgap
  have hS : ∀ v, ∃ C, ∀ n, Slope (C / g n) (centre T g A n v) := fun v => (hA v).imp fun _ hC n => slope_centre T g A (hC n)
  exact ⟨uniformTime_of_normalised T hL h0 hS, uniformField_of_gap T hL h0 hγ h hS (centred_centre T g A)⟩

/-- **`ContinuumCore` from the gap, `SpeedOne` and `Interacting`**: positive couplings, centred insertions of slope at most `C/g n`, one gap at every number of points, and the two clauses on
the limits that say what they are. The two uniform bounds and the unique vacuum are proved. -/
theorem continuumCore_of_gap (H : ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧ (∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) ∧ Centred T g A ∧
    CircleUniformGap T L g ∧ ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K → SpeedOne K ∧ Interacting K) :
    ContinuumCore T := fun L hL => by
  obtain ⟨g, A, h0, hA, hc, hgap, h⟩ := H L hL
  obtain ⟨γ, hγ, hg⟩ := (circleUniformGap_iff T hL h0).1 hgap
  refine ⟨g, A, h0, uniformTime_of_normalised T hL h0 hA, uniformField_of_gap T hL h0 hγ hg hA hc, fun p K hp hK => ?_⟩
  obtain ⟨h1, h2⟩ := h p K hp hK
  exact ⟨h1, h2, clustering_of_uniformGap T hL h0 hgap A hK⟩

/-- **The hypotheses of the two bounds are satisfiable with nothing assumed**: at a constant coupling in the window of `gap_small`. The limits there are trivial (`factorises_of_gap_top`), so this
is a check of the statements and not a step towards the target. -/
theorem bounds_at_weak (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) : ∃ g : ℕ → ℝ, (∀ n, 0 < g n) ∧ (∃ G : ℝ, ∀ n, g n ≤ G) ∧ CircleUniformGap T L g ∧
    UniformTime T g (centre T g A) L ∧ UniformField T g (centre T g A) L := by
  have he := epsStar_pos T
  set G : ℝ := max 1 (epsStar T)⁻¹ with hGd
  have hG1 : 1 ≤ G := le_max_left _ _
  have hG0 : 0 < G := one_pos.trans_le hG1
  have h0 : ∀ n : ℕ, 0 < (fun _ : ℕ => G) n := fun _ => hG0
  have hw : ∀ n, epsL (fun _ : ℕ => G) n ≤ epsStar T := fun n => by
    show (G ^ 4)⁻¹ ≤ _
    have a : (epsStar T)⁻¹ ≤ G ^ 4 := (le_max_right _ _).trans (le_self_pow₀ hG1 (by norm_num))
    exact inv_le_of_inv_le₀ he a
  have hgap : CircleUniformGap T L fun _ : ℕ => G := (circleUniformGap_iff T hL h0).2 ⟨G ^ 2 / (2 * L) * gammaStar T, mul_pos (by positivity) (gammaStar_pos T), fun n => by
    have k := gap_small T (epsL_nonneg (fun _ : ℕ => G) n) (hw n) (n + 1)
    rw [physGap, scaleL_eq hL]
    refine mul_le_mul ?_ k (gammaStar_pos T).le (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg G]⟩
  exact ⟨fun _ => G, h0, ⟨G, fun _ => le_rfl⟩, hgap,
    bounds_centre T hL h0 hgap (normalised_of_slope h0 (fun _ => le_rfl) hA)⟩

end bound

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.centred_phase_le
#print axioms RH.GravityLaw.CircleTime.vacMean_eq
#print axioms RH.GravityLaw.CircleTime.centred_centre
#print axioms RH.GravityLaw.CircleTime.slope_centre
#print axioms RH.GravityLaw.CircleTime.vac_phase_le
#print axioms RH.GravityLaw.CircleTime.field_modulus
#print axioms RH.GravityLaw.CircleTime.uniformField_of_gap
#print axioms RH.GravityLaw.CircleTime.bounds_centre
#print axioms RH.GravityLaw.CircleTime.continuumCore_of_gap
#print axioms RH.GravityLaw.CircleTime.bounds_at_weak
