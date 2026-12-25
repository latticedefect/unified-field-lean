import Vendor.Whole.Dec24.GravityLaw.Greybody.Wronskian

/-!
# Solutions with prescribed wave behaviour at an end of the line

For `Q` continuous with `Q − q²` integrable on every `(−∞, x]` and `q ≠ 0`:

* `exists_jost_atBot`: for every pair of amplitudes `A`, `B` there is a solution of `u″ + Q u = 0` on the whole line with
  `u ~ A e^{−iqx} + B e^{iqx}` at `−∞`, derivative included (`Asymp atBot q A B`).
* `exists_jost_atTop`: the same at `+∞`, when `Q − ω²` is integrable on every `[x, ∞)` and `ω ≠ 0`.

The construction (namespace `Jost`). Write `u = a e^{−iqx} + b e^{iqx}`, `u′ = −iq a e^{−iqx} + iq b e^{iqx}`; then `u″ + Q u = 0` is the
first-order system `(a, b)′ = N(x)(a, b)`, `N = ker V q`, `V = q² − Q` (`solves_of_system`), whose kernel has norm at most `|V|/|q|`
(`norm_ker_le`). The integral equation `F(x) = c + ∫_{−∞}^x N(y) F(y) dy` is solved on the whole line at once, by a contraction of
constant `½` on the bounded continuous functions `G = e^{−2φ/|q|} F`, `φ(x) = ∫_{−∞}^x |V|` (`op_contracting`, `exists_volterra`): the
weight absorbs the growth of `F`, so no smallness of `V` and no continuation of local solutions is needed. `F → c` at `−∞` because the
integral tends to zero.

On the proof path: with `Wronskian.lean` this gives, in `Line.lean`, the solution that is purely ingoing at the horizon and its two
amplitudes at infinity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set MeasureTheory Complex
open scoped BoundedContinuousFunction
open RH.GravityLaw.Bogoliubov (outProfile norm_outProfile)

namespace Jost

/-- The primitive from `−∞` of a continuous function integrable on every `(−∞, x]`. -/
theorem hasDerivAt_integral_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E}
    (hg : Continuous g) (hi : ∀ x, IntegrableOn g (Iic x)) (x : ℝ) :
    HasDerivAt (fun t => ∫ y in Iic t, g y) (g x) x := by
  have h1 : (fun t => ∫ y in Iic t, g y) = fun t => (∫ y in Iic (x - 1), g y) + ∫ y in (x - 1)..t, g y := by
    funext t
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi (x - 1)) (hi t)]; abel
  rw [h1]
  exact ((hg.integral_hasStrictDerivAt (x - 1) x).hasDerivAt).const_add _

variable {V : ℝ → ℝ}

/-! ## The weight -/

/-- `φ(x) = ∫_{−∞}^x |V|`. -/
def mass (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Iic x, |V y|

theorem mass_hasDerivAt (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) (x : ℝ) :
    HasDerivAt (mass V) |V x| x :=
  hasDerivAt_integral_Iic (g := fun y => |V y|) hV.abs (fun x => (hi x).abs) x

theorem mass_nonneg (x : ℝ) : 0 ≤ mass V x := setIntegral_nonneg measurableSet_Iic fun _ _ => abs_nonneg _

theorem mass_tendsto : Tendsto (mass V) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id

theorem mass_mono (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) : Monotone (mass V) :=
  monotone_of_deriv_nonneg (fun x => (mass_hasDerivAt hV hi x).differentiableAt)
    fun x => by rw [(mass_hasDerivAt hV hi x).deriv]; exact abs_nonneg _

/-- The weight `e^{2φ/|q|}`. -/
def wt (V : ℝ → ℝ) (q x : ℝ) : ℝ := Real.exp (2 * mass V x / |q|)

theorem wt_hasDerivAt (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) (q x : ℝ) :
    HasDerivAt (wt V q) (2 * (|V x| / |q|) * wt V q x) x := by
  have h := (((mass_hasDerivAt hV hi x).const_mul 2).div_const |q|).exp
  refine h.congr_deriv ?_
  unfold wt; ring

theorem one_le_wt (q x : ℝ) : 1 ≤ wt V q x := by
  unfold wt
  exact Real.one_le_exp (div_nonneg (mul_nonneg zero_le_two (mass_nonneg x)) (abs_nonneg q))

theorem wt_pos (q x : ℝ) : 0 < wt V q x := zero_lt_one.trans_le (one_le_wt q x)

theorem inv_wt_le (q x : ℝ) : (wt V q x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_wt q x)

theorem wt_mono (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) (q : ℝ) : Monotone (wt V q) := fun x y h => by
  unfold wt
  have := mass_mono hV hi h
  gcongr

theorem wt_continuous (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) (q : ℝ) : Continuous (wt V q) :=
  continuous_iff_continuousAt.2 fun t => (wt_hasDerivAt hV hi q t).continuousAt

theorem wt_tendsto (q : ℝ) : Tendsto (wt V q) atBot (𝓝 1) := by
  have h : Tendsto (fun x => 2 * mass V x / |q|) atBot (𝓝 0) := by
    simpa using (mass_tendsto (V := V).const_mul 2).div_const |q|
  have := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at this
  exact this

/-- `∫_{−∞}^x (|V|/|q|) e^{2φ/|q|} = (e^{2φ(x)/|q|} − 1)/2`. -/
theorem integral_wt (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) (q x : ℝ) :
    IntegrableOn (fun y => |V y| / |q| * wt V q y) (Iic x) ∧
      ∫ y in Iic x, |V y| / |q| * wt V q y = (wt V q x - 1) / 2 := by
  have hint : IntegrableOn (fun y => |V y| / |q| * wt V q y) (Iic x) := by
    refine Integrable.mono' (((hi x).abs.div_const |q|).mul_const (wt V q x))
      ((hV.abs.div_const _).mul (wt_continuous hV hi q)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have h1 := wt_mono hV hi q hy
    have h2 := (wt_pos (V := V) q y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) h2)]
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨hint, ?_⟩
  have hd : ∀ t ∈ Iic x, HasDerivAt (fun t => wt V q t / 2) (|V t| / |q| * wt V q t) t := fun t _ =>
    ((wt_hasDerivAt hV hi q t).div_const 2).congr_deriv (by ring)
  have hl : Tendsto (fun t => wt V q t / 2) atBot (𝓝 (1 / 2)) := (wt_tendsto q).div_const 2
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hd hint hl]; ring

/-! ## The kernel of the first-order system -/

/-- `N(y)(a, b) = (−k (a + ε b), k (ε⁻¹ a + b))`, `k = V/(2iq)`, `ε = e^{2iqy}`. -/
def ker (V : ℝ → ℝ) (q y : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (-((V y : ℂ) / (2 * I * q)) * (p.1 + Complex.exp (2 * I * q * y) * p.2),
    (V y : ℂ) / (2 * I * q) * (Complex.exp (-(2 * I * q * y)) * p.1 + p.2))

theorem norm_exp_two (q y : ℝ) : ‖Complex.exp (2 * I * q * y)‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_exp_two' (q y : ℝ) : ‖Complex.exp (-(2 * I * q * y))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- The kernel has norm at most `|V|/|q|`. -/
theorem norm_ker_le (V : ℝ → ℝ) (q y : ℝ) (p : ℂ × ℂ) : ‖ker V q y p‖ ≤ |V y| / |q| * ‖p‖ := by
  have hk : ‖(V y : ℂ) / (2 * I * q)‖ = |V y| / (2 * |q|) := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hV : 0 ≤ |V y| / (2 * |q|) := by positivity
  have e : |V y| / |q| * ‖p‖ = |V y| / (2 * |q|) * (‖p‖ + ‖p‖) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have : |q| ≠ 0 := abs_ne_zero.2 hq
      field_simp; ring
  rw [e, Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖-((V y : ℂ) / (2 * I * q)) * (p.1 + Complex.exp (2 * I * q * y) * p.2)‖ ≤ _
    rw [norm_mul, norm_neg, hk]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hV
    rw [norm_mul, norm_exp_two, one_mul]; exact add_le_add h1 h2
  · show ‖(V y : ℂ) / (2 * I * q) * (Complex.exp (-(2 * I * q * y)) * p.1 + p.2)‖ ≤ _
    rw [norm_mul, hk]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hV
    rw [norm_mul, norm_exp_two', one_mul]; exact add_le_add h1 h2

theorem ker_sub (V : ℝ → ℝ) (q y : ℝ) (p p' : ℂ × ℂ) : ker V q y (p - p') = ker V q y p - ker V q y p' := by
  unfold ker; ext <;> simp <;> ring

theorem ker_continuous (hV : Continuous V) (q : ℝ) {F : ℝ → ℂ × ℂ} (hF : Continuous F) :
    Continuous fun y => ker V q y (F y) := by
  unfold ker
  fun_prop

/-! ## The integral equation, in the weighted space -/

section Op

variable (hV : Continuous V) (hi : ∀ x, IntegrableOn V (Iic x)) (q : ℝ)

omit hV hi in
theorem norm_ker_wt_le (G : ℝ →ᵇ ℂ × ℂ) (y : ℝ) :
    ‖ker V q y (wt V q y • G y)‖ ≤ ‖G‖ * (|V y| / |q| * wt V q y) := by
  refine (norm_ker_le V q y _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wt_pos q y)]
  have := G.norm_coe_le_norm y
  have h0 : 0 ≤ |V y| / |q| * wt V q y := mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) (wt_pos q y).le
  calc |V y| / |q| * (wt V q y * ‖G y‖) = |V y| / |q| * wt V q y * ‖G y‖ := by ring
    _ ≤ |V y| / |q| * wt V q y * ‖G‖ := mul_le_mul_of_nonneg_left this h0
    _ = ‖G‖ * (|V y| / |q| * wt V q y) := by ring

include hV hi

theorem ker_wt_integrableOn (G : ℝ →ᵇ ℂ × ℂ) (x : ℝ) :
    IntegrableOn (fun y => ker V q y (wt V q y • G y)) (Iic x) :=
  Integrable.mono' ((integral_wt hV hi q x).1.const_mul ‖G‖)
    (ker_continuous hV q (((wt_continuous hV hi q).smul G.continuous))).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_ker_wt_le q G y)

theorem norm_integral_ker_wt_le (G : ℝ →ᵇ ℂ × ℂ) (x : ℝ) :
    ‖∫ y in Iic x, ker V q y (wt V q y • G y)‖ ≤ ‖G‖ * ((wt V q x - 1) / 2) := by
  have h := norm_integral_le_of_norm_le ((integral_wt hV hi q x).1.const_mul ‖G‖)
    (Eventually.of_forall fun y => norm_ker_wt_le q G y)
  rwa [integral_const_mul, (integral_wt hV hi q x).2] at h

omit hV hi in
/-- The map whose fixed point is the weighted solution: `G ↦ e^{−2φ/|q|} (c + ∫_{−∞}^x N e^{2φ/|q|} G)`. -/
def opFun (q : ℝ) (c : ℂ × ℂ) (G : ℝ →ᵇ ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (wt V q x)⁻¹ • (c + ∫ y in Iic x, ker V q y (wt V q y • G y))

theorem norm_opFun_le (c : ℂ × ℂ) (G : ℝ →ᵇ ℂ × ℂ) (x : ℝ) : ‖opFun (V := V) q c G x‖ ≤ ‖c‖ + ‖G‖ / 2 := by
  have hw := wt_pos (V := V) q x
  have h1 := norm_integral_ker_wt_le hV hi q G x
  unfold opFun
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw)]
  have h2 : ‖c + ∫ y in Iic x, ker V q y (wt V q y • G y)‖ ≤ ‖c‖ + ‖G‖ * ((wt V q x - 1) / 2) :=
    (norm_add_le _ _).trans (add_le_add_right h1 _)
  have h3 : (wt V q x)⁻¹ * (‖c‖ + ‖G‖ * ((wt V q x - 1) / 2)) ≤ ‖c‖ + ‖G‖ / 2 := by
    have e : (wt V q x)⁻¹ * (‖c‖ + ‖G‖ * ((wt V q x - 1) / 2)) =
        (wt V q x)⁻¹ * ‖c‖ + ‖G‖ / 2 * (1 - (wt V q x)⁻¹) := by field_simp
    rw [e]
    have i1 : (wt V q x)⁻¹ * ‖c‖ ≤ ‖c‖ := mul_le_of_le_one_left (norm_nonneg _) (inv_wt_le q x)
    have i2 : ‖G‖ / 2 * (1 - (wt V q x)⁻¹) ≤ ‖G‖ / 2 :=
      mul_le_of_le_one_right (by positivity) (by linarith [inv_pos.2 hw])
    linarith
  exact (mul_le_mul_of_nonneg_left h2 (inv_pos.2 hw).le).trans h3

theorem opFun_continuous (c : ℂ × ℂ) (G : ℝ →ᵇ ℂ × ℂ) : Continuous (opFun (V := V) q c G) := by
  have hc : Continuous fun y => ker V q y (wt V q y • G y) :=
    ker_continuous hV q ((wt_continuous hV hi q).smul G.continuous)
  have h1 : Continuous fun x => ∫ y in Iic x, ker V q y (wt V q y • G y) :=
    continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_integral_Iic hc (ker_wt_integrableOn hV hi q G) x).continuousAt
  unfold opFun
  exact ((wt_continuous hV hi q).inv₀ fun x => (wt_pos q x).ne').smul (continuous_const.add h1)

/-- The operator on bounded continuous functions. -/
def op (c : ℂ × ℂ) (G : ℝ →ᵇ ℂ × ℂ) : ℝ →ᵇ ℂ × ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (opFun (V := V) q c G) (opFun_continuous hV hi q c G)
    (‖c‖ + ‖G‖ / 2) (norm_opFun_le hV hi q c G)

theorem op_apply (c : ℂ × ℂ) (G : ℝ →ᵇ ℂ × ℂ) (x : ℝ) : op hV hi q c G x = opFun (V := V) q c G x := rfl

/-- **The operator is a contraction of constant `½`**, on the whole line. -/
theorem op_contracting (c : ℂ × ℂ) : ContractingWith (1 / 2) (op hV hi q c) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun G H => ?_⟩
  have h0 : (0 : ℝ) ≤ ((1 / 2 : NNReal) : ℝ) * dist G H := by positivity
  refine (BoundedContinuousFunction.dist_le h0).2 fun x => ?_
  have hw := wt_pos (V := V) q x
  rw [op_apply, op_apply, dist_eq_norm]
  unfold opFun
  rw [← smul_sub, add_sub_add_left_eq_sub, ← integral_sub (ker_wt_integrableOn hV hi q G x)
    (ker_wt_integrableOn hV hi q H x)]
  have e : (fun y => ker V q y (wt V q y • G y) - ker V q y (wt V q y • H y)) =
      fun y => ker V q y (wt V q y • (G - H) y) := by
    funext y; rw [← ker_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply, smul_sub]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw)]
  have h1 := norm_integral_ker_wt_le hV hi q (G - H) x
  rw [← dist_eq_norm] at h1
  have h2 : (wt V q x)⁻¹ * (dist G H * ((wt V q x - 1) / 2)) ≤ 1 / 2 * dist G H := by
    have e2 : (wt V q x)⁻¹ * (dist G H * ((wt V q x - 1) / 2)) = dist G H / 2 * (1 - (wt V q x)⁻¹) := by
      field_simp
    rw [e2]
    have := mul_le_of_le_one_right (show 0 ≤ dist G H / 2 by positivity)
      (show 1 - (wt V q x)⁻¹ ≤ 1 by linarith [inv_pos.2 hw])
    linarith
  have h3 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [h3]
  exact (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hw).le).trans h2

/-- **The first-order system has a solution on the whole line with any limit `c` at `−∞`.** -/
theorem exists_volterra (c : ℂ × ℂ) :
    ∃ F : ℝ → ℂ × ℂ, (∀ x, HasDerivAt F (ker V q x (F x)) x) ∧ Tendsto F atBot (𝓝 c) := by
  set G := ContractingWith.fixedPoint (op hV hi q c) (op_contracting hV hi q c) with hGdef
  have hG : op hV hi q c G = G := (op_contracting hV hi q c).fixedPoint_isFixedPt
  have hFc : Continuous fun x => wt V q x • G x := (wt_continuous hV hi q).smul G.continuous
  have hint : ∀ x, IntegrableOn (fun y => ker V q y (wt V q y • G y)) (Iic x) := ker_wt_integrableOn hV hi q G
  have heq : ∀ x, wt V q x • G x = c + ∫ y in Iic x, ker V q y (wt V q y • G y) := fun x => by
    have h : opFun (V := V) q c G x = G x := by rw [← op_apply hV hi q c G x, hG]
    have h' : wt V q x • opFun (V := V) q c G x = c + ∫ y in Iic x, ker V q y (wt V q y • G y) := by
      unfold opFun
      rw [smul_smul, mul_inv_cancel₀ (wt_pos q x).ne', one_smul]
    rw [← h']; rw [h]
  refine ⟨fun x => wt V q x • G x, fun x => ?_, ?_⟩
  · have h := (hasDerivAt_integral_Iic (ker_continuous hV q hFc) hint x).const_add c
    exact h.congr_of_eventuallyEq (Eventually.of_forall heq)
  · have h : Tendsto (fun x => c + ∫ y in Iic x, ker V q y (wt V q y • G y)) atBot (𝓝 (c + 0)) :=
      tendsto_const_nhds.add (tendsto_integral_Iic_zero tendsto_id)
    rw [add_zero] at h
    exact h.congr fun x => (heq x).symm

end Op

/-! ## From the system to the equation -/

theorem exp_two_mul (q x : ℝ) : Complex.exp (2 * I * q * x) * outProfile (-q) x = outProfile q x := by
  rw [outProfile, outProfile, ← Complex.exp_add]; congr 1; push_cast; ring

theorem exp_neg_two_mul (q x : ℝ) : Complex.exp (-(2 * I * q * x)) * outProfile q x = outProfile (-q) x := by
  rw [outProfile, outProfile, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Variation of constants.** If `(a, b)′ = N(x)(a, b)`, then `u = a e^{−iqx} + b e^{iqx}` solves `u″ + (q² − V) u = 0`, with
`u′ = −iq a e^{−iqx} + iq b e^{iqx}`. -/
theorem solves_of_system {q : ℝ} (hq : q ≠ 0) {F : ℝ → ℂ × ℂ} (hF : ∀ x, HasDerivAt F (ker V q x (F x)) x) :
    Solves (fun x => q ^ 2 - V x) (fun x => wave q (F x).1 (F x).2 x) (fun x => wave' q (F x).1 (F x).2 x) := by
  intro x
  have ha : HasDerivAt (fun x => (F x).1) (ker V q x (F x)).1 x := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := F x)).comp_hasDerivAt x (hF x)
    exact this
  have hb : HasDerivAt (fun x => (F x).2) (ker V q x (F x)).2 x := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := F x)).comp_hasDerivAt x (hF x)
    exact this
  have em := outProfile_hasDerivAt (-q) x
  have ep := outProfile_hasDerivAt q x
  have h1 := exp_two_mul q x
  have h2 := exp_neg_two_mul q x
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = (V x : ℂ) / (2 * I * q) := ⟨_, rfl⟩
  have hk2 : 2 * I * q * k = V x := by rw [hk]; field_simp
  have e1 : (ker V q x (F x)).1 = -k * ((F x).1 + Complex.exp (2 * I * q * x) * (F x).2) := by rw [hk]; rfl
  have e2 : (ker V q x (F x)).2 = k * (Complex.exp (-(2 * I * q * x)) * (F x).1 + (F x).2) := by rw [hk]; rfl
  rw [e1] at ha
  rw [e2] at hb
  constructor
  · refine ((ha.fun_mul em).fun_add (hb.fun_mul ep)).congr_deriv ?_
    unfold wave'
    push_cast
    linear_combination (-(k * (F x).2)) * h1 + (k * (F x).1) * h2
  · have h := ((ha.const_mul (-(I * q))).fun_mul em).fun_add ((hb.const_mul (I * q)).fun_mul ep)
    have h' : HasDerivAt (fun x => wave' q (F x).1 (F x).2 x)
        (-(I * q) * (-k * ((F x).1 + Complex.exp (2 * I * q * x) * (F x).2)) * outProfile (-q) x +
            -(I * q) * (F x).1 * (I * ((-q : ℝ) : ℂ) * outProfile (-q) x) +
          (I * q * (k * (Complex.exp (-(2 * I * q * x)) * (F x).1 + (F x).2)) * outProfile q x +
            I * q * (F x).2 * (I * q * outProfile q x))) x := h
    refine h'.congr_deriv ?_
    unfold wave
    push_cast
    linear_combination (I * q * k * (F x).2) * h1 + (I * q * k * (F x).1) * h2 +
      ((F x).1 * outProfile (-q) x + (F x).2 * outProfile q x) * hk2 +
      ((q : ℂ) ^ 2 * ((F x).1 * outProfile (-q) x + (F x).2 * outProfile q x)) * I_sq

end Jost

/-! ## The solutions -/

/-- **Jost solutions at `−∞`.** If `Q − q²` is integrable on every `(−∞, x]` and `q ≠ 0`, then for all amplitudes `A`, `B` there is a
solution of `u″ + Q u = 0` on the line with `u ~ A e^{−iqx} + B e^{iqx}` at `−∞`. -/
theorem exists_jost_atBot {Q : ℝ → ℝ} (hQ : Continuous Q) {q : ℝ} (hq : q ≠ 0)
    (hint : ∀ x, IntegrableOn (fun y => Q y - q ^ 2) (Iic x)) (A B : ℂ) :
    ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ Asymp atBot q A B u u' := by
  have hV : Continuous fun y => q ^ 2 - Q y := continuous_const.sub hQ
  have hi : ∀ x, IntegrableOn (fun y => q ^ 2 - Q y) (Iic x) := fun x =>
    ((hint x).neg).congr_fun (fun y _ => by simp) measurableSet_Iic
  obtain ⟨F, hF, hlim⟩ := Jost.exists_volterra hV hi q (A, B)
  have ha : Tendsto (fun x => (F x).1 - A) atBot (𝓝 0) := by
    have := ((continuous_fst.tendsto (A, B)).comp hlim).sub_const A
    simpa using this
  have hb : Tendsto (fun x => (F x).2 - B) atBot (𝓝 0) := by
    have := ((continuous_snd.tendsto (A, B)).comp hlim).sub_const B
    simpa using this
  have bd : ∀ p : ℝ, IsBoundedUnder (· ≤ ·) atBot ((fun z => ‖z‖) ∘ outProfile p) := fun p =>
    isBoundedUnder_of ⟨1, fun x => (norm_outProfile p x).le⟩
  have t1 := ha.zero_mul_isBoundedUnder_le (bd (-q))
  have t2 := hb.zero_mul_isBoundedUnder_le (bd q)
  refine ⟨fun x => wave q (F x).1 (F x).2 x, fun x => wave' q (F x).1 (F x).2 x, ?_, ?_, ?_⟩
  · have h := Jost.solves_of_system hq hF
    have e : (fun x => q ^ 2 - (q ^ 2 - Q x)) = Q := by funext x; ring
    rwa [e] at h
  · have h := t1.add t2
    rw [add_zero] at h
    exact h.congr fun x => by unfold wave; ring
  · have h := (t1.const_mul (-(I * q))).add (t2.const_mul (I * q))
    simp only [mul_zero, add_zero] at h
    exact h.congr fun x => by unfold wave'; ring

/-- **Jost solutions at `+∞`.** If `Q − ω²` is integrable on every `[x, ∞)` and `ω ≠ 0`, then for all amplitudes `A`, `B` there is a
solution of `u″ + Q u = 0` on the line with `u ~ A e^{−iωx} + B e^{iωx}` at `+∞`. It is the reflection `x ↦ −x` of
`exists_jost_atBot`. -/
theorem exists_jost_atTop {Q : ℝ → ℝ} (hQ : Continuous Q) {ω : ℝ} (hω : ω ≠ 0)
    (hint : ∀ x, IntegrableOn (fun y => Q y - ω ^ 2) (Ici x)) (A B : ℂ) :
    ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ Asymp atTop ω A B u u' := by
  have hQ' : Continuous fun y => Q (-y) := hQ.comp continuous_neg
  have hint' : ∀ x, IntegrableOn (fun y => Q (-y) - ω ^ 2) (Iic x) := fun x =>
    IntegrableOn.comp_neg_Iic (f := fun y => Q y - ω ^ 2) (hint (-x))
  obtain ⟨v, v', hv, hva⟩ := exists_jost_atBot hQ' hω hint' B A
  have p1 : ∀ x : ℝ, outProfile ω (-x) = outProfile (-ω) x := fun x => by
    unfold outProfile; congr 1; push_cast; ring
  have p2 : ∀ x : ℝ, outProfile (-ω) (-x) = outProfile ω x := fun x => by
    unfold outProfile; congr 1; push_cast; ring
  refine ⟨fun x => v (-x), fun x => -v' (-x), fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := (hv (-x)).1.scomp x (hasDerivAt_neg x)
    refine h.congr_deriv ?_
    simp
  · have h := ((hv (-x)).2.scomp x (hasDerivAt_neg x)).fun_neg
    refine h.congr_deriv ?_
    simp
  · have h := hva.1.comp tendsto_neg_atTop_atBot
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, wave, p1, p2]
    ring
  · have h := (hva.2.comp tendsto_neg_atTop_atBot).neg
    rw [neg_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, wave', p1, p2]
    ring

end RH.GravityLaw.Greybody
