import Vendor.Whole.Dec24.GravityLaw.Greybody.ExtremalTortoise
import Vendor.Whole.Dec24.GravityLaw.Greybody.Potential

/-!
# The radial coefficient of the extremal hole on the line

The coefficient `Qr M M om m lam` of the radial equation of Kerr at `a = M`, written in the extremal tortoise coordinate `x` by
`rOfE`. Every statement about a function of `x` assumes `0 < M`; `om`, `m`, `lam` are arbitrary real numbers. Write `q = om − m/(2M)`.

* `QxE_continuous`, `QxE_tendsto_atBot`, `QxE_tendsto_atTop`: the coefficient is continuous on `ℝ`, with limits `q²` at the horizon
  and `om²` at infinity. `QxE_integrableOn_Ici`: at infinity `QxE − om²` is integrable, as for `a < M`.
* The coefficient is long-range at the extremal horizon. `QxE_coulomb`: `x (QxE − q²) → −2qm` as `x → −∞`, so for `m ≠ 0` and `q ≠ 0`
  the difference is of the size `1/|x|`, and `QxE_not_integrableOn_Iic`: it is not integrable up to the horizon.
* This is why the phase is needed. `thetaE_hasDerivAt`, `kE_hasDerivAt`: the phase `thetaE = om x + mM/(r − M)` has derivative
  `kE = om − mM/(r² + M²)`, which has derivative `kE'`. `QxE_sub_kE_sq`: `QxE − kE² = −V`. `QxE_phase_integrableOn`:
  `|QxE − kE²| + |kE'|` is integrable up to the horizon. `thetaE_eq`: the phase is `q x + m r/(2M) + m log(r − M)`, the plane-wave phase
  plus a logarithm.
* `throat_euler`: at the threshold `om = m/(2M)`, that is `q = 0`, `x² QxE → m² − lam` as `x → −∞`: the leading coefficient of the
  radial equation at the horizon is that of the Euler equation `u″ + ((m² − lam)/x²) u = 0`. Only this limit of the coefficient is
  proved here, nothing about the solutions.

On the proof path: `Extremal.lean` applies `exists_jostP_atBot` (`PhaseJost.lean`) to `thetaE`, `kE`, `kE'`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set MeasureTheory Asymptotics RH.GravityLaw.Bogoliubov
open RH.GravityLaw.Horizon (Del)

/-- The coefficient of the radial equation at `a = M` as a function of the extremal tortoise coordinate. -/
def QxE (M om m lam x : ℝ) : ℝ := Qr M M om m lam (rOfE M x)

/-- The local wave number `om − mM/(r² + M²)`. -/
def kE (M om m x : ℝ) : ℝ := om - m * M / (rOfE M x ^ 2 + M ^ 2)

/-- The derivative of `kE` (`kE_hasDerivAt`). -/
def kE' (M m x : ℝ) : ℝ := 2 * m * M * rOfE M x * (rOfE M x - M) ^ 2 / (rOfE M x ^ 2 + M ^ 2) ^ 3

/-- The phase of the ingoing wave at the extremal horizon. -/
def thetaE (M om m x : ℝ) : ℝ := om * x + m * M / (rOfE M x - M)

theorem QxE_tortE {M : ℝ} (hM : 0 < M) (om m lam : ℝ) {r : ℝ} (hr : M < r) :
    QxE M om m lam (tortE M r) = Qr M M om m lam r := by
  rw [QxE, rOfE_tortE hM hr]

/-- **The coefficient is continuous on the whole line**, for `0 < M`. -/
theorem QxE_continuous {M : ℝ} (hM : 0 < M) (om m lam : ℝ) : Continuous (QxE M om m lam) :=
  continuous_iff_continuousAt.2 fun x =>
    (Qr_continuousAt M M om m lam (hM.trans (M_lt_rOfE hM x))).comp (rOfE_continuous hM).continuousAt

/-- **Against the local wave number the coefficient is exactly minus the potential.** -/
theorem QxE_sub_kE_sq {M : ℝ} (_hM : 0 < M) (om m lam x : ℝ) :
    QxE M om m lam x - kE M om m x ^ 2 = -pot M M lam (rOfE M x) := by
  unfold QxE Qr kE; ring

/-! ## The phase -/

/-- **The phase has derivative `kE`**, for `0 < M`. -/
theorem thetaE_hasDerivAt {M : ℝ} (hM : 0 < M) (om m x : ℝ) : HasDerivAt (thetaE M om m) (kE M om m x) x := by
  have h0 : rOfE M x - M ≠ 0 := (sub_pos.2 (M_lt_rOfE hM x)).ne'
  have h1 : rOfE M x ^ 2 + M ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id' x).const_mul om).fun_add
    ((hasDerivAt_const x (m * M)).fun_div ((rOfE_hasDerivAt hM x).sub_const M) h0)
  refine h.congr_deriv ?_
  unfold kE
  field_simp
  ring

/-- **`kE` has derivative `kE'`**, for `0 < M`. -/
theorem kE_hasDerivAt {M : ℝ} (hM : 0 < M) (om m x : ℝ) : HasDerivAt (kE M om m) (kE' M m x) x := by
  have h1 : rOfE M x ^ 2 + M ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const x om).fun_sub
    ((hasDerivAt_const x (m * M)).fun_div (((rOfE_hasDerivAt hM x).fun_pow 2).add_const (M ^ 2)) h1)
  refine h.congr_deriv ?_
  unfold kE'
  field_simp
  ring

theorem kE'_continuous {M : ℝ} (hM : 0 < M) (m : ℝ) : Continuous (kE' M m) := by
  have := rOfE_continuous hM
  have h1 : ∀ x, (rOfE M x ^ 2 + M ^ 2) ^ 3 ≠ 0 := fun x => by positivity
  unfold kE'
  fun_prop (disch := assumption)

/-- **The phase of the ingoing wave is the plane-wave phase plus a logarithm** and the term `m r/(2M)`, for `0 < M`. -/
theorem thetaE_eq {M : ℝ} (hM : 0 < M) (om m x : ℝ) :
    thetaE M om m x = (om - m / (2 * M)) * x + m * rOfE M x / (2 * M) + m * Real.log (rOfE M x - M) := by
  have h0 : rOfE M x - M ≠ 0 := (sub_pos.2 (M_lt_rOfE hM x)).ne'
  have e := tortE_rOfE hM x
  unfold tortE at e
  have e2 : m / (2 * M) * x = m * rOfE M x / (2 * M) + m * Real.log (rOfE M x - M) - m * M / (rOfE M x - M) := by
    calc m / (2 * M) * x = m / (2 * M) * (rOfE M x + 2 * M * Real.log (rOfE M x - M) - 2 * M ^ 2 / (rOfE M x - M)) := by rw [e]
      _ = _ := by field_simp
  unfold thetaE
  linear_combination e2

/-! ## The horizon: exact factors and limits -/

/-- The cofactor of `(r − M)²` in the potential at `a = M`. -/
def potCofE (M lam r : ℝ) : ℝ :=
  1 / (r ^ 2 + M ^ 2) ^ 2 * (lam + ((r - M) ^ 2 + 2 * r * (r - M)) / (r ^ 2 + M ^ 2) - 3 * r ^ 2 * (r - M) ^ 2 / (r ^ 2 + M ^ 2) ^ 2)

/-- The cofactor of `r − M` in `om − mM/(r² + M²) − (om − m/(2M))`. -/
def kCofE (M m r : ℝ) : ℝ := m * (r + M) / (2 * M * (r ^ 2 + M ^ 2))

/-- At `a = M` the potential has the factor `(r − M)²`. -/
theorem pot_extremal (M lam r : ℝ) : pot M M lam r = (r - M) ^ 2 * potCofE M lam r := by
  unfold pot potCofE; rw [Del_extremal]; ring

/-- The local wave number minus its horizon value has the factor `r − M`. -/
theorem k_sub_extremal {M : ℝ} (hM : 0 < M) (om m r : ℝ) :
    om - m * M / (r ^ 2 + M ^ 2) = om - m / (2 * M) + (r - M) * kCofE M m r := by
  have h1 : r ^ 2 + M ^ 2 ≠ 0 := by positivity
  unfold kCofE
  field_simp
  ring

theorem potCofE_continuous {M : ℝ} (hM : 0 < M) (lam : ℝ) : Continuous (potCofE M lam) := by
  have h1 : ∀ r : ℝ, r ^ 2 + M ^ 2 ≠ 0 := fun r => by positivity
  have h2 : ∀ r : ℝ, (r ^ 2 + M ^ 2) ^ 2 ≠ 0 := fun r => by positivity
  unfold potCofE
  fun_prop (disch := assumption)

theorem kCofE_continuous {M : ℝ} (hM : 0 < M) (m : ℝ) : Continuous (kCofE M m) := by
  have h1 : ∀ r : ℝ, 2 * M * (r ^ 2 + M ^ 2) ≠ 0 := fun r => by positivity
  unfold kCofE
  fun_prop (disch := assumption)

/-- A continuous function of `r` tends to its value at `r = M` as `x → −∞`. -/
theorem comp_rOfE_atBot {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g) : Tendsto (fun x => g (rOfE M x)) atBot (𝓝 (g M)) :=
  ((hg.tendsto M).mono_left nhdsWithin_le_nhds).comp (rOfE_tendsto_atBot hM)

theorem potCofE_self {M : ℝ} (hM : 0 < M) (lam : ℝ) : potCofE M lam M = lam / (4 * M ^ 4) := by
  unfold potCofE; field_simp; ring

theorem kCofE_self {M : ℝ} (hM : 0 < M) (m : ℝ) : kCofE M m M = m / (2 * M ^ 2) := by
  unfold kCofE; field_simp

/-- **At the horizon the local wave number tends to `om − m/(2M)`**, for `0 < M`. -/
theorem kE_tendsto_atBot {M : ℝ} (hM : 0 < M) (om m : ℝ) : Tendsto (kE M om m) atBot (𝓝 (om - m / (2 * M))) := by
  have c : Continuous fun r : ℝ => om - m / (2 * M) + (r - M) * kCofE M m r := by
    have := kCofE_continuous hM m; fun_prop
  have t := comp_rOfE_atBot hM c
  simp only [sub_self, zero_mul, add_zero] at t
  exact t.congr fun x => (k_sub_extremal hM om m _).symm

/-- **At infinity the local wave number tends to `om`**, for `0 < M`. -/
theorem kE_tendsto_atTop {M : ℝ} (hM : 0 < M) (om m : ℝ) : Tendsto (kE M om m) atTop (𝓝 om) := by
  have h1 : Tendsto (fun x => rOfE M x ^ 2 + M ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp (rOfE_tendsto_atTop hM))
  have h := (h1.const_div_atTop (m * M)).const_sub om
  rw [sub_zero] at h
  exact h

/-- **At the horizon the coefficient tends to `(om − m/(2M))²`**, for `0 < M`. -/
theorem QxE_tendsto_atBot {M : ℝ} (hM : 0 < M) (om m lam : ℝ) :
    Tendsto (QxE M om m lam) atBot (𝓝 ((om - m / (2 * M)) ^ 2)) := by
  have c : Continuous fun r : ℝ => (r - M) ^ 2 * potCofE M lam r := by
    have := potCofE_continuous hM lam; fun_prop
  have t := ((kE_tendsto_atBot hM om m).pow 2).sub (comp_rOfE_atBot hM c)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at t
  refine t.congr fun x => ?_
  have := QxE_sub_kE_sq hM om m lam x
  rw [pot_extremal] at this
  linarith

/-- **The coefficient is long-range at the extremal horizon**: `x (QxE − q²) → −2qm` as `x → −∞`, `q = om − m/(2M)`, for `0 < M`. The
limit is not zero when `m ≠ 0` and `q ≠ 0`; for `m = 0` or `q = 0` it is zero and this statement gives no `1/x` term. -/
theorem QxE_coulomb {M : ℝ} (hM : 0 < M) (om m lam : ℝ) :
    Tendsto (fun x => x * (QxE M om m lam x - (om - m / (2 * M)) ^ 2)) atBot (𝓝 (-(2 * (om - m / (2 * M)) * m))) := by
  have c : Continuous fun r : ℝ =>
      2 * (om - m / (2 * M)) * kCofE M m r + (r - M) * kCofE M m r ^ 2 - (r - M) * potCofE M lam r := by
    have := potCofE_continuous hM lam
    have := kCofE_continuous hM m
    fun_prop
  have t := (rOfE_mul_tendsto hM).mul (comp_rOfE_atBot hM c)
  have e : -(2 * M ^ 2) * (2 * (om - m / (2 * M)) * kCofE M m M + (M - M) * kCofE M m M ^ 2 - (M - M) * potCofE M lam M) =
      -(2 * (om - m / (2 * M)) * m) := by
    rw [kCofE_self hM]; field_simp; ring
  rw [e] at t
  refine t.congr fun x => ?_
  unfold QxE Qr
  rw [pot_extremal, k_sub_extremal hM]
  ring

/-- **The throat.** At the threshold `om = m/(2M)` the coefficient at the horizon is the Euler coefficient `(m² − lam)/x²`:
`x² QxE → m² − lam` as `x → −∞`, for `0 < M`. -/
theorem throat_euler {M : ℝ} (hM : 0 < M) (m lam : ℝ) :
    Tendsto (fun x => x ^ 2 * QxE M (m / (2 * M)) m lam x) atBot (𝓝 (m ^ 2 - lam)) := by
  have c : Continuous fun r : ℝ => kCofE M m r ^ 2 - potCofE M lam r :=
    ((kCofE_continuous hM m).pow 2).sub (potCofE_continuous hM lam)
  have t := ((rOfE_mul_tendsto hM).pow 2).mul (comp_rOfE_atBot hM c)
  have e : (-(2 * M ^ 2)) ^ 2 * (kCofE M m M ^ 2 - potCofE M lam M) = m ^ 2 - lam := by
    rw [kCofE_self hM, potCofE_self hM]; field_simp; ring
  rw [e] at t
  refine t.congr fun x => ?_
  unfold QxE Qr
  rw [pot_extremal, k_sub_extremal hM]
  ring

/-! ## Integrability up to the horizon -/

/-- `1/x²` is integrable at `−∞`. -/
theorem inv_sq_integrableAtFilter_atBot : IntegrableAtFilter (fun x : ℝ => x⁻¹ ^ 2) atBot := by
  refine ⟨Iic (-1), Iic_mem_atBot _, ?_⟩
  have h : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ici (-(-1))) := by
    rw [neg_neg, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  refine (IntegrableOn.comp_neg_Iic (f := fun t : ℝ => t ^ (-2 : ℝ)) h).congr_fun (fun x hx => ?_) measurableSet_Iic
  have hx' : 0 ≤ -x := by have := mem_Iic.1 hx; linarith
  simp only
  rw [Real.rpow_neg hx', Real.rpow_two, neg_sq, inv_pow]

/-- **Against the phase the error is integrable up to the horizon**, for `0 < M`: it is `O(1/x²)`. -/
theorem QxE_phase_integrableOn {M : ℝ} (hM : 0 < M) (om m lam x : ℝ) :
    IntegrableOn (fun y => |QxE M om m lam y - kE M om m y ^ 2| + |kE' M m y|) (Iic x) := by
  have hk : Continuous (kE M om m) := continuous_iff_continuousAt.2 fun y => (kE_hasDerivAt hM om m y).continuousAt
  have hc : Continuous fun y => |QxE M om m lam y - kE M om m y ^ 2| + |kE' M m y| :=
    ((QxE_continuous hM om m lam).sub (hk.pow 2)).abs.add (kE'_continuous hM m).abs
  refine (hc.locallyIntegrable.locallyIntegrableOn _).integrableOn_of_isBigO_atBot ?_ inv_sq_integrableAtFilter_atBot
  have b := (rOfE_sub_isBigO hM).pow 2
  have c2 : Continuous fun r : ℝ => 2 * m * M * r / (r ^ 2 + M ^ 2) ^ 3 := by
    have h1 : ∀ r : ℝ, (r ^ 2 + M ^ 2) ^ 3 ≠ 0 := fun r => by positivity
    fun_prop (disch := assumption)
  have b1 := b.mul ((comp_rOfE_atBot hM (potCofE_continuous hM lam)).isBigO_one ℝ)
  have b2 := b.mul ((comp_rOfE_atBot hM c2).isBigO_one ℝ)
  simp only [mul_one] at b1 b2
  refine IsBigO.add (IsBigO.abs_left (b1.neg_left.congr_left fun y => ?_)) (IsBigO.abs_left (b2.congr_left fun y => ?_))
  · rw [QxE_sub_kE_sq hM, pot_extremal]
  · unfold kE'; ring

/-- **Against the plane wave the error is not integrable up to the horizon** when `m ≠ 0` and `om ≠ m/(2M)`, for `0 < M`. -/
theorem QxE_not_integrableOn_Iic {M : ℝ} (hM : 0 < M) {om m : ℝ} (hm : m ≠ 0) (hq : om - m / (2 * M) ≠ 0) (lam x : ℝ) :
    ¬ IntegrableOn (fun y => QxE M om m lam y - (om - m / (2 * M)) ^ 2) (Iic x) := by
  intro h
  have hL : -(2 * (om - m / (2 * M)) * m) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hq) hm)
  have t := ((QxE_coulomb hM om m lam).inv₀ hL).isBigO_one ℝ
  have b := t.mul (isBigO_refl (fun y => QxE M om m lam y - (om - m / (2 * M)) ^ 2) atBot)
  have b' : (fun y : ℝ => y⁻¹) =O[atBot] fun y => QxE M om m lam y - (om - m / (2 * M)) ^ 2 := by
    refine b.congr' ?_ (Eventually.of_forall fun y => one_mul _)
    filter_upwards [(QxE_coulomb hM om m lam).eventually_ne hL] with y hy
    have h2 := right_ne_zero_of_mul hy
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  set c := min x (-1) with hc
  have hc0 : c < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Iic c) :=
    continuousOn_inv₀.mono fun y hy => ((mem_Iic.1 hy).trans_lt hc0).ne
  have h3 : IntegrableOn (fun y : ℝ => y⁻¹) (Iic c) :=
    (hcont.locallyIntegrableOn measurableSet_Iic).integrableOn_of_isBigO_atBot b' ⟨Iic x, Iic_mem_atBot x, h⟩
  have h4 := IntegrableOn.comp_neg_Ici (f := fun y : ℝ => y⁻¹) (c := -c) (by rwa [neg_neg])
  have h5 : IntegrableOn (fun y : ℝ => y⁻¹) (Ioi (-c)) := by
    refine (h4.neg.congr_fun (fun y _ => ?_) measurableSet_Ici).mono_set Ioi_subset_Ici_self
    simp [inv_neg]
  exact not_integrableOn_Ioi_inv h5

/-! ## Infinity -/

/-- `x/3 ≤ r` for large `x`, for `0 < M`. -/
theorem third_le_rOfE {M : ℝ} (hM : 0 < M) : ∀ᶠ x in atTop, x / 3 ≤ rOfE M x := by
  have h1 : M < 4 * M := by linarith
  have up : ∀ r, 4 * M ≤ r → tortE M r - tortE M (4 * M) ≤ 2 * (r - 4 * M) := fun r hr =>
    (convex_Ici (4 * M)).image_sub_le_mul_sub_of_deriv_le ((tortE_continuousOn M).mono fun s hs => h1.trans_le hs)
      (fun s hs => (tortE_hasDerivAt (h1.trans_le (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs1 : 4 * M ≤ s := interior_subset hs
        have hs2 : 0 < s - M := by linarith
        rw [(tortE_hasDerivAt (h1.trans_le hs1)).deriv, Del_extremal, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (by linarith : (0 : ℝ) ≤ s - 4 * M), sq_nonneg M])
      (4 * M) self_mem_Ici r hr hr
  filter_upwards [(rOfE_tendsto_atTop hM).eventually_ge_atTop (4 * M), eventually_ge_atTop (3 * (tortE M (4 * M) - 2 * (4 * M)))]
    with x h2 h3
  have := up _ h2
  rw [tortE_rOfE hM] at this
  linarith

/-- **At `x = +∞` the coefficient approaches `om²` at the rate `x⁻²`**, for `0 < M`. -/
theorem QxE_isBigO_atTop {M : ℝ} (hM : 0 < M) (om m lam : ℝ) :
    (fun y => QxE M om m lam y - om ^ 2) =O[atTop] fun y : ℝ => y ^ (-2 : ℝ) := by
  have inv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hs : Tendsto (fun r : ℝ => 1 / (r ^ 2 + M ^ 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)).const_div_atTop 1
  have ht : Tendsto (fun r : ℝ => r / (r ^ 2 + M ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ inv
    · filter_upwards [eventually_ge_atTop 0] with r hr using by positivity
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have : 0 < r := by linarith
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ this]
      nlinarith [sq_nonneg M]
  have hc : Continuous fun p : ℝ × ℝ => infCof M M om m lam p.1 p.2 := by unfold infCof; fun_prop
  have t := (((hc.tendsto (0, 0)).comp (hs.prodMk_nhds ht)).comp (rOfE_tendsto_atTop hM)).isBigO_one ℝ
  have b1 : (fun y => 1 / (rOfE M y ^ 2 + M ^ 2)) =O[atTop] fun y : ℝ => y ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 9 ?_
    filter_upwards [third_le_rOfE hM, eventually_gt_atTop 0] with y h1 h2
    have h3 : y ^ 2 / 9 ≤ rOfE M y ^ 2 + M ^ 2 := by nlinarith [sq_nonneg M]
    have h4 : 0 < y ^ 2 / 9 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_neg h2.le, Real.rpow_two]
    calc 1 / (rOfE M y ^ 2 + M ^ 2) ≤ 1 / (y ^ 2 / 9) := one_div_le_one_div_of_le h4 h3
      _ = 9 * (y ^ 2)⁻¹ := by field_simp
  refine ((b1.mul t).congr_left fun y => ?_).congr_right fun y => mul_one _
  exact (Qr_sub_infinity M M om m lam (hM.trans (M_lt_rOfE hM y))).symm

/-- **At infinity the coefficient tends to `om²`**, for `0 < M`. -/
theorem QxE_tendsto_atTop {M : ℝ} (hM : 0 < M) (om m lam : ℝ) : Tendsto (QxE M om m lam) atTop (𝓝 (om ^ 2)) := by
  have h0 : Tendsto (fun y : ℝ => y ^ (-2 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop two_pos
  have t := ((QxE_isBigO_atTop hM om m lam).trans_tendsto h0).add_const (om ^ 2)
  rw [zero_add] at t
  exact t.congr fun y => sub_add_cancel _ _

/-- **The difference from the value at infinity is integrable up to infinity**, for `0 < M`. -/
theorem QxE_integrableOn_Ici {M : ℝ} (hM : 0 < M) (om m lam x : ℝ) :
    IntegrableOn (fun y => QxE M om m lam y - om ^ 2) (Ici x) := by
  have hc : Continuous fun y => QxE M om m lam y - om ^ 2 := (QxE_continuous hM om m lam).sub continuous_const
  exact (hc.locallyIntegrable.locallyIntegrableOn _).integrableOn_of_isBigO_atTop (QxE_isBigO_atTop hM om m lam)
    (integrableAtFilter_rpow_atTop_iff.2 (by norm_num))

end RH.GravityLaw.Greybody
