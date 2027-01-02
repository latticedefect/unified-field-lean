import Vendor.Whole.Jan01.BubbleChain.One

/-!
# The bubble chain, the general step: every power of the logarithm, by one recursion

Tom, 2027-01-01: "Build it" (the general `(log u)ᵏ` machinery for steps 5 and 6 of
`dag/plans/2027-01-01_bubble_chain_lean.md`).

**The split, once for all `n`.** With `s = 1 − u` and `R = R₁₃(u) = (log u + s + s²/2)/s³`, the logarithm less its Taylor
polynomial of degree two at `u = 1` over the pole of order three, the tree's loop is, on `(0, 1)` (`loop_split`),
`A + B log u = rest s + weight s · R`, with `rest s = 4/9 − s/3 − s²/6` and `weight s = 4/3 − 2s + s³/3`: both polynomials.
The poles of `A` and of `B log u` cancel once and for all. So `u (A + B log u)ⁿ = (1 − s)(rest + weight · R)ⁿ` is a polynomial
in `R` and `s`, and `chain n` is a rational combination of the moments `Q(k, a) = ∫₀¹ Rᵏ sᵃ du` (`rmoment`).

**The recursion.** `R` is bounded by `1 − log u` (`abs_R3_le`), so every `Rᵏ g` with `g` continuous on `[0, 1]` is integrable
(`Rpow_mul_integrable`). Its derivative is `R′ = (1/u + 3R)/s` (`hasDerivAt_R3`). By parts against
`(s^{3k} − s^{a+1})/(a + 1 − 3k)`, whose boundary terms vanish at both ends (`byparts_core`):
* `Q(k, a) = −(k/(a + 1 − 3k)) Σ_{b=3k−1}^{a} Q(k − 1, b)` for `a ≥ 3k` (`rmoment_up`);
* `Q(k, a) = −(k/(3k − 1 − a)) Σ_{b=a}^{3k−2} Q(k − 1, b)` for `a ≤ 3k − 2` (`rmoment_down`);
* `Q(0, a) = 1/(a + 1)` (`rmoment_zero`);
* at the one index left, `a = 3k − 1`, the moment is `∫ (s³R)ᵏ/s = ∫ (log u)ᵏ/(1 − u) + (a polynomial in R and s)`, and the first
  integral is `(−1)ᵏ k! ζ(k + 1)` (`rmoment_zeta`, from `zeta_integral`). This is where every zeta value enters, and the only place.

So `chain n` is a rational number plus rational multiples of `ζ(2), …, ζ(n + 1)`, computed by the recursion
(`chain_list`, with the values in `Values.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory Filter Topology
open scoped Nat

/-! ## The regular piece of order three -/

theorem R3_eq : R1 3 = fun v : ℝ => (log v + (1 - v) + (1 - v) ^ 2 / 2) / (1 - v) ^ 3 := by
  funext v
  simp only [R1, show (3 : ℕ) - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem log_eq_R3 {u : ℝ} (hu : u ∈ Ioo 0 1) : log u = (1 - u) ^ 3 * R1 3 u - (1 - u) - (1 - u) ^ 2 / 2 := by
  have hs' : 1 - u ≠ 0 := by linarith [hu.2]
  have hs : (1 - u) ^ 3 ≠ 0 := pow_ne_zero 3 hs'
  rw [R3_eq]
  field_simp
  ring

/-- **`|R₁₃(u)| ≤ 1 − log u` on `(0, 1)`.** -/
theorem abs_R3_le {u : ℝ} (hu : u ∈ Ioo 0 1) : |R1 3 u| ≤ 1 - log u := by
  have h0 : 0 ≤ -R1 3 u := negR1_nonneg 2 hu
  have h1 : -R1 3 u ≤ -R1 1 u := negR1_le 2 hu
  rw [abs_of_nonpos (by linarith)]
  refine h1.trans ?_
  rw [R1_one_eq]
  have hs : 0 < 1 - u := by linarith [hu.2]
  have hl := one_sub_inv_le_log_of_pos hu.1
  have h2 : u * (1 - u⁻¹) ≤ u * log u := mul_le_mul_of_nonneg_left hl hu.1.le
  rw [mul_sub, mul_inv_cancel₀ hu.1.ne', mul_one] at h2
  rw [neg_div', div_le_iff₀ hs]
  nlinarith

/-! ## Integrability -/

theorem neglog_pow_integrable (m : ℕ) : IntegrableOn (fun u : ℝ => (-log u) ^ m) (Ioo 0 1) := by
  rw [← image_exp_neg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun η _ => exp_neg_deriv η) exp_neg_injOn]
  refine (moment_integrable m one_pos).congr_fun (fun η _ => ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), log_exp, neg_neg]
  simp only [one_mul]
  ring

theorem one_sub_log_pow_integrable (k : ℕ) : IntegrableOn (fun u : ℝ => (1 - log u) ^ k) (Ioo 0 1) := by
  have e : (fun u : ℝ => (1 - log u) ^ k) =
      fun u => ∑ m ∈ Finset.range (k + 1), (-log u) ^ m * 1 ^ (k - m) * (k.choose m : ℝ) := by
    funext u
    rw [← add_pow]
    ring
  rw [e]
  exact integrable_finsetSum _ fun m _ => ((neglog_pow_integrable m).mul_const _).mul_const _

theorem Rpow_integrable (k : ℕ) : IntegrableOn (fun u => R1 3 u ^ k) (Ioo 0 1) := by
  refine (one_sub_log_pow_integrable k).mono' (((R1_continuousOn 3).pow k).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_))
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_R3_le hu) k

/-- **Every `Rᵏ g`, `g` continuous on `[0, 1]`, is integrable on `(0, 1)`.** -/
theorem Rpow_mul_integrable (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun u => R1 3 u ^ k * g u) (Ioo 0 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (Rpow_integrable k).mul_bdd ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => hC u (Ioo_subset_Icc_self hu)))

/-- The moments of the regular piece: `Q(k, a) = ∫₀¹ R₁₃(u)ᵏ (1 − u)ᵃ du`. -/
def rmoment (k a : ℕ) : ℝ := ∫ u in Ioo (0 : ℝ) 1, R1 3 u ^ k * (1 - u) ^ a

theorem rmoment_integrable (k a : ℕ) : IntegrableOn (fun u => R1 3 u ^ k * (1 - u) ^ a) (Ioo 0 1) :=
  Rpow_mul_integrable k (by fun_prop : Continuous fun u : ℝ => (1 - u) ^ a).continuousOn

theorem rmoment_zero (a : ℕ) : rmoment 0 a = 1 / ((a : ℝ) + 1) := by
  simp only [rmoment, pow_zero, one_mul]
  exact integral_one_sub_pow a

/-! ## By parts -/

theorem hasDerivAt_R3 {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (R1 3) ((1 / u + 3 * R1 3 u) / (1 - u)) u := by
  have hu0 : u ≠ 0 := hu.1.ne'
  have hs : 1 - u ≠ 0 := by linarith [hu.2]
  have h1 : HasDerivAt (fun v : ℝ => log v + (1 - v) + (1 - v) ^ 2 / 2) (u⁻¹ + -1 + 2 * (1 - u) * -1 / 2) u := by
    have := ((hasDerivAt_log hu0).add ((hasDerivAt_id' u).const_sub 1)).add
      ((((hasDerivAt_id' u).const_sub 1).pow 2).div_const 2)
    refine this.congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun v : ℝ => (1 - v) ^ 3) (3 * (1 - u) ^ 2 * -1) u := by
    have := ((hasDerivAt_id' u).const_sub 1).pow 3
    refine this.congr_deriv ?_
    norm_num
  rw [R3_eq]
  refine (h1.div h2 (pow_ne_zero 3 hs)).congr_deriv ?_
  field_simp
  ring

theorem tendsto_mul_one_sub_log_pow (k : ℕ) : Tendsto (fun u : ℝ => u * (1 - log u) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => -log u) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun x : ℝ => (1 + x) ^ k * exp (-x)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul (exp 1)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp, id]
    rw [show -(1 + x) = -1 + -x by ring, exp_add, exp_neg 1]
    field_simp
  refine (h2.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp, neg_neg, exp_log (show (0 : ℝ) < u from hu)]
  ring

theorem one_sub_pow_bounds {u : ℝ} (hu : u ∈ Ioo 0 1) (n : ℕ) :
    0 ≤ 1 - (1 - u) ^ n ∧ 1 - (1 - u) ^ n ≤ n * u := by
  constructor
  · have : (1 - u) ^ n ≤ 1 := pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
    linarith
  · have := one_add_mul_le_pow (a := -u) (by linarith [hu.2]) n
    rw [← sub_eq_add_neg] at this
    linarith

/-- **By parts, the core.** For `G` with `G(u) · u = s^{3k+2} − sᵃ`, the moment `Q(k + 1, a)` is `−((k + 1)/N) ∫ Rᵏ G`, with
`N = a + 1 − 3(k + 1) ≠ 0`; the primitive `Rᵏ⁺¹ (s^{3k+3} − s^{a+1})/N` vanishes at both ends. -/
theorem byparts_core (k a : ℕ) {N : ℝ} (hN : N = (a : ℝ) + 1 - 3 * ((k : ℝ) + 1)) (hN0 : N ≠ 0)
    {G : ℝ → ℝ} (hGc : Continuous G) (hG : ∀ u, G u * u = (1 - u) ^ (3 * k + 2) - (1 - u) ^ a) :
    rmoment (k + 1) a = -(((k : ℝ) + 1) / N) * ∫ u in Ioo (0 : ℝ) 1, R1 3 u ^ k * G u := by
  set D : ℝ → ℝ := fun u => (1 - u) ^ (3 * k + 3) - (1 - u) ^ (a + 1) with hD
  set F : ℝ → ℝ := fun u => R1 3 u ^ (k + 1) * D u / N with hF
  set F' : ℝ → ℝ := fun u => R1 3 u ^ (k + 1) * (1 - u) ^ a + ((k : ℝ) + 1) / N * (R1 3 u ^ k * G u) with hF'
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' u) u := by
    intro u hu
    have hs : 1 - u ≠ 0 := by linarith [hu.2]
    have hu0 : u ≠ 0 := hu.1.ne'
    have hDd : HasDerivAt D (((3 * k + 3 : ℕ) : ℝ) * (1 - u) ^ (3 * k + 3 - 1) * -1 -
        ((a + 1 : ℕ) : ℝ) * (1 - u) ^ (a + 1 - 1) * -1) u :=
      (((hasDerivAt_id' u).const_sub 1).pow (3 * k + 3)).sub (((hasDerivAt_id' u).const_sub 1).pow (a + 1))
    refine ((((hasDerivAt_R3 hu).pow (k + 1)).mul hDd).div_const N).congr_deriv ?_
    have e1 : D u = (1 - u) * (G u * u) := by rw [hG, hD]; ring
    rw [e1, show 3 * k + 3 - 1 = 3 * k + 2 by omega, show a + 1 - 1 = a by omega, show k + 1 - 1 = k by omega, hF']
    have hGu := hG u
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    rw [hN]
    linear_combination (3 * ((k : ℝ) + 1) * R1 3 u ^ (k + 1)) * hGu
  have hint : IntegrableOn F' (Ioo 0 1) :=
    (rmoment_integrable (k + 1) a).add ((Rpow_mul_integrable k hGc.continuousOn).const_mul _)
  have hbound : ∀ u ∈ Ioo (0 : ℝ) 1, ‖F u‖ ≤ (1 - log u) ^ (k + 1) * |D u| / |N| := by
    intro u hu
    simp only [hF, norm_div, norm_mul, norm_pow, Real.norm_eq_abs]
    gcongr
    exact abs_R3_le hu
  have hDle : ∀ u ∈ Ioo (0 : ℝ) 1, |D u| ≤ (((3 * k + 3 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ)) * u := by
    intro u hu
    have h1 := one_sub_pow_bounds hu (3 * k + 3)
    have h2 := one_sub_pow_bounds hu (a + 1)
    simp only [hD]
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_mul_one_sub_log_pow (k + 1)).const_mul ((((3 * k + 3 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ)) / |N|)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    refine (hbound u hu).trans ?_
    have hl : 0 ≤ 1 - log u := by linarith [(abs_R3_le hu), abs_nonneg (R1 3 u)]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (abs_pos.2 hN0)]
    calc (1 - log u) ^ (k + 1) * |D u| ≤ (1 - log u) ^ (k + 1) * ((((3 * k + 3 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ)) * u) :=
          mul_le_mul_of_nonneg_left (hDle u hu) (pow_nonneg hl _)
      _ = _ := by ring
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (1 - log u) ^ (k + 1) * |D u| / |N|) 1 := by
      simp only [hD]
      exact ((((continuousAt_const.sub (continuousAt_log one_ne_zero)).pow _).mul (by fun_prop)).div_const _)
    have h0 : (1 - log 1) ^ (k + 1) * |D 1| / |N| = 0 := by simp [hD]
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [h0] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Ioo_mem_nhdsLT one_pos] with u hu
    exact hbound u hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint) hlim0 hlim1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_zero, hF',
    integral_add (rmoment_integrable _ _) ((Rpow_mul_integrable k hGc.continuousOn).const_mul _),
    integral_const_mul] at hftc
  unfold rmoment
  linear_combination hftc

/-- **The recursion upward**, `a ≥ 3k`: `Q(k, a) = −(k/(a + 1 − 3k)) Σ_{l < a + 1 − 3k} Q(k − 1, 3k − 1 + l)`. -/
theorem rmoment_up {k a : ℕ} (hk : 1 ≤ k) (ha : 3 * k ≤ a) :
    rmoment k a = -((k : ℝ) / ((a + 1 - 3 * k : ℕ) : ℝ)) *
      ∑ l ∈ Finset.range (a + 1 - 3 * k), rmoment (k - 1) (3 * k - 1 + l) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hN : (((a + 1 - 3 * (k + 1) : ℕ)) : ℝ) = (a : ℝ) + 1 - 3 * ((k : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hN0 : (((a + 1 - 3 * (k + 1) : ℕ)) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    omega
  rw [byparts_core k a hN hN0 (G := fun u => ∑ l ∈ Finset.range (a + 1 - 3 * (k + 1)), (1 - u) ^ (3 * k + 2 + l))
    (by fun_prop) ?_]
  · have hI : ∫ u in Ioo (0 : ℝ) 1, R1 3 u ^ k * ∑ l ∈ Finset.range (a + 1 - 3 * (k + 1)), (1 - u) ^ (3 * k + 2 + l) =
        ∑ l ∈ Finset.range (a + 1 - 3 * (k + 1)), rmoment k (3 * k + 2 + l) := by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun l _ => rmoment_integrable k _]
      rfl
    rw [hI]
    simp only [Nat.add_sub_cancel, show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
    push_cast
    ring
  · intro u
    have hg := geom_sum_mul_neg (1 - u) (a + 1 - 3 * (k + 1))
    rw [show 1 - (1 - u) = u by ring] at hg
    simp_rw [pow_add (1 - u) (3 * k + 2), ← Finset.mul_sum]
    rw [mul_assoc, hg, mul_sub, mul_one, ← pow_add, show 3 * k + 2 + (a + 1 - 3 * (k + 1)) = a by omega]

/-- **The recursion downward**, `a ≤ 3k − 2`: `Q(k, a) = −(k/(3k − 1 − a)) Σ_{l < 3k − 1 − a} Q(k − 1, a + l)`. -/
theorem rmoment_down {k a : ℕ} (hk : 1 ≤ k) (ha : a + 2 ≤ 3 * k) :
    rmoment k a = -((k : ℝ) / ((3 * k - 1 - a : ℕ) : ℝ)) *
      ∑ l ∈ Finset.range (3 * k - 1 - a), rmoment (k - 1) (a + l) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hM : (((3 * (k + 1) - 1 - a : ℕ)) : ℝ) = 3 * ((k : ℝ) + 1) - 1 - a := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hM0 : (((3 * (k + 1) - 1 - a : ℕ)) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    omega
  have hN : -(((3 * (k + 1) - 1 - a : ℕ)) : ℝ) = (a : ℝ) + 1 - 3 * ((k : ℝ) + 1) := by rw [hM]; ring
  rw [byparts_core k a hN (neg_ne_zero.2 hM0)
    (G := fun u => -∑ l ∈ Finset.range (3 * (k + 1) - 1 - a), (1 - u) ^ (a + l)) (by fun_prop) ?_]
  · have hI : ∫ u in Ioo (0 : ℝ) 1, R1 3 u ^ k * -∑ l ∈ Finset.range (3 * (k + 1) - 1 - a), (1 - u) ^ (a + l) =
        -∑ l ∈ Finset.range (3 * (k + 1) - 1 - a), rmoment k (a + l) := by
      simp_rw [mul_neg, Finset.mul_sum]
      rw [integral_neg, integral_finsetSum _ fun l _ => rmoment_integrable k _]
      rfl
    rw [hI]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  · intro u
    have hg := geom_sum_mul_neg (1 - u) (3 * (k + 1) - 1 - a)
    rw [show 1 - (1 - u) = u by ring] at hg
    simp_rw [pow_add (1 - u) a, ← Finset.mul_sum]
    rw [neg_mul, mul_assoc, hg, mul_sub, mul_one, ← pow_add, show a + (3 * (k + 1) - 1 - a) = 3 * k + 2 by omega]
    ring

/-! ## Finite sums of moments -/

/-- A term `c · Rᵏ sᵃ`, written `(c, k, a)`. -/
def term (t : ℝ × ℕ × ℕ) (u : ℝ) : ℝ := t.1 * (R1 3 u ^ t.2.1 * (1 - u) ^ t.2.2)

/-- Its integral `c · Q(k, a)`. -/
def termVal (t : ℝ × ℕ × ℕ) : ℝ := t.1 * rmoment t.2.1 t.2.2

theorem integrable_list (l : List (ℝ × ℕ × ℕ)) :
    IntegrableOn (fun u => (l.map fun t => term t u).sum) (Ioo 0 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((rmoment_integrable _ _).const_mul _).add ih

theorem integral_list (l : List (ℝ × ℕ × ℕ)) :
    ∫ u in Ioo (0 : ℝ) 1, (l.map fun t => term t u).sum = (l.map termVal).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (f := fun u => term t u) ((rmoment_integrable _ _).const_mul _) (integrable_list l), ih]
    congr 1
    simp only [term, termVal, rmoment]
    exact integral_const_mul _ _

/-! ## The zeta values -/

/-- **Where `ζ(k + 1)` enters.** If `Rᵏ s^{3k−1} = (log u)ᵏ/(1 − u) + Σ terms` on `(0, 1)`, then
`Q(k, 3k − 1) = (−1)ᵏ k! ζ(k + 1) + Σ` their moments. -/
theorem rmoment_zeta (k : ℕ) (hk : 1 ≤ k) (l : List (ℝ × ℕ × ℕ))
    (h : ∀ u ∈ Ioo (0 : ℝ) 1,
      R1 3 u ^ k * (1 - u) ^ (3 * k - 1) = log u ^ k / (1 - u) + (l.map fun t => term t u).sum) :
    rmoment k (3 * k - 1) = (-1) ^ k * k ! * zr (k + 1) + (l.map termVal).sum := by
  have hL := integrable_list l
  have hint : IntegrableOn (fun u => log u ^ k / (1 - u)) (Ioo 0 1) := by
    refine ((rmoment_integrable k (3 * k - 1)).sub hL).congr_fun (fun u hu => ?_) measurableSet_Ioo
    simp only [Pi.sub_apply]
    rw [h u hu]
    ring
  have hval : ∫ u in Ioo (0 : ℝ) 1, log u ^ k / (1 - u) = (-1) ^ k * k ! * zr (k + 1) := by
    rw [mul_assoc, ← zeta_integral hk, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    rw [mul_div_assoc', ← mul_pow, neg_one_mul, neg_neg]
  unfold rmoment
  rw [setIntegral_congr_fun measurableSet_Ioo h, integral_add hint hL, hval, integral_list]

/-- `rmoment_zeta` with the index written out: `3k = a + 1`. -/
theorem rmoment_zeta' (k a : ℕ) (hk : 1 ≤ k) (ha : 3 * k = a + 1) (l : List (ℝ × ℕ × ℕ))
    (h : ∀ u ∈ Ioo (0 : ℝ) 1,
      R1 3 u ^ k * (1 - u) ^ a = log u ^ k / (1 - u) + (l.map fun t => term t u).sum) :
    rmoment k a = (-1) ^ k * k ! * zr (k + 1) + (l.map termVal).sum := by
  obtain rfl : a = 3 * k - 1 := by omega
  exact rmoment_zeta k hk l h

/-! ## The chain -/

/-- The part of the loop without the regular piece. -/
def rest (s : ℝ) : ℝ := 4 / 9 - s / 3 - s ^ 2 / 6

/-- The weight of the regular piece in the loop. -/
def weight (s : ℝ) : ℝ := 4 / 3 - 2 * s + s ^ 3 / 3

/-- **The loop with its poles cancelled**: `A + B log u = rest s + weight s · R₁₃(u)`, `s = 1 − u`. -/
theorem loop_split {u : ℝ} (hu : u ∈ Ioo 0 1) : A u + B u * log u = rest (1 - u) + weight (1 - u) * R1 3 u := by
  have hs : 1 - u ≠ 0 := by linarith [hu.2]
  rw [log_eq_R3 hu]
  unfold A B cU rest weight
  field_simp
  ring

/-- **`chain n` from an expansion of `u (rest + weight · R)ⁿ` into terms.** -/
theorem chain_list (n : ℕ) (l : List (ℝ × ℕ × ℕ))
    (h : ∀ u : ℝ, u * (rest (1 - u) + weight (1 - u) * R1 3 u) ^ n = (l.map fun t => term t u).sum) :
    chain n = (l.map termVal).sum := by
  rw [chain_eq_u, ← integral_list]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [chainU, loop_split hu, h u]

end RH.BubbleChain

end
