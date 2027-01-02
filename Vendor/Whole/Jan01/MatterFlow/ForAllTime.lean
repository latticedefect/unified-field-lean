import Vendor.Whole.Jan01.MatterFlow.BackToRound
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Existence

/-!
# The flow with a field runs for all time, from every start

Tom, 2027-01-01: "chase that the flow runs for all time". The three endings of `BackToRound.lean` are about a flow that lasts for all of the time `t`. Here it is, from every start: any three sides, any field along the first of them, any coupling `q ≥ 0`.

* **`heron`**: `x²(y − w)² + y²(w − x)² + w²(x − y)² ≤ x⁴ + y⁴ + w⁴`. So without the field the sum `S` of the squares `X² + Y² + W²` does not grow.
* **`stays_bounded`**: with the field `log S + ½ q φ²` grows at most at the rate `q φ₀²`: what the field adds to the sides it pays for by fading. So on any finite stretch of time the sides and the field stay between bounds that depend on the start alone.
* **`flow_from`**: there is a flow for all `t ≥ 0` from every start. The step from the bound to the flow is the tree's `RH.GravityLaw.BianchiNine.global_backward`. **`flow_unique`**: and only one.
* **`every_round_start`**: so from every size of a round universe and every field there is one flow, and it comes back to round exactly when `qφ² < X` at the start.

**In which time.** `t` is the time of `flow_light_iff`, in which the speed of the flow is `e^{2Σb}`. In the flow's own time the universe may end: `own_time_ends`, `own_time_endless`.

**Triviality check.** That a smooth law with bounded solutions runs for ever is the textbook theorem. The content is the bound. `heron` says that sixteen times the square of the area of a triangle with the sides `x`, `y`, `w` is at most `2xyw(x + y + w)`, and it is proved for any three numbers `≥ 0` as a sum of squares.

The endings for three different sides are in `Uneven.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology Set
open scoped NNReal
open RH.GravityLaw.BianchiNine RH.HalphenFlow
open Real (exp log)

/-! ## 1. The bound -/

/-- The inequality behind the bound. -/
theorem heron {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) : x ^ 2 * (y - w) ^ 2 + y ^ 2 * (w - x) ^ 2 + w ^ 2 * (x - y) ^ 2 ≤ x ^ 4 + y ^ 4 + w ^ 4 := by
  have e : x ^ 4 + y ^ 4 + w ^ 4 - (x ^ 2 * (y - w) ^ 2 + y ^ 2 * (w - x) ^ 2 + w ^ 2 * (x - y) ^ 2) =
      1 / 2 * ((y - w) ^ 2 * (y + w - x) ^ 2 + (w - x) ^ 2 * (w + x - y) ^ 2 + (x - y) ^ 2 * (x + y - w) ^ 2) + (x * y * (x - y) ^ 2 + y * w * (y - w) ^ 2 + w * x * (w - x) ^ 2) + x * y * w * (x + y + w) := by ring
  have h : 0 ≤ x ^ 4 + y ^ 4 + w ^ 4 - (x ^ 2 * (y - w) ^ 2 + y ^ 2 * (w - x) ^ 2 + w ^ 2 * (x - y) ^ 2) := by rw [e]; positivity
  linarith

/-- The law of the flow on the three sides and the field. -/
def flowLaw (q : ℝ) (y : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ := (fun i => wallForce y.1 i + side i * (q / 2 * (exp (2 * y.1 0) * y.2 ^ 2)), -(exp (2 * y.1 0) ^ 2 * y.2))

theorem contDiff_flowLaw (q : ℝ) : ContDiff ℝ 1 (flowLaw q) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) ?_
  · have h1 : ContDiff ℝ 1 fun y : (Fin 3 → ℝ) × ℝ => wallForce y.1 i := (contDiff_pi.1 contDiff_wallForce i).comp contDiff_fst
    exact h1.add (by fun_prop)
  · fun_prop

/-- `S = X² + Y² + W²`, the sum of the fourth powers of the sides. -/
def fourth (c : Fin 3 → ℝ) : ℝ := exp (2 * c 0) ^ 2 + exp (2 * c 1) ^ 2 + exp (2 * c 2) ^ 2

theorem fourth_pos (c : Fin 3 → ℝ) : 0 < fourth c := by unfold fourth; positivity

/-- What `log S` can reach by the time `T`. -/
def reach (q T : ℝ) (y : (Fin 3 → ℝ) × ℝ) : ℝ := log (fourth y.1) + q / 2 * y.2 ^ 2 + q * y.2 ^ 2 * T

/-- How fast a side can shrink. -/
def drop (q T : ℝ) (y : (Fin 3 → ℝ) × ℝ) : ℝ := exp (reach q T y) + q / 2 * ((exp (reach q T y) + 1) * y.2 ^ 2)

/-- **On a finite stretch of time the flow stays bounded**, by a bound that depends on the start and the stretch alone. -/
theorem stays_bounded {q T b : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (hbT : b ≤ T) {y : ℝ → (Fin 3 → ℝ) × ℝ} (hc : ContinuousOn y (Icc 0 b)) (hy : ∀ s ∈ Ioo 0 b, HasDerivAt y (flowLaw q (y s)) s) :
    ∀ s ∈ Icc 0 b, ‖y s‖ ≤ |reach q T (y 0)| + ‖y 0‖ + drop q T (y 0) * T := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hT : 0 ≤ T := hb.le.trans hbT
  have cc : ∀ i, ContinuousOn (fun s => (y s).1 i) (Icc 0 b) := fun i => (continuous_apply i).comp_continuousOn (continuous_fst.comp_continuousOn hc)
  have cf : ContinuousOn (fun s => (y s).2) (Icc 0 b) := continuous_snd.comp_continuousOn hc
  have dc : ∀ s ∈ Ioo 0 b, ∀ i, HasDerivAt (fun s => (y s).1 i) (wallForce (y s).1 i + side i * (q / 2 * (exp (2 * (y s).1 0) * (y s).2 ^ 2))) s := fun s hs i => hasDerivAt_pi.1 (hy s hs).fst i
  have df : ∀ s ∈ Ioo 0 b, HasDerivAt (fun s => (y s).2) (-(exp (2 * (y s).1 0) ^ 2 * (y s).2)) s := fun s hs => (hy s hs).snd
  have s0 : side 0 = -1 := rfl
  have s1 : side 1 = 1 := rfl
  have s2 : side 2 = 1 := rfl
  -- the field does not grow
  have hφ : ∀ s ∈ Icc 0 b, (y s).2 ^ 2 ≤ (y 0).2 ^ 2 := fun s hs => by
    have hm : AntitoneOn (fun s => (y s).2 ^ 2) (Icc 0 b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (cf.pow 2) (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Icc] at hs; exact ((df s hs).fun_pow 2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [((df s hs).fun_pow 2).deriv]
        have : 0 ≤ exp (2 * (y s).1 0) ^ 2 * (y s).2 ^ 2 := by positivity
        push_cast; linarith
    exact hm h0 hs hs.1
  -- the sum of the fourth powers
  have cS : ContinuousOn (fun s => fourth (y s).1) (Icc 0 b) := by
    have e : ∀ i, ContinuousOn (fun s => exp (2 * (y s).1 i) ^ 2) (Icc 0 b) := fun i => (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (cc i))).pow 2
    exact ((e 0).add (e 1)).add (e 2)
  have dS : ∀ s ∈ Ioo 0 b, ∃ d, HasDerivAt (fun s => fourth (y s).1) d s ∧ d ≤ q * ((exp (2 * (y s).1 0) ^ 2 + 1) * (y s).2 ^ 2) * fourth (y s).1 := fun s hs => by
    have e : ∀ i, HasDerivAt (fun s => exp (2 * (y s).1 i) ^ 2) (2 * exp (2 * (y s).1 i) * (exp (2 * (y s).1 i) * (2 * (wallForce (y s).1 i + side i * (q / 2 * (exp (2 * (y s).1 0) * (y s).2 ^ 2)))))) s := fun i => by
      simpa using (((dc s hs i).const_mul 2).exp).fun_pow 2
    refine ⟨_, ((e 0).fun_add (e 1)).fun_add (e 2), ?_⟩
    have hh := heron (Real.exp_pos (2 * (y s).1 0)).le (Real.exp_pos (2 * (y s).1 1)).le (Real.exp_pos (2 * (y s).1 2)).le
    rw [wallForce_zero, wallForce_one, wallForce_two, s0, s1, s2, fourth]
    have hX := Real.exp_pos (2 * (y s).1 0)
    generalize exp (2 * (y s).1 0) = X at *
    generalize exp (2 * (y s).1 1) = Y at *
    generalize exp (2 * (y s).1 2) = W at *
    have hf : 0 ≤ q * (y s).2 ^ 2 := by positivity
    have h2 : 0 ≤ q * (y s).2 ^ 2 * (X - 1) ^ 2 * (X ^ 2 + Y ^ 2 + W ^ 2) := by positivity
    have h3 : 0 ≤ q * (y s).2 ^ 2 * (X * X ^ 2) := by positivity
    linarith [show 2 * X * (X * (2 * (1 / 2 * ((Y - W) ^ 2 - X ^ 2) + -1 * (q / 2 * (X * (y s).2 ^ 2))))) + 2 * Y * (Y * (2 * (1 / 2 * ((W - X) ^ 2 - Y ^ 2) + 1 * (q / 2 * (X * (y s).2 ^ 2))))) + 2 * W * (W * (2 * (1 / 2 * ((X - Y) ^ 2 - W ^ 2) + 1 * (q / 2 * (X * (y s).2 ^ 2))))) =
      q * ((X ^ 2 + 1) * (y s).2 ^ 2) * (X ^ 2 + Y ^ 2 + W ^ 2) - q * (y s).2 ^ 2 * (X - 1) ^ 2 * (X ^ 2 + Y ^ 2 + W ^ 2) - 4 * (q * (y s).2 ^ 2 * (X * X ^ 2)) - 2 * (X ^ 4 + Y ^ 4 + W ^ 4 - (X ^ 2 * (Y - W) ^ 2 + Y ^ 2 * (W - X) ^ 2 + W ^ 2 * (X - Y) ^ 2)) by ring]
  have hS : ∀ s ∈ Icc 0 b, log (fourth (y s).1) ≤ reach q T (y 0) := fun s hs => by
    have hm : AntitoneOn (fun s => log (fourth (y s).1) + q / 2 * (y s).2 ^ 2 - q * (y 0).2 ^ 2 * s) (Icc 0 b) := by
      have hd : ∀ s ∈ Ioo 0 b, ∃ d ≤ 0, HasDerivAt (fun s => log (fourth (y s).1) + q / 2 * (y s).2 ^ 2 - q * (y 0).2 ^ 2 * s) d s := fun s hs => by
        obtain ⟨d, h1, h2⟩ := dS s hs
        have hp := fourth_pos (y s).1
        refine ⟨_, ?_, ((h1.log hp.ne').fun_add (((df s hs).fun_pow 2).const_mul (q / 2))).fun_sub ((hasDerivAt_id s).const_mul (q * (y 0).2 ^ 2))⟩
        have h3 : d / fourth (y s).1 ≤ q * ((exp (2 * (y s).1 0) ^ 2 + 1) * (y s).2 ^ 2) := by rwa [div_le_iff₀ hp]
        have h4 := mul_le_mul_of_nonneg_left (hφ s (Ioo_subset_Icc_self hs)) hq
        push_cast; linarith
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (((cS.log fun s _ => (fourth_pos _).ne').add (continuousOn_const.mul (cf.pow 2))).sub (by fun_prop)) (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Icc] at hs; obtain ⟨d, -, h1⟩ := hd s hs; exact h1.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs; obtain ⟨d, h0, h1⟩ := hd s hs; rw [h1.deriv]; exact h0
    have h1 := hm h0 hs hs.1
    simp only [mul_zero, sub_zero] at h1
    have h2 : 0 ≤ q / 2 * (y s).2 ^ 2 := by positivity
    have h3 : q * (y 0).2 ^ 2 * s ≤ q * (y 0).2 ^ 2 * T := mul_le_mul_of_nonneg_left (hs.2.trans hbT) (by positivity)
    unfold reach; linarith
  have hsq : ∀ s ∈ Icc 0 b, ∀ i, exp (2 * (y s).1 i) ^ 2 ≤ exp (reach q T (y 0)) := fun s hs i => by
    have h1 : fourth (y s).1 ≤ exp (reach q T (y 0)) := by rw [← Real.exp_log (fourth_pos (y s).1)]; exact Real.exp_le_exp.2 (hS s hs)
    refine le_trans ?_ h1
    have p : ∀ i, 0 ≤ exp (2 * (y s).1 i) ^ 2 := fun i => by positivity
    unfold fourth
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [p 0, p 1, p 2]
  have hup : ∀ s ∈ Icc 0 b, ∀ i, (y s).1 i ≤ |reach q T (y 0)| := fun s hs i => by
    have h1 := hsq s hs i
    rw [← Real.exp_nat_mul, Real.exp_le_exp] at h1
    push_cast at h1
    have h2 := le_abs_self (reach q T (y 0))
    have h3 := abs_nonneg (reach q T (y 0))
    linarith
  have hlow : ∀ s ∈ Icc 0 b, ∀ i, (y 0).1 i - drop q T (y 0) * T ≤ (y s).1 i := fun s hs i => by
    have hK : 0 ≤ drop q T (y 0) := by unfold drop; positivity
    have hm : MonotoneOn (fun s => (y s).1 i + drop q T (y 0) * s) (Icc 0 b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) ((cc i).add (by fun_prop)) (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Icc] at hs; exact ((dc s hs i).fun_add ((hasDerivAt_id s).const_mul (drop q T (y 0)))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have hs' := Ioo_subset_Icc_self hs
        have hdd : HasDerivAt (fun s => (y s).1 i + drop q T (y 0) * s) (wallForce (y s).1 i + side i * (q / 2 * (exp (2 * (y s).1 0) * (y s).2 ^ 2)) + drop q T (y 0) * 1) s := (dc s hs i).fun_add ((hasDerivAt_id s).const_mul (drop q T (y 0)))
        rw [hdd.deriv]
        have h1 := hsq s hs' i
        have h2 := hsq s hs' 0
        have h3 := hφ s hs'
        have hX := Real.exp_pos (2 * (y s).1 0)
        have h4 : exp (2 * (y s).1 0) ≤ exp (reach q T (y 0)) + 1 := by nlinarith [sq_nonneg (exp (2 * (y s).1 0) - 1)]
        have h5 : exp (2 * (y s).1 0) * (y s).2 ^ 2 ≤ (exp (reach q T (y 0)) + 1) * (y 0).2 ^ 2 := mul_le_mul h4 h3 (sq_nonneg _) (by positivity)
        have h6 : 0 ≤ exp (2 * (y s).1 0) * (y s).2 ^ 2 := by positivity
        have h7 : -(q / 2 * ((exp (reach q T (y 0)) + 1) * (y 0).2 ^ 2)) ≤ side i * (q / 2 * (exp (2 * (y s).1 0) * (y s).2 ^ 2)) := by
          have a1 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ q / 2 by positivity)
          have a2 : 0 ≤ q / 2 * (exp (2 * (y s).1 0) * (y s).2 ^ 2) := by positivity
          fin_cases i
          · show _ ≤ side 0 * _; rw [s0]; linarith
          · show _ ≤ side 1 * _; rw [s1]; linarith
          · show _ ≤ side 2 * _; rw [s2]; linarith
        have h8 : -(exp (reach q T (y 0))) ≤ wallForce (y s).1 i := by
          rw [wallForce, exp_four]
          have := sq_nonneg (exp (2 * (y s).1 (i + 1)) - exp (2 * (y s).1 (i + 2)))
          have := Real.exp_pos (reach q T (y 0))
          linarith
        simp only [mul_one]; unfold drop; linarith
    have h1 := hm h0 hs hs.1
    simp only [mul_zero, add_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left (hs.2.trans hbT) hK
    linarith
  intro s hs
  have hK : 0 ≤ drop q T (y 0) * T := mul_nonneg (by unfold drop; positivity) hT
  have hR : 0 ≤ |reach q T (y 0)| := abs_nonneg _
  have hn : 0 ≤ ‖y 0‖ := norm_nonneg _
  rw [Prod.norm_def, max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hup s hs i
    have h2 := hlow s hs i
    have h3 : |(y 0).1 i| ≤ ‖y 0‖ := (norm_le_pi_norm (y 0).1 i).trans (norm_fst_le _)
    have h4 := (abs_le.1 h3).1
    constructor <;> linarith
  · have h1 : |(y s).2| ≤ |(y 0).2| := sq_le_sq.1 (hφ s hs)
    have h2 : |(y 0).2| ≤ ‖y 0‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (y 0)
    rw [Real.norm_eq_abs]; linarith

/-! ## 2. The flow -/

/-- **From every start the flow runs for all time.** Any three sides, any field along the first, any coupling `q ≥ 0`. -/
theorem flow_from {q : ℝ} (hq : 0 ≤ q) (c₀ : Fin 3 → ℝ) (φ₀ : ℝ) : ∃ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), c 0 = c₀ ∧ φ 0 = φ₀ ∧ FieldFlow q c φ := by
  have hV := contDiff_flowLaw q
  obtain ⟨Γ, g0, gl, gd⟩ := global_backward (X := fun y => -flowLaw q y) hV.neg (y₀ := (c₀, φ₀)) fun T hT => by
    refine ⟨|reach q T (c₀, φ₀)| + ‖(c₀, φ₀)‖ + drop q T (c₀, φ₀) * T, fun a ha γ h0 hc hd t ht => ?_⟩
    have hneg : MapsTo (fun s : ℝ => -s) (Icc 0 (-a)) (Icc a 0) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := stays_bounded (T := T) (y := fun s => γ (-s)) hq (show 0 < -a by linarith [ha.2]) (by linarith [ha.1]) (hc.comp continuous_neg.continuousOn hneg) (fun s hs => by
      have h1 : HasDerivAt (fun s => γ (-s)) ((-1 : ℝ) • -flowLaw q (γ (-s))) s := (hd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s (hasDerivAt_neg s)
      exact h1.congr_deriv (by rw [neg_one_smul, neg_neg])) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [h0] using h
  obtain ⟨α, a0, ε, hε, ha⟩ := (hV.contDiffAt (x := (c₀, φ₀))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  let g : ℝ → (Fin 3 → ℝ) × ℝ := fun t => if 0 < t then Γ (-t) else α t
  have g00 : g 0 = (c₀, φ₀) := by simp [g, a0]
  have gp : ∀ t > 0, HasDerivAt g (flowLaw q (g t)) t := fun t ht => by
    have e : g =ᶠ[𝓝 t] fun t => Γ (-t) := by filter_upwards [lt_mem_nhds ht] with s hs using if_pos hs
    have h1 : HasDerivAt (fun t => Γ (-t)) ((-1 : ℝ) • -flowLaw q (Γ (-t))) t := (gd (-t) (by linarith)).scomp t (hasDerivAt_neg t)
    rw [e.eq_of_nhds]
    exact (h1.congr_deriv (by rw [neg_one_smul, neg_neg])).congr_of_eventuallyEq e
  have lim : Tendsto g (𝓝[>] 0) (𝓝 (c₀, φ₀)) := by
    have h1 : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht using mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 ht))
    refine (gl.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (if_pos ht).symm
  have gz : HasDerivAt g (flowLaw q (g 0)) 0 := by
    have hr : HasDerivWithinAt g (flowLaw q (c₀, φ₀)) (Ici 0) 0 := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 1) (fun t ht => (gp t ht.1).differentiableAt.differentiableWithinAt) ?_ (Ioo_mem_nhdsGT one_pos) ?_
      · rw [ContinuousWithinAt, g00]; exact lim.mono_left (nhdsWithin_mono _ fun t ht => ht.1)
      · refine ((hV.continuous.tendsto _).comp lim).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht using (gp t ht).deriv.symm
    have hl : HasDerivWithinAt g (flowLaw q (c₀, φ₀)) (Iic 0) 0 := by
      have h1 := (ha 0 ⟨by linarith, by linarith⟩).hasDerivWithinAt (s := Iic 0)
      rw [a0] at h1
      exact h1.congr (fun t ht => if_neg (not_lt.2 ht)) (if_neg (lt_irrefl _))
    have := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    rwa [g00]
  have gall : ∀ t ≥ 0, HasDerivAt g (flowLaw q (g t)) t := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h]; exact gz
    · exact gp t h
  exact ⟨fun t => (g t).1, fun t => (g t).2, congrArg Prod.fst g00, congrArg Prod.snd g00, ⟨fun t ht i => hasDerivAt_pi.1 (gall t ht).fst i, fun t ht => (gall t ht).snd⟩⟩

/-- **And only one.** -/
theorem flow_unique {q : ℝ} {c c' : ℝ → Fin 3 → ℝ} {φ φ' : ℝ → ℝ} (h : FieldFlow q c φ) (h' : FieldFlow q c' φ') (h0 : c 0 = c' 0) (h1 : φ 0 = φ' 0) : ∀ t ≥ 0, c t = c' t ∧ φ t = φ' t := by
  intro t ht
  have d : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → ∀ s ≥ 0, HasDerivAt (fun s => (c s, φ s)) (flowLaw q (c s, φ s)) s := fun h s hs => (hasDerivAt_pi.2 (h.sides s hs)).prodMk (h.field s hs)
  have cont : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → ContinuousOn (fun s => (c s, φ s)) (Icc 0 t) := fun h s hs => (d h s hs.1).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont h)
  obtain ⟨R', hR'⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont h')
  set r := max R R' with hr
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K (flowLaw q) (Metric.closedBall 0 r) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin 3 → ℝ) × ℝ) r).exists_bound_of_continuousOn ((contDiff_flowLaw q).continuous_fderiv one_ne_zero).continuousOn
    refine ⟨Real.toNNReal C, (convex_closedBall (0 : (Fin 3 → ℝ) × ℝ) r).lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => ((contDiff_flowLaw q).differentiable one_ne_zero) x) fun x hx => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC x hx).trans (Real.le_coe_toNNReal C)
  have e := ODE_solution_unique_of_mem_Icc_right (v := fun _ => flowLaw q) (s := fun _ => Metric.closedBall 0 r) (K := K) (a := 0) (b := t) (fun _ _ => hK)
    (cont h) (fun s hs => (d h s hs.1).hasDerivWithinAt) (fun s hs => mem_closedBall_zero_iff.2 ((hR s ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)))
    (cont h') (fun s hs => (d h' s hs.1).hasDerivWithinAt) (fun s hs => mem_closedBall_zero_iff.2 ((hR' s ⟨hs.1, hs.2.le⟩).trans (le_max_right _ _))) (by simp only [h0, h1]) (right_mem_Icc.2 ht)
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **Every round universe with a field**: whatever its size `e^{a}` and the field `φ₀`, it has a flow for all time, and it comes back to round exactly when `q φ₀² < e^{2a}`. -/
theorem every_round_start {q : ℝ} (hq : 0 ≤ q) (a φ₀ : ℝ) : ∃ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), (c 0 = fun _ => a) ∧ φ 0 = φ₀ ∧ FieldFlow q c φ ∧ (Tendsto (fun t => aniso (c t)) atTop (𝓝 0) ↔ q * φ₀ ^ 2 < exp (2 * a)) := by
  obtain ⟨c, φ, h0, h1, h⟩ := flow_from hq (fun _ => a) φ₀
  refine ⟨c, φ, h0, h1, h, ?_⟩
  rw [round_again_iff h hq ⟨by rw [h0], by rw [h0]⟩, h0, h1]

end RH.MatterFlow

end

#print axioms RH.MatterFlow.heron
#print axioms RH.MatterFlow.stays_bounded
#print axioms RH.MatterFlow.flow_from
#print axioms RH.MatterFlow.flow_unique
#print axioms RH.MatterFlow.every_round_start
