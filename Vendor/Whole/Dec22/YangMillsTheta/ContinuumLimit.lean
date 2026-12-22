import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The continuum limit of the SU(2) lattice Yang–Mills torus is a theta series

`W_k(x) = decayRatio k (x/2)` is the spin-`k/2` Wilson weight at lattice coupling `x` (Schultz's `β`), and
`RH.MigdalJoin.migdal_torus` writes the lattice torus with product Haar measure as `Z/Z_β^A = Σ_k W_k(β)^A`.

* **The weak-coupling rate** (`tendsto_weight`): `x (1 − W_k(x)) → k(k + 2)/2`, the quadratic Casimir. The case `k = 1`
  (`tendsto_gap`, limit `3/2`) comes from the Riccati equation of `W_1`; the rest from the Bessel recursion.
* **The continuum limit** (`tendsto_torus`): when `β → ∞` and the number of plaquettes `A` has `A/(2β) → t > 0`,
  `Z/Z_β^A → Σ_k e^{−k(k+2)t}`; with the 't Hooft twist, `Σ_k (−1)^k e^{−k(k+2)t}` (`tendsto_torus_twisted`).

On the proof path: the limit is the theta series whose Mellin transform in the area is `Γ(s) ζ(2s)`
(`RH.YangMillsTheta.mellin_ymTorus`), which joins the lattice gauge theory's own partition function to `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YangMillsTheta

open Real Filter Topology RH.ClassGaugeBridge RH.WilsonBessel RH.WilsonEdgeODE RH.WilsonTorus RH.MigdalJoin

/-- The spin-`k/2` Wilson weight at lattice coupling `x`. -/
def weight (k : ℕ) (x : ℝ) : ℝ := decayRatio k (x / 2)

theorem weight_eq (k : ℕ) {x : ℝ} (hx : 0 < x) : weight k x = bJ (k + 1) x / bJ 1 x := by
  unfold weight
  rw [decayRatio_eq k (half_pos hx), show 2 * (x / 2) = x by ring]

theorem weight_zero {x : ℝ} (hx : 0 < x) : weight 0 x = 1 := decayRatio_zero_eq (half_pos hx)

theorem weight_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < weight k x := decayRatio_pos k (half_pos hx)

theorem weight_one {x : ℝ} (hx : 0 < x) : weight 1 x = mR x := by
  show r1 (x / 2) = mR x
  rw [r1_eq_mR (half_pos hx), show 2 * (x / 2) = x by ring]

theorem weight_le_pow (k : ℕ) {x : ℝ} (hx : 0 < x) : weight k x ≤ weight 1 x ^ k := wilson_le_pow (half_pos hx) k

/-- The Bessel recursion on the weights. -/
theorem weight_rec (k : ℕ) {x : ℝ} (hx : 0 < x) :
    x * (weight k x - weight (k + 2) x) = 2 * ((k : ℝ) + 2) * weight (k + 1) x := by
  have h := bJ_rec (k + 1) x
  have h1 := (bJ_pos 1 hx).ne'
  rw [weight_eq k hx, weight_eq (k + 1) hx, weight_eq (k + 2) hx]
  push_cast at h
  field_simp
  linear_combination h

/-- `x (1 − W_1(x)) ≤ 2`, from `W_2 ≤ W_1²`. -/
theorem gap_le_two {x : ℝ} (hx : 0 < x) : x * (1 - mR x) ≤ 2 := by
  have h2 := weight_le_pow 2 hx
  have hr := weight_rec 0 hx
  rw [weight_zero hx] at hr
  norm_num at hr
  rw [weight_one hx] at h2 hr
  have hm0 := mR_pos hx
  have hm1 := mR_lt_one hx
  have h3 : x * (1 - mR x) * (1 + mR x) ≤ 4 * mR x := by nlinarith
  have h4 : x * (1 - mR x) * (1 + mR x) ≤ 2 * (1 + mR x) := by linarith
  exact le_of_mul_le_mul_right h4 (by linarith)

/-- `3 W_1/(1 + W_1) ≤ x (1 − W_1)`, from `W_1' ≥ 0`. -/
theorem le_gap {x : ℝ} (hx : 0 < x) : 3 * mR x / (1 + mR x) ≤ x * (1 - mR x) := by
  have hp := pX_nonneg hx
  have hm0 := mR_pos hx
  unfold pX at hp
  have h : 0 ≤ x * (1 - mR x ^ 2 - 3 * mR x / x) := mul_nonneg hx.le hp
  have e : x * (1 - mR x ^ 2 - 3 * mR x / x) = x * (1 - mR x) * (1 + mR x) - 3 * mR x := by
    field_simp
    ring
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `e^{2x} (x (1 − W_1(x)) − 3/2)` is decreasing: its derivative is `e^{2x} (1 − W_1)(x(1 − W_1) − 2)`. -/
theorem gap_antitone : AntitoneOn (fun x => exp (2 * x) * (x * (1 - mR x) - 3 / 2)) (Set.Ici 1) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => exp (2 * x) * (x * (1 - mR x) - 3 / 2))
      (exp (2 * x) * ((1 - mR x) * (x * (1 - mR x) - 2))) x := by
    intro x hx
    have he : HasDerivAt (fun x : ℝ => exp (2 * x)) (exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).exp
    have hm : HasDerivAt (fun x => x * (1 - mR x) - 3 / 2) (1 * (1 - mR x) + x * (0 - pX x)) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_mR hx))).sub_const _
    refine (he.mul hm).congr_deriv ?_
    unfold pX
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hd x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    exact (hd x (lt_trans one_pos hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans one_pos hx
    rw [(hd x hx0).deriv]
    have h1 := gap_le_two hx0
    have h2 := mR_lt_one hx0
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

theorem tendsto_mR : Tendsto mR atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 - 2 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := gap_le_two hx
    have h2 : 1 - mR x ≤ 2 / x := by rw [le_div_iff₀ hx]; linarith
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx using (mR_lt_one hx).le

/-- **The mass-gap rate of the fundamental weight**: `x (1 − W_1(x)) → 3/2`. -/
theorem tendsto_gap : Tendsto (fun x => x * (1 - mR x)) atTop (𝓝 (3 / 2)) := by
  have hl : Tendsto (fun x => 3 * mR x / (1 + mR x)) atTop (𝓝 (3 / 2)) := by
    have := (tendsto_mR.const_mul 3).div (tendsto_mR.const_add 1) (by norm_num)
    have e : (3 / 2 : ℝ) = 3 * 1 / (1 + 1) := by norm_num
    rw [e]
    exact this
  have hu : Tendsto (fun x : ℝ => 3 / 2 + exp (2 - 2 * x) / 2) atTop (𝓝 (3 / 2)) := by
    have h1 : Tendsto (fun x : ℝ => 2 - 2 * x) atTop atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [eventually_ge_atTop ((2 - b) / 2)] with x hx
      linarith
    simpa using ((tendsto_exp_atBot.comp h1).div_const 2).const_add (3 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using le_gap hx
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h := gap_antitone (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    have h1 := gap_le_two one_pos
    have hE := exp_pos (2 * x)
    have e : exp (2 - 2 * x) = exp (2 * 1) / exp (2 * x) := by rw [← exp_sub]; norm_num
    rw [e]
    have h2 : exp (2 * x) * (x * (1 - mR x) - 3 / 2) ≤ exp (2 * 1) * (1 / 2) :=
      h.trans (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)
    have h3 : x * (1 - mR x) - 3 / 2 ≤ exp (2 * 1) * (1 / 2) / exp (2 * x) := by
      rw [le_div_iff₀ hE]; linarith
    have h4 : exp (2 * 1) * (1 / 2) / exp (2 * x) = exp (2 * 1) / exp (2 * x) / 2 := by ring
    linarith

theorem tendsto_one_of_rate {f : ℝ → ℝ} {c : ℝ} (h : Tendsto (fun x => x * (1 - f x)) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 1) := by
  have h1 : Tendsto (fun x => 1 - x * (1 - f x) / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h.div_atTop tendsto_id)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp
  ring

/-- **The weak-coupling rate of every weight is its Casimir**: `x (1 − W_k(x)) → k(k + 2)/2`. -/
theorem tendsto_weight : ∀ k : ℕ, Tendsto (fun x => x * (1 - weight k x)) atTop (𝓝 ((k : ℝ) * (k + 2) / 2))
  | 0 => by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_ |>.trans_eq ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [weight_zero hx]; ring
    · norm_num
  | 1 => by
    have h := tendsto_gap
    have e : ((1 : ℕ) : ℝ) * ((1 : ℕ) + 2) / 2 = 3 / 2 := by norm_num
    rw [e]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [weight_one hx]
  | k + 2 => by
    have h0 := tendsto_weight k
    have h1 := tendsto_one_of_rate (tendsto_weight (k + 1))
    have h := h0.add (h1.const_mul (2 * ((k : ℝ) + 2)))
    have e : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) + 2) / 2 = (k : ℝ) * (k + 2) / 2 + 2 * ((k : ℝ) + 2) * 1 := by
      push_cast; ring
    rw [e]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hr := weight_rec k hx
    linear_combination -hr

/-! ## The continuum limit -/

section Limit

variable {ι : Type*} {l : Filter ι} {b : ι → ℝ} {A : ι → ℕ} {t : ℝ}

/-- Each weight, raised to the area, converges to the heat-kernel weight of its Casimir. -/
theorem tendsto_weight_pow (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (A i : ℝ) / (2 * b i)) l (𝓝 t)) (k : ℕ) :
    Tendsto (fun i => weight k (b i) ^ A i) l (𝓝 (exp (-((k : ℝ) * (k + 2)) * t))) := by
  have hr := (tendsto_weight k).comp hb
  have h1 := (tendsto_one_of_rate (tendsto_weight k)).comp hb
  have hpos : ∀ᶠ i in l, 0 < b i := hb.eventually_gt_atTop 0
  have hu : Tendsto (fun i => (A i : ℝ) * (weight k (b i) - 1)) l (𝓝 (-((k : ℝ) * (k + 2)) * t)) := by
    have h := (hA.mul hr).const_mul (-2)
    have e : -((k : ℝ) * (k + 2)) * t = -2 * (t * ((k : ℝ) * (k + 2) / 2)) := by ring
    rw [e]
    refine h.congr' ?_
    filter_upwards [hpos] with i hi
    simp only [Function.comp]
    field_simp
    ring
  have hl : Tendsto (fun i => (A i : ℝ) * (weight k (b i) - 1) / weight k (b i)) l (𝓝 (-((k : ℝ) * (k + 2)) * t)) := by
    have h := hu.div h1 one_ne_zero
    rw [div_one] at h
    exact h
  have hlog : Tendsto (fun i => (A i : ℝ) * log (weight k (b i))) l (𝓝 (-((k : ℝ) * (k + 2)) * t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hpos] with i hi
      have hw := weight_pos k hi
      have h := one_sub_inv_le_log_of_pos hw
      have e : (A i : ℝ) * (weight k (b i) - 1) / weight k (b i) = (A i : ℝ) * (1 - (weight k (b i))⁻¹) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    · filter_upwards [hpos] with i hi
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (weight_pos k hi)) (Nat.cast_nonneg _)
  refine ((continuous_exp.tendsto _).comp hlog).congr' ?_
  filter_upwards [hpos] with i hi
  simp only [Function.comp]
  rw [← log_pow, exp_log (pow_pos (weight_pos k hi) _)]

/-- The limit may be taken inside the sum over representations, with any signs of modulus at most one. -/
theorem tendsto_tsum_weight (ht : 0 < t) (hb : Tendsto b l atTop)
    (hA : Tendsto (fun i => (A i : ℝ) / (2 * b i)) l (𝓝 t)) (ε : ℕ → ℝ) (hε : ∀ k, |ε k| ≤ 1) :
    Tendsto (fun i => ∑' k, ε k * weight k (b i) ^ A i) l (𝓝 (∑' k : ℕ, ε k * exp (-((k : ℝ) * (k + 2)) * t))) := by
  have hq1 : exp (-t) < 1 := by rw [exp_lt_one_iff]; linarith
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => exp (-t) ^ k)
    (summable_geometric_of_lt_one (exp_pos _).le hq1) (fun k => (tendsto_weight_pow hb hA k).const_mul (ε k)) ?_
  have h1 := tendsto_weight_pow hb hA 1
  have hlt : exp (-(((1 : ℕ) : ℝ) * ((1 : ℕ) + 2)) * t) < exp (-t) := by
    rw [exp_lt_exp]; push_cast; linarith
  filter_upwards [h1.eventually_lt_const hlt, hb.eventually_gt_atTop 0] with i hi hbi k
  have hw := (weight_pos k hbi).le
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw _)]
  calc |ε k| * weight k (b i) ^ A i ≤ 1 * (weight 1 (b i) ^ k) ^ A i :=
        mul_le_mul (hε k) (pow_le_pow_left₀ hw (weight_le_pow k hbi) _) (pow_nonneg hw _) one_pos.le
    _ = (weight 1 (b i) ^ A i) ^ k := by rw [one_mul, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ exp (-t) ^ k := pow_le_pow_left₀ (pow_nonneg (weight_pos 1 hbi).le _) hi.le _

end Limit

/-- **The continuum SU(2) Yang–Mills torus** at area `t`: the sum over spins `k/2` of the heat-kernel weight
`e^{−k(k+2)t}`. -/
def ymTorus (t : ℝ) : ℝ := ∑' k : ℕ, exp (-((k : ℝ) * (k + 2)) * t)

/-- The continuum torus with one unit of 't Hooft flux. -/
def ymTorusTwisted (t : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * exp (-((k : ℝ) * (k + 2)) * t)

/-- **The continuum limit of the SU(2) lattice Yang–Mills torus.** Along any lattices of sides `m + 1`, `n + 1` whose
coupling `β → ∞` with `(m + 1)(n + 1)/(2β) → t > 0`, the partition function on product Haar measure, divided by the
one-plaquette `Z_β` per plaquette, converges to `ymTorus t`. -/
theorem tendsto_torus {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => YMCentre.Toy2D.torusZ (m i) (n i) (b i) 0 /
      YMCentre.Toy2D.Zβ (b i) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorus t)) := by
  have h := tendsto_tsum_weight ht hb hA (fun _ => 1) (fun _ => by norm_num)
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with i hi
  rw [migdal_torus hi]
  rfl

/-- **The continuum limit in the twisted sector.** -/
theorem tendsto_torus_twisted {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => YMCentre.Toy2D.torusZ (m i) (n i) (b i) 1 /
      YMCentre.Toy2D.Zβ (b i) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorusTwisted t)) := by
  have h := tendsto_tsum_weight ht hb hA (fun k => (-1) ^ k) (fun k => by simp)
  refine h.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with i hi
  exact (migdal_torus_twisted hi (m i) (n i)).tsum_eq

end RH.YangMillsTheta
