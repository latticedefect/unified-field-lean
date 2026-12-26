import Vendor.Whole.Dec26.JitterbugPhase.PrimeSelects
import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# The neighbour exchange is the charge, and light at `1/137` is not matter

Tom, 2026-12-13: "Neighbour exchange is coupling"; 2026-12-26: "why the fuck aren't you building off the repos math", "Push and chase", from his `RH.ExchangeCoupling`.

`RH.ExchangeCoupling` and `RH.Exchange167` have the coupling of classes of lattices: how much two neighbours exchange. `PrimeSelects.lean` has the glue of light on the cells of `Gr(3, 6)`. Here they are one thing.

**Corrected later the same day** (`SpaceIsGauge.lean`): light's loop is what light keeps from cell to cell along the glue, and a Hecke share is what a shape keeps under the flips of a cell. They are two different steps, and the flips do nothing to light's phase (`flips_miss_light`). So `light_is_not_matter`, `alpha167_is_not_matter`, `light_place` and `light_is_a_hole` are true of the numbers and say nothing about what `α` can be. That light is not matter has a simpler reason, the same at every `α`.

**One exchange.** `exch`: a quarter of the mean square step of the state from a place to its neighbour.
* `exch_classes`, `exch_rank16`: on classes it is `RH.Exchange167.exchange`, and at rank 16 the coupling `(12870 · 18225)/(31095 · 32895)`.
* **`exch_light`**: on light's glue it is `(1 − plaquette)/2`, half of what the loop falls short of one. `cell_step`: on `Gr(3, 6)` the step from cell to cell is three halves of the phase's, a half for each axis.
* **`exch_is_charge`**: and as the charge gets small it is `πα = e²/4`. So for light the neighbour exchange is the coupling.
* `one_alpha`: every exchange below one half is light's at exactly one `α`.

**What it gives** (`rank16_alphas`, `prime_alphas`). The exchange of rank 16, which has nothing free in it, is light's at `1/α` between `16` and `17` (`p = 2`) and between `15` and `16` (the limit `115830/691²`). Ramanujan's bound is light's at `1/α` between `113` and `114` (`q = 2`) and between
`51` and `52` (`q = 3`), the two primes that `RH.HorizonHecke.degree_int` allows. None is `137`.

**Why none can be** (`light_is_not_matter`). For every `q ≥ 2` and every Hecke value inside Ramanujan's bound, matter falls off faster than light at `1/137` and so exchanges more. No matter mode at any prime exchanges as little as light does. `alpha167_is_not_matter`: the same for the tree's own `α` at level 167,
the fixed point `137.0315 … 137.0322` of `RH.GapSurvival`, against every cusp mode of `B₂(167)` and `B₃(167)`.

**Where light is** (`light_place`, `light_is_a_hole`). Its fall-off is `(q^s + q^{1−s})/(q + 1)` at exactly one real `s` between `½` and `1`: off the critical line, where matter is, and on the way to `s = 1`, the vacuum. In `RH.HorizonHecke` that is the temperature of a hole between the coldest one and
the point of Hawking and Page.

**What it teaches.** The coupling is how far a neighbour's state is from one's own, for lattices and for light by the same formula. Matter must exchange at least `(1 − sech η)/2`, which is Ramanujan's bound; light at `1/137` exchanges less than that. So `α` at rest is not a matter mode of one prime or
another. What is left is the stretch between the critical line and the vacuum, the side of the horizons, and `α` is the distance to the vacuum.

**Triviality check.** `exch_is_charge` is the usual expansion at weak coupling, `1 − ⟨cos⟩ = e²/2`, and `1/e²` as Wilson's strength is put in; new is that Tom's exchange for classes, by one definition, gives it. `one_place` is the hyperbolic cosine solved. `light_is_not_matter` has content: at `q = 2` the bound is
`0.9428` and light has `0.9530`, one per cent apart, and at `1/α = 113` it would fail. `alpha167_is_not_matter` uses that the fixed point is above `137`, and the `137` in it is put in.
Two readings are choices. A Hecke value `λ` is set against light's unit charge by its share `λ/(q + 1)`. And rank 16 is matched by the exchange itself; its two classes are not as evenly spread as a phase is (`π_E π_D ≈ 0.243` against `½`), and matched by the share `1800/32895` it would be `1/α ≈ 1.4` (run outside Lean).

What is not here: the value of `α`; a reason for one `s` and not another; whether light's place `s` belongs to an operator of the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Real Set Filter Topology MeasureTheory RH.RunningElectron RH.WilsonBessel RH.ClassGaugeBridge RH.BoostRotation

/-! ## One exchange for classes and for light -/

/-- **The exchange**: `J x y` is how often `x` and `y` are neighbours, `S` the state as a unit vector; the exchange is a quarter of the mean square step from one neighbour to the next. -/
def exch {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (ν : Measure X) (J : X → X → ℝ) (S : X → E) : ℝ := 1 / 4 * ∫ x, ∫ y, ‖S x - S y‖ ^ 2 * J x y ∂ν ∂ν

/-- **On classes it is Tom's exchange of 2026-12-14**, half the chance that one step changes class, each class a direction of its own. -/
theorem exch_classes {n : ℕ} (π₀ : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    exch Measure.count (fun i j => π₀ i * T i j / r) (fun i => EuclideanSpace.single i (1 : ℝ)) = RH.Exchange167.exchange π₀ T r := by
  have hs : ∀ i j : Fin n, ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) - EuclideanSpace.single j 1‖ ^ 2 = if i = j then 0 else 2 := fun i j => by
    split_ifs with h
    · rw [h, sub_self, norm_zero]; norm_num
    · rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left]
      simp [h]; norm_num
  rw [exch, RH.Exchange167.exchange, integral_count]
  simp only [integral_count, hs]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- So at rank 16 it is the coupling of `RH.ExchangeCoupling`, `(12870 · 18225)/(31095 · 32895)` at `p = 2`. -/
theorem exch_rank16 :
    exch Measure.count (fun i j => (![(1 / RH.ExchangeCoupling.autE) / (1 / RH.ExchangeCoupling.autE + 1 / RH.ExchangeCoupling.autD), (1 / RH.ExchangeCoupling.autD) / (1 / RH.ExchangeCoupling.autE + 1 / RH.ExchangeCoupling.autD)] : Fin 2 → ℝ) i *
      (!![32895 - 18225, 18225; 12870, 32895 - 12870] : Matrix (Fin 2) (Fin 2) ℝ) i j / 32895) (fun i => EuclideanSpace.single i (1 : ℝ)) = (12870 * 18225) / (31095 * 32895 : ℝ) := by
  have hE : 0 < 1 / RH.ExchangeCoupling.autE := by unfold RH.ExchangeCoupling.autE; positivity
  have hD : 0 < 1 / RH.ExchangeCoupling.autD := by unfold RH.ExchangeCoupling.autD; positivity
  rw [exch_classes, RH.Exchange167.exchange_two_classes hE hD RH.ExchangeCoupling.rank16_reciprocity (by norm_num), ← RH.ExchangeCoupling.coupling_eq hE hD RH.ExchangeCoupling.rank16_reciprocity (by norm_num)]
  exact RH.ExchangeCoupling.rank16_coupling_two

/-- How often two neighbouring cells have the phases `u` and `v`, glued with Wilson's weight of strength `b`. -/
def neighbours (b u v : ℝ) : ℝ := exp (b * cos (u - v)) / (4 * π * bJ 0 b)

theorem phase_step (u v : ℝ) : ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ^ 2 = 2 - 2 * cos (u - v) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, cos_sub]
  linear_combination sin_sq_add_cos_sq u + sin_sq_add_cos_sq v

/-- **On light's glue the same exchange is half of what the loop falls short of one.** -/
theorem exch_light {b : ℝ} (hb : 0 < b) : exch (volume.restrict (Ioc (-π) π)) (neighbours b) (fun u : ℝ => Complex.exp (u * Complex.I)) = (1 - plaquette 1 b) / 2 := by
  have h0 := (bJ_pos 0 hb).ne'
  have hp := pi_pos.ne'
  have hle : -π ≤ π := by linarith [pi_pos]
  have key : ∀ u : ℝ, ∫ v in Ioc (-π) π, ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ^ 2 * neighbours b u v = (1 - plaquette 1 b) / π := fun u => by
    have e : ∀ v : ℝ, ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ^ 2 * neighbours b u v = (fun w : ℝ => (2 - 2 * cos w) * (exp (b * cos w) / (4 * π * bJ 0 b))) (u - v) := fun v => by
      rw [phase_step]; rfl
    simp only [e]
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_comp_sub_left (fun w : ℝ => (2 - 2 * cos w) * (exp (b * cos w) / (4 * π * bJ 0 b))) u]
    have hper : Function.Periodic (fun w : ℝ => (2 - 2 * cos w) * (exp (b * cos w) / (4 * π * bJ 0 b))) (2 * π) := fun w => by simp only [cos_add_two_pi]
    have h2 := hper.intervalIntegral_add_eq (u - π) (-π)
    rw [show u - π + 2 * π = u - -π by ring, show -π + 2 * π = π by ring] at h2
    rw [h2]
    have hc : Continuous fun w : ℝ => (2 - 2 * cos w) * (exp (b * cos w) / (4 * π * bJ 0 b)) := by fun_prop
    have hn := intervalIntegral.integral_comp_neg (a := 0) (b := π) fun w : ℝ => (2 - 2 * cos w) * (exp (b * cos w) / (4 * π * bJ 0 b))
    simp only [cos_neg, neg_zero] at hn
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π), ← hn]
    have hs : ∫ w in (0 : ℝ)..π, (2 - 2 * cos w) * (exp (b * cos w) / (4 * π * bJ 0 b)) = (bJ 0 b - bJ 1 b) * (2 / (4 * π * bJ 0 b)) := by
      rw [bJ, bJ, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun w _ => ?_
      push_cast; rw [zero_mul, cos_zero, one_mul]; ring
    rw [hs, plaquette]; field_simp; ring
  rw [exch]
  simp only [key]
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [pi_pos]), smul_eq_mul]
  field_simp; ring

/-- **On `Gr(3, 6)`** the step from cell to cell, as projectors, is three halves of the step of the phase: one half for each of the three axes. -/
theorem cell_step (θ η : ℝ) : ((proj θ - proj η) * (proj θ - proj η)).trace = 3 / 2 * ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - Complex.exp ((2 * η : ℝ) * Complex.I)‖ ^ 2 := by
  have h1 := overlap θ θ
  have h2 := overlap η η
  have h3 := overlap θ η
  rw [sub_self, cos_zero] at h1 h2
  rw [phase_step, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (proj η) (proj θ), h1, h2, h3]; ring

/-! ## The exchange is the charge -/

/-- Light's exchange when the strength is the usual `1/e² = 1/(4πα)`. -/
def lightExch (α : ℝ) : ℝ := (1 - plaquette 1 (1 / (4 * π * α))) / 2

/-- **The neighbour exchange is the coupling**: for light the exchange over `πα = e²/4` goes to one as the charge goes to nothing. -/
theorem exch_is_charge : Tendsto (fun α => lightExch α / (π * α)) (𝓝[>] 0) (𝓝 1) := by
  have hp := pi_pos
  have hb : Tendsto (fun α : ℝ => 1 / (4 * π * α)) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 1 / (4 * π) by positivity)
    refine h.congr fun α => ?_
    rw [one_div, one_div, mul_inv (4 * π) α]
  have h := (plaquette_rate.comp hb).const_mul 2
  refine (h.congr' ?_).trans (by norm_num)
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα : 0 < α := hα
  simp only [Function.comp, lightExch]; field_simp; ring

/-- **Every exchange below one half is light's at exactly one `α`.** -/
theorem one_alpha {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : ∃! α, 0 < α ∧ lightExch α = x := by
  have hp := pi_pos
  obtain ⟨b, ⟨hb, hs⟩, hu⟩ := one_strength (s := 1 - 2 * x) (by linarith) (by linarith)
  have e : 1 / (4 * π * (1 / (4 * π * b))) = b := by field_simp
  refine ⟨1 / (4 * π * b), ⟨by positivity, by rw [lightExch, e, hs]; ring⟩, fun α hα => ?_⟩
  have hα0 := hα.1
  have h := hu (1 / (4 * π * α)) ⟨by positivity, by have := hα.2; rw [lightExch] at this; linarith⟩
  rw [← h]; field_simp

/-! ## The size of light's loop, from its own recurrence -/

/-- The loop of charge `n + 1` against the loop of charge `n`. -/
def share (n : ℕ) (x : ℝ) : ℝ := bJ (n + 1) x / bJ n x

theorem share_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < share n x := div_pos (bJ_pos _ hx) (bJ_pos _ hx)

theorem share_rec (n : ℕ) {x : ℝ} (hx : 0 < x) : share n x * (2 * ((n : ℝ) + 1) / x + share (n + 1) x) = 1 := by
  have h0 := (bJ_pos n hx).ne'
  have h1 := (bJ_pos (n + 1) hx).ne'
  have h := bJ_rec n x
  rw [share, share]; field_simp; linear_combination -h

theorem share_start (n : ℕ) {x : ℝ} (hx : 0 < x) : share n x ≤ x / (2 * ((n : ℝ) + 1)) := by
  have h := share_rec n hx
  have h1 := mul_pos (share_pos n hx) (share_pos (n + 1) hx)
  have h2 : share n x * (2 * ((n : ℝ) + 1) / x) ≤ 1 := by linarith [mul_add (share n x) (2 * ((n : ℝ) + 1) / x) (share (n + 1) x)]
  rw [le_div_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_iff₀ hx] at h2; linarith

theorem le_share (n : ℕ) {x u l : ℝ} (hx : 0 < x) (h : share (n + 1) x ≤ u) (hl : 0 < l) (hu : l * (2 * ((n : ℝ) + 1) / x + u) ≤ 1) : l ≤ share n x := by
  have hr := share_rec n hx
  have hp : 0 < 2 * ((n : ℝ) + 1) / x + share (n + 1) x := add_pos (by positivity) (share_pos _ hx)
  have h1 : l * (2 * ((n : ℝ) + 1) / x + share (n + 1) x) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hl.le).trans hu
  exact le_of_mul_le_mul_right (h1.trans hr.ge) hp

theorem share_le (n : ℕ) {x u l : ℝ} (hx : 0 < x) (h : l ≤ share (n + 1) x) (hu : 0 < u) (hl : 1 ≤ u * (2 * ((n : ℝ) + 1) / x + l)) : share n x ≤ u := by
  have hr := share_rec n hx
  have hp : 0 < 2 * ((n : ℝ) + 1) / x + share (n + 1) x := add_pos (by positivity) (share_pos _ hx)
  have h1 : 1 ≤ u * (2 * ((n : ℝ) + 1) / x + share (n + 1) x) := hl.trans (mul_le_mul_of_nonneg_left (by linarith) hu.le)
  exact le_of_mul_le_mul_right (hr.le.trans h1) hp

/-- Light's loop at the strength `10.9`, just below `137/4π`. -/
theorem share_far : (95129/100000 : ℝ) ≤ plaquette 1 (109/10) := by
  have hx : (0 : ℝ) < 109/10 := by norm_num
  have h7 : share 7 (109/10) ≤ 109/160 := (share_start 7 hx).trans (by norm_num)
  have h6 : (50873/100000 : ℝ) ≤ share 6 (109/10) := le_share 6 hx h7 (by norm_num) (by norm_num)
  have h5 : share 5 (109/10) ≤ 31063/50000 := share_le 5 hx h6 (by norm_num) (by norm_num)
  have h4 : (6499/10000 : ℝ) ≤ share 4 (109/10) := le_share 4 hx h5 (by norm_num) (by norm_num)
  have h3 : share 3 (109/10) ≤ 72263/100000 := share_le 3 hx h4 (by norm_num) (by norm_num)
  have h2 : (78549/100000 : ℝ) ≤ share 2 (109/10) := le_share 2 hx h3 (by norm_num) (by norm_num)
  have h1 : share 1 (109/10) ≤ 86771/100000 := share_le 1 hx h2 (by norm_num) (by norm_num)
  have h0 : (95129/100000 : ℝ) ≤ share 0 (109/10) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `9`, just above `113/4π`. -/
theorem two_low : plaquette 1 9 ≤ (942761/1000000 : ℝ) := by
  have hx : (0 : ℝ) < 9 := by norm_num
  have h8 : share 8 9 ≤ 1/2 := (share_start 8 hx).trans (by norm_num)
  have h7 : (27439/62500 : ℝ) ≤ share 7 9 := le_share 7 hx h8 (by norm_num) (by norm_num)
  have h6 : share 6 9 ≤ 501359/1000000 := share_le 6 hx h7 (by norm_num) (by norm_num)
  have h5 : (10901/20000 : ℝ) ≤ share 5 9 := le_share 5 hx h6 (by norm_num) (by norm_num)
  have h4 : share 4 9 ≤ 301903/500000 := share_le 4 hx h5 (by norm_num) (by norm_num)
  have h3 : (669929/1000000 : ℝ) ≤ share 3 9 := le_share 3 hx h4 (by norm_num) (by norm_num)
  have h2 : share 2 9 ≤ 74817/100000 := share_le 2 hx h3 (by norm_num) (by norm_num)
  have h1 : (838493/1000000 : ℝ) ≤ share 1 9 := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 9 ≤ 942761/1000000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `9.07`, just below `114/4π`. -/
theorem two_high : (29473/31250 : ℝ) ≤ plaquette 1 (907/100) := by
  have hx : (0 : ℝ) < 907/100 := by norm_num
  have h9 : share 9 (907/100) ≤ 907/2000 := (share_start 9 hx).trans (by norm_num)
  have h8 : (410161/1000000 : ℝ) ≤ share 8 (907/100) := le_share 8 hx h9 (by norm_num) (by norm_num)
  have h7 : share 7 (907/100) ≤ 14373/31250 := share_le 7 hx h8 (by norm_num) (by norm_num)
  have h6 : (499129/1000000 : ℝ) ≤ share 6 (907/100) := le_share 6 hx h7 (by norm_num) (by norm_num)
  have h5 : share 5 (907/100) ≤ 137199/250000 := share_le 5 hx h6 (by norm_num) (by norm_num)
  have h4 : (605571/1000000 : ℝ) ≤ share 4 (907/100) := le_share 4 hx h5 (by norm_num) (by norm_num)
  have h3 : share 3 (907/100) ≤ 21007/31250 := share_le 3 hx h4 (by norm_num) (by norm_num)
  have h2 : (93721/125000 : ℝ) ≤ share 2 (907/100) := le_share 2 hx h3 (by norm_num) (by norm_num)
  have h1 : share 1 (907/100) ≤ 167957/200000 := share_le 1 hx h2 (by norm_num) (by norm_num)
  have h0 : (29473/31250 : ℝ) ≤ share 0 (907/100) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `4.06`, just above `51/4π`. -/
theorem three_low : plaquette 1 (203/50) ≤ (173159/200000 : ℝ) := by
  have hx : (0 : ℝ) < 203/50 := by norm_num
  have h6 : share 6 (203/50) ≤ 29/100 := (share_start 6 hx).trans (by norm_num)
  have h5 : (308103/1000000 : ℝ) ≤ share 5 (203/50) := le_share 5 hx h6 (by norm_num) (by norm_num)
  have h4 : share 4 (203/50) ≤ 360861/1000000 := share_le 4 hx h5 (by norm_num) (by norm_num)
  have h3 : (26809/62500 : ℝ) ≤ share 3 (203/50) := le_share 3 hx h4 (by norm_num) (by norm_num)
  have h2 : share 2 (203/50) ≤ 262223/500000 := share_le 2 hx h3 (by norm_num) (by norm_num)
  have h1 : (662397/1000000 : ℝ) ≤ share 1 (203/50) := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 (203/50) ≤ 173159/200000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `4.13`, just below `52/4π`. -/
theorem three_high : (86827/100000 : ℝ) ≤ plaquette 1 (413/100) := by
  have hx : (0 : ℝ) < 413/100 := by norm_num
  have h5 : share 5 (413/100) ≤ 344167/1000000 := (share_start 5 hx).trans (by norm_num)
  have h4 : (361601/1000000 : ℝ) ≤ share 4 (413/100) := le_share 4 hx h5 (by norm_num) (by norm_num)
  have h3 : share 3 (413/100) ≤ 435039/1000000 := share_le 3 hx h4 (by norm_num) (by norm_num)
  have h2 : (52971/100000 : ℝ) ≤ share 2 (413/100) := le_share 2 hx h3 (by norm_num) (by norm_num)
  have h1 : share 1 (413/100) ≤ 667453/1000000 := share_le 1 hx h2 (by norm_num) (by norm_num)
  have h0 : (86827/100000 : ℝ) ≤ share 0 (413/100) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `1.28`, just above `16/4π`. -/
theorem cls_low : plaquette 1 (32/25) ≤ (10741/20000 : ℝ) := by
  have hx : (0 : ℝ) < 32/25 := by norm_num
  have h2 : share 2 (32/25) ≤ 10667/50000 := (share_start 2 hx).trans (by norm_num)
  have h1 : (5991/20000 : ℝ) ≤ share 1 (32/25) := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 (32/25) ≤ 10741/20000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `1.35`, just below `17/4π`. -/
theorem cls_high : (2199/4000 : ℝ) ≤ plaquette 1 (27/20) := by
  have hx : (0 : ℝ) < 27/20 := by norm_num
  have h1 : share 1 (27/20) ≤ 27/80 := (share_start 1 hx).trans (by norm_num)
  have h0 : (2199/4000 : ℝ) ≤ share 0 (27/20) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `1.2`, just above `15/4π`. -/
theorem lim_low : plaquette 1 (6/5) ≤ (51291/100000 : ℝ) := by
  have hx : (0 : ℝ) < 6/5 := by norm_num
  have h2 : share 2 (6/5) ≤ 1/5 := (share_start 2 hx).trans (by norm_num)
  have h1 : (28301/100000 : ℝ) ≤ share 1 (6/5) := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 (6/5) ≤ 51291/100000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- At `1.27`, just below `16/4π`. -/
theorem lim_high : (10569/20000 : ℝ) ≤ plaquette 1 (127/100) := by
  have hx : (0 : ℝ) < 127/100 := by norm_num
  have h1 : share 1 (127/100) ≤ 127/400 := (share_start 1 hx).trans (by norm_num)
  have h0 : (10569/20000 : ℝ) ≤ share 0 (127/100) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-! ## What the exchange gives for `α` -/

/-- A loop of size `s` has `1/α` above `A` when the loop at a strength at least `A/4π` is still smaller. -/
theorem above {α x A s : ℝ} (hα : 0 < α) (hs : plaquette 1 (1 / (4 * π * α)) = s) (hx : 0 ≤ x) (h : plaquette 1 x < s) (hA : A ≤ 4 * π * x) : A < 1 / α := by
  have hp := pi_pos
  rw [← hs, plaquette_strictMono.lt_iff_lt hx (show (0 : ℝ) ≤ 1 / (4 * π * α) by positivity), lt_div_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ hα]; nlinarith

theorem below {α x A s : ℝ} (hα : 0 < α) (hs : plaquette 1 (1 / (4 * π * α)) = s) (hx : 0 ≤ x) (h : s < plaquette 1 x) (hA : 4 * π * x ≤ A) : 1 / α < A := by
  have hp := pi_pos
  rw [← hs, plaquette_strictMono.lt_iff_lt (show (0 : ℝ) ≤ 1 / (4 * π * α) by positivity) hx, div_lt_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ hα]; nlinarith

theorem edge_eq {q : ℝ} (hq : 1 < q) : decayRatio 1 (couplingStar q) = 2 * √q / (q + 1) := by
  rw [show decayRatio 1 (couplingStar q) = 1 / cosh (rapidity q) from (couplingStar_spec hq).2, cosh_rapidity (by linarith), one_div_div]

/-- **Ramanujan's bound at the two primes a hole allows**: `1/α` is between `113` and `114` at `q = 2`, and between `51` and `52` at `q = 3`. -/
theorem prime_alphas {α : ℝ} (hα : 0 < α) :
    (plaquette 1 (1 / (4 * π * α)) = decayRatio 1 (couplingStar 2) → 113 < 1 / α ∧ 1 / α < 114) ∧
      (plaquette 1 (1 / (4 * π * α)) = decayRatio 1 (couplingStar 3) → 51 < 1 / α ∧ 1 / α < 52) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  constructor
  · intro h
    rw [edge_eq (by norm_num)] at h
    have r1 : (1.4142 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
    have r2 : √2 < (1.4143 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
    exact ⟨above hα h (by norm_num) (two_low.trans_lt (by linarith)) (by linarith), below hα h (by norm_num) (lt_of_lt_of_le (by linarith) two_high) (by linarith)⟩
  · intro h
    rw [edge_eq (by norm_num)] at h
    have r1 : (1.7320 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
    have r2 : √3 < (1.7321 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
    exact ⟨above hα h (by norm_num) (three_low.trans_lt (by linarith)) (by linarith), below hα h (by norm_num) (lt_of_lt_of_le (by linarith) three_high) (by linarith)⟩

/-- **The rank-16 exchange read as light's**: `1/α` is between `16` and `17` at `p = 2`, and between `15` and `16` at the limit `115830/691²`. With nothing free, and not nature's. -/
theorem rank16_alphas {α : ℝ} (hα : 0 < α) :
    (lightExch α = (12870 * 18225) / (31095 * 32895) → 16 < 1 / α ∧ 1 / α < 17) ∧ (lightExch α = RH.ExchangeCoupling.piEpiD → 15 < 1 / α ∧ 1 / α < 16) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  constructor
  · intro h
    have h : plaquette 1 (1 / (4 * π * α)) = 1 - 2 * ((12870 * 18225) / (31095 * 32895)) := by rw [← h, lightExch]; ring
    exact ⟨above hα h (by norm_num) (cls_low.trans_lt (by norm_num)) (by linarith), below hα h (by norm_num) (lt_of_lt_of_le (by norm_num) cls_high) (by linarith)⟩
  · intro h
    have h : plaquette 1 (1 / (4 * π * α)) = 1 - 2 * (115830 / 691 ^ 2) := by rw [← RH.ExchangeCoupling.piEpiD_eq_691, ← h, lightExch]; ring
    exact ⟨above hα h (by norm_num) (lim_low.trans_lt (by norm_num)) (by linarith), below hα h (by norm_num) (lt_of_lt_of_le (by norm_num) lim_high) (by linarith)⟩

/-! ## Light at `1/137` is not matter -/

theorem loop_lt_one {b : ℝ} (hb : 0 < b) : plaquette 1 b < 1 := by
  have h1 := spread_pos hb.le
  have h0 := bJ_pos 0 hb
  have h2 := bJ_pos 1 hb
  have hr := bJ_rec 0 b
  have h3 : bJ 2 b < bJ 0 b := by
    by_contra hc
    have h4 : b * (bJ 0 b - bJ 2 b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
    norm_num at hr
    linarith
  rw [plaquette, div_lt_one h0]
  by_contra hc
  nlinarith [mul_pos h0 (sub_pos.2 h3)]

theorem loop_far {α : ℝ} (hα : 0 < α) (h : 137 ≤ 1 / α) : 0.9429 < plaquette 1 (1 / (4 * π * α)) ∧ plaquette 1 (1 / (4 * π * α)) < 1 := by
  have hp := pi_pos
  have p2 := pi_lt_d4
  have hb : 0 < 1 / (4 * π * α) := by positivity
  constructor
  · have h1 : (109 / 10 : ℝ) ≤ 1 / (4 * π * α) := by
      rw [show 1 / (4 * π * α) = 1 / α / (4 * π) by field_simp, le_div_iff₀ (by positivity)]; linarith
    exact lt_of_lt_of_le (by norm_num) (share_far.trans (plaquette_strictMono.monotoneOn (show (0 : ℝ) ≤ 109 / 10 by norm_num) hb.le h1))
  · exact loop_lt_one hb

theorem edge_le {q : ℝ} (hq : 2 ≤ q) : 2 * √q / (q + 1) ≤ 0.9429 := by
  have h1 : (1.414 : ℝ) ≤ √q := le_sqrt_of_sq_le (by norm_num; linarith)
  have h2 : √q ^ 2 = q := sq_sqrt (by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Light at `1/137` or weaker is no matter mode, at any prime**: under Ramanujan's bound every Hecke value falls off faster than light does, and so exchanges more with its neighbours. -/
theorem light_is_not_matter {q l α : ℝ} (hq : 2 ≤ q) (hl : |l| ≤ 2 * √q) (hα : 0 < α) (h : 137 ≤ 1 / α) :
    |l| / (q + 1) < plaquette 1 (1 / (4 * π * α)) ∧ lightExch α < (1 - |l| / (q + 1)) / 2 := by
  have h1 : |l| / (q + 1) < plaquette 1 (1 / (4 * π * α)) := ((div_le_div_of_nonneg_right hl (by linarith)).trans (edge_le hq)).trans_lt (loop_far hα h).1
  exact ⟨h1, by rw [lightExch]; linarith⟩

/-- **So it is with the tree's own `α` at level 167**, the fixed point of `RH.GapSurvival`: no cusp mode of `B₂(167)` or `B₃(167)` exchanges as little as light with that `α`. -/
theorem alpha167_is_not_matter : ∃ β : ℝ, RH.GapSurvival.alpha167 β = β ∧ β ∈ Icc (1370315 / 10000 : ℝ) (1370322 / 10000) ∧
    (∀ v l, RH.GapSurvival.IsCuspEigen RH.Thesis.Framework.Brandt.B167 v l → |l| / 3 < plaquette 1 (β / (4 * π))) ∧
      ∀ v l, RH.GapSurvival.IsCuspEigen RH.Thesis.Framework.Brandt.B3_167 v l → |l| / 4 < plaquette 1 (β / (4 * π)) := by
  obtain ⟨β, -, hf, -, -, -, hβ, -⟩ := RH.GapSurvival.alpha_fixed_point_167
  have hb : 0 < β := by linarith [hβ.1]
  have e : 1 / (4 * π * (1 / β)) = β / (4 * π) := by have := pi_pos; field_simp
  have h137 : 137 ≤ 1 / (1 / β) := by rw [one_div_one_div]; linarith [hβ.1]
  refine ⟨β, hf, hβ, fun v l h => ?_, fun v l h => ?_⟩
  · have := (light_is_not_matter (q := 2) le_rfl (RH.GapSurvival.ramanujan_two h) (one_div_pos.2 hb) h137).1
    rw [e] at this; norm_num at this ⊢; exact this
  · have := (light_is_not_matter (q := 3) (by norm_num) (RH.GapSurvival.ramanujan_three h) (one_div_pos.2 hb) h137).1
    rw [e] at this; norm_num at this ⊢; exact this

/-! ## Where it is instead -/

/-- **Between matter and the vacuum there is one place for each size**: `q^s + q^{1−s}` with `s` real, between the critical line `½` and the vacuum `1`. -/
theorem one_place {q p : ℝ} (hq : 1 < q) (h1 : 2 * √q / (q + 1) < p) (h2 : p < 1) : ∃! s, s ∈ Ioo (1 / 2 : ℝ) 1 ∧ (q ^ s + q ^ (1 - s)) / (q + 1) = p := by
  have hq0 : 0 < q := by linarith
  have hr : 0 < rapidity q := by unfold rapidity; have := Real.log_pos hq; linarith
  have hs : 0 < 2 * √q := by have := sqrt_pos.2 hq0; linarith
  rw [div_lt_iff₀ (by linarith)] at h1
  obtain ⟨η, hη, e⟩ := RH.GapSurvival.exists_rapidity hq0 h1.le
  have c1 : 1 < cosh η := by rw [e] at h1; nlinarith
  have hη0 : 0 < η := lt_of_le_of_ne hη fun h => by rw [← h, cosh_zero] at c1; exact lt_irrefl _ c1
  have c2 : η < rapidity q := by
    have h3 : 2 * √q * cosh η < 2 * √q * cosh (rapidity q) := by rw [← e, ← vacuum_eq hq0]; nlinarith
    have h4 := lt_of_mul_lt_mul_left h3 hs.le
    rwa [cosh_lt_cosh, abs_of_pos hη0, abs_of_pos hr] at h4
  have val : ∀ s : ℝ, (q ^ s + q ^ (1 - s)) / (q + 1) = p ↔ cosh ((2 * s - 1) * rapidity q) = cosh η := fun s => by
    rw [RH.GapSurvival.spectral_rapidity hq0, div_eq_iff (by linarith), e]
    exact ⟨fun h => mul_left_cancel₀ hs.ne' h, fun h => by rw [h]⟩
  refine ⟨(1 + η / rapidity q) / 2, ⟨⟨?_, ?_⟩, (val _).2 ?_⟩, fun s hs' => ?_⟩
  · have := div_pos hη0 hr; linarith
  · have := (div_lt_one hr).2 c2; linarith
  · congr 1; field_simp; ring
  · have h3 := (val s).1 hs'.2
    have h4 : 0 < (2 * s - 1) * rapidity q := mul_pos (by linarith [hs'.1.1]) hr
    have h5 := cosh_strictMonoOn.injOn h4.le hη0.le h3
    rw [← h5]; field_simp; ring

/-- **Light at `1/137` or weaker has its place off the critical line, on the way to the vacuum**, at every `q ≥ 2`. -/
theorem light_place {q α : ℝ} (hq : 2 ≤ q) (hα : 0 < α) (h : 137 ≤ 1 / α) : ∃! s, s ∈ Ioo (1 / 2 : ℝ) 1 ∧ (q ^ s + q ^ (1 - s)) / (q + 1) = plaquette 1 (1 / (4 * π * α)) :=
  one_place (by linarith) ((edge_le hq).trans_lt (loop_far hα h).1) (loop_far hα h).2

/-- **There it is a hole's temperature** in units of Hawking and Page's: a hole of radius `ρ < 1`, above the coldest one and below the point where holes win over empty space. -/
theorem light_is_a_hole {d α : ℝ} (hd : 2 < d) (hd4 : d ≤ 4) (hα : 0 < α) (h : 137 ≤ 1 / α) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ RH.HorizonHecke.hecke d ρ / RH.HorizonHecke.hecke d 1 = plaquette 1 (1 / (4 * π * α)) ∧ 0 < RH.HorizonHecke.freeEnergy d ρ := by
  have hq : 2 ≤ RH.HorizonHecke.degree d := by rw [RH.HorizonHecke.degree, le_div_iff₀ (by linarith)]; linarith
  obtain ⟨s, ⟨⟨h1, h2⟩, e⟩, -⟩ := light_place hq hα h
  have hr : RH.HorizonHecke.degree d ^ (s - 1) < 1 := rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hp : 0 < RH.HorizonHecke.degree d ^ (s - 1) := rpow_pos_of_pos (by linarith) _
  refine ⟨_, hp, hr, by rw [RH.HorizonHecke.hecke_spectral hd, RH.HorizonHecke.hecke_one hd, e], ?_⟩
  exact mul_pos (rpow_pos_of_pos hp _) (by nlinarith)

end RH.JitterbugPhase
