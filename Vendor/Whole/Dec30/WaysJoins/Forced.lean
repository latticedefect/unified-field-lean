import Vendor.Whole.Dec30.WaysJoins.KeptForms
import Vendor.Whole.Dec30.WaysJoins.WaveSpeed

/-!
# Symmetry forces the splitting

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle".

`WaveSpeed.lean` found the splitting of Regge's waves, and said that its form has to be this one by an argument from symmetry. Here the argument is a theorem, for every condition `P(K) = 0` that Hurwitz's units keep and that begins as light does.

* `TwoAtLight`, `TogetherFirst`: what is asked of a condition `P(K) = 0`: to the lowest order it is `c (K₀² + K₁² + K₂² + K₃²)²`, two waves at the speed of light; and it has no part of the sixth degree on the light cone, so that they do not part in the first order of the wave number.
* **`forced`**: let `P` have a power series at 0, be kept by Hurwitz's units from both sides, and be such a condition. Then there is one number `m`, the same for all directions: for a wave at `1 + s q²`, `P / q⁸` goes to `4 c s² − m (split3 n)²`. **`forced_waves`**: so for `c ≠ 0` a family of waves at `1 + s q²` whose `s` goes to `s₀` has `s₀² = m (split3 n)²`, with one `m` for all directions.
* **`forced_first`**: without the last condition the two can part in the first order, and then only by the sixth form: at `1 + s q` the limit is `4 c s² + m |a b (a⁴ − b⁴)|²`.
* `light_cone`, `spinor_of`: a wave of light in the direction `n` is the point of the cone made of a spinor of `n` and its conjugate, and every direction has a spinor.

**What it teaches.** The splitting is given by the symmetry up to one number, and the number by the rule. The mean of the two speeds is that of light in every direction, to the order `q²`, once the two do not part in the first order: a change of the mean would be linear in `s`, and so a kept form of the fourth degree, and there is none. At the next order the mean does move: for Regge's rule it is `1 + q⁴/96` along an axis, and less in other directions (computed).

**Triviality check.** For the mean the units from one side are enough; for the form of the splitting both sides are needed. With the turns of space alone, which act on both spinors at once, there are more forms. A kept condition that parts the two in the first order has a mean that moves with the direction at `q²` (computed), so `TogetherFirst` is needed. On the Kuhn lattice, which does not have the quarter turns of the cube, the mean depends on the direction (Washburn and Allahyarov, arXiv 2612.04408).
**What it is not.** It speaks of conditions `P(K) = 0`, and does not say that every rule for lengths has one. For Regge's rule there is one (`regge_meets`), and for every law of the strain of the cells (`law_meets`). Nor does it say that there are waves: `m` may be 0, negative or not real, and where it is not positive `forced_waves` leaves only `s₀ = 0`, or no such family at all, in a direction with `split3 n ≠ 0`. A family that departs from light by more than every multiple of `q²` is not spoken of.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open MvPolynomial Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The parts of a condition by their degree -/

/-- A condition that has a power series at 0 is, up to the ninth power, a sum of homogeneous polynomials. -/
theorem expand {P : (Fin 4 → ℂ) → ℂ} (h : AnalyticAt ℂ P 0) : ∃ H : ℕ → MvPolynomial (Fin 4) ℂ, (∀ d, (H d).IsHomogeneous d) ∧ (fun K => P K - ∑ d ∈ Finset.range 9, MvPolynomial.eval K (H d)) =O[𝓝 0] fun K => ‖K‖ ^ 9 := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun d => ∑ t : Fin d → Fin 4, C (p d fun i => Pi.single (t i) 1) * ∏ i, X (t i), fun d => ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun t _ => ?_
    have a := IsHomogeneous.prod (Finset.univ : Finset (Fin d)) (fun i => (X (t i) : MvPolynomial (Fin 4) ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X _ _
    have b := (isHomogeneous_C (Fin 4) (p d fun i => Pi.single (t i) 1)).mul a
    simpa using b
  · have e : ∀ d K, MvPolynomial.eval K (∑ t : Fin d → Fin 4, C (p d fun i => Pi.single (t i) 1) * ∏ i, X (t i)) = p d fun _ => K := fun d K => by
      have k : K = ∑ j, K j • (Pi.single j 1 : Fin 4 → ℂ) := by funext i; simp [Finset.sum_apply, Pi.single_apply]
      have m : (p d fun _ => K) = ∑ t : Fin d → Fin 4, p d fun i => K (t i) • (Pi.single (t i) 1 : Fin 4 → ℂ) := by
        conv_lhs => rw [k]
        exact (p d).map_sum fun _ j => K j • (Pi.single j 1 : Fin 4 → ℂ)
      rw [m, map_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [(p d).map_smul_univ, map_mul, eval_C, map_prod]; simp only [eval_X, smul_eq_mul]; ring
    have := hp.isBigO_sub_partialSum_pow 9
    simp only [zero_add] at this
    refine this.congr_left fun K => ?_
    rw [FormalMultilinearSeries.partialSum]; congr 1
    exact Finset.sum_congr rfl fun d _ => (e d K).symm

theorem small_poly {b : ℕ → ℂ} {N m : ℕ} (h : (fun t : ℂ => ∑ d ∈ Finset.range N, b d * t ^ d) =O[𝓝 0] fun t => t ^ m) : ∀ d < N, d < m → b d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hN hm
    let g : ℂ → ℂ := fun t => ∑ k ∈ Finset.range N, if k < d then 0 else b k * t ^ (k - d)
    have cg : Continuous g := continuous_finsetSum _ fun k _ => by split_ifs <;> fun_prop
    have g0 : g 0 = b d := by
      show ∑ k ∈ Finset.range N, (if k < d then 0 else b k * (0 : ℂ) ^ (k - d)) = b d
      rw [Finset.sum_eq_single d (fun k _ ne => ?_) (fun h => absurd (Finset.mem_range.2 hN) h)]
      · simp
      · split_ifs with l
        · rfl
        · rw [zero_pow (by omega), mul_zero]
    have fg : ∀ t, ∑ k ∈ Finset.range N, b k * t ^ k = t ^ d * g t := fun t => by
      show _ = t ^ d * ∑ k ∈ Finset.range N, (if k < d then 0 else b k * t ^ (k - d))
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      split_ifs with l
      · rw [ih k l (Finset.mem_range.1 hk) (by omega)]; ring
      · rw [mul_left_comm, ← pow_add]; congr 2; omega
    have a : Tendsto g (𝓝[≠] 0) (𝓝 (b d)) := by rw [← g0]; exact (cg.tendsto 0).mono_left nhdsWithin_le_nhds
    have z : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      obtain ⟨C, hC⟩ := h.bound
      have t : Tendsto (fun t : ℂ => C * ‖t‖ ^ (m - d)) (𝓝[≠] 0) (𝓝 0) := by
        have c : Continuous fun t : ℂ => C * ‖t‖ ^ (m - d) := by fun_prop
        have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        rwa [norm_zero, zero_pow (by omega), mul_zero] at this
      refine squeeze_zero_norm' ?_ t
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht ne
      have ne : t ≠ 0 := ne
      have p : 0 < ‖t‖ ^ d := by have := norm_pos_iff.2 ne; positivity
      rw [fg, norm_mul, norm_pow, norm_pow, show m = d + (m - d) by omega, pow_add] at ht
      exact le_of_mul_le_mul_left (by linarith) p
    exact tendsto_nhds_unique a z

/-- A condition for waves on the lattice, near 0: its parts `H d` of degree `d` below the ninth. -/
structure Parts (P : (Fin 4 → ℂ) → ℂ) (H : ℕ → MvPolynomial (Fin 4) ℂ) : Prop where
  deg : ∀ d, (H d).IsHomogeneous d
  near : (fun K => P K - ∑ d ∈ Finset.range 9, MvPolynomial.eval K (H d)) =O[𝓝 0] fun K => ‖K‖ ^ 9

variable {P : (Fin 4 → ℂ) → ℂ} {H : ℕ → MvPolynomial (Fin 4) ℂ}

theorem Parts.on_ray (h : Parts P H) (K : Fin 4 → ℂ) : (fun t : ℂ => P (t • K) - ∑ d ∈ Finset.range 9, MvPolynomial.eval K (H d) * t ^ d) =O[𝓝 0] fun t => t ^ 9 := by
  have l : Tendsto (fun t : ℂ => t • K) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℂ => t • K := by fun_prop
    simpa using this.tendsto 0
  have a := h.near.comp_tendsto l
  refine (a.congr_left fun t => ?_).trans (IsBigO.of_bound (‖K‖ ^ 9) (Eventually.of_forall fun t => ?_))
  · simp only [Function.comp]; congr 1
    exact Finset.sum_congr rfl fun d _ => by rw [show t • K = fun i => t * K i from rfl, eval_times (h.deg d)]; ring
  · simp only [Function.comp, norm_smul, norm_pow, norm_norm, norm_mul, mul_pow]; exact le_of_eq (mul_comm _ _)

theorem units_scale {g : (Fin 4 → ℂ) → Fin 4 → ℂ} (hg : g ∈ units6) (K : Fin 4 → ℂ) (t : ℂ) : g (t • K) = t • g K := by
  have a := units_line hg 0 K t; have b := units_line hg 0 0 1
  simp only [smul_zero, add_zero, one_smul] at b
  have z : g 0 = 0 := by simpa using b
  rwa [zero_add, z, zero_add] at a

/-- The parts of a kept condition are kept. -/
theorem Parts.kept (h : Parts P H) (hP : Kept P) {d : ℕ} (hd : d < 9) : Kept fun K => MvPolynomial.eval K (H d) := fun g hg K => by
  have a := (h.on_ray (g K)).sub (h.on_ray K)
  have b := small_poly (b := fun d => MvPolynomial.eval K (H d) - MvPolynomial.eval (g K) (H d)) (N := 9) (m := 9) (a.congr_left fun t => by
    rw [← units_scale hg, hP g hg, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ => by ring) d hd hd
  exact (sub_eq_zero.1 b).symm

/-- Turned round by `i² = −1`: a kept condition has no odd parts. -/
theorem Parts.odd (h : Parts P H) (hP : Kept P) {d : ℕ} (hd : d < 9) (o : Odd d) (K : Fin 4 → ℂ) : MvPolynomial.eval K (H d) = 0 := by
  have k := h.kept hP hd
  have i := k leftI (by simp [units6])
  have a : MvPolynomial.eval (fun i => (-1 : ℂ) * K i) (H d) = MvPolynomial.eval K (H d) := by
    have := (i (leftI K)).trans (i K)
    refine (?_ : _ = _).trans this
    show MvPolynomial.eval _ (H d) = MvPolynomial.eval _ (H d)
    congr 2; funext i; fin_cases i <;> simp [leftI]
  rw [eval_times (h.deg d), o.neg_one_pow] at a; linear_combination (-1 / 2 : ℂ) * a

/-! ## 2. What a condition has to be like -/

/-- **To the lowest order both shapes run at the speed of light**: the condition begins with `c (K₀² + K₁² + K₂² + K₃²)²`. -/
def TwoAtLight (P : (Fin 4 → ℂ) → ℂ) (c : ℂ) : Prop := ∀ K : Fin 4 → ℂ, (fun t : ℂ => P (t • K) - c * (∑ i, K i ^ 2) ^ 2 * t ^ 4) =O[𝓝 0] fun t => t ^ 5

/-- **They do not part in the first order** of the wave number: on the light cone the condition has no part of the sixth degree. -/
def TogetherFirst (P : (Fin 4 → ℂ) → ℂ) : Prop := ∀ K : Fin 4 → ℂ, ∑ i, K i ^ 2 = 0 → (fun t : ℂ => P (t • K)) =O[𝓝 0] fun t => t ^ 7

theorem Parts.low (h : Parts P H) {c : ℂ} (hc : TwoAtLight P c) (K : Fin 4 → ℂ) : (∀ d < 4, MvPolynomial.eval K (H d) = 0) ∧ MvPolynomial.eval K (H 4) = c * (∑ i, K i ^ 2) ^ 2 := by
  have p95 : (fun t : ℂ => t ^ 9) =O[𝓝 0] fun t => t ^ 5 := IsBigO.of_bound 1 (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht
    have : ‖t‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
    rw [norm_pow, norm_pow, one_mul]; exact pow_le_pow_of_le_one (norm_nonneg _) this (by norm_num))
  have a := (hc K).sub ((h.on_ray K).trans p95)
  have b := small_poly (b := fun d => MvPolynomial.eval K (H d) - if d = 4 then c * (∑ i, K i ^ 2) ^ 2 else 0) (N := 9) (m := 5) (a.congr_left fun t => by
    rw [sub_sub_sub_cancel_left]; simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range 9) 4, if_pos (by simp)])
  constructor
  · intro d hd; have := b d (by omega) (by omega); rwa [if_neg (by omega), sub_zero] at this
  · have := b 4 (by norm_num) (by norm_num); rw [if_pos rfl] at this; exact sub_eq_zero.1 this

theorem Parts.six (h : Parts P H) (hf : TogetherFirst P) {K : Fin 4 → ℂ} (hK : ∑ i, K i ^ 2 = 0) : MvPolynomial.eval K (H 6) = 0 := by
  have p97 : (fun t : ℂ => t ^ 9) =O[𝓝 0] fun t => t ^ 7 := IsBigO.of_bound 1 (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht
    have : ‖t‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
    rw [norm_pow, norm_pow, one_mul]; exact pow_le_pow_of_le_one (norm_nonneg _) this (by norm_num))
  have a := (hf K hK).sub ((h.on_ray K).trans p97)
  exact small_poly (b := fun d => MvPolynomial.eval K (H d)) (N := 9) (m := 7) (a.congr_left fun t => by rw [sub_sub_cancel]) 6 (by norm_num) (by norm_num)

/-! ## 3. The direction of a wave as a point of the cone -/

/-- The direction of a spinor, with the first axis for the one along which the spinor `(1, 0)` points. -/
def axisSpinor (a b : ℂ) : Fin 3 → ℝ := ![Complex.normSq a - Complex.normSq b, 2 * (starRingEnd ℂ a * b).im, 2 * (starRingEnd ℂ a * b).re]

/-- **A wave of light in the direction of a spinor is a point of the cone**: twice `i` times the spinor, and its conjugate. -/
theorem light_cone {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : inTime 1 (axisSpinor a b) = cone (2 * Complex.I * a) (2 * Complex.I * b) (starRingEnd ℂ a) (starRingEnd ℂ b) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set A := starRingEnd ℂ a with hA
  set B := starRingEnd ℂ b with hB
  have pa : ((Complex.normSq a : ℝ) : ℂ) = a * A := (Complex.mul_conj a).symm
  have pb : ((Complex.normSq b : ℝ) : ℂ) = b * B := (Complex.mul_conj b).symm
  have hc : a * A + b * B = 1 := by rw [← pa, ← pb, ← Complex.ofReal_add, h, Complex.ofReal_one]
  have ct : starRingEnd ℂ (A * b) = a * B := by rw [map_mul, hA, Complex.conj_conj]
  have n2 : ((axisSpinor a b 2 : ℝ) : ℂ) = A * b + a * B := by rw [← ct, Complex.add_conj]; rfl
  have n1 : ((axisSpinor a b 1 : ℝ) : ℂ) * Complex.I = A * b - a * B := by rw [← ct, Complex.sub_conj]; rfl
  have n0 : ((axisSpinor a b 0 : ℝ) : ℂ) = a * A - b * B := by rw [← pa, ← pb, ← Complex.ofReal_sub]; rfl
  funext i; fin_cases i
  · show ((1 : ℝ) : ℂ) * Complex.I = (2 * Complex.I * a * A + 2 * Complex.I * b * B) / 2
    push_cast; linear_combination -Complex.I * hc
  · show ((axisSpinor a b 0 : ℝ) : ℂ) = -Complex.I * (2 * Complex.I * a * A - 2 * Complex.I * b * B) / 2
    rw [n0]; linear_combination (a * A - b * B) * I2
  · show ((axisSpinor a b 1 : ℝ) : ℂ) = (2 * Complex.I * a * B - 2 * Complex.I * b * A) / 2
    linear_combination ((axisSpinor a b 1 : ℝ) : ℂ) * I2 - Complex.I * n1
  · show ((axisSpinor a b 2 : ℝ) : ℂ) = -Complex.I * (2 * Complex.I * a * B + 2 * Complex.I * b * A) / 2
    rw [n2]; linear_combination (A * b + a * B) * I2

/-- Every direction is that of a spinor. -/
theorem spinor_of {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧ axisSpinor a b = n := by
  by_cases h : n 0 = -1
  · have h1 : n 1 = 0 := by rw [h] at hn; nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
    have h2 : n 2 = 0 := by rw [h] at hn; nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
    refine ⟨0, 1, by simp, ?_⟩
    funext i; fin_cases i <;> simp [axisSpinor, h, h1, h2]
  · have p : 0 < (1 + n 0) / 2 := by
      have : -1 ≤ n 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
      rcases lt_or_eq_of_le this with l | l
      · linarith
      · exact absurd l.symm h
    set r := √((1 + n 0) / 2) with hr
    have r0 : 0 < r := Real.sqrt_pos.2 p
    have r2 : r ^ 2 = (1 + n 0) / 2 := Real.sq_sqrt p.le
    have nb : Complex.normSq ⟨n 2 / (2 * r), n 1 / (2 * r)⟩ = (1 - n 0) / 2 := by
      rw [Complex.normSq_mk]; field_simp
      have e : n 1 ^ 2 + n 2 ^ 2 = (1 + n 0) * (1 - n 0) := by linarith
      nlinarith
    have na : Complex.normSq (r : ℂ) = (1 + n 0) / 2 := by rw [Complex.normSq_ofReal, ← r2]; ring
    refine ⟨r, ⟨n 2 / (2 * r), n 1 / (2 * r)⟩, by rw [na, nb]; ring, ?_⟩
    funext i; fin_cases i
    · show Complex.normSq (r : ℂ) - _ = _; rw [na, nb]; show _ = n 0; ring
    · show 2 * (starRingEnd ℂ (r : ℂ) * ⟨n 2 / (2 * r), n 1 / (2 * r)⟩).im = n 1
      rw [Complex.conj_ofReal, Complex.im_ofReal_mul]; field_simp
    · show 2 * (starRingEnd ℂ (r : ℂ) * ⟨n 2 / (2 * r), n 1 / (2 * r)⟩).re = n 2
      rw [Complex.conj_ofReal, Complex.re_ofReal_mul]; field_simp

theorem split_axis {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : ‖eighth a b‖ = 12 * split3 (axisSpinor a b) := by
  have e : split3 (axisSpinor a b) = split3 (ofSpinor a b) := by
    show √((1 + axisSpinor a b 0 ^ 4 + axisSpinor a b 1 ^ 4 + axisSpinor a b 2 ^ 4) ^ 2 - 48 * (axisSpinor a b 0 * axisSpinor a b 1 * axisSpinor a b 2) ^ 2) / 24 =
      √((1 + axisSpinor a b 2 ^ 4 + axisSpinor a b 1 ^ 4 + axisSpinor a b 0 ^ 4) ^ 2 - 48 * (axisSpinor a b 2 * axisSpinor a b 1 * axisSpinor a b 0) ^ 2) / 24
    congr 2; ring
  rw [e, (split_spinor h).2]; ring

/-- The numbers of a wave that runs at `1 + e`: `q` times a point of the cone, and `e` along time. -/
theorem wave_numbers (q e : ℝ) (n : Fin 3 → ℝ) : inTime (q * (1 + e)) (ray q n) = (q : ℂ) • (inTime 1 n + (e : ℂ) • ![Complex.I, 0, 0, 0]) := by
  funext i; fin_cases i <;> simp [inTime, ray] <;> ring

theorem light_square {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (e : ℂ) : ∑ i, (inTime 1 n + e • ![Complex.I, 0, 0, 0]) i ^ 2 = -(2 * e + e ^ 2) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  rw [Fin.sum_univ_four]; simp [inTime]; linear_combination h + (1 + e) ^ 2 * I2

/-! ## 4. The splitting is forced -/

/-- What a condition is along a wave: `q⁸` times three limits, and a rest of the ninth order. -/
theorem Parts.rest (h : Parts P H) {n : Fin 3 → ℝ} {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    (fun q : ℝ => P (inTime (q * (1 + e q)) (ray q n)) - ∑ d ∈ Finset.range 9, (q : ℂ) ^ d * MvPolynomial.eval (inTime 1 n + (e q : ℂ) • ![Complex.I, 0, 0, 0]) (H d)) =O[𝓝[>] 0] fun q : ℝ => q ^ 9 := by
  let K : ℝ → Fin 4 → ℂ := fun q => inTime 1 n + (e q : ℂ) • ![Complex.I, 0, 0, 0]
  have K0 : Tendsto K (𝓝[>] 0) (𝓝 (inTime 1 n)) := by
    have c : Continuous fun x : ℝ => inTime 1 n + (x : ℂ) • ![Complex.I, 0, 0, 0] := by fun_prop
    have := (c.tendsto 0).comp he; simp only [Complex.ofReal_zero, zero_smul, add_zero] at this; exact this
  have q0 : Tendsto (fun q : ℝ => (q : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))); simpa using this
  have l : Tendsto (fun q : ℝ => (q : ℂ) • K q) (𝓝[>] 0) (𝓝 0) := by simpa using q0.smul K0
  have a := h.near.comp_tendsto l
  have b : (fun q : ℝ => K q) =O[𝓝[>] 0] fun _ => (1 : ℝ) := K0.isBigO_one ℝ
  have s : (fun q : ℝ => ‖(q : ℂ) • K q‖ ^ 9) =O[𝓝[>] 0] fun q : ℝ => q ^ 9 := by
    have b9 : (fun q : ℝ => ‖K q‖ ^ 9) =O[𝓝[>] 0] fun _ => (1 : ℝ) := by simpa using b.norm_left.pow 9
    refine ((isBigO_refl (fun q : ℝ => q ^ 9) (𝓝[>] 0)).mul b9).congr' ?_ (Eventually.of_forall fun q => mul_one _)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq : 0 < q := hq
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hq.le]
  refine (a.trans s).congr_left fun q => ?_
  simp only [Function.comp, wave_numbers]; congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (q : ℂ) • K q = fun i => (q : ℂ) * K q i from rfl, eval_times (h.deg d)]

theorem rest_small {f : ℝ → ℂ} {m k : ℕ} (hk : k < m) (h : f =O[𝓝[>] 0] fun q : ℝ => q ^ m) : Tendsto (fun q : ℝ => f q / (q : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.bound
  have t : Tendsto (fun q : ℝ => C * q ^ (m - k)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun q : ℝ => C * q ^ (m - k) := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); rwa [zero_pow (by omega), mul_zero] at this
  refine squeeze_zero_norm' ?_ t
  filter_upwards [hC, self_mem_nhdsWithin] with q h hq
  have hq : 0 < q := hq
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le, div_le_iff₀ (by positivity)]
  rw [Real.norm_of_nonneg (by positivity)] at h
  rwa [mul_assoc, ← pow_add, show m - k + k = m by omega]

theorem eval_tends {n : Fin 3 → ℝ} {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (Q : MvPolynomial (Fin 4) ℂ) :
    Tendsto (fun q => MvPolynomial.eval (inTime 1 n + (e q : ℂ) • ![Complex.I, 0, 0, 0]) Q) (𝓝[>] 0) (𝓝 (MvPolynomial.eval (inTime 1 n) Q)) := by
  have c : Continuous fun x : ℝ => MvPolynomial.eval (inTime 1 n + (x : ℂ) • ![Complex.I, 0, 0, 0]) Q := (MvPolynomial.continuous_eval Q).comp (by fun_prop)
  have := (c.tendsto 0).comp he; simp only [Complex.ofReal_zero, zero_smul, add_zero] at this; exact this

theorem square_small {s : ℝ → ℝ} {s0 : ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 s0)) {k : ℕ} (hk : 0 < k) : Tendsto (fun q => s q * q ^ k) (𝓝[>] 0) (𝓝 0) := by
  have c : Tendsto (fun q : ℝ => q ^ k) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow k).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); rwa [zero_pow (by omega)] at this
  simpa using hs.mul c

/-- **Symmetry forces the splitting.** Take any condition for waves on the lattice that has a power series, that Hurwitz's units keep from both sides, that begins as light does with both shapes together, and that does not part them in the first order. Then there is one number `m` for all directions: for a wave that runs at `1 + s q²`, the condition over `q⁸` goes to `4 c s² − m (split3 n)²`. So to the order `q²` the mean of the two speeds is that of light, and the splitting is a multiple of `|a⁸ + 14 a⁴b⁴ + b⁸|`. -/
theorem forced (hA : AnalyticAt ℂ P 0) (hP : Kept P) {c : ℂ} (hc : TwoAtLight P c) (hf : TogetherFirst P) :
    ∃ m : ℂ, ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → ∀ (s : ℝ → ℝ) (s0 : ℝ), Tendsto s (𝓝[>] 0) (𝓝 s0) →
      Tendsto (fun q : ℝ => P (inTime (q * (1 + s q * q ^ 2)) (ray q n)) / (q : ℂ) ^ 8) (𝓝[>] 0) (𝓝 (4 * c * s0 ^ 2 - m * split3 n ^ 2)) := by
  obtain ⟨H, hd, near⟩ := expand hA
  have h : Parts P H := ⟨hd, near⟩
  obtain ⟨m, hm⟩ := cone_eight (hd 8) (h.kept hP (by norm_num))
  have z6 : ∀ a b c d, MvPolynomial.eval (cone a b c d) (H 6) = 0 := fun a b c d => h.six hf (cone_null a b c d)
  refine ⟨-(256 * 144 * m), fun n hn s s0 hs => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := spinor_of hn
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have he : Tendsto (fun q => s q * q ^ 2) (𝓝[>] 0) (𝓝 0) := square_small hs (by norm_num)
  have K1 := light_cone hab
  obtain ⟨R, cR, hR⟩ := poly_line (H 6) (inTime 1 (axisSpinor a b)) ![Complex.I, 0, 0, 0]
  have sl := slope_cone (hd 6) (h.kept hP (by norm_num)) z6 (2 * Complex.I * a) (2 * Complex.I * b) (starRingEnd ℂ a) (starRingEnd ℂ b) ![Complex.I, 0, 0, 0]
  rw [← K1] at sl
  -- the four limits
  have l0 := rest_small (k := 8) (by norm_num) (h.rest (n := axisSpinor a b) he)
  have hsC : Tendsto (fun q => (s q : ℂ)) (𝓝[>] 0) (𝓝 (s0 : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hs
  have l4 : Tendsto (fun q : ℝ => c * (2 * (s q : ℂ) + (s q : ℂ) * ((s q * q ^ 2 : ℝ) : ℂ)) ^ 2) (𝓝[>] 0) (𝓝 (c * (2 * (s0 : ℂ) + s0 * ((0 : ℝ) : ℂ)) ^ 2)) :=
    (((hsC.const_mul 2).add (hsC.mul ((Complex.continuous_ofReal.tendsto _).comp he))).pow 2).const_mul c
  have l6 : Tendsto (fun q : ℝ => ((s q : ℂ) * ((s q * q ^ 2 : ℝ) : ℂ)) * R ((s q * q ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((s0 * ((0 : ℝ) : ℂ)) * R ((0 : ℝ) : ℂ))) :=
    (hsC.mul ((Complex.continuous_ofReal.tendsto _).comp he)).mul ((cR.comp Complex.continuous_ofReal).tendsto _ |>.comp he)
  have l8 := eval_tends (n := axisSpinor a b) he (H 8)
  have v8 : MvPolynomial.eval (inTime 1 (axisSpinor a b)) (H 8) = 256 * 144 * m * split3 (axisSpinor a b) ^ 2 := by
    have e2 : eighth a b * eighth (starRingEnd ℂ a) (starRingEnd ℂ b) = ((12 * split3 (axisSpinor a b) : ℝ) : ℂ) ^ 2 := by
      have : eighth (starRingEnd ℂ a) (starRingEnd ℂ b) = starRingEnd ℂ (eighth a b) := by simp only [eighth, map_add, map_mul, map_pow, map_ofNat]
      rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, split_axis hab]; push_cast; ring
    have e1 : eighth (2 * Complex.I * a) (2 * Complex.I * b) = 256 * eighth a b := by
      have I8 : Complex.I ^ 8 = 1 := by linear_combination (Complex.I ^ 6 - Complex.I ^ 4 + Complex.I ^ 2 - 1) * I2
      simp only [eighth]; linear_combination 256 * (a ^ 8 + 14 * a ^ 4 * b ^ 4 + b ^ 8) * I8
    rw [K1, hm, e1, mul_assoc, e2]; push_cast; ring
  have sum := ((l0.add l4).add l6).add l8
  rw [v8] at sum
  have lim : (0 : ℂ) + c * (2 * (s0 : ℂ) + s0 * ((0 : ℝ) : ℂ)) ^ 2 + s0 * ((0 : ℝ) : ℂ) * R ((0 : ℝ) : ℂ) + 256 * 144 * m * split3 (axisSpinor a b) ^ 2 = 4 * c * s0 ^ 2 - -(256 * 144 * m) * split3 (axisSpinor a b) ^ 2 := by push_cast; ring
  rw [lim] at sum
  refine sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq : (q : ℂ) ≠ 0 := by have : 0 < q := hq; exact_mod_cast this.ne'
  set K := inTime 1 (axisSpinor a b) + ((s q * q ^ 2 : ℝ) : ℂ) • ![Complex.I, 0, 0, 0] with hK
  have lo := h.low hc K
  have e6 := hR ((s q * q ^ 2 : ℝ) : ℂ)
  rw [← hK, K1, z6, zero_add] at e6
  have sl' : ∑ i, (![Complex.I, 0, 0, 0] : Fin 4 → ℂ) i * MvPolynomial.eval (cone (2 * Complex.I * a) (2 * Complex.I * b) (starRingEnd ℂ a) (starRingEnd ℂ b)) (pderiv i (H 6)) = 0 := by rw [← K1]; exact sl
  rw [sl', mul_zero, zero_add] at e6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [lo.1 0 (by norm_num), lo.1 1 (by norm_num), lo.1 2 (by norm_num), lo.1 3 (by norm_num), lo.2, h.odd hP (d := 5) (by norm_num) (by decide), h.odd hP (d := 7) (by norm_num) (by decide), e6, hK, light_square hn]
  push_cast; field_simp; ring

/-- **So the waves can part only so.** For any such condition with `c ≠ 0` there is one number `m`, the same in every direction: if waves run at `1 + s q²` with `s` going to `s0`, then `s0² = m (split3 n)²`. -/
theorem forced_waves (hA : AnalyticAt ℂ P 0) (hP : Kept P) {c : ℂ} (c0 : c ≠ 0) (hc : TwoAtLight P c) (hf : TogetherFirst P) :
    ∃ m : ℂ, ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → ∀ (s : ℝ → ℝ) (s0 : ℝ), Tendsto s (𝓝[>] 0) (𝓝 s0) → (∀ᶠ q in 𝓝[>] (0 : ℝ), P (inTime (q * (1 + s q * q ^ 2)) (ray q n)) = 0) → (s0 : ℂ) ^ 2 = m * split3 n ^ 2 := by
  obtain ⟨m, hm⟩ := forced hA hP hc hf
  refine ⟨m / (4 * c), fun n hn s s0 hs z => ?_⟩
  have a := hm n hn s s0 hs
  have b : Tendsto (fun q : ℝ => P (inTime (q * (1 + s q * q ^ 2)) (ray q n)) / (q : ℂ) ^ 8) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [z] with q hq; rw [hq, zero_div])
  have := tendsto_nhds_unique a b
  field_simp; linear_combination this

/-- **And if they part in the first order, it is by the sixth form.** Without the last condition: for waves that run at `1 + s q` there is one number `m`, and in the direction of the spinor `(a, b)` the condition over `q⁶` goes to `4 c s² + m |a b (a⁴ − b⁴)|²`. -/
theorem forced_first (hA : AnalyticAt ℂ P 0) (hP : Kept P) {c : ℂ} (hc : TwoAtLight P c) :
    ∃ m : ℂ, ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 → ∀ (s : ℝ → ℝ) (s0 : ℝ), Tendsto s (𝓝[>] 0) (𝓝 s0) →
      Tendsto (fun q : ℝ => P (inTime (q * (1 + s q * q)) (ray q (axisSpinor a b))) / (q : ℂ) ^ 6) (𝓝[>] 0) (𝓝 (4 * c * s0 ^ 2 + m * ‖sixth a b‖ ^ 2)) := by
  obtain ⟨H, hd, near⟩ := expand hA
  have h : Parts P H := ⟨hd, near⟩
  obtain ⟨m, hm⟩ := cone_six (hd 6) (h.kept hP (by norm_num))
  refine ⟨-(64 * m), fun a b hab s s0 hs => ?_⟩
  have hn : axisSpinor a b 0 ^ 2 + axisSpinor a b 1 ^ 2 + axisSpinor a b 2 ^ 2 = 1 := by have := (split_spinor hab).1; simp only [ofSpinor, axisSpinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢; linarith
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have he : Tendsto (fun q => s q * q) (𝓝[>] 0) (𝓝 0) := by simpa using square_small hs (k := 1) (by norm_num)
  have l0 := rest_small (k := 6) (by norm_num) (h.rest (n := axisSpinor a b) he)
  have hsC : Tendsto (fun q => (s q : ℂ)) (𝓝[>] 0) (𝓝 (s0 : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hs
  have l4 : Tendsto (fun q : ℝ => c * (2 * (s q : ℂ) + (s q : ℂ) * ((s q * q : ℝ) : ℂ)) ^ 2) (𝓝[>] 0) (𝓝 (c * (2 * (s0 : ℂ) + s0 * ((0 : ℝ) : ℂ)) ^ 2)) :=
    (((hsC.const_mul 2).add (hsC.mul ((Complex.continuous_ofReal.tendsto _).comp he))).pow 2).const_mul c
  have l6 := eval_tends (n := axisSpinor a b) he (H 6)
  have q2 : Tendsto (fun q : ℝ => (q : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun q : ℝ => (q : ℂ) ^ 2 := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa using this
  have l8 := q2.mul (eval_tends (n := axisSpinor a b) he (H 8))
  have v6 : MvPolynomial.eval (inTime 1 (axisSpinor a b)) (H 6) = -(64 * m) * ‖sixth a b‖ ^ 2 := by
    have e2 : sixth a b * sixth (starRingEnd ℂ a) (starRingEnd ℂ b) = ((‖sixth a b‖ : ℝ) : ℂ) ^ 2 := by
      have : sixth (starRingEnd ℂ a) (starRingEnd ℂ b) = starRingEnd ℂ (sixth a b) := by simp only [sixth, map_sub, map_mul, map_pow]
      rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have e1 : sixth (2 * Complex.I * a) (2 * Complex.I * b) = -64 * sixth a b := by
      have I6 : Complex.I ^ 6 = -1 := by linear_combination (Complex.I ^ 4 - Complex.I ^ 2 + 1) * I2
      simp only [sixth]; linear_combination 64 * (a * b * (a ^ 4 - b ^ 4)) * I6
    rw [light_cone hab, hm, e1, mul_assoc, e2]; ring
  have sum := ((l0.add l4).add l6).add l8
  rw [v6] at sum
  have lim : (0 : ℂ) + c * (2 * (s0 : ℂ) + s0 * ((0 : ℝ) : ℂ)) ^ 2 + -(64 * m) * ‖sixth a b‖ ^ 2 + 0 * MvPolynomial.eval (inTime 1 (axisSpinor a b)) (H 8) = 4 * c * s0 ^ 2 + -(64 * m) * ‖sixth a b‖ ^ 2 := by push_cast; ring
  rw [lim] at sum
  refine sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq : (q : ℂ) ≠ 0 := by have : 0 < q := hq; exact_mod_cast this.ne'
  set K := inTime 1 (axisSpinor a b) + ((s q * q : ℝ) : ℂ) • ![Complex.I, 0, 0, 0] with hK
  have lo := h.low hc K
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [lo.1 0 (by norm_num), lo.1 1 (by norm_num), lo.1 2 (by norm_num), lo.1 3 (by norm_num), lo.2, h.odd hP (d := 5) (by norm_num) (by decide), h.odd hP (d := 7) (by norm_num) (by decide), hK, light_square hn]
  push_cast; field_simp; ring

end RH.WaysJoins
