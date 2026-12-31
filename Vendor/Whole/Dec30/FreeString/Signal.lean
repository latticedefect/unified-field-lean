import Vendor.Whole.Dec30.FreeString.Defs

/-!
# The signal of the string has speed one

The commutator and the real part of the Green function of the string of `N` points, averaged over two boxes of width `2r`, after the real time `t`
(in units of the circle), as `N → ∞`, uniformly in the places of the boxes. The proof is in `NOTES.md`, section 7.

* `quad_box`: the form between two boxes is `(1/N) ∑_k f(ν_k) β_k² cos(2πk(i−j)/N)`, `β_k` the average of `cos(2πkl/N)` over `|l| ≤ m`.
* `form_near`: it tends to its Fourier series, uniformly in `i`, `j`.
* `signal_outside`, `signal_inside`: it tends to `0` when the boxes are farther apart than `t`, and to `1/4` when they are nearer and the signal has not yet gone round the
  circle (`d + t + 2r < 1`).
* `green_real_ge`: the real part is bounded below.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

namespace Signal

/-! ## 1. The form between two boxes -/

/-- The average of `cos(2πkl/N)` over `|l| ≤ m`. -/
def avg (N m k : ℕ) : ℝ := ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), Real.cos (2 * π * k / N * ((l : ℝ) - m))

theorem sum_sin_centred (m : ℕ) (θ : ℝ) : ∑ l ∈ Finset.range (2 * m + 1), Real.sin (θ * ((l : ℝ) - m)) = 0 := by
  have h := Finset.sum_range_reflect (fun l : ℕ => Real.sin (θ * ((l : ℝ) - m))) (2 * m + 1)
  have h2 : ∑ l ∈ Finset.range (2 * m + 1), Real.sin (θ * (((2 * m + 1 - 1 - l : ℕ) : ℝ) - m)) =
      -∑ l ∈ Finset.range (2 * m + 1), Real.sin (θ * ((l : ℝ) - m)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [← Real.sin_neg, Nat.add_sub_cancel, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  linarith [h2.symm.trans h]

theorem sum_cos_shift (m : ℕ) (A θ : ℝ) : ∑ l ∈ Finset.range (2 * m + 1), Real.cos (A + θ * ((l : ℝ) - m)) =
    Real.cos A * ∑ l ∈ Finset.range (2 * m + 1), Real.cos (θ * ((l : ℝ) - m)) := by
  simp_rw [Real.cos_add]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sin_centred, mul_zero, sub_zero]

variable {N : ℕ}

/-- The place of the `l`-th point of the box around `i`. -/
def spot [NeZero N] (m : ℕ) (i : Fin N) (l : ℕ) : Fin N := ⟨((i : ℕ) + l + m * (N - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem spot_eq [NeZero N] (m : ℕ) (i : Fin N) (l : ℕ) : ∃ z : ℤ, ((spot m i l : ℕ) : ℝ) = (i : ℝ) + ((l : ℝ) - m) + N * z := by
  have h1 := Nat.mod_add_div ((i : ℕ) + l + m * (N - 1)) N
  have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (NeZero.one_le (n := N)), Nat.cast_one]
  have h3 : ((spot m i l : ℕ) : ℝ) + N * ((((i : ℕ) + l + m * (N - 1)) / N : ℕ) : ℝ) = (i : ℕ) + l + m * ((N : ℝ) - 1) := by
    rw [← h2]
    exact_mod_cast h1
  refine ⟨(m : ℤ) - ((((i : ℕ) + l + m * (N - 1)) / N : ℕ) : ℤ), ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linarith

theorem sum_box [NeZero N] (m : ℕ) (i : Fin N) (φ : Fin N → ℝ) :
    ∑ j, box m i j * φ j = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), φ (spot m i l) := by
  have h : ∀ j : Fin N, box m i j * φ j = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), if spot m i l = j then φ j else 0 := fun j => by
    rw [box, mul_assoc, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : (((i : ℕ) + l + m * (N - 1)) % N = (j : ℕ) % N) ↔ spot m i l = j := by
      rw [Fin.ext_iff, Nat.mod_eq_of_lt j.2]; rfl
    simp only [e, ite_mul, one_mul, zero_mul]
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem circ_shift (hN : N ≠ 0) (f : ℝ → ℝ) (x : ℝ) (z : ℤ) : circ N f (x + N * z) = circ N f x := by
  unfold circ
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : 2 * π * k * (x + N * z) / N = 2 * π * k * x / N + ((k * z : ℤ) : ℝ) * (2 * π) := by
    push_cast; field_simp
  rw [e, Real.cos_add_int_mul_two_pi]

/-- **The form of a function of the frequency between two boxes.** -/
theorem quad_box [NeZero N] (f : ℝ → ℝ) (m : ℕ) (i j : Fin N) : quad f (box m i) (box m j) =
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (nu N k) * (avg N m k ^ 2 * Real.cos (2 * π * k * (((i : ℝ) - j) / N))) := by
  have hN : N ≠ 0 := NeZero.ne N
  have h1 : quad f (box m i) (box m j) = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), (((2 * m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ l' ∈ Finset.range (2 * m + 1), circ N f (((i : ℝ) - j) + ((l : ℝ) - m) - ((l' : ℝ) - m))) := by
    unfold quad
    rw [sum_box]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold act
    simp_rw [mul_comm (circ N f _)]
    rw [sum_box]
    congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    obtain ⟨z, hz⟩ := spot_eq m i l
    obtain ⟨z', hz'⟩ := spot_eq m j l'
    rw [hz, hz', show (i : ℝ) + ((l : ℝ) - m) + N * z - ((j : ℝ) + ((l' : ℝ) - m) + N * z') =
      (((i : ℝ) - j) + ((l : ℝ) - m) - ((l' : ℝ) - m)) + N * ((z - z' : ℤ) : ℝ) by push_cast; ring, circ_shift hN]
  have h2 : ∀ k : ℕ, ∑ l ∈ Finset.range (2 * m + 1), ∑ l' ∈ Finset.range (2 * m + 1),
      Real.cos (2 * π * k * (((i : ℝ) - j) + ((l : ℝ) - m) - ((l' : ℝ) - m)) / N) =
      Real.cos (2 * π * k * (((i : ℝ) - j) / N)) * (∑ l ∈ Finset.range (2 * m + 1), Real.cos (2 * π * k / N * ((l : ℝ) - m))) ^ 2 := fun k => by
    have e : ∀ l l' : ℕ, 2 * π * k * (((i : ℝ) - j) + ((l : ℝ) - m) - ((l' : ℝ) - m)) / N =
        (2 * π * k * (((i : ℝ) - j) / N) + 2 * π * k / N * ((l : ℝ) - m)) + (-(2 * π * k / N)) * ((l' : ℝ) - m) := fun l l' => by ring
    simp_rw [e, sum_cos_shift, neg_mul, Real.cos_neg]
    rw [← Finset.sum_mul, sum_cos_shift]
    ring
  have h3 : ∑ l ∈ Finset.range (2 * m + 1), ∑ l' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.range N,
      f (nu N k) * Real.cos (2 * π * k * (((i : ℝ) - j) + ((l : ℝ) - m) - ((l' : ℝ) - m)) / N) =
      ∑ k ∈ Finset.range N, f (nu N k) * (Real.cos (2 * π * k * (((i : ℝ) - j) / N)) *
        (∑ l ∈ Finset.range (2 * m + 1), Real.cos (2 * π * k / N * ((l : ℝ) - m))) ^ 2) := by
    simp_rw [← h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun l' _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have h4 : ∑ k ∈ Finset.range N, f (nu N k) * (avg N m k ^ 2 * Real.cos (2 * π * k * (((i : ℝ) - j) / N))) =
      (((2 * m + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ k ∈ Finset.range N, f (nu N k) * (Real.cos (2 * π * k * (((i : ℝ) - j) / N)) *
        (∑ l ∈ Finset.range (2 * m + 1), Real.cos (2 * π * k / N * ((l : ℝ) - m))) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold avg
    ring
  rw [h1, h4, ← h3]
  unfold circ
  simp_rw [← Finset.mul_sum]
  ring

/-! ## 2. The average of a cosine over a box -/

theorem avg_mul_sin (N m k : ℕ) : avg N m k * (((2 * m + 1 : ℕ) : ℝ) * Real.sin (π * k / N)) = Real.sin (((2 * m + 1 : ℕ) : ℝ) * (π * k / N)) := by
  have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set θ : ℝ := π * k / N with hθ
  have h : (∑ l ∈ Finset.range (2 * m + 1), Real.cos (2 * π * k / N * ((l : ℝ) - m))) * (2 * Real.sin θ) =
      ∑ l ∈ Finset.range (2 * m + 1), (Real.sin (θ * (2 * ((l + 1 : ℕ) : ℝ) - 2 * m - 1)) - Real.sin (θ * (2 * ((l : ℕ) : ℝ) - 2 * m - 1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.sin_sub_sin]
    have e1 : (θ * (2 * ((l + 1 : ℕ) : ℝ) - 2 * m - 1) - θ * (2 * ((l : ℕ) : ℝ) - 2 * m - 1)) / 2 = θ := by push_cast; ring
    have e2 : (θ * (2 * ((l + 1 : ℕ) : ℝ) - 2 * m - 1) + θ * (2 * ((l : ℕ) : ℝ) - 2 * m - 1)) / 2 = 2 * π * k / N * ((l : ℝ) - m) := by
      rw [hθ]; push_cast; ring
    rw [e1, e2]
    ring
  rw [Finset.sum_range_sub (fun l : ℕ => Real.sin (θ * (2 * (l : ℝ) - 2 * m - 1)))] at h
  have e3 : θ * (2 * ((2 * m + 1 : ℕ) : ℝ) - 2 * m - 1) = ((2 * m + 1 : ℕ) : ℝ) * θ := by push_cast; ring
  have e4 : θ * (2 * ((0 : ℕ) : ℝ) - 2 * m - 1) = -(((2 * m + 1 : ℕ) : ℝ) * θ) := by push_cast; ring
  rw [e3, e4, Real.sin_neg] at h
  unfold avg
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hm, one_mul]
  linarith

theorem abs_avg_le_one (N m k : ℕ) : |avg N m k| ≤ 1 := by
  have hm : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  unfold avg
  rw [abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_one₀ hm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => Real.abs_cos_le_one _).trans ?_)
  simp

theorem avg_zero (N m : ℕ) : avg N m 0 = 1 := by
  have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold avg
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hm

/-- `4k ≤ N ν_k` for `k ≤ N/2`. -/
theorem nu_ge {k : ℕ} (hN : N ≠ 0) (hk : 2 * k ≤ N) : 4 * (k : ℝ) ≤ N * nu N k := by
  have hN' : (0 : ℝ) < N := by positivity
  have hk' : 2 * (k : ℝ) ≤ N := by exact_mod_cast hk
  have h := Real.mul_le_sin (x := π * k / N) (by positivity) (by
    rw [div_le_div_iff₀ hN' two_pos]; nlinarith [Real.pi_pos])
  have e : 2 / π * (π * k / N) = 2 * k / N := by field_simp
  rw [e, div_le_iff₀ hN'] at h
  unfold nu
  linarith

theorem box_ge {r : ℝ} (N : ℕ) : r * N ≤ ((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one (r * N)
  push_cast
  have : (0 : ℝ) ≤ ⌊r * N⌋₊ := Nat.cast_nonneg _
  linarith

theorem abs_avg_le {r : ℝ} (hr : 0 < r) {k : ℕ} (hN : N ≠ 0) (hk : 2 * k ≤ N) (hk0 : k ≠ 0) : |avg N ⌊r * N⌋₊ k| ≤ 1 / (2 * r * k) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hk' : (0 : ℝ) < k := by positivity
  have h1 := nu_ge hN hk
  have h2 := box_ge (r := r) N
  have h3 : |avg N ⌊r * N⌋₊ k| * (((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) * Real.sin (π * k / N)) ≤ 1 := by
    have hs : 0 ≤ Real.sin (π * k / N) := by
      unfold nu at h1
      by_contra hc
      push Not at hc
      nlinarith
    calc _ = |avg N ⌊r * N⌋₊ k * (((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) * Real.sin (π * k / N))| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)]
      _ ≤ 1 := by rw [avg_mul_sin]; exact Real.abs_sin_le_one _
  have h4 : 2 * r * k ≤ ((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) * Real.sin (π * k / N) := by
    unfold nu at h1
    have hs : 2 * k / N ≤ Real.sin (π * k / N) := by rw [div_le_iff₀ hN']; linarith
    calc 2 * r * k = (r * N) * (2 * k / N) := by field_simp
      _ ≤ _ := mul_le_mul h2 hs (by positivity) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans h3

theorem tendsto_sin_mul (c : ℝ) (hc : c ≠ 0) : Tendsto (fun N : ℕ => (N : ℝ) * Real.sin (c / N)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun N : ℕ => c * Real.sinc (c / N)) atTop (𝓝 (c * Real.sinc 0)) :=
    ((Real.continuous_sinc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat c)).const_mul c
  rw [Real.sinc_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero (div_ne_zero hc hN')]
  field_simp

theorem tendsto_nu {k : ℕ} (hk : k ≠ 0) : Tendsto (fun N : ℕ => (N : ℝ) * nu N k) atTop (𝓝 (2 * π * k)) := by
  have h := (tendsto_sin_mul (π * k) (by positivity)).const_mul 2
  refine (h.congr fun N => ?_).trans (by rw [mul_assoc])
  unfold nu; ring

theorem tendsto_width {r : ℝ} (hr : 0 < r) : Tendsto (fun N : ℕ => ((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) / N) atTop (𝓝 (2 * r)) := by
  have h1 := ((tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have h2 := h1.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- The limit of `β_k`: `sin(2πkr)/(2πkr)`. -/
theorem tendsto_avg {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => avg N ⌊r * N⌋₊ k) atTop (𝓝 (Real.sin (2 * π * k * r) / (2 * π * k * r))) := by
  have hk' : (0 : ℝ) < k := by positivity
  have hpk : π * k ≠ 0 := by positivity
  have h1 := tendsto_width hr
  have h2 := tendsto_sin_mul (π * k) hpk
  have h3 : Tendsto (fun N : ℕ => Real.sin (((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) / N * (π * k)) /
      (((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) / N * (N * Real.sin (π * k / N)))) atTop (𝓝 (Real.sin (2 * r * (π * k)) / (2 * r * (π * k)))) :=
    ((Real.continuous_sin.tendsto _).comp (h1.mul_const _)).div (h1.mul h2) (by positivity)
  have e : Real.sin (2 * r * (π * k)) / (2 * r * (π * k)) = Real.sin (2 * π * k * r) / (2 * π * k * r) := by
    rw [show 2 * r * (π * k) = 2 * π * k * r by ring]
  rw [← e]
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * k)] with N hN
  have hN0 : N ≠ 0 := by omega
  have hN' : (0 : ℝ) < N := by positivity
  have h5 := nu_ge hN0 hN
  have h6 : (N : ℝ) * Real.sin (π * k / N) ≠ 0 := by unfold nu at h5; intro h; nlinarith
  have h7 : Real.sin (π * k / N) ≠ 0 := right_ne_zero_of_mul h6
  have h8 : ((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff (mul_ne_zero (div_ne_zero h8 hN'.ne') h6)]
  have h9 := avg_mul_sin N ⌊r * N⌋₊ k
  rw [show ((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) / N * (π * k) = ((2 * ⌊r * N⌋₊ + 1 : ℕ) : ℝ) * (π * k / N) by ring, ← h9]
  field_simp

/-! ## 3. The form as a series -/

/-- One for `k < N/2`, one half at `k = N/2`, zero beyond. -/
def half (N k : ℕ) : ℝ := if 2 * k < N then 1 else if 2 * k = N then 1 / 2 else 0

theorem half_add {k : ℕ} (hk : k ≤ N) : half N k + half N (N - k) = 1 := by
  unfold half
  rcases lt_trichotomy (2 * k) N with h | h | h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), zero_add]

theorem half_zero {k : ℕ} (hk : N < 2 * k) : half N k = 0 := by
  unfold half
  rw [if_neg (by omega), if_neg (by omega)]

theorem abs_half_le (N k : ℕ) : |half N k| ≤ 1 := by
  unfold half
  split_ifs <;> norm_num [abs_of_pos]

/-- The `k`-th coefficient of the form at size `N`. -/
def coef (g : ℝ → ℝ) (t r : ℝ) (N k : ℕ) : ℝ := half N k * (g (t * N * nu N k) / (N * nu N k)) * avg N ⌊r * N⌋₊ k ^ 2

/-- Its limit. -/
def coefLim (g : ℝ → ℝ) (t r : ℝ) (k : ℕ) : ℝ := g (2 * π * k * t) / (2 * π * k) * (Real.sin (2 * π * k * r) / (2 * π * k * r)) ^ 2

theorem cos_reflect {k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) (z : ℤ) : Real.cos (2 * π * (N - k : ℕ) / N * z) = Real.cos (2 * π * k / N * z) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : 2 * π * (N - k : ℕ) / N * z = -(2 * π * k / N * z) + (z : ℝ) * (2 * π) := by
    rw [Nat.cast_sub hk]; field_simp; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem avg_reflect {k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) (m : ℕ) : avg N m (N - k) = avg N m k := by
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := cos_reflect hN hk ((l : ℤ) - m)
  push_cast at h
  exact h

theorem nu_reflect {k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) : nu N (N - k) = nu N k := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  unfold nu
  have e : π * (N - k : ℕ) / N = π - π * k / N := by rw [Nat.cast_sub hk]; field_simp
  rw [e, Real.sin_pi_sub]

theorem nu_zero' (N : ℕ) : nu N 0 = 0 := by simp [nu]

theorem nu_pos' {k : ℕ} (hk0 : k ≠ 0) (hk : k < N) : 0 < nu N k := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hk1 : (k : ℝ) < N := by exact_mod_cast hk
  have hk' : (0 : ℝ) < k := by positivity
  refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ hN']
  nlinarith [Real.pi_pos]

/-- **The form between two boxes is a series**, for a function `f ν = g(tNν)/(2ν)` with the value `a` at `ν = 0`. -/
theorem quad_eq_tsum [NeZero N] (g f : ℝ → ℝ) (t r a : ℝ) (hf : ∀ ν, f ν = if ν = 0 then a else g (t * N * ν) / (2 * ν)) (i j : Fin N) :
    quad f (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ j) = a / N + ∑' k : ℕ, coef g t r N k * Real.cos (2 * π * k * (((i : ℝ) - j) / N)) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set m := ⌊r * N⌋₊ with hm
  set B : ℕ → ℝ := fun k => g (t * N * nu N k) / (2 * nu N k) * (avg N m k ^ 2 * Real.cos (2 * π * k * (((i : ℝ) - j) / N))) with hB
  have hBN : B N = 0 := by
    have : nu N N = 0 := by rw [← nu_reflect hN le_rfl, Nat.sub_self, nu_zero']
    simp [hB, this]
  have hBr : ∀ k ≤ N, B (N - k) = B k := fun k hk => by
    have h := cos_reflect hN hk ((i : ℤ) - j)
    push_cast at h
    simp only [hB]
    rw [nu_reflect hN hk, avg_reflect hN hk]
    rw [show 2 * π * ((N - k : ℕ) : ℝ) * (((i : ℝ) - j) / N) = 2 * π * ((N - k : ℕ) : ℝ) / N * ((i : ℝ) - j) by ring, h]
    rw [show 2 * π * (k : ℝ) / N * ((i : ℝ) - j) = 2 * π * k * (((i : ℝ) - j) / N) by ring]
  have h1 : ∑ k ∈ Finset.range N, f (nu N k) * (avg N m k ^ 2 * Real.cos (2 * π * k * (((i : ℝ) - j) / N))) = a + ∑ k ∈ Finset.range N, B k := by
    have e : ∀ k ∈ Finset.range N, f (nu N k) * (avg N m k ^ 2 * Real.cos (2 * π * k * (((i : ℝ) - j) / N))) = (if k = 0 then a else 0) + B k := fun k hk => by
      by_cases h0 : k = 0
      · subst h0
        simp [hB, hf, nu_zero', avg_zero]
      · rw [if_neg h0, hf, if_neg (nu_pos' h0 (Finset.mem_range.1 hk)).ne', zero_add]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.pos_of_ne_zero hN))]
  have h2 : ∑ k ∈ Finset.range N, B k = 2 * ∑ k ∈ Finset.range (N + 1), half N k * B k := by
    have e1 : ∑ k ∈ Finset.range N, B k = ∑ k ∈ Finset.range (N + 1), B k := by rw [Finset.sum_range_succ, hBN, add_zero]
    have e2 : ∑ k ∈ Finset.range (N + 1), half N (N - k) * B k = ∑ k ∈ Finset.range (N + 1), half N k * B k := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ N := by have := Finset.mem_range.1 hk; omega
      rw [Nat.add_sub_cancel, hBr k hk', Nat.sub_sub_self hk']
    rw [e1, two_mul]
    nth_rw 2 [← e2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← add_mul, half_add (by have := Finset.mem_range.1 hk; omega), one_mul]
  have h3 : ∑' k : ℕ, coef g t r N k * Real.cos (2 * π * k * (((i : ℝ) - j) / N)) =
      ∑ k ∈ Finset.range (N + 1), coef g t r N k * Real.cos (2 * π * k * (((i : ℝ) - j) / N)) := by
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    unfold coef
    rw [half_zero (by omega), zero_mul, zero_mul, zero_mul]
  rw [quad_box, h1, h2, h3, mul_add, ← div_eq_inv_mul]
  congr 1
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hB, coef]
  rw [← hm]
  by_cases h0 : nu N k = 0
  · simp [h0]
  · field_simp

/-! ## 4. The limit, uniformly in the places of the boxes -/

theorem abs_coef_le {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1) (t : ℝ) {r : ℝ} (hr : 0 < r) (N k : ℕ) :
    |coef g t r N k| ≤ 1 / (16 * r ^ 2) * (1 / (k : ℝ) ^ 3) := by
  have h0 : 0 ≤ 1 / (16 * r ^ 2) * (1 / (k : ℝ) ^ 3) := by positivity
  rcases lt_or_ge N (2 * k) with h | h
  · rw [coef, half_zero h, zero_mul, zero_mul, abs_zero]; exact h0
  rcases eq_or_ne k 0 with rfl | hk
  · rw [coef, nu_zero', mul_zero, mul_zero, div_zero, mul_zero, zero_mul, abs_zero]; exact h0
  have hN : N ≠ 0 := by omega
  have hk' : (0 : ℝ) < k := by positivity
  have h1 := nu_ge hN h
  have h2 := abs_avg_le hr hN h hk
  have h3 : |g (t * N * nu N k) / (N * nu N k)| ≤ 1 / (4 * k) := by
    rw [abs_div, abs_of_pos (a := (N : ℝ) * nu N k) (by linarith)]
    exact div_le_div₀ zero_le_one (hb _) (by positivity) h1
  have h4 : |avg N ⌊r * N⌋₊ k| ^ 2 ≤ (1 / (2 * r * k)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [coef, abs_mul, abs_mul, abs_pow]
  calc |half N k| * |g (t * N * nu N k) / (N * nu N k)| * |avg N ⌊r * N⌋₊ k| ^ 2 ≤ 1 * (1 / (4 * k)) * (1 / (2 * r * k)) ^ 2 :=
        mul_le_mul (mul_le_mul (abs_half_le _ _) h3 (abs_nonneg _) zero_le_one) h4 (by positivity) (by positivity)
    _ = 1 / (16 * r ^ 2) * (1 / (k : ℝ) ^ 3) := by field_simp; norm_num

theorem tendsto_coef {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Tendsto (fun N : ℕ => coef g t r N k) atTop (𝓝 (coefLim g t r k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [coef, coefLim, nu_zero']
  have hk' : (0 : ℝ) < k := by positivity
  have h1 := tendsto_nu hk
  have h2 : Tendsto (fun N : ℕ => g (t * (N * nu N k)) / (N * nu N k)) atTop (𝓝 (g (t * (2 * π * k)) / (2 * π * k))) :=
    ((hg.tendsto _).comp (h1.const_mul t)).div h1 (by positivity)
  have h3 := h2.mul ((tendsto_avg hr hk).pow 2)
  rw [mul_comm t] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * k)] with N hN
  rw [coef, half, if_pos hN, one_mul, mul_assoc t]

theorem abs_coefLim_le {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (t : ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    |coefLim g t r k| ≤ 1 / (16 * r ^ 2) * (1 / (k : ℝ) ^ 3) :=
  le_of_tendsto (tendsto_coef hg t hr k).abs (Eventually.of_forall fun N => abs_coef_le hb t hr N k)

theorem summable_cube (C : ℝ) : Summable fun k : ℕ => C * (1 / (k : ℝ) ^ 3) :=
  (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left C

theorem circDist_one (x y : ℝ) : circDist 1 x y = |x - y - round (x - y)| := by
  rw [circDist, AddCircle.norm_eq, inv_one, one_mul, mul_one]

theorem cos_circDist (k : ℕ) (x y : ℝ) : Real.cos (2 * π * k * circDist 1 x y) = Real.cos (2 * π * k * (x - y)) := by
  rw [circDist_one, ← Real.cos_abs, abs_mul, abs_abs, ← abs_mul, Real.cos_abs,
    show 2 * π * k * (x - y - round (x - y)) = 2 * π * k * (x - y) + ((-(k * round (x - y)) : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

/-- **The form between two boxes tends to its Fourier series, uniformly in the places of the boxes.** -/
theorem form_near {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (t : ℝ) {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (f : ℝ → ℝ) (a : ℝ), (∀ ν, f ν = if ν = 0 then a else g (t * N * ν) / (2 * ν)) → ∀ i j : Fin N,
      |quad f (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ j) - (a / N + ∑' k : ℕ, coefLim g t r k * Real.cos (2 * π * k * circDist 1 ((i : ℝ) / N) ((j : ℝ) / N)))| ≤ η := by
  set C : ℝ := 1 / (16 * r ^ 2) with hC
  have hs := summable_cube C
  have h1 : Tendsto (fun N : ℕ => ∑' k : ℕ, |coef g t r N k - coefLim g t r k|) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (hs.add hs) (fun k => ?_) (Eventually.of_forall fun N k => ?_)
    · have := ((tendsto_coef hg t hr k).sub_const (coefLim g t r k)).abs
      rwa [sub_self, abs_zero] at this
    · rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_coef_le hb t hr N k) (abs_coefLim_le hg hb t hr k))
  rw [tsum_zero] at h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hη))
  refine ⟨N₀, fun N _ hN f a hf i j => ?_⟩
  refine le_trans ?_ (hN₀ N hN).le
  rw [quad_eq_tsum g f t r a hf i j, add_sub_add_left_eq_sub, sub_div]
  simp_rw [cos_circDist]
  have hc : ∀ (u : ℕ → ℝ), (∀ k, |u k| ≤ C * (1 / (k : ℝ) ^ 3)) → Summable fun k : ℕ => u k * Real.cos (2 * π * k * ((i : ℝ) / N - (j : ℝ) / N)) := fun u hu =>
    Summable.of_norm_bounded hs fun k => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hu k)
  rw [← (hc _ (abs_coef_le hb t hr N)).tsum_sub (hc _ (abs_coefLim_le hg hb t hr))]
  have hd : Summable fun k : ℕ => |coef g t r N k - coefLim g t r k| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k => (abs_sub _ _).trans (add_le_add (abs_coef_le hb t hr N k) (abs_coefLim_le hg hb t hr k))) (hs.add hs)
  refine (Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded hd.hasSum fun k => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-! ## 5. The series of the commutator -/

theorem hasSum_sin_cube {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => Real.sin (2 * π * k * y) * (1 / (k : ℝ) ^ 3)) (2 * π ^ 3 / 3 * (y ^ 3 - 3 / 2 * y ^ 2 + y / 2)) := by
  have h := hasSum_one_div_nat_pow_mul_sin one_ne_zero hy
  have e : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1 + 1))).eval y = y ^ 3 - 3 / 2 * y ^ 2 + y / 2 := by
    rw [show 2 * 1 + 1 = 3 from rfl, Polynomial.eval_map]
    simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval₂_add, Polynomial.eval₂_monomial]
    rw [Finset.sum_range_zero, Polynomial.eval₂_zero, zero_add, _root_.bernoulli_one]
    rw [bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three]
    simp [Nat.choose]
    ring
  rw [e] at h
  convert! h using 1
  · ext k; ring
  · rw [show (2 * 1 + 1 : ℕ).factorial = 6 from rfl]; push_cast; ring

/-- The second difference of the cubic. -/
theorem hasSum_second {r y : ℝ} (hr : 0 < r) (h0 : 2 * r ≤ y) (h1 : y + 2 * r ≤ 1) :
    HasSum (fun k : ℕ => Real.sin (2 * π * k * y) * (1 - Real.cos (2 * (2 * π * k * r))) * (1 / (k : ℝ) ^ 3)) (4 * π ^ 3 * r ^ 2 * (1 - 2 * y)) := by
  have a := hasSum_sin_cube (y := y) ⟨by linarith, by linarith⟩
  have b := (hasSum_sin_cube (y := y + 2 * r) ⟨by linarith, by linarith⟩).mul_left (1 / 2)
  have c := (hasSum_sin_cube (y := y - 2 * r) ⟨by linarith, by linarith⟩).mul_left (1 / 2)
  have h := (a.sub b).sub c
  convert! h using 1
  · ext k
    rw [show 2 * π * k * (y + 2 * r) = 2 * π * k * y + 2 * (2 * π * k * r) by ring, show 2 * π * k * (y - 2 * r) = 2 * π * k * y - 2 * (2 * π * k * r) by ring,
      Real.sin_add, Real.sin_sub]
    ring
  · ring

theorem coefLim_sin (t x : ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) : coefLim Real.sin t r k * Real.cos (2 * π * k * x) =
    1 / (32 * π ^ 3 * r ^ 2) * (Real.sin (2 * π * k * (t + x)) * (1 - Real.cos (2 * (2 * π * k * r))) * (1 / (k : ℝ) ^ 3) +
      Real.sin (2 * π * k * (t - x)) * (1 - Real.cos (2 * (2 * π * k * r))) * (1 / (k : ℝ) ^ 3)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [coefLim]
  have hk' : (0 : ℝ) < k := by positivity
  rw [coefLim, div_pow, Real.sin_sq_eq_half_sub, mul_add (2 * π * k), mul_sub (2 * π * k), Real.sin_add, Real.sin_sub]
  field_simp
  ring

theorem hasSum_inside {r t x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (h1 : x + 2 * r ≤ t) (h2 : t + x + 2 * r ≤ 1) :
    HasSum (fun k : ℕ => coefLim Real.sin t r k * Real.cos (2 * π * k * x)) (1 / 4 - t / 2) := by
  have a := hasSum_second (y := t + x) hr (by linarith) (by linarith)
  have b := hasSum_second (y := t - x) hr (by linarith) (by linarith)
  have h := (a.add b).mul_left (1 / (32 * π ^ 3 * r ^ 2))
  simp_rw [coefLim_sin t x hr]
  convert! h using 1
  field_simp
  ring

theorem hasSum_outside {r t x : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (h1 : t + 2 * r ≤ x) (h2 : x ≤ 1 / 2) :
    HasSum (fun k : ℕ => coefLim Real.sin t r k * Real.cos (2 * π * k * x)) (-(t / 2)) := by
  have a := hasSum_second (y := t + x) hr (by linarith) (by linarith)
  have b := (hasSum_second (y := x - t) hr (by linarith) (by linarith)).neg
  have h := (a.add b).mul_left (1 / (32 * π ^ 3 * r ^ 2))
  have e : ∀ k : ℕ, Real.sin (2 * π * k * (t - x)) = -Real.sin (2 * π * k * (x - t)) := fun k => by rw [← Real.sin_neg]; congr 1; ring
  simp_rw [coefLim_sin t x hr, e, neg_mul]
  convert! h using 1
  field_simp
  ring

/-! ## 6. The real part is bounded below -/

/-- `q` keeps the bound `∑ ρ^k cos(kθ)/k = −log|1 − ρe^{iθ}| ≥ −log 2` for every `θ`. -/
def Good (ρ : ℝ) (q : ℕ → ℝ) : Prop := (∀ k, |q k| ≤ 1) ∧ ∀ θ : ℝ, -Real.log 2 ≤ ∑' k : ℕ, ρ ^ k / k * (q k * Real.cos (k * θ))

theorem summable_good {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {q : ℕ → ℝ} (hq : ∀ k, |q k| ≤ 1) : Summable fun k : ℕ => ρ ^ k / k * q k := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) fun k => ?_
  have hp : 0 ≤ ρ ^ k := pow_nonneg h0 k
  have h2 : ρ ^ k / k ≤ ρ ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact div_le_self hp (by exact_mod_cast hk)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (Nat.cast_nonneg _))]
  exact (mul_le_of_le_one_right (div_nonneg hp (Nat.cast_nonneg _)) (hq k)).trans h2

theorem abs_mul_cos_le {q : ℝ} (hq : |q| ≤ 1) (θ : ℝ) : |q * Real.cos θ| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ hq (abs_nonneg _) (Real.abs_cos_le_one _)

theorem good_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Good ρ fun _ => 1 := by
  refine ⟨fun _ => by simp, fun θ => ?_⟩
  set z : ℂ := (ρ : ℂ) * Complex.exp (θ * Complex.I) with hz
  have hn : ‖z‖ = ρ := by rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log (z := z) (by rw [hn]; exact h1))
  have e : ∀ k : ℕ, (z ^ k / k).re = ρ ^ k / k * (1 * Real.cos (k * θ)) := fun k => by
    have : z ^ k / k = ((ρ ^ k / k : ℝ) : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, one_mul]
  simp_rw [e] at h
  rw [h.tsum_eq, Complex.neg_re, Complex.log_re, neg_le_neg_iff]
  refine Real.log_le_log (norm_pos_iff.2 fun h2 => ?_) ?_
  · have : ‖z‖ = 1 := by rw [← sub_eq_zero.1 h2, norm_one]
    linarith
  · calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one, hn]; linarith

theorem Good.cos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {q : ℕ → ℝ} (hq : Good ρ q) (a : ℝ) : Good ρ fun k => q k * Real.cos (k * a) := by
  refine ⟨fun k => abs_mul_cos_le (hq.1 k) _, fun θ => ?_⟩
  have e : ∀ k : ℕ, ρ ^ k / k * (q k * Real.cos (k * a) * Real.cos (k * θ)) =
      1 / 2 * (ρ ^ k / k * (q k * Real.cos (k * (θ + a))) + ρ ^ k / k * (q k * Real.cos (k * (θ - a)))) := fun k => by
    rw [mul_add (k : ℝ), mul_sub (k : ℝ), Real.cos_add, Real.cos_sub]; ring
  simp_rw [e]
  rw [tsum_mul_left, Summable.tsum_add (summable_good h0 h1 fun k => abs_mul_cos_le (hq.1 k) _) (summable_good h0 h1 fun k => abs_mul_cos_le (hq.1 k) _)]
  linarith [hq.2 (θ + a), hq.2 (θ - a)]

theorem Good.avg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {q : ℕ → ℝ} (hq : Good ρ q) (N m : ℕ) : Good ρ fun k => q k * avg N m k := by
  refine ⟨fun k => by rw [abs_mul]; exact mul_le_one₀ (hq.1 k) (abs_nonneg _) (abs_avg_le_one _ _ _), fun θ => ?_⟩
  have hm : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have e : ∀ k : ℕ, ρ ^ k / k * (q k * Signal.avg N m k * Real.cos (k * θ)) = ((2 * m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ l ∈ Finset.range (2 * m + 1), ρ ^ k / k * (q k * Real.cos (k * (2 * π / N * ((l : ℝ) - m))) * Real.cos (k * θ)) := fun k => by
    unfold Signal.avg
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [show ∀ l : ℕ, 2 * π * k / N * ((l : ℝ) - m) = k * (2 * π / N * ((l : ℝ) - m)) from fun l => by ring]
    ring
  simp_rw [e]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ => summable_good h0 h1 fun k => abs_mul_cos_le (abs_mul_cos_le (hq.1 k) _) _]
  have h2 : ∑ _l ∈ Finset.range (2 * m + 1), -Real.log 2 ≤ ∑ l ∈ Finset.range (2 * m + 1),
      ∑' k : ℕ, ρ ^ k / k * (q k * Real.cos (k * (2 * π / N * ((l : ℝ) - m))) * Real.cos (k * θ)) :=
    Finset.sum_le_sum fun l _ => (hq.cos h0 h1 _).2 θ
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  calc -Real.log 2 = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * (((2 * m + 1 : ℕ) : ℝ) * -Real.log 2) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hm).le

/-- `sin(2πkr)/(2πkr)`, the average of `cos(2πks)` over `|s| ≤ r`. -/
def sm (r : ℝ) (k : ℕ) : ℝ := Real.sin (2 * π * k * r) / (2 * π * k * r)

theorem good_sm {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {r : ℝ} (hr : 0 < r) (t x : ℝ) :
    -Real.log 2 ≤ ∑' k : ℕ, ρ ^ k / k * (Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x)) := by
  have h : ∀ N : ℕ, -Real.log 2 ≤ ∑' k : ℕ, ρ ^ k / k * (Real.cos (2 * π * k * t) * avg N ⌊r * N⌋₊ k * avg N ⌊r * N⌋₊ k * Real.cos (2 * π * k * x)) := fun N => by
    have := (((good_one h0 h1).cos h0 h1 (2 * π * t)).avg h0 h1 N ⌊r * N⌋₊).avg h0 h1 N ⌊r * N⌋₊ |>.2 (2 * π * x)
    convert! this using 6 with k
    all_goals ring_nf
  have hl : Tendsto (fun N : ℕ => ∑' k : ℕ, ρ ^ k / k * (Real.cos (2 * π * k * t) * avg N ⌊r * N⌋₊ k * avg N ⌊r * N⌋₊ k * Real.cos (2 * π * k * x))) atTop
      (𝓝 (∑' k : ℕ, ρ ^ k / k * (Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x)))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one h0 h1) (fun k => ?_) (Eventually.of_forall fun N k => ?_)
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have a := tendsto_avg hr hk
        exact (((a.const_mul (Real.cos (2 * π * k * t))).mul a).mul_const _).const_mul _
    · have hp : 0 ≤ ρ ^ k := pow_nonneg h0 k
      have h2 : ρ ^ k / k ≤ ρ ^ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · exact div_le_self hp (by exact_mod_cast hk)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (Nat.cast_nonneg _))]
      refine (mul_le_of_le_one_right (div_nonneg hp (Nat.cast_nonneg _)) (abs_mul_cos_le ?_ _)).trans h2
      rw [abs_mul, abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (abs_avg_le_one _ _ _)) (abs_nonneg _) (abs_avg_le_one _ _ _)
  exact ge_of_tendsto' hl h

/-- The limit of the real part is at least `−(log 2)/2π`. -/
theorem green_limit_ge {r : ℝ} (hr : 0 < r) (t x : ℝ) :
    -(Real.log 2 / (2 * π)) ≤ ∑' k : ℕ, coefLim Real.cos t r k * Real.cos (2 * π * k * x) := by
  have hρ0 : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 1) := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hρ1 : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hρ : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  have hsm : ∀ k : ℕ, |sm r k| ^ 2 ≤ 1 / (4 * π ^ 2 * r ^ 2) * (1 / (k : ℝ) ^ 2) := fun k => by
    rw [sq_abs, sm, div_pow]
    calc _ ≤ 1 / (2 * π * k * r) ^ 2 := div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
      _ = _ := by rw [one_div_mul_one_div]; congr 1; ring
  have hl : Tendsto (fun n : ℕ => ∑' k : ℕ, (1 - 1 / ((n : ℝ) + 1)) ^ k / k * (Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x))) atTop
      (𝓝 (∑' k : ℕ, 1 ^ k / k * (Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x)))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_cube (1 / (4 * π ^ 2 * r ^ 2))) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · exact ((hρ.pow k).div_const _).mul_const _
    · have hp : 0 ≤ (1 - 1 / ((n : ℝ) + 1)) ^ k := pow_nonneg (hρ0 n) k
      have hp1 : (1 - 1 / ((n : ℝ) + 1)) ^ k ≤ 1 := pow_le_one₀ (hρ0 n) (hρ1 n).le
      have h2 : |Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x)| ≤ |sm r k| ^ 2 := by
        rw [show Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x) = (Real.cos (2 * π * k * t) * Real.cos (2 * π * k * x)) * sm r k ^ 2 by ring,
          abs_mul, abs_pow]
        exact mul_le_of_le_one_left (by positivity) (abs_mul_cos_le (Real.abs_cos_le_one _) _)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (Nat.cast_nonneg _))]
      calc _ ≤ 1 / (k : ℝ) * (1 / (4 * π ^ 2 * r ^ 2) * (1 / (k : ℝ) ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hp1 (Nat.cast_nonneg _)) (h2.trans (hsm k)) (abs_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ (k : ℝ) 2, ← one_div_mul_one_div]; ring
  have h := ge_of_tendsto' hl fun n => good_sm (hρ0 n) (hρ1 n) hr t x
  have e : ∀ k : ℕ, coefLim Real.cos t r k * Real.cos (2 * π * k * x) =
      1 / (2 * π) * (1 ^ k / k * (Real.cos (2 * π * k * t) * sm r k * sm r k * Real.cos (2 * π * k * x))) := fun k => by
    rw [coefLim, sm, one_pow, ← div_div]; ring
  simp_rw [e]
  rw [tsum_mul_left]
  calc -(Real.log 2 / (2 * π)) = 1 / (2 * π) * -Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem sigF_eq (t : ℝ) (N : ℕ) (ν : ℝ) : sigF (t * N / 2) ν = if ν = 0 then t * N / 2 else Real.sin (t * N * ν) / (2 * ν) := by
  rw [sigF, show 2 * (t * N / 2) * ν = t * N * ν by ring]

end Signal

open Signal

/-- **No signal outside the light cone**: averaged over two boxes farther apart than the time `t`, the commutator of the string tends to `0`. -/
theorem signal_outside (r t d η : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hd : t + 2 * r < d) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ i j : Fin N,
    d ≤ circDist 1 ((i : ℝ) / N) ((j : ℝ) / N) → |quad (sigF (t * N / 2)) (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ j)| ≤ η := by
  obtain ⟨N₀, h⟩ := form_near Real.continuous_sin Real.abs_sin_le_one t hr hη
  refine ⟨N₀, fun N _ hN i j hij => ?_⟩
  have hN' : (N : ℝ) ≠ 0 := NeZero.ne _
  have h1 := h N hN _ _ (sigF_eq t N) i j
  have h2 : circDist 1 ((i : ℝ) / N) ((j : ℝ) / N) ≤ 1 / 2 := by rw [circDist_one]; exact abs_sub_round _
  rw [(hasSum_outside hr ht (hd.le.trans hij) h2).tsum_eq] at h1
  have e : t * N / 2 / N + -(t / 2) = 0 := by field_simp; ring
  rwa [e, sub_zero] at h1

/-- **The signal inside the light cone is `1/4`**: averaged over two boxes nearer than the time `t`, the commutator of the string tends to `1/4`. -/
theorem signal_inside (r t d η : ℝ) (hr : 0 < r) (hd : d + 2 * r < t) (ht : d + t + 2 * r < 1) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ i j : Fin N,
    circDist 1 ((i : ℝ) / N) ((j : ℝ) / N) ≤ d → |quad (sigF (t * N / 2)) (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ j) - 1 / 4| ≤ η := by
  obtain ⟨N₀, h⟩ := form_near Real.continuous_sin Real.abs_sin_le_one t hr hη
  refine ⟨N₀, fun N _ hN i j hij => ?_⟩
  have hN' : (N : ℝ) ≠ 0 := NeZero.ne _
  have h1 := h N hN _ _ (sigF_eq t N) i j
  have h2 : 0 ≤ circDist 1 ((i : ℝ) / N) ((j : ℝ) / N) := norm_nonneg _
  rw [(hasSum_inside hr h2 (by linarith) (by linarith)).tsum_eq] at h1
  have e : t * N / 2 / N + (1 / 4 - t / 2) = 1 / 4 := by field_simp; ring
  rwa [e] at h1

/-- The real part of the Green function after a real time, averaged over two boxes, is at least `−1` for all large `N`. -/
theorem green_real_ge (r t : ℝ) (hr : 0 < r) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ i j : Fin N,
    -1 ≤ quad (cosF (t * N / 2)) (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ j) := by
  obtain ⟨N₀, h⟩ := form_near Real.continuous_cos Real.abs_cos_le_one t hr (η := 1 / 2) (by norm_num)
  refine ⟨N₀, fun N _ hN i j => ?_⟩
  have h1 := (abs_le.1 (h N hN (cosF (t * N / 2)) 0 (fun ν => by rw [cosF, show 2 * (t * N / 2) * ν = t * N * ν by ring]) i j)).1
  have h2 := green_limit_ge hr t (circDist 1 ((i : ℝ) / N) ((j : ℝ) / N))
  have h3 : Real.log 2 / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  rw [zero_div, zero_add] at h1
  linarith

end RH.GravityLaw.FreeString
