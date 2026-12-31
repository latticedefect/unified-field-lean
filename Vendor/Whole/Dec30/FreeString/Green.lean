import Vendor.Whole.Dec30.FreeString.Circ

/-!
# The Green function of the closed string

`G_N(x) = circ N covF x` is the Green function of the closed string of `N` points without its centre of mass. Proved here:

* `green_step`: the difference of two neighbours is a cotangent, `G_N(x+1) − G_N(x) = −(1/2N) cot(π(2x+1)/2N)`. So `G_N` is at most
  `(3/8) log(N/x)` and a constant (`green_le_log`; the true rate is `1/2π`, and only a rate below `1/2` is used), and away from `0` neighbours differ by
  `O(1/x)` (`green_lip`).
* `second_moment`: `(1/N) ∑_x e^{θ G_N(x)}` is bounded for `0 ≤ θ ≤ 1`, uniformly in `N`; `exp_moment` is the same for `0 ≤ θ ≤ 2`.
* `box m i` is the average over the `2m + 1` points nearest `i`: `sum_box`, `box_symm`, `box_le`, `sum_box_mul`.
* `mollify`: averaging both ends of `e^{θ G_N}` over boxes of the fixed relative size `r` changes it little in the mean, uniformly in `N`.
* `box_bound`: a box of fixed relative size has a bounded form.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

variable {N : ℕ}

/-! ## 1. The average over neighbouring points -/

theorem box_nonneg (m : ℕ) (i j : Fin N) : 0 ≤ box m i j := by
  unfold box
  positivity

/-- The box counts the `l` with `i + l − m = j` on the circle. -/
theorem box_eq [NeZero N] (m : ℕ) (i j : Fin N) :
    box m i j = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), if (N : ℤ) ∣ ((i : ℕ) : ℤ) + l - m - ((j : ℕ) : ℤ) then (1 : ℝ) else 0 := by
  have hN : 1 ≤ N := NeZero.pos N
  unfold box
  rw [Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : (((i : ℕ) + l + m * (N - 1)) % N = (j : ℕ) % N) ↔ (N : ℤ) ∣ ((i : ℕ) : ℤ) + l - m - ((j : ℕ) : ℤ) := by
    have h1 : (((i : ℕ) + l + m * (N - 1)) % N = (j : ℕ) % N) ↔ (N : ℤ) ∣ ((j : ℕ) : ℤ) - (((i : ℕ) + l + m * (N - 1) : ℕ) : ℤ) := Nat.modEq_iff_dvd
    rw [h1, ← dvd_neg]
    have h2 : -(((j : ℕ) : ℤ) - (((i : ℕ) + l + m * (N - 1) : ℕ) : ℤ)) = (((i : ℕ) : ℤ) + l - m - ((j : ℕ) : ℤ)) + N * m := by
      push_cast [Nat.cast_sub hN]
      ring
    rw [h2]
    exact dvd_add_left (dvd_mul_right _ _)
  simp only [h]

/-- A function on the circle at an integer point. -/
theorem periodic_of_dvd {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) {x y : ℤ} (h : (N : ℤ) ∣ x - y) : F x = F y := by
  obtain ⟨q, hq⟩ := h
  have hp : Function.Periodic F (N : ℤ) := hF
  rw [show x = y + q * N by linarith]
  exact hp.int_mul q y

theorem sum_box_mul [NeZero N] (m : ℕ) (i : Fin N) {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) :
    ∑ j : Fin N, box m i j * F ((j : ℕ) : ℤ) = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), F (((i : ℕ) : ℤ) + l - m) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  simp_rw [box_eq, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  set x : ℤ := ((i : ℕ) : ℤ) + l - m with hx
  have h0 : 0 ≤ x % N := Int.emod_nonneg _ hN.ne'
  have h1 : x % N < N := Int.emod_lt_of_pos _ hN
  let j₀ : Fin N := ⟨(x % N).toNat, by omega⟩
  have hj₀ : (((j₀ : Fin N) : ℕ) : ℤ) = x % N := Int.toNat_of_nonneg h0
  have hd : (N : ℤ) ∣ x - (((j₀ : Fin N) : ℕ) : ℤ) := by
    rw [hj₀]
    exact Int.dvd_self_sub_emod
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos hd, one_mul]
    exact (periodic_of_dvd hF hd).symm
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h
    refine hj ((fin_dvd_sub_iff j j₀).1 ?_)
    have := hd.sub h
    rwa [sub_sub_sub_cancel_left] at this
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_box [NeZero N] (m : ℕ) (i : Fin N) : ∑ j, box m i j = 1 := by
  have h := sum_box_mul (N := N) m i (F := fun _ => 1) fun _ => rfl
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [h, inv_mul_cancel₀ (by positivity)]

theorem box_symm [NeZero N] (m : ℕ) (i j : Fin N) : box m i j = box m j i := by
  rw [box_eq, box_eq, ← Finset.sum_range_reflect _ (2 * m + 1)]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  have h : ((i : ℕ) : ℤ) + ((2 * m + 1 - 1 - l : ℕ) : ℤ) - m - ((j : ℕ) : ℤ) = -(((j : ℕ) : ℤ) + l - m - ((i : ℕ) : ℤ)) := by
    omega
  rw [h]
  simp only [dvd_neg]

theorem sum_box_left [NeZero N] (m : ℕ) (j : Fin N) : ∑ i, box m i j = 1 := by
  simp_rw [box_symm m _ j]
  exact sum_box m j

theorem box_le [NeZero N] {m : ℕ} (hm : 2 * m + 1 ≤ N) (i j : Fin N) : box m i j ≤ 1 / (2 * m + 1) := by
  rw [box_eq, one_div]
  push_cast
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Finset.sum_boole]
  have h : ((Finset.range (2 * m + 1)).filter fun l : ℕ => (N : ℤ) ∣ ((i : ℕ) : ℤ) + l - m - ((j : ℕ) : ℤ)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have h1 := ha.2.sub hb.2
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
    omega
  exact_mod_cast h

theorem sum_box_sq_le [NeZero N] {m : ℕ} (hm : 2 * m + 1 ≤ N) (i : Fin N) : ∑ j, box m i j ^ 2 ≤ 1 / (2 * m + 1) := by
  calc ∑ j, box m i j ^ 2 ≤ ∑ j, 1 / (2 * (m : ℝ) + 1) * box m i j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (box_le hm i j) (box_nonneg _ _ _)
    _ = 1 / (2 * m + 1) := by rw [← Finset.mul_sum, sum_box, mul_one]

/-! ## 2. The neighbours differ by a cotangent -/

theorem sum_sin_odd [NeZero N] {x : ℤ} (h0 : 0 ≤ x) (h1 : x < N) :
    ∑ k ∈ Finset.range N, Real.sin (π * k * (2 * x + 1) / N) = Real.cos (π * (2 * x + 1) / (2 * N)) / Real.sin (π * (2 * x + 1) / (2 * N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx1 : (x : ℝ) + 1 ≤ N := by exact_mod_cast h1
  set t : ℝ := π * (2 * x + 1) / (2 * N) with ht
  have hs : 0 < Real.sin t := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [ht, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  rw [eq_div_iff hs.ne', Finset.sum_mul]
  have e : ∀ k ∈ Finset.range N, Real.sin (π * k * (2 * x + 1) / N) * Real.sin t =
      Real.cos ((2 * k - 1) * t) / 2 - Real.cos ((2 * ((k + 1 : ℕ) : ℝ) - 1) * t) / 2 := by
    intro k _
    rw [show π * k * (2 * x + 1) / N = 2 * k * t by rw [ht]; field_simp, show (2 * (k : ℝ) - 1) * t = 2 * k * t - t by ring,
      show (2 * ((k + 1 : ℕ) : ℝ) - 1) * t = 2 * k * t + t by push_cast; ring, Real.cos_sub, Real.cos_add]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub' (fun k : ℕ => Real.cos ((2 * (k : ℝ) - 1) * t) / 2)]
  rw [show (2 * (N : ℝ) - 1) * t = (π - t) + x * (2 * π) by rw [ht]; field_simp; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub,
    show (2 * ((0 : ℕ) : ℝ) - 1) * t = -t by push_cast; ring, Real.cos_neg]
  ring

/-- **Two neighbours differ by a cotangent.** -/
theorem green_step [NeZero N] {x : ℤ} (h0 : 0 ≤ x) (h1 : x < N) :
    circ N covF ((x : ℝ) + 1) - circ N covF x = -(1 / (2 * N)) * (Real.cos (π * (2 * x + 1) / (2 * N)) / Real.sin (π * (2 * x + 1) / (2 * N))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [← sum_sin_odd h0 h1]
  unfold circ
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mul_sub, Real.cos_sub_cos]
  have e1 : (2 * π * k * ((x : ℝ) + 1) / N + 2 * π * k * x / N) / 2 = π * k * (2 * x + 1) / N := by ring
  have e2 : (2 * π * k * ((x : ℝ) + 1) / N - 2 * π * k * x / N) / 2 = π * k / N := by ring
  rw [e1, e2]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have h := nu_pos hk0 (Finset.mem_range.1 hk)
    rw [covF, if_neg h.ne']
    have h' : Real.sin (π * k / N) ≠ 0 := by
      intro h''
      rw [nu, h'', mul_zero] at h
      exact lt_irrefl _ h
    rw [nu]
    field_simp

/-! ## 3. The Green function at the integers -/

/-- The Green function at an integer point. -/
def grn (N : ℕ) (x : ℤ) : ℝ := circ N covF x

theorem grn_neg (x : ℤ) : grn N (-x) = grn N x := by
  unfold grn
  rw [Int.cast_neg, circ_neg]

theorem grn_period [NeZero N] (x : ℤ) : grn N (x + N) = grn N x := by
  unfold grn
  rw [Int.cast_add, Int.cast_natCast, circ_add_period]

theorem grn_succ [NeZero N] {x : ℤ} (h0 : 0 ≤ x) (h1 : x < N) :
    grn N (x + 1) - grn N x = -(1 / (2 * N)) * (Real.cos (π * (2 * x + 1) / (2 * N)) / Real.sin (π * (2 * x + 1) / (2 * N))) := by
  unfold grn
  rw [Int.cast_add, Int.cast_one, green_step h0 h1]

/-- Away from `0` two neighbours are close. -/
theorem grn_succ_abs_le [NeZero N] {a : ℕ} {x : ℤ} (h0 : (a : ℤ) ≤ x) (h1 : x + 1 + a ≤ N) : |grn N (x + 1) - grn N x| ≤ 1 / (2 * (2 * a + 1)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hx0 : (a : ℝ) ≤ x := by exact_mod_cast h0
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hx1 : (x : ℝ) + 1 + a ≤ N := by exact_mod_cast h1
  rw [grn_succ (by omega) (by omega)]
  set t : ℝ := π * (2 * x + 1) / (2 * N) with ht
  have key : ∀ u : ℝ, (2 * a + 1 : ℝ) ≤ u → u ≤ N → (2 * a + 1 : ℝ) / N ≤ Real.sin (π * u / (2 * N)) := by
    intro u hu huN
    have hu0 : 0 ≤ u := by linarith
    have h := Real.mul_le_sin (x := π * u / (2 * N)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos])
    rw [show 2 / π * (π * u / (2 * N)) = u / N by field_simp] at h
    exact (div_le_div_of_nonneg_right hu hN.le).trans h
  have hs : (2 * a + 1 : ℝ) / N ≤ Real.sin t := by
    rcases le_or_gt (2 * (x : ℝ) + 1) N with h | h
    · exact key _ (by linarith) h
    · have h2 := key (2 * N - (2 * x + 1)) (by linarith) (by linarith)
      rwa [show π * (2 * N - (2 * x + 1)) / (2 * N) = π - t by rw [ht]; field_simp, Real.sin_pi_sub] at h2
  have hs0 : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hs
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * N)), abs_div, abs_of_pos hs0]
  calc 1 / (2 * (N : ℝ)) * (|Real.cos t| / Real.sin t) ≤ 1 / (2 * (N : ℝ)) * (1 / ((2 * a + 1) / N)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (Real.abs_cos_le_one t) (by positivity) hs) (by positivity)
    _ = 1 / (2 * (2 * a + 1)) := by field_simp

/-- **Away from `0` the Green function is Lipschitz.** -/
theorem green_lip [NeZero N] {a : ℕ} {x y : ℤ} (hx0 : (a : ℤ) ≤ x) (hx1 : x + a ≤ N) (hy0 : (a : ℤ) ≤ y) (hy1 : y + a ≤ N) :
    |grn N x - grn N y| ≤ |(x : ℝ) - y| * (1 / (2 * (2 * a + 1))) := by
  have key : ∀ (n : ℕ) (z : ℤ), (a : ℤ) ≤ z → z + n + a ≤ N → |grn N (z + n) - grn N z| ≤ n * (1 / (2 * (2 * a + 1))) := by
    intro n
    induction n with
    | zero => intro z _ _; simp
    | succ n ih =>
      intro z hz0 hz1
      push_cast at hz1
      have h1 := ih z hz0 (by omega)
      have h2 := grn_succ_abs_le (N := N) (a := a) (x := z + n) (by omega) (by omega)
      have h3 := abs_add_le (grn N (z + n + 1) - grn N (z + n)) (grn N (z + n) - grn N z)
      rw [sub_add_sub_cancel] at h3
      push_cast
      rw [← add_assoc]
      linarith
  rcases le_total x y with h | h
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    have h2 := key n x hx0 hy1
    rw [abs_sub_comm]
    refine h2.trans (le_of_eq ?_)
    push_cast
    rw [show (x : ℝ) - (x + n) = -n by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    have h2 := key n y hy0 hx1
    refine h2.trans (le_of_eq ?_)
    push_cast
    rw [show (y : ℝ) + n - y = n by ring, abs_of_nonneg (Nat.cast_nonneg n)]

/-- Up to half the circle the Green function decreases, by at most `1/(π(2x+1))`. -/
theorem grn_drop [NeZero N] {x : ℕ} (hx : 2 * x + 1 ≤ N) : grn N (x + 1) ≤ grn N x ∧ grn N x ≤ grn N (x + 1) + 1 / (π * (2 * x + 1)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hx' : 2 * (x : ℝ) + 1 ≤ N := by exact_mod_cast hx
  have h := grn_succ (N := N) (x := (x : ℤ)) (by omega) (by omega)
  rw [Int.cast_natCast] at h
  set t : ℝ := π * (2 * x + 1) / (2 * N) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ π / 2 := by
    rw [ht, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ht1
  have hq : Real.cos t / Real.sin t ≤ 1 / t := by
    rcases ht1.eq_or_lt with h1 | h1
    · rw [h1, Real.cos_pi_div_two, zero_div]
      positivity
    · have h2 := Real.lt_tan ht0 h1
      have hc' : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc'] at h2
      rw [div_le_div_iff₀ hs ht0]
      linarith
  have e : 1 / (2 * (N : ℝ)) * (1 / t) = 1 / (π * (2 * x + 1)) := by
    rw [ht]
    field_simp
  have h3 : 0 ≤ 1 / (2 * (N : ℝ)) * (Real.cos t / Real.sin t) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 1 / (2 * N))
  rw [e] at h4
  constructor <;> linarith

/-- The sum over the circle does not depend on the starting point. -/
theorem sum_shift {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) (t : ℤ) : ∑ j ∈ Finset.range N, F (j + t) = ∑ j ∈ Finset.range N, F j := by
  have key : ∀ t : ℤ, ∑ j ∈ Finset.range N, F (j + (t + 1)) = ∑ j ∈ Finset.range N, F (j + t) := by
    intro t
    have h1 := Finset.sum_range_succ (fun j : ℕ => F (j + t)) N
    rw [Finset.sum_range_succ' (fun j : ℕ => F (j + t)) N] at h1
    have h2 : F (N + t) = F (((0 : ℕ) : ℤ) + t) := by
      rw [add_comm, hF]
      simp
    rw [h2, add_left_inj] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    congr 1
    ring
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih => rw [key, ih]
  | pred n ih => rw [← ih, ← key (-(n : ℤ) - 1), sub_add_cancel]

/-- The sum over the circle of a function of the difference. -/
theorem sum_diff {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) (hE : ∀ x, F (-x) = F x) (i : ℤ) :
    ∑ j : Fin N, F (i - ((j : ℕ) : ℤ)) = ∑ j ∈ Finset.range N, F j := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => F (i - (j : ℤ))) N, ← sum_shift hF (-i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hE]
  congr 1
  ring

/-- An even function on the circle: half the circle, twice. -/
theorem sum_half_le {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) (hE : ∀ x, F (-x) = F x) (h0 : ∀ x, 0 ≤ F x) :
    ∑ j ∈ Finset.range N, F j ≤ 2 * ∑ j ∈ Finset.range (N / 2 + 1), F j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using h0 0
  set M := N / 2 with hM
  obtain ⟨K, hK⟩ : ∃ K, N = (M + 1) + K := ⟨N - (M + 1), by omega⟩
  have h1 : ∑ j ∈ Finset.range N, F j = ∑ j ∈ Finset.range (M + 1), F j + ∑ j ∈ Finset.range K, F ((j : ℤ) + 1) := by
    have h2 := Finset.sum_range_add (fun j : ℕ => F j) (M + 1) K
    rw [← hK] at h2
    rw [h2, ← Finset.sum_range_reflect (fun j : ℕ => F ((M + 1 + j : ℕ) : ℤ)) K]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [← hE ((j : ℤ) + 1), ← hF (-((j : ℤ) + 1))]
    congr 1
    omega
  have h3 : ∑ j ∈ Finset.range K, F ((j : ℤ) + 1) ≤ ∑ j ∈ Finset.range (M + 1), F j := by
    rw [Finset.sum_range_succ']
    have h4 : ∑ j ∈ Finset.range K, F ((j : ℤ) + 1) ≤ ∑ j ∈ Finset.range M, F ((j : ℤ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => h0 _
    push_cast
    linarith [h0 0]
  linarith

theorem sum_grn [NeZero N] : ∑ j ∈ Finset.range N, grn N j = 0 := by
  rw [← sum_diff grn_period grn_neg 0]
  have h := sum_circ (N := N) covF 0
  rw [show covF 0 = 0 by simp [covF]] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold grn
  push_cast
  rfl

/-- At the far side of the circle the Green function is not positive. -/
theorem grn_half_nonpos [NeZero N] : grn N ((N / 2 : ℕ) : ℤ) ≤ 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set M := N / 2 with hM
  have h1 : ∀ n x : ℕ, x + n = M → grn N M ≤ grn N x := by
    intro n
    induction n with
    | zero => intro x hx; rw [← hx]; simp
    | succ n ih =>
      intro x hx
      have h2 := ih (x + 1) (by omega)
      have h3 := (grn_drop (N := N) (x := x) (by omega)).1
      push_cast at h2
      linarith
  have h2 : ∀ x ∈ Finset.range N, grn N M ≤ grn N x := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    rcases le_or_gt x M with h | h
    · exact h1 (M - x) x (by omega)
    · have h3 := h1 (M - (N - x)) (N - x) (by omega)
      rwa [show ((N - x : ℕ) : ℤ) = -(x : ℤ) + N by omega, grn_period, grn_neg] at h3
  have h3 := Finset.card_nsmul_le_sum (Finset.range N) (fun x : ℕ => grn N x) (grn N M) h2
  rw [sum_grn, Finset.card_range, nsmul_eq_mul] at h3
  by_contra h
  push Not at h
  nlinarith [mul_pos hN h]

/-- **The Green function grows at most like a logarithm towards `0`**, with a constant below `1/2`. -/
theorem green_le_log [NeZero N] {x : ℕ} (hx : x ≤ N / 2) :
    grn N x ≤ 3 / 8 * (Real.log ((N / 2 : ℕ) + 1) - Real.log (x + 1)) + 1 := by
  set M := N / 2 with hM
  have key : ∀ n x : ℕ, x + n = M → grn N x ≤ 3 / 8 * (Real.log ((M : ℝ) + 1) - Real.log (x + 1)) + 1 / ((x : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl : x = M := by omega
      have h1 := grn_half_nonpos (N := N)
      rw [sub_self, mul_zero, zero_add]
      exact h1.trans (by positivity)
    | succ n ih =>
      intro x hx
      have h1 := ih (x + 1) (by omega)
      have h2 := (grn_drop (N := N) (x := x) (by omega)).2
      push_cast at h1
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have h3 : 1 / ((x : ℝ) + 2) ≤ Real.log ((x : ℝ) + 1 + 1) - Real.log (x + 1) := by
        have h4 := Real.one_sub_inv_le_log_of_pos (x := ((x : ℝ) + 1 + 1) / (x + 1)) (by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h4
        refine le_trans (le_of_eq ?_) h4
        field_simp
        ring
      have h5 : 1 / (π * (2 * (x : ℝ) + 1)) ≤ 1 / (3 * (2 * x + 1)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity))
      have h6 : 1 / (3 * (2 * (x : ℝ) + 1)) ≤ 3 / 8 * (1 / ((x : ℝ) + 2)) + (1 / ((x : ℝ) + 1) - 1 / ((x : ℝ) + 1 + 1)) := by
        rw [← sub_nonneg]
        have e : 3 / 8 * (1 / ((x : ℝ) + 2)) + (1 / ((x : ℝ) + 1) - 1 / ((x : ℝ) + 1 + 1)) - 1 / (3 * (2 * (x : ℝ) + 1)) =
            (10 * x ^ 2 + 51 * x + 17) / (24 * (x + 1) * (x + 2) * (2 * x + 1)) := by
          rw [show (x : ℝ) + 1 + 1 = x + 2 by ring]
          field_simp
          ring
        rw [e]
        positivity
      linarith
  have h1 := key (M - x) x (by omega)
  have h2 : 1 / ((x : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  linarith

/-! ## 4. The exponential moments -/

/-- `∑_{x<n} (x+1)^{−3/4} ≤ 4 n^{1/4}`. -/
theorem sum_fourth_root_le (n : ℕ) : ∑ x ∈ Finset.range n, (√√((x : ℝ) + 1))⁻¹ ^ 3 ≤ 4 * √√(n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hu4 : √√((n : ℝ) + 1) ^ 4 = n + 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hv4 : √√(n : ℝ) ^ 4 = n := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hn]
    have hu : 0 < √√((n : ℝ) + 1) := by positivity
    have hv : 0 ≤ √√(n : ℝ) := by positivity
    set u := √√((n : ℝ) + 1)
    set v := √√(n : ℝ)
    have h1 : u⁻¹ ^ 3 ≤ 4 * u - 4 * v := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (u - v)) (by positivity : 0 ≤ 3 * u ^ 2 + 2 * u * v + v ^ 2)]
    linarith

theorem exp_log_fourth {a : ℝ} (ha : 0 < a) : Real.exp (3 / 4 * Real.log a) = √√a ^ 3 := by
  have h : Real.log (√√a) = Real.log a / 4 := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt ha.le]
    ring
  rw [show 3 / 4 * Real.log a = ((3 : ℕ) : ℝ) * Real.log (√√a) by rw [h]; push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- **The exponential moments of the Green function are bounded**, uniformly in the size of the circle, for `0 ≤ θ ≤ 2`. -/
theorem exp_moment [NeZero N] {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2) : ∑ x ∈ Finset.range N, Real.exp (θ * grn N x) ≤ N * (16 * Real.exp 2) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h1 := sum_half_le (N := N) (F := fun x => Real.exp (θ * grn N x)) (fun x => by rw [grn_period]) (fun x => by rw [grn_neg]) fun _ => (Real.exp_pos _).le
  set M := N / 2 with hM
  have hMN : (M : ℝ) + 1 ≤ 2 * N := by
    have : M + 1 ≤ 2 * N := by have := NeZero.pos N; omega
    exact_mod_cast this
  have h3 : ∀ x ∈ Finset.range (M + 1), Real.exp (θ * grn N x) ≤ Real.exp 2 * √√((M : ℝ) + 1) ^ 3 * (√√((x : ℝ) + 1))⁻¹ ^ 3 := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hxM : (x : ℝ) ≤ M := by exact_mod_cast (by omega : x ≤ M)
    have h4 := green_le_log (N := N) (x := x) (by omega)
    have h5 : Real.log ((x : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
    rw [← hM] at h4
    have h6 : θ * grn N x ≤ 2 + (3 / 4 * Real.log ((M : ℝ) + 1) - 3 / 4 * Real.log ((x : ℝ) + 1)) := by
      have h7 : 0 ≤ 3 / 8 * (Real.log ((M : ℝ) + 1) - Real.log (x + 1)) + 1 := by linarith
      calc θ * grn N x ≤ θ * (3 / 8 * (Real.log ((M : ℝ) + 1) - Real.log (x + 1)) + 1) := mul_le_mul_of_nonneg_left h4 h0
        _ ≤ 2 * (3 / 8 * (Real.log ((M : ℝ) + 1) - Real.log (x + 1)) + 1) := mul_le_mul_of_nonneg_right h2 h7
        _ = _ := by ring
    refine (Real.exp_le_exp.2 h6).trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_sub, exp_log_fourth (by positivity), exp_log_fourth (by positivity), inv_pow, div_eq_mul_inv, mul_assoc]
  have h8 := sum_fourth_root_le (M + 1)
  push_cast at h8
  have h9 : √√((M : ℝ) + 1) ^ 4 = M + 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  calc ∑ x ∈ Finset.range N, Real.exp (θ * grn N x) ≤ 2 * ∑ x ∈ Finset.range (M + 1), Real.exp (θ * grn N x) := h1
    _ ≤ 2 * ∑ x ∈ Finset.range (M + 1), Real.exp 2 * √√((M : ℝ) + 1) ^ 3 * (√√((x : ℝ) + 1))⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) two_pos.le
    _ ≤ 2 * (Real.exp 2 * √√((M : ℝ) + 1) ^ 3 * (4 * √√((M : ℝ) + 1))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity)) two_pos.le
    _ = 8 * Real.exp 2 * √√((M : ℝ) + 1) ^ 4 := by ring
    _ = 8 * Real.exp 2 * (M + 1) := by rw [h9]
    _ ≤ 8 * Real.exp 2 * (2 * N) := mul_le_mul_of_nonneg_left hMN (by positivity)
    _ = N * (16 * Real.exp 2) := by ring

theorem quad_single_grn (i j : Fin N) : quad covF (Pi.single i 1) (Pi.single j 1) = grn N (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
  rw [quad_single, grn]
  push_cast
  rfl

theorem second_moment : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ i : Fin N,
    (N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp (θ * quad covF (Pi.single i 1) (Pi.single j 1)) ≤ C := by
  refine ⟨16 * Real.exp 2, by positivity, fun N _ θ h0 h1 i => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  simp_rw [quad_single_grn]
  rw [sum_diff (F := fun x => Real.exp (θ * grn N x)) (fun x => by rw [grn_period]) (fun x => by rw [grn_neg]), inv_mul_le_iff₀ hN]
  exact exp_moment h0 (by linarith)

/-! ## 5. Averages over boxes -/

/-- The average of a function over the `2m + 1` integers nearest `x`. -/
def avg (m : ℕ) (F : ℤ → ℝ) (x : ℤ) : ℝ := ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), F (x + l - m)

theorem avg_reflect (m : ℕ) (F : ℤ → ℝ) (x : ℤ) : avg m F x = ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (2 * m + 1), F (x - l + m) := by
  unfold avg
  rw [← Finset.sum_range_reflect _ (2 * m + 1)]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  congr 1
  omega

theorem avg_period {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) (m : ℕ) (x : ℤ) : avg m F (x + N) = avg m F x := by
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hF (x + l - m)]
  congr 1
  ring

theorem avg_neg {F : ℤ → ℝ} (hE : ∀ x, F (-x) = F x) (m : ℕ) (x : ℤ) : avg m F (-x) = avg m F x := by
  rw [avg_reflect, avg]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hE]
  congr 1
  ring

theorem avg_const_mul (θ : ℝ) (m : ℕ) (F : ℤ → ℝ) (x : ℤ) : avg m (fun y => θ * F y) x = θ * avg m F x := by
  unfold avg
  rw [← Finset.mul_sum, mul_left_comm]

theorem avg_const (m : ℕ) (a : ℝ) (x : ℤ) : avg m (fun _ => a) x = a := by
  unfold avg
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem abs_avg_sub_avg_le {F F' : ℤ → ℝ} {m : ℕ} {x : ℤ} {κ : ℝ}
    (h : ∀ l ∈ Finset.range (2 * m + 1), |F (x + l - m) - F' (x + l - m)| ≤ κ) : |avg m F x - avg m F' x| ≤ κ := by
  have hm : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  unfold avg
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Jensen's inequality for the average. -/
theorem exp_avg_le (m : ℕ) (F : ℤ → ℝ) (x : ℤ) : Real.exp (2 * avg m F x) ≤ avg m (fun y => Real.exp (2 * F y)) x := by
  have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h := convexOn_exp.map_sum_le (t := Finset.range (2 * m + 1)) (w := fun _ => ((2 * m + 1 : ℕ) : ℝ)⁻¹) (p := fun l : ℕ => 2 * F (x + l - m))
    (fun _ _ => by positivity) (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hm]) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rwa [mul_left_comm] at h

theorem sum_avg {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) (m : ℕ) : ∑ x ∈ Finset.range N, avg m F x = ∑ x ∈ Finset.range N, F x := by
  unfold avg
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : ∀ l ∈ Finset.range (2 * m + 1), ∑ x ∈ Finset.range N, F ((x : ℤ) + l - m) = ∑ x ∈ Finset.range N, F x := by
    intro l _
    rw [← sum_shift hF ((l : ℤ) - m)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

/-- Averaging does not raise the exponential moment. -/
theorem sum_exp_avg_le {F : ℤ → ℝ} (hF : ∀ x, F (x + N) = F x) (m : ℕ) :
    ∑ x ∈ Finset.range N, Real.exp (2 * avg m F x) ≤ ∑ x ∈ Finset.range N, Real.exp (2 * F x) := by
  rw [← sum_avg (F := fun x => Real.exp (2 * F x)) (fun x => by rw [hF]) m]
  exact Finset.sum_le_sum fun x _ => exp_avg_le m F x

theorem quad_single_left (f : ℝ → ℝ) (i : Fin N) (c : Fin N → ℝ) : quad f (Pi.single i 1) c = act f c i := by
  simp [quad, Pi.single_apply]

theorem act_box [NeZero N] (m : ℕ) (i j : Fin N) : act covF (box m j) i = avg m (grn N) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
  have h := sum_box_mul (N := N) m j (F := fun y => grn N (((i : ℕ) : ℤ) - y)) fun y => by
    rw [← grn_period]
    congr 1
    ring
  rw [avg_reflect]
  have e : act covF (box m j) i = ∑ a : Fin N, box m j a * grn N (((i : ℕ) : ℤ) - ((a : ℕ) : ℤ)) := by
    unfold act grn
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  rw [e, h]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

/-- The form between a point and a box. -/
theorem quad_single_box [NeZero N] (m : ℕ) (i j : Fin N) :
    quad covF (Pi.single i 1) (box m j) = avg m (grn N) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
  rw [quad_single_left, act_box]

theorem quad_box_single [NeZero N] (m : ℕ) (i j : Fin N) :
    quad covF (box m i) (Pi.single j 1) = avg m (grn N) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
  rw [quad_symm, quad_single_box, ← avg_neg grn_neg]
  congr 1
  ring

/-- The form between two boxes. -/
theorem quad_box_box [NeZero N] (m : ℕ) (i j : Fin N) :
    quad covF (box m i) (box m j) = avg m (avg m (grn N)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
  have h := sum_box_mul (N := N) m i (F := fun y => avg m (grn N) (y - ((j : ℕ) : ℤ))) fun y => by
    rw [← avg_period (grn_period (N := N)) m (y - ((j : ℕ) : ℤ))]
    congr 1
    ring
  unfold quad
  simp_rw [act_box]
  rw [h, avg]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

/-! ## 6. Smoothing -/

theorem abs_exp_sub_le (a b : ℝ) : |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have key : ∀ a b : ℝ, Real.exp a - Real.exp b ≤ |a - b| * (Real.exp a + Real.exp b) := by
    intro a b
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := by
      rw [h2]
      nlinarith [Real.exp_pos a]
    calc Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := h3
      _ ≤ |a - b| * Real.exp a := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos a).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos b]) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have h := key b a
    rw [abs_sub_comm b a] at h
    linarith
  · exact key a b

/-- The two bounds of the smoothing at one point: crude (`x` near `0`) and by the small differences of the exponents. -/
theorem smooth_point {a b c η : ℝ} (hη : 0 < η) :
    |Real.exp a - Real.exp b - Real.exp b + Real.exp c| ≤ η * (4 + (Real.exp (2 * a) + 2 * Real.exp (2 * b) + Real.exp (2 * c))) + 1 / η ∧
    (|a - b| ≤ η → |c - b| ≤ η →
      |Real.exp a - Real.exp b - Real.exp b + Real.exp c| ≤ η * (4 + (Real.exp (2 * a) + 2 * Real.exp (2 * b) + Real.exp (2 * c)))) := by
  have hsq : ∀ t : ℝ, Real.exp (2 * t) = Real.exp t ^ 2 := fun t => by rw [← Real.exp_nat_mul]; norm_num
  have h1 : |Real.exp a - Real.exp b - Real.exp b + Real.exp c| ≤ |Real.exp a - Real.exp b| + |Real.exp c - Real.exp b| := by
    rw [show Real.exp a - Real.exp b - Real.exp b + Real.exp c = (Real.exp a - Real.exp b) + (Real.exp c - Real.exp b) by ring]
    exact abs_add_le _ _
  have pa := Real.exp_pos a
  have pb := Real.exp_pos b
  have pc := Real.exp_pos c
  rw [hsq, hsq, hsq]
  constructor
  · have h2 : ∀ t : ℝ, t ≤ η * t ^ 2 + 1 / (4 * η) := by
      intro t
      have h3 : η * t ^ 2 + 1 / (4 * η) - t = (2 * η * t - 1) ^ 2 / (4 * η) := by
        field_simp
        ring
      have h4 : 0 ≤ (2 * η * t - 1) ^ 2 / (4 * η) := by positivity
      linarith
    have h5 : |Real.exp a - Real.exp b| ≤ Real.exp a + Real.exp b := by rw [abs_le]; constructor <;> linarith
    have h6 : |Real.exp c - Real.exp b| ≤ Real.exp c + Real.exp b := by rw [abs_le]; constructor <;> linarith
    have e : 1 / η = 4 * (1 / (4 * η)) := by field_simp
    rw [e]
    linarith [h2 (Real.exp a), h2 (Real.exp b), h2 (Real.exp c)]
  · intro hab hcb
    have h2 : ∀ t : ℝ, t ≤ 1 + t ^ 2 := fun t => by nlinarith [sq_nonneg (t - 1 / 2)]
    have h3 := (abs_exp_sub_le a b).trans (mul_le_mul_of_nonneg_right hab (by positivity))
    have h4 := (abs_exp_sub_le c b).trans (mul_le_mul_of_nonneg_right hcb (by positivity))
    have h5 : Real.exp a + Real.exp b + (Real.exp c + Real.exp b) ≤ 4 + (Real.exp a ^ 2 + 2 * Real.exp b ^ 2 + Real.exp c ^ 2) := by
      linarith [h2 (Real.exp a), h2 (Real.exp b), h2 (Real.exp c)]
    have h6 := mul_le_mul_of_nonneg_left h5 hη.le
    linarith

/-- The averages of the Green function are close to it away from `0`. -/
theorem avg_grn_close [NeZero N] {a m x : ℕ} (hx : a + 2 * m ≤ x) (hxN : x ≤ N / 2) :
    |grn N x - avg m (grn N) x| ≤ m / (2 * (2 * a + 1)) ∧ |avg m (avg m (grn N)) x - avg m (grn N) x| ≤ m / (2 * (2 * a + 1)) := by
  have hN := NeZero.pos N
  have key : ∀ y : ℤ, (a : ℤ) + m ≤ y → y + a + m ≤ N → |avg m (grn N) y - grn N y| ≤ m / (2 * (2 * a + 1)) := by
    intro y h0 h1
    have h2 : |avg m (grn N) y - avg m (fun _ => grn N y) y| ≤ m / (2 * (2 * a + 1)) := by
      refine abs_avg_sub_avg_le fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      refine (green_lip (N := N) (a := a) (by omega) (by omega) (by omega) (by omega)).trans ?_
      rw [div_eq_mul_one_div (m : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 : (l : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : l ≤ 2 * m)
      have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      push_cast
      rw [abs_le]
      constructor <;> linarith
    rwa [avg_const] at h2
  constructor
  · rw [abs_sub_comm]
    exact key x (by omega) (by omega)
  · refine abs_avg_sub_avg_le fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    exact key _ (by omega) (by omega)

/-- The mean over the circle of the smoothing error, at a given size. -/
theorem mollify_sum [NeZero N] {θ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hη : 0 < η) {a m : ℕ} (hκ : (m : ℝ) / (2 * (2 * a + 1)) ≤ η) :
    ∑ x ∈ Finset.range N, |Real.exp (θ * grn N x) - Real.exp (θ * avg m (grn N) x) - Real.exp (θ * avg m (grn N) x) + Real.exp (θ * avg m (avg m (grn N)) x)| ≤
      2 * (η * (N * (4 + 4 * (16 * Real.exp 2))) + (a + 2 * m) / η) := by
  have hN := NeZero.pos N
  set H : ℤ → ℝ := fun x => θ * grn N x with hH
  have hHp : ∀ x, H (x + N) = H x := fun x => by simp only [hH, grn_period]
  have hHe : ∀ x, H (-x) = H x := fun x => by simp only [hH, grn_neg]
  have e1 : ∀ x, θ * avg m (grn N) x = avg m H x := fun x => (avg_const_mul θ m (grn N) x).symm
  have e2 : ∀ x, θ * avg m (avg m (grn N)) x = avg m (avg m H) x := fun x => by
    rw [← avg_const_mul]
    congr 1
    funext y
    exact e1 y
  have e0 : ∀ x, θ * grn N x = H x := fun _ => rfl
  simp_rw [e0, e1, e2]
  set W : ℤ → ℝ := fun x => Real.exp (2 * H x) + 2 * Real.exp (2 * avg m H x) + Real.exp (2 * avg m (avg m H) x) with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x => by simp only [hW]; positivity
  have hWs : ∑ x ∈ Finset.range N, W x ≤ N * (4 * (16 * Real.exp 2)) := by
    have m0 : ∑ x ∈ Finset.range N, Real.exp (2 * H x) ≤ N * (16 * Real.exp 2) := by
      have h := exp_moment (N := N) (θ := 2 * θ) (by linarith) (by linarith)
      simpa only [hH, mul_assoc] using h
    have m1 := (sum_exp_avg_le hHp m).trans m0
    have m2 := (sum_exp_avg_le (avg_period hHp m) m).trans m1
    simp only [hW, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hp : ∀ x ∈ Finset.range (N / 2 + 1), |Real.exp (H x) - Real.exp (avg m H x) - Real.exp (avg m H x) + Real.exp (avg m (avg m H) x)| ≤
      η * (4 + W x) + if x < a + 2 * m then 1 / η else 0 := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hs := smooth_point (a := H x) (b := avg m H x) (c := avg m (avg m H) x) hη
    split_ifs with h
    · exact hs.1
    · rw [add_zero]
      have hc := avg_grn_close (N := N) (a := a) (m := m) (x := x) (by omega) (by omega)
      have hθ : ∀ u v : ℝ, |u - v| ≤ m / (2 * (2 * a + 1)) → |θ * u - θ * v| ≤ η := by
        intro u v huv
        rw [← mul_sub, abs_mul, abs_of_nonneg h0]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (huv.trans hκ)
      refine hs.2 ?_ ?_
      · rw [← e1]
        exact hθ _ _ hc.1
      · rw [← e1, ← e2]
        exact hθ _ _ hc.2
  have hcount : ∑ x ∈ Finset.range (N / 2 + 1), (if x < a + 2 * m then 1 / η else 0) ≤ (a + 2 * m) / η := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div ((a : ℝ) + 2 * m)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h : ((Finset.range (N / 2 + 1)).filter fun x => x < a + 2 * m).card ≤ a + 2 * m := by
      refine (Finset.card_le_card (t := Finset.range (a + 2 * m)) fun x hx => ?_).trans (Finset.card_range _).le
      exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
    exact_mod_cast h
  have hhalf := sum_half_le (N := N) (F := fun x => |Real.exp (H x) - Real.exp (avg m H x) - Real.exp (avg m H x) + Real.exp (avg m (avg m H) x)|)
    (fun x => by rw [hHp, avg_period hHp, avg_period (avg_period hHp m)]) (fun x => by rw [hHe, avg_neg hHe, avg_neg (avg_neg hHe m)]) fun _ => abs_nonneg _
  refine hhalf.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hp).trans ?_) two_pos.le)
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ hcount
  calc ∑ x ∈ Finset.range (N / 2 + 1), η * (4 + W x) ≤ ∑ x ∈ Finset.range N, η * (4 + W x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun x _ _ => mul_nonneg hη.le (by linarith [hW0 x])
    _ = η * (N * 4 + ∑ x ∈ Finset.range N, W x) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ η * (N * (4 + 4 * (16 * Real.exp 2))) := mul_le_mul_of_nonneg_left (by linarith) hη.le

/-- **Smoothing**: averaging both ends of `e^{θG}` over boxes of the relative size `r` changes it little in the mean, uniformly in the size of the circle. -/
theorem mollify : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, |Real.exp (θ * quad covF (Pi.single i 1) (Pi.single j 1)) -
      Real.exp (θ * quad covF (Pi.single i 1) (box ⌊r * N⌋₊ j)) - Real.exp (θ * quad covF (box ⌊r * N⌋₊ i) (Pi.single j 1)) +
      Real.exp (θ * quad covF (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ j))| ≤ ε := by
  intro ε hε
  set C : ℝ := 4 + 4 * (16 * Real.exp 2) with hC
  have hC0 : 0 < C := by positivity
  set η : ℝ := ε / (4 * C) with hη
  have hη0 : 0 < η := by positivity
  set δ : ℝ := ε * η / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨min (δ / 4) (δ * η), by positivity, fun r hr hr₀ => ⟨0, fun N _ _ θ h0 h1 i => ?_⟩⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hr1 : r < δ / 4 := hr₀.trans_le (min_le_left _ _)
  have hr2 : r < δ * η := hr₀.trans_le (min_le_right _ _)
  set m := ⌊r * N⌋₊ with hm
  have hmN : (m : ℝ) ≤ r * N := Nat.floor_le (by positivity)
  set a := ⌊δ * N / 2⌋₊ with ha
  have haN : (a : ℝ) ≤ δ * N / 2 := Nat.floor_le (by positivity)
  have haN' : δ * N / 2 < a + 1 := Nat.lt_floor_add_one _
  have hκ : (m : ℝ) / (2 * (2 * a + 1)) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h3 : (m : ℝ) ≤ δ * η * N := hmN.trans (mul_le_mul_of_nonneg_right hr2.le hN.le)
    have h4 : η * (δ * N / 2) ≤ η * (a + 1) := mul_le_mul_of_nonneg_left haN'.le hη0.le
    nlinarith [mul_nonneg hη0.le ha0]
  have hS := mollify_sum (N := N) h0 h1 hη0 hκ
  simp_rw [quad_single_grn, quad_single_box, quad_box_single, quad_box_box]
  rw [sum_diff (F := fun x => |Real.exp (θ * grn N x) - Real.exp (θ * avg m (grn N) x) - Real.exp (θ * avg m (grn N) x) + Real.exp (θ * avg m (avg m (grn N)) x)|)
    (fun x => by rw [grn_period, avg_period grn_period, avg_period (avg_period grn_period m)])
    (fun x => by rw [grn_neg, avg_neg grn_neg, avg_neg (avg_neg grn_neg m)]), inv_mul_le_iff₀ hN]
  refine hS.trans ?_
  have h5 : ((a : ℝ) + 2 * m) / η ≤ N * (ε / 4) := by
    rw [div_le_iff₀ hη0]
    have h6 : (m : ℝ) ≤ δ / 4 * N := hmN.trans (mul_le_mul_of_nonneg_right hr1.le hN.le)
    calc (a : ℝ) + 2 * m ≤ δ * N := by linarith
      _ = N * (ε / 4) * η := by rw [hδ]; ring
  have h7 : η * (N * C) = N * (ε / 4) := by
    rw [hη]
    field_simp
  rw [h7]
  linarith

/-- **A box of a fixed relative size has a bounded form.** -/
theorem box_bound : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∃ (B : ℝ) (N₀ : ℕ), 0 < B ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ i : Fin N,
    quad covF (box ⌊r * N⌋₊ i) (box ⌊r * N⌋₊ i) ≤ B ∧ N * ∑ j, box ⌊r * N⌋₊ i j ^ 2 ≤ B := by
  intro r hr hr2
  refine ⟨1 / r, ⌈1 / (1 - 2 * r)⌉₊, by positivity, fun N _ hN₀ i => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set m := ⌊r * N⌋₊ with hm
  have hmN : (m : ℝ) ≤ r * N := Nat.floor_le (by positivity)
  have hmN' : r * N < m + 1 := Nat.lt_floor_add_one _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 2 * m + 1 ≤ N := by
    have h2 : 1 / (1 - 2 * r) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN₀)
    rw [div_le_iff₀ (by linarith)] at h2
    have h3 : 2 * (m : ℝ) + 1 ≤ N := by nlinarith
    exact_mod_cast h3
  have h4 : N * ∑ j, box m i j ^ 2 ≤ 1 / r := by
    calc N * ∑ j, box m i j ^ 2 ≤ N * (1 / (2 * m + 1)) := mul_le_mul_of_nonneg_left (sum_box_sq_le h1 i) hN.le
      _ ≤ 1 / r := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hr]
        linarith
  refine ⟨?_, h4⟩
  have h5 := abs_quad_le (N := N) (f := covF) (B := N / 8) (by positivity) (fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [nu_zero, covF, if_pos rfl, abs_zero]
      positivity
    · have h6 := nu_ge hk0 hk
      have h7 := nu_pos hk0 hk
      rw [covF, if_neg h7.ne', abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ hN] at h6
      linarith) (box m i) (box m i)
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h5
  have h8 : 0 ≤ N * ∑ j, box m i j ^ 2 := mul_nonneg hN.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith [le_abs_self (quad covF (box m i) (box m i))]

end RH.GravityLaw.FreeString
