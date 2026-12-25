import Vendor.Whole.Dec25.FixedBox.BestRate
import Vendor.Whole.Dec25.WeakCoupling.FirstOrder

/-!
# The slope of the best ratio along a path of operators

`T t` is a path of symmetric operators, each with some ratio below one; `D` is its derivative at `s`; `Ω` is the top vector of `T s`, at `lam`; the
**level** is the set of unit vectors `v ⟂ Ω` with `T s v = κ v`, `κ = q lam`, `q = bestRatio (T s)`. The slope of `v` is
`slopeV = ⟪v, D v⟫ / κ - ⟪Ω, D Ω⟫ / lam`.

* **`ratio_ge_slope`**: every `v` on the level bounds the ratio near `s` from below on **both** sides: `q e^{(t-s) slope - ε |t-s|} ≤ b t`.
* **`ratio_le_slope`**: to the right of `s` the ratio is at most `q e^{M (t-s)}` if all slopes are `< M` (`form_right` of `MagneticPath/RatioPath.lean`).
* `exists_at_best`: the least ratio is attained by a state. `exists_max_slope`, `exists_min_slope`: so are the extreme slopes.
* **`hasDerivWithinAt_log_best_right`**, **`hasDerivWithinAt_log_best_left`**: `log bestRatio` has the one-sided derivatives `max slope` to the right
  and `min slope` to the left.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open Filter Topology Set RH.TransferOperator RH.HurwitzGauge RH.MagneticPath RH.FixedBox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## Two elementary inequalities -/

theorem quad_drop {G K k y : ℝ} (hG : 0 < G) (h : 4 * K * k ≤ G) : -(G * y ^ 2) + 2 * K * k * y ^ 2 + 2 * K * k * y ≤ 2 * K ^ 2 * k ^ 2 / G := by
  have h1 : 2 * K * k * y ^ 2 ≤ G / 2 * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
  have h2 : 0 ≤ G / 2 * (y - 2 * K * k / G) ^ 2 := by positivity
  have h3 : G / 2 * (y - 2 * K * k / G) ^ 2 = G / 2 * y ^ 2 - 2 * K * k * y + 2 * K ^ 2 * k ^ 2 / G := by field_simp; ring
  linarith

theorem exp_le_one_add {x y : ℝ} (hx : x < 1) (h : y * x ≤ y - x) : Real.exp x ≤ 1 + y := by
  have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  have h2 : 0 < 1 - x := by linarith
  have h3 : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ h2]
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine h3.trans ((div_le_iff₀ h2).2 ?_)
  nlinarith

/-! ## First order of the two top levels -/

section forms

variable {S D A : H →L[ℝ] H} {lam : ℝ} {Ω : H}

/-- The top level after a small change, from above. -/
theorem top_first {q h e : ℝ} (hs : (S : H →ₗ[ℝ] H).IsSymmetric) (hl : 0 < lam) (hq : q < 1) (hΩ1 : ‖Ω‖ = 1) (hΩ : S Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖S f‖ ≤ q * lam * ‖f‖) (hA : ‖A - S - h • D‖ ≤ e) (hsmall : 4 * ‖D‖ * |h| ≤ (1 - q) * lam) {x : H} (hx : ‖x‖ = 1) :
    inner ℝ x (A x) ≤ lam + h * inner ℝ Ω (D Ω) + e + 2 * ‖D‖ ^ 2 * |h| ^ 2 / ((1 - q) * lam) := by
  set a := inner ℝ Ω x with ha
  set g := x - a • Ω with hg
  have hxe : x = a • Ω + g := by rw [hg]; abel
  have hgo : inner ℝ Ω g = 0 := by rw [hg, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ1, ← ha]; ring
  have hgo' : inner ℝ g Ω = 0 := by rw [real_inner_comm]; exact hgo
  have hn : a ^ 2 + ‖g‖ ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = a ^ 2 + ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq x, hxe, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, hgo, hgo', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hΩ1, RCLike.conj_to_real]; ring
    rw [← h1, hx]; norm_num
  have ha1 : |a| ≤ 1 := by rw [ha]; have := abs_real_inner_le_norm Ω x; rwa [hΩ1, hx, one_mul] at this
  set y := ‖g‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg g
  have hSg : inner ℝ Ω (S g) = 0 := by
    have h1 : inner ℝ (S Ω) g = inner ℝ Ω (S g) := hs Ω g
    rw [← h1, hΩ, real_inner_smul_left, hgo, mul_zero]
  have hSform : inner ℝ x (S x) ≤ a ^ 2 * lam + q * lam * y ^ 2 := by
    have h1 : inner ℝ x (S x) = a ^ 2 * lam + inner ℝ g (S g) := by
      rw [hxe, map_add, map_smul, hΩ, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, inner_smul_right, hSg, hgo', real_inner_self_eq_norm_sq, hΩ1]
      ring
    have h2 : inner ℝ g (S g) ≤ q * lam * y ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      calc ‖g‖ * ‖S g‖ ≤ ‖g‖ * (q * lam * ‖g‖) := mul_le_mul_of_nonneg_left (hf g hgo) hy0
        _ = _ := by rw [← hy]; ring
    linarith
  set d := inner ℝ Ω (D Ω) with hd
  have hd1 : |d| ≤ ‖D‖ := by have := form_le D Ω; rwa [hΩ1, one_pow, mul_one] at this
  have hDform : h * inner ℝ x (D x) ≤ h * d + 2 * ‖D‖ * |h| * y ^ 2 + 2 * ‖D‖ * |h| * y := by
    have h1 : inner ℝ x (D x) = a ^ 2 * d + a * (inner ℝ Ω (D g) + inner ℝ g (D Ω)) + inner ℝ g (D g) := by
      rw [hxe, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, inner_smul_right]
      ring
    have h2 : h * inner ℝ x (D x) - h * d = h * (-(y ^ 2 * d) + a * (inner ℝ Ω (D g) + inner ℝ g (D Ω)) + inner ℝ g (D g)) := by
      rw [h1, show a ^ 2 = 1 - y ^ 2 by linarith]; ring
    have b1 := cross_le D Ω g
    have b2 := cross_le D g Ω
    have b3 := form_le D g
    rw [hΩ1] at b1 b2
    have h3 : |-(y ^ 2 * d) + a * (inner ℝ Ω (D g) + inner ℝ g (D Ω)) + inner ℝ g (D g)| ≤ 2 * ‖D‖ * y ^ 2 + 2 * ‖D‖ * y := by
      have c1 : |-(y ^ 2 * d)| ≤ y ^ 2 * ‖D‖ := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg y)]; exact mul_le_mul_of_nonneg_left hd1 (sq_nonneg y)
      have c2 : |a * (inner ℝ Ω (D g) + inner ℝ g (D Ω))| ≤ 2 * ‖D‖ * y := by
        rw [abs_mul]
        calc |a| * |inner ℝ Ω (D g) + inner ℝ g (D Ω)| ≤ 1 * (‖D‖ * (1 * ‖g‖) + ‖D‖ * (‖g‖ * 1)) :=
              mul_le_mul ha1 ((abs_add_le _ _).trans (add_le_add b1 b2)) (abs_nonneg _) zero_le_one
          _ = _ := by rw [← hy]; ring
      calc _ ≤ |-(y ^ 2 * d)| + |a * (inner ℝ Ω (D g) + inner ℝ g (D Ω))| + |inner ℝ g (D g)| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ y ^ 2 * ‖D‖ + 2 * ‖D‖ * y + ‖D‖ * y ^ 2 := add_le_add (add_le_add c1 c2) b3
        _ = _ := by ring
    have h4 := (le_abs_self _).trans ((abs_mul h _).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg h)))
    rw [← h2] at h4
    linarith
  have hR : inner ℝ x ((A - S - h • D) x) ≤ e := by
    have := (le_abs_self _).trans (form_le (A - S - h • D) x)
    rw [hx, one_pow, mul_one] at this
    exact this.trans hA
  have hsplit : inner ℝ x (A x) = inner ℝ x (S x) + h * inner ℝ x (D x) + inner ℝ x ((A - S - h • D) x) := by
    simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right]; ring
  have hq' : 0 < (1 - q) * lam := mul_pos (by linarith) hl
  have hquad := quad_drop (K := ‖D‖) (k := |h|) (y := y) hq' hsmall
  rw [hsplit]
  have : a ^ 2 = 1 - y ^ 2 := by linarith
  rw [this] at hSform
  nlinarith

/-- Off any one vector there is a state that keeps the second level at first order, from below. -/
theorem second_first {κ h e : ℝ} {v : H} (hκ : κ < lam) (hΩ1 : ‖Ω‖ = 1) (hΩ : S Ω = lam • Ω) (hv1 : ‖v‖ = 1) (hv : S v = κ • v) (ho : inner ℝ Ω v = 0)
    (hA : ‖A - S - h • D‖ ≤ e) (hsmall : 4 * ‖D‖ * |h| ≤ lam - κ) (Ω' : H) :
    ∃ x, ‖x‖ = 1 ∧ inner ℝ Ω' x = 0 ∧ κ + h * inner ℝ v (D v) - e - 2 * ‖D‖ ^ 2 * |h| ^ 2 / (lam - κ) ≤ inner ℝ x (A x) := by
  have ho' : inner ℝ v Ω = 0 := by rw [real_inner_comm]; exact ho
  -- a unit vector of the plane of `Ω` and `v` orthogonal to `Ω'`
  obtain ⟨a, b, hab, hor⟩ : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a * inner ℝ Ω' Ω + b * inner ℝ Ω' v = 0 := by
    set p := inner ℝ Ω' Ω
    set r := inner ℝ Ω' v
    by_cases h0 : p ^ 2 + r ^ 2 = 0
    · have h1 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg r]
      have h2 : r = 0 := by nlinarith [sq_nonneg p, sq_nonneg r]
      exact ⟨1, 0, by norm_num, by rw [h1, h2]; ring⟩
    · have hpos : 0 < p ^ 2 + r ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hs := Real.sq_sqrt hpos.le
      have hs0 : Real.sqrt (p ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      refine ⟨r / Real.sqrt (p ^ 2 + r ^ 2), -p / Real.sqrt (p ^ 2 + r ^ 2), ?_, by field_simp; ring⟩
      rw [div_pow, div_pow, hs]; field_simp; ring
  set x := a • Ω + b • v with hx
  have hx1 : ‖x‖ = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hx, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, inner_smul_right, ho, ho', real_inner_self_eq_norm_sq, hΩ1, hv1]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h1
  refine ⟨x, hx1, by rw [hx, inner_add_right, inner_smul_right, inner_smul_right]; exact hor, ?_⟩
  have hSform : inner ℝ x (S x) = κ + a ^ 2 * (lam - κ) := by
    rw [hx, map_add, map_smul, map_smul, hΩ, hv, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, inner_smul_right, ho, ho', real_inner_self_eq_norm_sq, hΩ1, hv1]
    linear_combination κ * hab
  have hDform : h * inner ℝ v (D v) - 2 * ‖D‖ * |h| * |a| ^ 2 - 2 * ‖D‖ * |h| * |a| ≤ h * inner ℝ x (D x) := by
    have h1 : inner ℝ x (D x) = a ^ 2 * inner ℝ Ω (D Ω) + a * b * (inner ℝ Ω (D v) + inner ℝ v (D Ω)) + b ^ 2 * inner ℝ v (D v) := by
      rw [hx, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, inner_smul_right]
      ring
    have h2 : h * inner ℝ x (D x) - h * inner ℝ v (D v) =
        h * (a ^ 2 * (inner ℝ Ω (D Ω) - inner ℝ v (D v)) + a * b * (inner ℝ Ω (D v) + inner ℝ v (D Ω))) := by
      rw [h1, show b ^ 2 = 1 - a ^ 2 by linarith]; ring
    have b1 := cross_le D Ω v
    have b2 := cross_le D v Ω
    have b3 := form_le D Ω
    have b4 := form_le D v
    rw [hΩ1] at b1 b2 b3
    rw [hv1] at b1 b2 b4
    have hb1 : |b| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg a])
    have h3 : |a ^ 2 * (inner ℝ Ω (D Ω) - inner ℝ v (D v)) + a * b * (inner ℝ Ω (D v) + inner ℝ v (D Ω))| ≤
        2 * ‖D‖ * |a| ^ 2 + 2 * ‖D‖ * |a| := by
      have c1 : |a ^ 2 * (inner ℝ Ω (D Ω) - inner ℝ v (D v))| ≤ 2 * ‖D‖ * |a| ^ 2 := by
        rw [abs_mul, abs_pow]
        calc |a| ^ 2 * |inner ℝ Ω (D Ω) - inner ℝ v (D v)| ≤ |a| ^ 2 * (‖D‖ * 1 ^ 2 + ‖D‖ * 1 ^ 2) :=
              mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add b3 b4)) (by positivity)
          _ = _ := by ring
      have c2 : |a * b * (inner ℝ Ω (D v) + inner ℝ v (D Ω))| ≤ 2 * ‖D‖ * |a| := by
        rw [abs_mul, abs_mul]
        calc |a| * |b| * |inner ℝ Ω (D v) + inner ℝ v (D Ω)| ≤ |a| * 1 * (‖D‖ * (1 * 1) + ‖D‖ * (1 * 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb1 (abs_nonneg a)) ((abs_add_le _ _).trans (add_le_add b1 b2)) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      exact (abs_add_le _ _).trans (add_le_add c1 c2)
    have h4 := (neg_abs_le _).trans' (neg_le_neg ((abs_mul h _).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg h))))
    rw [← h2] at h4
    linarith
  have hR : -e ≤ inner ℝ x ((A - S - h • D) x) := by
    have := (neg_abs_le (inner ℝ x ((A - S - h • D) x))).trans' (neg_le_neg (form_le (A - S - h • D) x))
    rw [hx1, one_pow, mul_one] at this
    exact (neg_le_neg hA).trans this
  have hsplit : inner ℝ x (A x) = inner ℝ x (S x) + h * inner ℝ x (D x) + inner ℝ x ((A - S - h • D) x) := by
    simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right]; ring
  have hquad := quad_drop (K := ‖D‖) (k := |h|) (y := |a|) (sub_pos.2 hκ) hsmall
  rw [hsplit, hSform, ← sq_abs a]
  nlinarith

end forms

/-! ## The ratio near a point of a path -/

section path

variable {T : ℝ → H →L[ℝ] H} {D : H →L[ℝ] H} {s : ℝ}

/-- The slope of a state on the level, against the top. -/
def slopeV (D : H →L[ℝ] H) (lam κ : ℝ) (Ω v : H) : ℝ := inner ℝ v (D v) / κ - inner ℝ Ω (D Ω) / lam

/-- **Every state on the level bounds the ratio from below at first order, on both sides.** -/
theorem ratio_ge_slope (hd : HasDerivAt T D s) (hsym : ((T s : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric) {q lam κ : ℝ} {Ω v : H} (hl : 0 < lam) (hq : q < 1)
    (hΩ1 : ‖Ω‖ = 1) (hΩ : T s Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T s f‖ ≤ q * lam * ‖f‖) (hv1 : ‖v‖ = 1) (hv : T s v = κ • v)
    (ho : inner ℝ Ω v = 0) (hκ : 0 < κ) {b : ℝ → ℝ} (hb : ∀ t, HasRatio (T t) (b t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, κ / lam * Real.exp ((t - s) * slopeV D lam κ Ω v - ε * |t - s|) ≤ b t := by
  have hκl : κ < lam := by
    have h1 := hf v ho
    rw [hv, norm_smul, hv1, mul_one, mul_one, Real.norm_of_nonneg hκ.le] at h1
    nlinarith
  set a := inner ℝ v (D v) with ha
  set d := inner ℝ Ω (D Ω) with hdd
  set G := min ((1 - q) * lam) (lam - κ) with hG
  have hG0 : 0 < G := lt_min (mul_pos (by linarith) hl) (sub_pos.2 hκl)
  -- the size of the errors
  set ε₁ := ε * κ / 6 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set C := |a| / κ + ε / 3 with hC
  have hC0 : 0 < C := by positivity
  have hk : ∀ B : ℝ, 0 < B → ∀ A' : ℝ, ∀ᶠ t in 𝓝 s, A' * |t - s| < B := fun B hB A' => by
    have h : Tendsto (fun t => A' * |t - s|) (𝓝 s) (𝓝 (A' * |s - s|)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto s
    rw [sub_self, abs_zero, mul_zero] at h
    exact h.eventually (gt_mem_nhds hB)
  have hlo : ∀ᶠ t in 𝓝 s, ‖T t - T s - (t - s) • D‖ ≤ ε₁ * ‖t - s‖ := (hasDerivAt_iff_isLittleO.1 hd).def hε₁0
  filter_upwards [hlo, hk G hG0 (4 * ‖D‖), hk ε₁ hε₁0 (2 * ‖D‖ ^ 2 / G), hk (ε / 3) (by positivity) (C ^ 2 + C * ε / 3), hk 1 one_pos C]
    with t h1 h2 h3 h4 h5
  set h := t - s with hh
  set k := |h| with hkk
  have hk0 : 0 ≤ k := abs_nonneg h
  rw [Real.norm_eq_abs] at h1
  obtain ⟨lt, Ωt, hlt, hΩt1, hΩt, hft⟩ := hb t
  have hdiv : ∀ G' : ℝ, G ≤ G' → 2 * ‖D‖ ^ 2 * k ^ 2 / G' ≤ ε₁ * k := fun G' hG' => by
    calc 2 * ‖D‖ ^ 2 * k ^ 2 / G' ≤ 2 * ‖D‖ ^ 2 * k ^ 2 / G := div_le_div_of_nonneg_left (by positivity) hG0 hG'
      _ = 2 * ‖D‖ ^ 2 / G * k * k := by ring
      _ ≤ ε₁ * k := mul_le_mul_of_nonneg_right h3.le hk0
  -- the top from above
  have htop : lt ≤ lam + h * d + 2 * ε₁ * k := by
    have e1 := top_first (A := T t) (D := D) (h := h) hsym hl hq hΩ1 hΩ hf h1 (h2.le.trans (min_le_left _ _)) hΩt1
    rw [hΩt, inner_smul_right, real_inner_self_eq_norm_sq, hΩt1] at e1
    have e2 := hdiv _ (min_le_left ((1 - q) * lam) (lam - κ))
    linarith
  -- the second level from below
  obtain ⟨x, hx1, hxo, hx⟩ := second_first (A := T t) (D := D) (h := h) hκl hΩ1 hΩ hv1 hv ho h1 (h2.le.trans (min_le_right _ _)) Ωt
  have hsec : κ + h * a - 2 * ε₁ * k ≤ b t * lt := by
    have e1 := (real_inner_le_norm x (T t x)).trans (mul_le_mul_of_nonneg_left (hft x hxo) (norm_nonneg x))
    rw [hx1, one_mul, mul_one] at e1
    have e2 := hdiv _ (min_le_right ((1 - q) * lam) (lam - κ))
    linarith
  -- exponentials
  set Y := (h * d + 2 * ε₁ * k) / lam with hY
  set y := (h * a - 2 * ε₁ * k) / κ with hy
  have htop' : lt ≤ lam * Real.exp Y := by
    have e1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp Y) hl.le
    have e2 : lam * (Y + 1) = lam + h * d + 2 * ε₁ * k := by rw [hY]; field_simp; ring
    linarith
  have hεk : 2 * ε₁ * k / κ = ε / 3 * k := by rw [hε₁]; field_simp; ring
  have hylow : |y| ≤ C * k := by
    have e1 : y = h * a / κ - ε / 3 * k := by rw [hy, sub_div, hεk]
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos hκ, abs_of_nonneg (show 0 ≤ ε / 3 * k by positivity), hC]
    apply le_of_eq; ring
  have hexp : Real.exp (y - ε / 3 * k) ≤ 1 + y := by
    have e1 := (le_abs_self y).trans hylow
    refine exp_le_one_add ?_ ?_
    · have : 0 ≤ ε / 3 * k := by positivity
      linarith
    · have e2 : y * (y - ε / 3 * k) ≤ (C * k) ^ 2 + C * k * (ε / 3 * k) := by
        have e3 : y ^ 2 ≤ (C * k) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hylow).1]) e1
        have e4 : -y * (ε / 3 * k) ≤ C * k * (ε / 3 * k) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hylow).1]) (by positivity)
        nlinarith
      have e5 : (C * k) ^ 2 + C * k * (ε / 3 * k) = (C ^ 2 + C * ε / 3) * k * k := by ring
      have e6 := mul_le_mul_of_nonneg_right h4.le hk0
      linarith
  have hκy : κ * (1 + y) = κ + h * a - 2 * ε₁ * k := by rw [hy]; field_simp; ring
  have hmain : κ * Real.exp (y - ε / 3 * k) ≤ b t * lt := by
    have := mul_le_mul_of_nonneg_left hexp hκ.le
    linarith
  have hbt : 0 < b t := pos_of_mul_pos_left ((mul_pos hκ (Real.exp_pos _)).trans_le hmain) hlt.le
  have h6 : κ * Real.exp (y - ε / 3 * k) ≤ b t * (lam * Real.exp Y) := hmain.trans (mul_le_mul_of_nonneg_left htop' hbt.le)
  have h7 : h * slopeV D lam κ Ω v - ε * k ≤ y - ε / 3 * k - Y := by
    have e1 : 2 * ε₁ * k / lam ≤ ε / 3 * k := by rw [← hεk]; exact div_le_div_of_nonneg_left (by positivity) hκ hκl.le
    have e2 : y - Y = h * slopeV D lam κ Ω v - 2 * ε₁ * k / κ - 2 * ε₁ * k / lam := by
      rw [hy, hY]; unfold slopeV; rw [← ha, ← hdd]; ring
    have e3 : y - ε / 3 * k - Y = h * slopeV D lam κ Ω v - 2 * ε₁ * k / κ - 2 * ε₁ * k / lam - ε / 3 * k := by rw [← e2]; ring
    rw [e3, hεk]; linarith
  calc κ / lam * Real.exp (h * slopeV D lam κ Ω v - ε * k) ≤ κ / lam * Real.exp (y - ε / 3 * k - Y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h7) (by positivity)
    _ = κ * Real.exp (y - ε / 3 * k) / (lam * Real.exp Y) := by rw [Real.exp_sub]; field_simp
    _ ≤ b t := (div_le_iff₀ (mul_pos hl (Real.exp_pos _))).2 h6

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- **To the right the ratio is at most what the largest slope allows.** -/
theorem ratio_le_slope (hd : HasDerivAt T D s) (hc : ∀ t, IsCompactOperator (T t)) (hsym : ∀ t, ((T t : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric)
    (hpos : ∀ t f, 0 ≤ inner ℝ f (T t f)) (hap : ∀ t, ∃ r₀ < 1, HasRatio (T t) r₀) {q lam M : ℝ} {Ω : H} (hl : 0 < lam) (hq0 : 0 < q)
    (hΩ1 : ‖Ω‖ = 1) (hΩ : T s Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T s f‖ ≤ q * lam * ‖f‖)
    (hM : ∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → T s k = (q * lam) • k → slopeV D lam (q * lam) Ω k < M) :
    ∀ᶠ t in 𝓝[>] s, HasRatio (T t) (q * Real.exp (M * (t - s))) := by
  set r : ℝ → ℝ := fun t => q * Real.exp (M * (t - s)) with hr
  have hrd : HasDerivAt r (M * q) s := by
    have h1 : HasDerivAt (fun t => M * (t - s)) M s := by simpa using ((hasDerivAt_id s).sub_const s).const_mul M
    refine (h1.exp.const_mul q).congr_deriv ?_
    rw [sub_self, mul_zero, Real.exp_zero]; ring
  have hrs : r s = q := by simp [hr]
  have hql : 0 < q * lam := mul_pos hq0 hl
  have hright := form_right (r := r) (hc s) (hsym s) hd.hasDerivWithinAt hrd.hasDerivWithinAt (by rw [hrs]; exact hq0) hl hΩ1 hΩ
    (by rw [hrs]; exact hf) (fun k h1 h2 h3 => by
      rw [hrs] at h3 ⊢
      have h4 := mul_lt_mul_of_pos_right (hM k h1 h2 h3) hql
      have e : slopeV D lam (q * lam) Ω k * (q * lam) = inner ℝ k (D k) - q * inner ℝ Ω (D Ω) := by unfold slopeV; field_simp
      rw [e] at h4; linarith)
  filter_upwards [hright] with t ht
  have hr0 : 0 ≤ r t := (mul_pos hq0 (Real.exp_pos _)).le
  refine hasRatio_of_form (hc t) (hsym t) (hpos t) (hap t) hr0 (Ω := Ω) fun lam' h' f hfo => (ht f hfo).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr0) (sq_nonneg _)
  refine (real_inner_le_norm _ _).trans ?_
  have := h' Ω
  rwa [hΩ1, one_mul, ← mul_one lam', ← hΩ1]

/-- **The least ratio is attained by a state.** -/
theorem exists_at_best {S : H →L[ℝ] H} (hc : IsCompactOperator S) (hs : (S : H →ₗ[ℝ] H).IsSymmetric) (hpos : ∀ f, 0 ≤ inner ℝ f (S f))
    (hap : ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio S r₀) (h0 : 0 < bestRatio S) {lam : ℝ} {Ω : H} (hl : 0 < lam) (hΩ1 : ‖Ω‖ = 1) (hΩ : S Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖S f‖ ≤ bestRatio S * lam * ‖f‖) :
    ∃ v, ‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ S v = (bestRatio S * lam) • v := by
  by_contra hcon
  push Not at hcon
  have hw : 0 < bestRatio S * lam := mul_pos h0 hl
  have hzero : ∀ k, inner ℝ Ω k = 0 → S k = (bestRatio S * lam) • k → k = 0 := fun k h1 h2 => by
    by_contra hk
    have hk' : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
    refine hcon ((‖k‖⁻¹ : ℝ) • k) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk']) (by rw [inner_smul_right, h1, mul_zero]) ?_
    rw [map_smul, h2, smul_comm]
  obtain ⟨w₁, hw₁, hform⟩ := form_lt_off_level hc hw hf
  set w₂ := max w₁ 0 with hw₂
  have hw₂lt : w₂ < bestRatio S * lam := max_lt hw₁ hw
  obtain ⟨r₀, -, hr₀, hR⟩ := hap
  have h1 : HasRatio S (w₂ / lam) := by
    refine hasRatio_of_form hc hs hpos ⟨r₀, hr₀, hR⟩ (div_nonneg (le_max_right _ _) hl.le) (Ω := Ω) fun lam' h' f hfo => ?_
    refine (hform f hfo fun k h1 h2 => by rw [hzero k h1 h2, inner_zero_left]).trans ?_
    have h2 : lam ≤ lam' := by
      have := h' Ω
      rwa [hΩ, norm_smul, hΩ1, mul_one, mul_one, Real.norm_of_nonneg hl.le] at this
    refine mul_le_mul_of_nonneg_right ((le_max_left w₁ 0).trans ?_) (sq_nonneg _)
    calc w₂ = w₂ / lam * lam := by field_simp
      _ ≤ w₂ / lam * lam' := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_max_right _ _) hl.le)
  have h2 := (hasRatio_iff hs ⟨r₀, by
    obtain ⟨l, Ω', hl', hΩ1', hΩ', hf'⟩ := hR
    by_contra hneg; push Not at hneg
    have h3 : (bestRatio S) ≤ 0 := by
      refine le_of_not_gt fun _ => ?_
      -- a negative ratio leaves no vector off the top, so the ratio `0` is one too
      have h4 : HasRatio S 0 := ⟨l, Ω', hl', hΩ1', hΩ', fun f h0 => (hf' f h0).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hneg.le hl'.le) (norm_nonneg f))⟩
      have h5 : bestRatio S ≤ 0 := csInf_le (s := {r | 0 ≤ r ∧ HasRatio S r}) ⟨0, fun _ h => h.1⟩ ⟨le_rfl, h4⟩
      linarith
    linarith, hr₀, hR⟩ (div_nonneg (le_max_right _ _) hl.le)).1 h1
  rw [le_div_iff₀ hl] at h2
  linarith

/-- **The largest slope on a level is attained.** -/
theorem exists_max_slope {S D : H →L[ℝ] H} (hc : IsCompactOperator S) {κ : ℝ} (hκ : 0 < κ) (lam : ℝ) {Ω : H}
    (hne : ∃ v, ‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ S v = κ • v) :
    ∃ v, (‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ S v = κ • v) ∧ ∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → S k = κ • k → slopeV D lam κ Ω k ≤ slopeV D lam κ Ω v := by
  set L : Set H := {k | ‖k‖ = 1 ∧ inner ℝ Ω k = 0 ∧ S k = κ • k} with hL
  have hLc : IsCompact L := by
    have hQ : IsCompact ((fun x : H => κ⁻¹ • x) '' closure (S '' Metric.closedBall 0 1)) :=
      (hc.isCompact_closure_image_closedBall 1).image (continuous_const_smul _)
    refine hQ.of_isClosed_subset ?_ fun k hk => ?_
    · exact (isClosed_eq continuous_norm continuous_const).inter
        ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
          (isClosed_eq S.continuous (continuous_const_smul _)))
    · refine ⟨S k, subset_closure ⟨k, by simp [hk.1], rfl⟩, ?_⟩
      show κ⁻¹ • S k = k
      rw [hk.2.2, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  obtain ⟨v, hv, hmax⟩ := hLc.exists_isMaxOn (f := fun k => slopeV D lam κ Ω k) hne
    (((continuous_id.inner D.continuous).div_const κ).sub continuous_const).continuousOn
  exact ⟨v, hv, fun k h1 h2 h3 => hmax ⟨h1, h2, h3⟩⟩

theorem slopeV_neg (D : H →L[ℝ] H) (lam κ : ℝ) (Ω v : H) : slopeV (-D) lam κ Ω v = -slopeV D lam κ Ω v := by
  unfold slopeV; rw [neg_apply, neg_apply, inner_neg_right, inner_neg_right]; ring

/-- **The right derivative of the logarithm of the best ratio is the largest slope on its level.** -/
theorem hasDerivWithinAt_log_best_right (hd : HasDerivAt T D s) (hc : ∀ t, IsCompactOperator (T t))
    (hsym : ∀ t, ((T t : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric) (hpos : ∀ t f, 0 ≤ inner ℝ f (T t f))
    (hap : ∀ t, ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio (T t) r₀) (h0 : 0 < bestRatio (T s)) {lam : ℝ} {Ω v : H} (hl : 0 < lam) (hΩ1 : ‖Ω‖ = 1)
    (hΩ : T s Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T s f‖ ≤ bestRatio (T s) * lam * ‖f‖) (hv1 : ‖v‖ = 1) (ho : inner ℝ Ω v = 0)
    (hv : T s v = (bestRatio (T s) * lam) • v)
    (hmax : ∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → T s k = (bestRatio (T s) * lam) • k →
      slopeV D lam (bestRatio (T s) * lam) Ω k ≤ slopeV D lam (bestRatio (T s) * lam) Ω v) :
    HasDerivWithinAt (fun t => Real.log (bestRatio (T t))) (slopeV D lam (bestRatio (T s) * lam) Ω v) (Ioi s) s := by
  set q := bestRatio (T s) with hq
  set σ := slopeV D lam (q * lam) Ω v with hσ
  have hap' : ∀ t, ∃ r₀ < 1, HasRatio (T t) r₀ := fun t => by obtain ⟨r₀, -, h1, h2⟩ := hap t; exact ⟨r₀, h1, h2⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := (ratio_ge_slope hd (hsym s) hl (bestRatio_lt_one (hap s)) hΩ1 hΩ hf hv1 hv ho (mul_pos h0 hl)
    (fun t => bestRatio_attained (hsym t) (hap t)) hε).filter_mono (nhdsWithin_le_nhds (s := Ioi s))
  have h2 := ratio_le_slope hd hc hsym hpos hap' (M := σ + ε) hl h0 hΩ1 hΩ hf fun k a b c => (hmax k a b c).trans_lt (by linarith)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t h3 h4 h5
  have hts : 0 < t - s := sub_pos.2 h5
  rw [abs_of_pos hts, show q * lam / lam = q by field_simp] at h3
  have hbt : 0 < bestRatio (T t) := (mul_pos h0 (Real.exp_pos _)).trans_le h3
  have h6 := Real.log_le_log (mul_pos h0 (Real.exp_pos _)) h3
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
  have h7 := Real.log_le_log hbt ((hasRatio_iff (hsym t) (hap t) (mul_pos h0 (Real.exp_pos _)).le).1 h4)
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hts, smul_eq_mul, abs_le]
  constructor <;> nlinarith

/-- **The left derivative is the smallest slope on the level.** -/
theorem hasDerivWithinAt_log_best_left (hd : HasDerivAt T D s) (hc : ∀ t, IsCompactOperator (T t))
    (hsym : ∀ t, ((T t : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric) (hpos : ∀ t f, 0 ≤ inner ℝ f (T t f))
    (hap : ∀ t, ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio (T t) r₀) (h0 : 0 < bestRatio (T s)) {lam : ℝ} {Ω v : H} (hl : 0 < lam) (hΩ1 : ‖Ω‖ = 1)
    (hΩ : T s Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T s f‖ ≤ bestRatio (T s) * lam * ‖f‖) (hv1 : ‖v‖ = 1) (ho : inner ℝ Ω v = 0)
    (hv : T s v = (bestRatio (T s) * lam) • v)
    (hmin : ∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → T s k = (bestRatio (T s) * lam) • k →
      slopeV D lam (bestRatio (T s) * lam) Ω v ≤ slopeV D lam (bestRatio (T s) * lam) Ω k) :
    HasDerivWithinAt (fun t => Real.log (bestRatio (T t))) (slopeV D lam (bestRatio (T s) * lam) Ω v) (Iio s) s := by
  have hneg : T (- -s) = T s := by rw [neg_neg]
  have hd' : HasDerivAt (fun t => T (-t)) (-D) (-s) := by
    have h1 : HasDerivAt T D (- -s) := by rw [neg_neg]; exact hd
    have h2 : HasDerivAt (fun t => T (-t)) ((-1 : ℝ) • D) (-s) := h1.scomp (-s) (hasDerivAt_neg (-s))
    rwa [neg_one_smul] at h2
  have h := hasDerivWithinAt_log_best_right (T := fun t => T (-t)) (D := -D) (s := -s) hd' (fun t => hc _) (fun t => hsym _) (fun t => hpos _)
    (fun t => hap _) (by simpa only [hneg] using h0) (lam := lam) (Ω := Ω) (v := v) hl hΩ1 (by simpa only [hneg] using hΩ)
    (by simpa only [hneg] using hf) hv1 ho (by simpa only [hneg] using hv)
    (fun k a b c => by
      simp only [hneg] at c ⊢
      rw [slopeV_neg, slopeV_neg]; exact neg_le_neg (hmin k a b c))
  simp only [hneg, slopeV_neg] at h
  have h2 : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Iio s) s := (hasDerivAt_neg s).hasDerivWithinAt
  have h3 := h.scomp s h2 fun t ht => by show -s < -t; exact neg_lt_neg ht
  simpa [Function.comp_def] using h3

end path

end RH.WeakCoupling

#print axioms RH.WeakCoupling.ratio_ge_slope
#print axioms RH.WeakCoupling.ratio_le_slope
#print axioms RH.WeakCoupling.exists_at_best
#print axioms RH.WeakCoupling.hasDerivWithinAt_log_best_right
#print axioms RH.WeakCoupling.hasDerivWithinAt_log_best_left
