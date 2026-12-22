import Mathlib

/-!
# Second-order bounds for the terms of the reference potential

The inequalities behind the certified minimum of `RH.ReferenceWell`: each term of the potential, near the centre, against
its second-order expansion with an explicit error.

* `exp_sub_one_ge`: a positive term `e^G − 1 ≥ G + (49/100)G²`.
* `square_jet`: the stiff squares `e^G(e − Δ)²`, `e` the exponential defect of a length ratio or a shear.
* `casimir_jet`: a winding of the Casimir sum. With weights `w` (the shares of the five lengths in the winding's squared
  length) its energy ratio is a power mean of exponentials, bounded by its mean and variance.
* `casimir_crude`: the same ratio to first order, for the windings outside the finite sum.

Why it is here: these turn the positivity of the potential's curvature into one quadratic form with rational entries.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

/-- `|e^x − (1 + x + x²/2)| ≤ (2/9)|x|³` for `|x| ≤ 1`. -/
theorem exp_three {x : ℝ} (h : |x| ≤ 1) : |exp x - (1 + x + x ^ 2 / 2)| ≤ 2 / 9 * |x| ^ 3 := by
  have := Real.exp_bound h (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  convert this using 1
  ring

theorem exp_sub_one_ge {G : ℝ} (h : |G| ≤ 1 / 50) : G + 49 / 100 * G ^ 2 ≤ exp G - 1 := by
  have h1 := (abs_le.1 (exp_three (h.trans (by norm_num)))).1
  have h2 : |G| ^ 3 ≤ 1 / 50 * G ^ 2 := by
    rw [pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg G)
  nlinarith [sq_nonneg G]

theorem exp_neg_sub_one_le {l : ℝ} (h : |l| ≤ 1 / 25) : exp (-l) - 1 ≤ -l + 13 / 25 * l ^ 2 := by
  have h1 := (abs_le.1 (exp_three (x := -l) (by rw [abs_neg]; exact h.trans (by norm_num)))).2
  have h2 : |(-l)| ^ 3 ≤ 1 / 25 * l ^ 2 := by
    rw [abs_neg, pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg l)
  nlinarith [sq_nonneg l]

/-- The stiff square: for `s ≤ e ≤ s + s²`, `e^G(e − Δ)²` is at least its expansion with `(19/20)s²`. -/
theorem square_jet {G s e Δ : ℝ} (hG : |G| ≤ 1 / 100) (hs : |s| ≤ 1 / 100) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1 / 1000)
    (he : s ≤ e) (he' : e ≤ s + s ^ 2) :
    Δ ^ 2 + Δ ^ 2 * G - 2 * Δ * s - 2 * Δ * (s * G) + 19 / 20 * s ^ 2 ≤ exp G * (e - Δ) ^ 2 := by
  obtain ⟨g1, g2⟩ := abs_le.1 hG
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hx : (1 + G) * (e - Δ) ^ 2 ≤ exp G * (e - Δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp G]) (sq_nonneg _)
  refine le_trans ?_ hx
  obtain ⟨t, rfl⟩ : ∃ t, e = s + t := ⟨e - s, by ring⟩
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ s ^ 2 := by linarith
  have hS := sq_nonneg s
  have k1 : -(1 / 50 * s ^ 2) ≤ 2 * s * t := by nlinarith
  have k2 : 2 * Δ * t ≤ 1 / 500 * s ^ 2 := by nlinarith
  have k3 : 489 / 500 * s ^ 2 ≤ s ^ 2 + 2 * s * t + t ^ 2 - 2 * Δ * t := by nlinarith [sq_nonneg t]
  have k4 : 19 / 20 * s ^ 2 ≤ (1 + G) * (s ^ 2 + 2 * s * t + t ^ 2 - 2 * Δ * t) := by nlinarith
  nlinarith

/-- `e^s − 1` lies between `s` and `s + s²` for `|s| ≤ 1`. -/
theorem exp_defect {s : ℝ} (hs : |s| ≤ 1) : s ≤ exp s - 1 ∧ exp s - 1 ≤ s + s ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hs
  exact ⟨by linarith [add_one_le_exp s], by linarith [(abs_le.1 h).2]⟩

theorem inv_sqrt_pow_eq {R : ℝ} (hR : 0 < R) : ((√R) ^ 11)⁻¹ = exp (-(11 / 2) * log R) := by
  rw [show √R = exp (log R / 2) by rw [← log_sqrt hR.le, exp_log (sqrt_pos.2 hR)], ← exp_nat_mul, ← exp_neg]
  congr 1
  push_cast
  ring

/-- If `R ≥ 1 − t` with `|t| ≤ 1/210`, then `(√R)⁻¹¹ ≤ 1 + P + (13/22 + 1/100)P²`, `P = (11/2)t`. -/
theorem inv_sqrt_pow_le {R t : ℝ} (ht : |t| ≤ 1 / 210) (hR : 1 - t ≤ R) :
    ((√R) ^ 11)⁻¹ ≤ 1 + 11 / 2 * t + (13 / 22 + 1 / 100) * (11 / 2 * t) ^ 2 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have h1t : 0 < 1 - t := by linarith
  have hRp : 0 < R := lt_of_lt_of_le h1t hR
  have hlog : log (1 - t) ≤ log R := log_le_log h1t hR
  have hb := Real.abs_log_sub_add_sum_range_le (x := t) (by linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num at hb
  have hcub : |t| ^ 3 / (1 - |t|) ≤ 1 / 200 * t ^ 2 := by
    rw [div_le_iff₀ (by linarith), pow_succ, sq_abs]
    nlinarith [sq_nonneg t, abs_nonneg t]
  have hl : -(t + t ^ 2 / 2 + 1 / 200 * t ^ 2) ≤ log R := by linarith [(abs_le.1 hb).1]
  rw [inv_sqrt_pow_eq hRp]
  obtain ⟨u, hu⟩ : ∃ u, u = 11 / 2 * t + 11 / 2 * (101 / 200) * t ^ 2 := ⟨_, rfl⟩
  have hle : -(11 / 2) * log R ≤ u := by rw [hu]; linarith
  refine (exp_le_exp.2 hle).trans ?_
  have hT : t ^ 2 ≤ 1 / 210 * |t| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  have hu1 : |u| ≤ 138 / 25 * |t| := by
    have h2 : |11 / 2 * (101 / 200) * t ^ 2| = 11 / 2 * (101 / 200) * t ^ 2 := abs_of_nonneg (by positivity)
    have h3 : |11 / 2 * t| = 11 / 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 2)]
    rw [hu]
    refine (abs_add_le _ _).trans ?_
    rw [h2, h3]
    linarith [abs_nonneg t]
  have hu2 : |u| ≤ 1 / 38 := hu1.trans (by linarith)
  have h3 := (abs_le.1 (exp_three (hu2.trans (by norm_num)))).2
  have hu3 : |u| ^ 3 ≤ 1 / 38 * u ^ 2 := by
    rw [pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
  have hu4 : u ^ 2 ≤ (138 / 25) ^ 2 * t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg u) hu1 2
    rwa [sq_abs, mul_pow, sq_abs] at this
  have hu5 : u ^ 2 ≤ (11 / 2) ^ 2 * t ^ 2 + 11 / 2 * (101 / 200) * t ^ 2 * (1 / 19) := by
    have e2 : u + 11 / 2 * t ≤ 1 / 19 := by linarith [le_abs_self u]
    have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 11 / 2 * (101 / 200) * t ^ 2)
    have e : u ^ 2 - (11 / 2) ^ 2 * t ^ 2 = 11 / 2 * (101 / 200) * t ^ 2 * (u + 11 / 2 * t) := by rw [hu]; ring
    linarith
  have hsq : (11 / 2 * t) ^ 2 = (11 / 2) ^ 2 * t ^ 2 := by ring
  rw [hsq]
  linarith [sq_nonneg t]

/-- The jet of one winding, in terms of the mean `m` and the mean square `v` of the exponents. -/
theorem jet_scalar {m v η h b R : ℝ} (hm : |m| ≤ 1 / 40) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 1600) (hmv : m ^ 2 ≤ v)
    (hb : |b| ≤ 1 / 40) (hh : |h| ≤ 1 / 2) (hη : |η| ≤ 1 / 20000)
    (hR : 1 - 2 / 11 * m + 164 / 10000 * v + (2 * η * h - 4 / 11 * η * h * b - 1 / 900000000) ≤ R) :
    ((√R) ^ 11)⁻¹ ≤ 1 + (m - 11 * η * h) + 13 / 22 * (m - 11 * η * h) ^ 2 - (1 / 11 - 1 / 50) * v + 2 * η * h * b
      + 1 / 5000000 := by
  have hc : |η * h| ≤ 1 / 40000 := by
    rw [abs_mul]
    calc _ ≤ 1 / 20000 * (1 / 2) := mul_le_mul hη hh (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hcb : |η * h * b| ≤ 1 / 1600000 := by
    rw [abs_mul]
    calc _ ≤ 1 / 40000 * (1 / 40) := mul_le_mul hc hb (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  obtain ⟨c, hcdef⟩ : ∃ c, c = η * h := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = η * h * b := ⟨_, rfl⟩
  rw [← hcdef] at hc
  rw [← hd] at hcb
  have e1 : 2 * η * h = 2 * c := by rw [hcdef]; ring
  have e2 : 4 / 11 * η * h * b = 4 / 11 * d := by rw [hd]; ring
  have e3 : 11 * η * h = 11 * c := by rw [hcdef]; ring
  have e4 : 2 * η * h * b = 2 * d := by rw [hd]; ring
  rw [e1, e2] at hR
  rw [e3, e4]
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨d1, d2⟩ := abs_le.1 hcb
  obtain ⟨t, ht⟩ : ∃ t, t = 2 / 11 * m - 164 / 10000 * v - 2 * c + 4 / 11 * d + 1 / 900000000 := ⟨_, rfl⟩
  have htb : |t| ≤ 1 / 210 := by rw [ht, abs_le]; constructor <;> linarith
  refine (inv_sqrt_pow_le htb (by rw [ht]; linarith)).trans ?_
  obtain ⟨n, hn⟩ : ∃ n, n = m - 11 * c := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * d - 902 / 10000 * v + 11 / 1800000000 := ⟨_, rfl⟩
  have hP : 11 / 2 * t = n + δ := by rw [ht, hn, hδ]; ring
  rw [hP, ← hn]
  have hnb : |n| ≤ 1 / 39 := by rw [hn, abs_le]; constructor <;> linarith
  have hδb : |δ| ≤ 902 / 10000 * v + 1 / 750000 := by rw [hδ, abs_le]; constructor <;> linarith
  have hnδ : n * δ ≤ 1 / 39 * (902 / 10000 * v + 1 / 750000) := by
    calc n * δ ≤ |n * δ| := le_abs_self _
      _ = |n| * |δ| := abs_mul _ _
      _ ≤ _ := mul_le_mul hnb hδb (abs_nonneg _) (by norm_num)
  have hδ2 : δ ^ 2 ≤ 1 / 10000 * (902 / 10000 * v + 1 / 750000) := by
    have h5 : |δ| ≤ 1 / 10000 := by linarith
    rw [← sq_abs, sq]
    exact mul_le_mul h5 hδb (abs_nonneg _) (by norm_num)
  have hc2 : c ^ 2 ≤ (1 / 40000) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hn2 : n ^ 2 ≤ 101 / 100 * m ^ 2 + 101 * (121 * c ^ 2) := by
    rw [hn]
    nlinarith [sq_nonneg (m + 100 * (11 * c))]
  have e5 : (n + δ) ^ 2 = n ^ 2 + 2 * (n * δ) + δ ^ 2 := by ring
  rw [e5]
  linarith

section Weights

variable {w a : Fin 5 → ℝ}

theorem mean_sq_le (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : (∑ i, w i * a i) ^ 2 ≤ ∑ i, w i * a i ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ k, w k * a k := ⟨_, rfl⟩
  have h : 0 ≤ ∑ i, w i * (a i - m) ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : ∀ i, w i * (a i - m) ^ 2 = w i * a i ^ 2 - 2 * m * (w i * a i) + m ^ 2 * w i := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ← hm] at h
  rw [← hm]
  linarith

/-- **The jet of one winding.** The weights `w` are the shares of the five lengths in its squared length, `h` the product
share of the two components mixed by the shear `η`. -/
theorem casimir_jet (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ha : ∀ i, |a i| ≤ 1 / 40) {h η g : ℝ} (hh : |h| ≤ 1 / 2)
    (hη : |η| ≤ 1 / 20000) (hg : 0 ≤ g) :
    ((√(∑ i, w i * exp (-(2 / 11) * a i) + exp (-(2 / 11) * a 2) * (2 * η * h + η ^ 2 * g))) ^ 11)⁻¹ ≤
      1 + (∑ i, w i * a i - 11 * η * h) + 13 / 22 * (∑ i, w i * a i - 11 * η * h) ^ 2
        - (1 / 11 - 1 / 50) * ∑ i, w i * a i ^ 2 + 2 * η * h * a 2 + 1 / 5000000 := by
  have hm1 : |∑ i, w i * a i| ≤ 1 / 40 := by
    calc _ ≤ ∑ i, |w i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i * (1 / 40) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hw i)]; exact mul_le_mul_of_nonneg_left (ha i) (hw i)
      _ = 1 / 40 := by rw [← Finset.sum_mul, hs, one_mul]
  have hv0 : 0 ≤ ∑ i, w i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hv1 : ∑ i, w i * a i ^ 2 ≤ 1 / 1600 := by
    calc _ ≤ ∑ i, w i * (1 / 1600) := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hw i)
          have := pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
          rw [sq_abs] at this
          linarith
      _ = 1 / 1600 := by rw [← Finset.sum_mul, hs, one_mul]
  refine jet_scalar hm1 hv0 hv1 (mean_sq_le hw hs) (ha 2) hh hη (add_le_add ?_ ?_)
  · have hexp : ∀ i, 1 - 2 / 11 * a i + 164 / 10000 * a i ^ 2 ≤ exp (-(2 / 11) * a i) := by
      intro i
      have hx : |(-(2 / 11) * a i)| ≤ 1 / 220 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 11)]; linarith [ha i]
      have h1 := (abs_le.1 (exp_three (hx.trans (by norm_num)))).1
      have h2 : |(-(2 / 11) * a i)| ^ 3 ≤ 1 / 220 * (-(2 / 11) * a i) ^ 2 := by
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      nlinarith [sq_nonneg (a i)]
    have e : ∀ i, w i * (1 - 2 / 11 * a i + 164 / 10000 * a i ^ 2) =
        w i - 2 / 11 * (w i * a i) + 164 / 10000 * (w i * a i ^ 2) := fun i => by ring
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hexp i) (hw i)
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs] at h3
    exact h3
  · have h2a := ha 2
    generalize a 2 = b at h2a ⊢
    have hηh : |2 * η * h| ≤ 1 / 20000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg η, abs_nonneg h]
    have hx : |(-(2 / 11) * b)| ≤ 1 / 220 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 11)]; linarith
    have h1 := Real.abs_exp_sub_one_sub_id_le (hx.trans (by norm_num))
    have hx2 : (-(2 / 11) * b) ^ 2 ≤ 1 / 48400 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at this
      linarith
    have h3 : |(2 * η * h) * (exp (-(2 / 11) * b) - 1 - -(2 / 11) * b)| ≤ 1 / 900000000 := by
      rw [abs_mul]
      calc _ ≤ 1 / 20000 * (1 / 48400) := mul_le_mul hηh (h1.trans hx2) (abs_nonneg _) (by norm_num)
        _ ≤ _ := by norm_num
    have h4 : 0 ≤ exp (-(2 / 11) * b) * (η ^ 2 * g) := by positivity
    have h5 := (abs_le.1 h3).1
    have e : (2 * η * h) * (exp (-(2 / 11) * b) - 1 - -(2 / 11) * b) =
        exp (-(2 / 11) * b) * (2 * η * h) - 2 * η * h + 4 / 11 * η * h * b := by ring
    rw [e] at h5
    rw [mul_add]
    linarith

/-- **The crude bound**, for windings outside the finite sum: `|a i| ≤ A` gives a ratio at most `1 + (12/11)A + 12|η|`. -/
theorem casimir_crude (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {A : ℝ} (ha : ∀ i, |a i| ≤ A) (hA : A ≤ 1 / 40)
    {h η g : ℝ} (hh : |h| ≤ 1 / 2) (hη : |η| ≤ 1 / 20000) (hg : 0 ≤ g) :
    ((√(∑ i, w i * exp (-(2 / 11) * a i) + exp (-(2 / 11) * a 2) * (2 * η * h + η ^ 2 * g))) ^ 11)⁻¹ ≤
      1 + 12 / 11 * A + 12 * |η| := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have h1 : 1 - 2 / 11 * A ≤ ∑ i, w i * exp (-(2 / 11) * a i) := by
    calc 1 - 2 / 11 * A = ∑ i, w i * (1 - 2 / 11 * A) := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
          linarith [add_one_le_exp (-(2 / 11) * a i), (abs_le.1 (ha i)).2]) (hw i)
  have h2 : -(2 * |η|) ≤ exp (-(2 / 11) * a 2) * (2 * η * h + η ^ 2 * g) := by
    have e1 : exp (-(2 / 11) * a 2) ≤ 2 := by
      have hx : -(2 / 11) * a 2 ≤ 1 / 2 := by linarith [(abs_le.1 (ha 2)).1]
      have := exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
      exact (exp_le_exp.2 hx).trans (this.trans (by norm_num))
    have e2 : |2 * η * h| ≤ |η| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg η]
    have e3 : -(exp (-(2 / 11) * a 2) * |η|) ≤ exp (-(2 / 11) * a 2) * (2 * η * h) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 e2).1]) (exp_pos _).le
    have e4 : 0 ≤ exp (-(2 / 11) * a 2) * (η ^ 2 * g) := by positivity
    nlinarith [abs_nonneg η]
  set R := ∑ i, w i * exp (-(2 / 11) * a i) + exp (-(2 / 11) * a 2) * (2 * η * h + η ^ 2 * g) with hR
  set t := 2 / 11 * A + 2 * |η| with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 200 := by rw [ht]; linarith
  have hRt : 1 - t ≤ R := by rw [hR, ht]; linarith
  have hRp : 0 < R := by linarith
  have h11 : 1 - 11 * t ≤ (1 - t) ^ 11 := by
    have := one_add_mul_le_pow (a := -t) (by linarith) 11
    push_cast at this
    linarith [show (1 + -t) ^ 11 = (1 - t) ^ 11 by ring]
  have h12 : (1 : ℝ) ≤ (1 + 6 * t) ^ 2 * (1 - t) ^ 11 := by
    have : (1 : ℝ) ≤ (1 + 6 * t) ^ 2 * (1 - 11 * t) := by nlinarith [mul_nonneg ht0 ht0, mul_nonneg (mul_nonneg ht0 ht0) ht0]
    exact this.trans (mul_le_mul_of_nonneg_left h11 (sq_nonneg _))
  have h13 : (1 : ℝ) ≤ (1 + 6 * t) * (√R) ^ 11 := by
    have h14 : (1 : ℝ) ≤ ((1 + 6 * t) * (√R) ^ 11) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 11 2, pow_mul, sq_sqrt hRp.le]
      exact h12.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hRt 11) (sq_nonneg _))
    exact (one_le_sq_iff₀ (by positivity)).1 h14
  have hp : 0 < (√R) ^ 11 := pow_pos (sqrt_pos.2 hRp) _
  rw [inv_le_iff_one_le_mul₀ hp]
  calc (1 : ℝ) ≤ (1 + 6 * t) * (√R) ^ 11 := h13
    _ = _ := by rw [ht]; ring

end Weights

end RH.ReferenceWell
