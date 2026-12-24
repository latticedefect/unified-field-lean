import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.TraceWords
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PeriodicPoints

/-!
# The two determinants of Mayer's operator as a sum over periodic points

* `hasSum_Tr_Fix`: `Tr (mayerOp s ^ n) = ∑ μ^{−2s}/(1 − (−1)ⁿ μ^{−2})` over the points of `(0, 1)` of period `n` under the
  Gauss map, `μ = mult n x`.
* `norm_Tr_pow_le`: geometric decay in `n` for `Re s > 1`.
* `det_mul_det`: `det (1 − L_s) · det (1 + L_s) = exp (−∑_{j ≥ 1} Tr (L_s^{2j})/j)`: only the even periods survive, the closed
  orbits of the square of the Gauss map.

On the proof path: the squares of the Gauss map are the orientation-preserving returns, so this is where the product of the two
determinants becomes a sum over the closed orbits of the square of the Gauss map.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Set RH.BilliardBound

/-- **The trace of the `n`-th power is a sum over the points of period `n`.** -/
theorem hasSum_Tr_Fix {s : ℂ} (hs : 1 / 2 < s.re) {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun x : Fix n => wt s n (mult n x)) (Tr (mayerOp s ^ n)) := by
  rw [← (wordEquiv hn).hasSum_iff]
  refine (hasSum_Tr_pow hs hn).congr_fun fun w => ?_
  have h1 := Tr_wordOp (s := s) (by linarith) (ofFn_ne_nil hn w) (fixPt_mem hn w) (psiR_fixPt hn w)
  have h2 := den_eq_mult (fixPt_mem hn w) (psiR_fixPt hn w)
  rw [List.length_ofFn] at h1 h2
  rw [h1, h2]
  rfl

theorem norm_wt_le {s : ℂ} (n : ℕ) {μ : ℝ} (hμ : 3 / 2 ≤ μ) : ‖wt s n μ‖ ≤ 9 / 5 * μ ^ (-(2 * s.re)) := by
  have h0 : 0 < μ := by linarith
  have h1 : (5 : ℝ) / 9 ≤ ‖1 - (-1) ^ n / (μ : ℂ) ^ 2‖ := by
    have h2 : ‖(-1 : ℂ) ^ n / (μ : ℂ) ^ 2‖ ≤ 4 / 9 := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
        div_le_iff₀ (by positivity)]
      nlinarith
    have h3 := norm_sub_norm_le (1 : ℂ) ((-1) ^ n / (μ : ℂ) ^ 2)
    rw [norm_one] at h3
    linarith
  rw [wt, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos h0, div_le_iff₀ (by linarith)]
  have e : (-(2 * s)).re = -(2 * s.re) := by simp
  rw [e]
  have : 0 ≤ μ ^ (-(2 * s.re)) := by positivity
  nlinarith

/-- The size of a weight against the invariant density. -/
theorem rpow_mult_le {σ : ℝ} (hσ : 1 < σ) (k r : ℕ) (hn : 2 * k + r ≠ 0) {x : ℝ} (hx : x ∈ Fix (2 * k + r)) :
    mult (2 * k + r) x ^ (-(2 * σ)) ≤ ((2 : ℝ) ^ (-(2 * (σ - 1)))) ^ k * (mult (2 * k + r) x ^ 2)⁻¹ := by
  have h := orbit_mem hn hx.1 hx.2
  have h1 := two_pow_le_mult k r h
  have h0 := mult_pos (n := 2 * k + r) h
  have e : mult (2 * k + r) x ^ (-(2 * σ)) =
      mult (2 * k + r) x ^ (-(2 * (σ - 1))) * (mult (2 * k + r) x ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
    congr 1
    push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]

/-- The absolute sum over the points of period `n = 2k + r`, `Re s > 1`. -/
theorem summable_rpow_mult {σ : ℝ} (hσ : 1 < σ) (k r : ℕ) (hn : 2 * k + r ≠ 0) :
    (Summable fun x : Fix (2 * k + r) => mult (2 * k + r) x ^ (-(2 * σ))) ∧
      ∑' x : Fix (2 * k + r), mult (2 * k + r) x ^ (-(2 * σ)) ≤ 2 * ((2 : ℝ) ^ (-(2 * (σ - 1)))) ^ k := by
  obtain ⟨h1, h2⟩ := summable_mult hn
  have h3 := h1.mul_left (((2 : ℝ) ^ (-(2 * (σ - 1)))) ^ k)
  have h0 : ∀ x : Fix (2 * k + r), 0 ≤ mult (2 * k + r) x ^ (-(2 * σ)) := fun x =>
    Real.rpow_nonneg (mult_pos (orbit_mem hn x.2.1 x.2.2)).le _
  have h4 : Summable fun x : Fix (2 * k + r) => mult (2 * k + r) x ^ (-(2 * σ)) :=
    Summable.of_nonneg_of_le h0 (fun x => rpow_mult_le hσ k r hn x.2) h3
  refine ⟨h4, (h4.tsum_le_tsum (fun x => rpow_mult_le hσ k r hn x.2) h3).trans ?_⟩
  rw [tsum_mul_left, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- **The traces decay geometrically** for `Re s > 1`. -/
theorem norm_Tr_pow_le {s : ℂ} (hs : 1 < s.re) (k r : ℕ) (hn : 2 * k + r ≠ 0) :
    ‖Tr (mayerOp s ^ (2 * k + r))‖ ≤ 18 / 5 * ((2 : ℝ) ^ (-(2 * (s.re - 1)))) ^ k := by
  obtain ⟨h1, h2⟩ := summable_rpow_mult hs k r hn
  rw [← (hasSum_Tr_Fix (by linarith : 1 / 2 < s.re) hn).tsum_eq]
  refine (tsum_of_norm_bounded (h1.mul_left (9 / 5)).hasSum fun x =>
    norm_wt_le _ (three_halves_le_mult hn x.2)).trans ?_
  rw [tsum_mul_left]
  linarith

theorem two_rpow_lt_one {σ : ℝ} (hσ : 1 < σ) : (2 : ℝ) ^ (-(2 * (σ - 1))) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

theorem summable_Tr_pow {s : ℂ} (hs : 1 < s.re) : Summable fun n : ℕ => ‖Tr (mayerOp s ^ (n + 1))‖ / (n + 1) := by
  have hq := summable_geometric_of_lt_one (by positivity) (two_rpow_lt_one hs)
  have h0 : ∀ n : ℕ, ‖Tr (mayerOp s ^ (n + 1))‖ / (n + 1) ≤ ‖Tr (mayerOp s ^ (n + 1))‖ := fun n =>
    div_le_self (norm_nonneg _) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  refine Summable.of_nonneg_of_le (fun n => by positivity) h0 ?_
  refine Summable.even_add_odd (f := fun n : ℕ => ‖Tr (mayerOp s ^ (n + 1))‖) ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hq.mul_left (18 / 5))
    exact norm_Tr_pow_le hs k 1 (by omega)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (((summable_nat_add_iff 1).2 hq).mul_left (18 / 5))
    exact norm_Tr_pow_le hs (k + 1) 0 (by omega)

theorem Tr_smul (c : ℂ) (T : W →L[ℂ] W) : Tr (c • T) = c * Tr T := by
  rw [Tr, Tr, ← tsum_mul_left]; rfl

/-- **`det (1 − L_s)` is the exponential of its trace series** for `Re s > 1`. -/
theorem Det_mayerOp {s : ℂ} (hs : 1 < s.re) :
    Det (mayerOp s) = Complex.exp (-∑' n : ℕ, Tr (mayerOp s ^ (n + 1)) / (n + 1)) :=
  Det_eq_exp (rowBound_mayerOp (by linarith)) (summable_Tr_pow hs)

theorem neg_pow_op (T : W →L[ℂ] W) (n : ℕ) : (-T) ^ n = ((-1 : ℂ) ^ n) • T ^ n := by
  rw [← neg_one_smul ℂ T, smul_pow]

/-- **`det (1 + L_s)` is the exponential of its alternating trace series** for `Re s > 1`. -/
theorem Det_neg_mayerOp {s : ℂ} (hs : 1 < s.re) :
    Det (-mayerOp s) = Complex.exp (-∑' n : ℕ, (-1) ^ (n + 1) * Tr (mayerOp s ^ (n + 1)) / (n + 1)) := by
  have h1 : ∀ n : ℕ, Tr ((-mayerOp s) ^ (n + 1)) = (-1) ^ (n + 1) * Tr (mayerOp s ^ (n + 1)) := fun n => by
    rw [neg_pow_op, Tr_smul]
  have h2 := (rowBound_mayerOp (s := s) (by linarith)).smul (-1)
  have e : (fun i k => (-1 : ℂ) * entry (mayerOp s) i k) = entry (-mayerOp s) := by
    funext i k; simp [entry]
  rw [e] at h2
  have h3 := Det_eq_exp h2 (by
    refine (summable_Tr_pow hs).congr fun n => ?_
    rw [h1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
  rw [h3]
  simp_rw [h1]

/-- Adding a series to its alternating version leaves twice the even terms. -/
theorem even_terms {t : ℕ → ℂ} (ht : Summable fun n : ℕ => ‖t (n + 1)‖ / (n + 1)) :
    ∑' n : ℕ, t (n + 1) / (n + 1) + ∑' n : ℕ, (-1) ^ (n + 1) * t (n + 1) / (n + 1) = ∑' j : ℕ, t (2 * (j + 1)) / (j + 1) := by
  have hn : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = n + 1 := fun n => by exact_mod_cast Complex.norm_natCast (n + 1)
  have h1 : Summable fun n : ℕ => t (n + 1) / (n + 1) := Summable.of_norm (ht.congr fun n => by rw [norm_div, hn])
  have h2 : Summable fun n : ℕ => (-1) ^ (n + 1) * t (n + 1) / (n + 1) :=
    Summable.of_norm (ht.congr fun n => by rw [norm_div, hn, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ, ∀ n, F n = t (n + 1) / (n + 1) + (-1) ^ (n + 1) * t (n + 1) / (n + 1) :=
    ⟨_, fun _ => rfl⟩
  have h3 : Summable F := (h1.add h2).congr fun n => (hF n).symm
  have h4 : ∑' n, F n = ∑' n : ℕ, t (n + 1) / (n + 1) + ∑' n : ℕ, (-1) ^ (n + 1) * t (n + 1) / (n + 1) := by
    rw [← h1.tsum_add h2]
    exact tsum_congr hF
  have e1 : ∀ k : ℕ, F (2 * k) = 0 := fun k => by
    rw [hF, pow_succ, pow_mul]; ring
  have e2 : ∀ k : ℕ, F (2 * k + 1) = t (2 * (k + 1)) / (k + 1) := fun k => by
    have h4 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have h5 : ((2 * k + 1 : ℕ) : ℂ) + 1 = 2 * (k + 1) := by push_cast; ring
    rw [hF, h5, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
    field_simp
    norm_num
  have h5 := tsum_even_add_odd (f := F) (h3.comp_injective fun a b h => by simpa using h)
    (h3.comp_injective fun a b h => by simpa using h)
  rw [← h4, ← h5, tsum_congr e1, tsum_zero, zero_add]
  exact tsum_congr e2

/-- **The product of the two determinants sees only the even periods.** -/
theorem det_mul_det {s : ℂ} (hs : 1 < s.re) :
    Det (mayerOp s) * Det (-mayerOp s) = Complex.exp (-∑' j : ℕ, Tr (mayerOp s ^ (2 * (j + 1))) / (j + 1)) := by
  rw [Det_mayerOp hs, Det_neg_mayerOp hs, ← Complex.exp_add, ← neg_add]
  congr 2
  exact even_terms (t := fun n => Tr (mayerOp s ^ n)) (summable_Tr_pow hs)

end RH.GravityLaw.ClassicalLimit
