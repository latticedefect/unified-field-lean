import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Continuation

/-!
# The two determinants on the whole plane

* `arr_eq`: the matrix of a branch in closed form, so the matrix of Mayer's operator is a finite sum of values
  `ζ(2s + j + i)` with polynomial coefficients; only its row `i = 0` has poles, at `2s + j = 1`.
* `detE c`: the Fredholm determinant with the row `0` multiplied by `1/Γ(2s − 1)`. `differentiable_detE`: it is entire.
* `detMinus_eq_Gamma`, `detPlus_eq_Gamma`: `det (1 ∓ L_s) = Γ(2s − 1) · detE (∓1) s`.
* `detPlusC`: `det (1 + L_s)` is holomorphic at `s = ½` too: at `½` the function `1 − (z + 1)^{−1}` is a null vector of the row
  of residues.

On the proof path: this is the true form of "the determinants are entire in `s`", the continuation of the zeta function of the
classical orbits to the line where the waves are.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Metric Set RH.BilliardBound

/-! ## The zeta function without its pole -/

/-- `(w − 1) ζ(w)`, with its value `1` at `w = 1`. -/
def Ez : ℂ → ℂ := Function.update (fun w => (w - 1) * riemannZeta w) 1 1

theorem Ez_of_ne {w : ℂ} (h : w ≠ 1) : Ez w = (w - 1) * riemannZeta w := by simp [Ez, Function.update_of_ne h]

theorem Ez_one : Ez 1 = 1 := by simp [Ez]

theorem differentiable_Ez : Differentiable ℂ Ez := by
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem]
  constructor
  · intro w hw
    have h : w ≠ 1 := hw.2
    have h1 : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) w :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact Ez_of_ne hy
  · exact continuousAt_update_same.2 riemannZeta_residue_one

/-- The first four terms of the Dirichlet series of `ζ`. -/
def fs (w : ℂ) : ℂ := ∑ n ∈ Finset.range 4, ((n : ℂ) + 1) ^ (-w)

theorem differentiable_fs : Differentiable ℂ fs := by
  unfold fs
  refine Differentiable.fun_sum fun n _ => ?_
  exact differentiable_neg.const_cpow (Or.inl (Nat.cast_add_one_ne_zero n))

/-- The tail of the Dirichlet series. -/
theorem hasSum_tail {w : ℂ} (hw : 1 < w.re) : HasSum (fun m : ℕ => ((m : ℂ) + 5) ^ (-w)) (riemannZeta w - fs w) := by
  have h1 : Summable fun n : ℕ => ((n : ℂ) + 1) ^ (-w) := by
    have h := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hw)
    refine h.congr fun n => ?_
    rw [Complex.cpow_neg, one_div]; push_cast; rfl
  have h2 : riemannZeta w = ∑' n : ℕ, ((n : ℂ) + 1) ^ (-w) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    exact tsum_congr fun n => by rw [Complex.cpow_neg, one_div]
  have h3 := h1.sum_add_tsum_nat_add 4
  have h4 := ((summable_nat_add_iff 4).2 h1).hasSum
  have h5 : riemannZeta w - fs w = ∑' m : ℕ, (((m + 4 : ℕ) : ℂ) + 1) ^ (-w) := by
    rw [h2, fs, ← h3]; ring
  rw [h5]
  refine h4.congr_fun fun m => ?_
  congr 1; push_cast; ring

theorem exists_tail_bound : ∃ S : ℝ, 0 ≤ S ∧ ∀ w : ℂ, 2 ≤ w.re → ‖riemannZeta w - fs w‖ ≤ S * (5 : ℝ) ^ (-w.re) := by
  have hs : Summable fun m : ℕ => 25 * ((m : ℝ) + 5) ^ (-2 : ℝ) := by
    refine Summable.mul_left _ ?_
    have h := (summable_nat_add_iff 5).2 (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
    exact_mod_cast h
  refine ⟨∑' m : ℕ, 25 * ((m : ℝ) + 5) ^ (-2 : ℝ), tsum_nonneg fun m => by positivity, fun w hw => ?_⟩
  rw [← (hasSum_tail (by linarith)).tsum_eq]
  refine tsum_of_norm_bounded (hs.hasSum.mul_right _) fun m => ?_
  have hm : (0 : ℝ) < (m : ℝ) + 5 := by positivity
  have e : ((m : ℂ) + 5) = (((m : ℝ) + 5 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hm, Complex.neg_re]
  have e1 : ((m : ℝ) + 5) ^ (-w.re) = ((m : ℝ) + 5) ^ (-2 : ℝ) * ((m : ℝ) + 5) ^ (-(w.re - 2)) := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have e2 : (5 : ℝ) ^ (-w.re) = (5 : ℝ) ^ (-2 : ℝ) * (5 : ℝ) ^ (-(w.re - 2)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have e3 : (5 : ℝ) ^ (-2 : ℝ) = 1 / 25 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have h1 : ((m : ℝ) + 5) ^ (-(w.re - 2)) ≤ (5 : ℝ) ^ (-(w.re - 2)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) (by linarith)
  rw [e1, e2, e3]
  have h2 : 0 ≤ ((m : ℝ) + 5) ^ (-2 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-! ## The binomial coefficients -/

/-- `σ (σ + 1) ⋯ (σ + i − 1)/i!`. -/
def pc (i : ℕ) (σ : ℂ) : ℂ := (∏ l ∈ Finset.range i, (σ + l)) / (Nat.factorial i : ℂ)

theorem differentiable_pc (i : ℕ) : Differentiable ℂ (pc i) := by
  unfold pc
  refine Differentiable.div_const ?_ _
  exact Differentiable.fun_finsetProd fun l _ => differentiable_id.add_const _

theorem norm_pc_le {σ : ℂ} {n : ℕ} (h : ‖σ‖ ≤ n) (i : ℕ) : ‖pc i σ‖ ≤ 2 ^ (n + i) := by
  have hf : (0 : ℝ) < (Nat.factorial i : ℝ) := by exact_mod_cast i.factorial_pos
  rw [pc, norm_div, Complex.norm_natCast, div_le_iff₀ hf, norm_prod]
  have h1 : ∏ l ∈ Finset.range i, ‖σ + l‖ ≤ ∏ l ∈ Finset.range i, (((n + 1 : ℕ) : ℝ) + l) := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]; push_cast; linarith
  have h2 : ∏ l ∈ Finset.range i, (((n + 1 : ℕ) : ℝ) + l) = (Nat.factorial i : ℝ) * ((n + i).choose i : ℕ) := by
    have h3 := Nat.ascFactorial_eq_factorial_mul_choose n i
    rw [Nat.ascFactorial_eq_prod_range] at h3
    exact_mod_cast h3
  have h4 : (((n + i).choose i : ℕ) : ℝ) ≤ 2 ^ (n + i) := by exact_mod_cast Nat.choose_le_two_pow _ _
  rw [h2] at h1
  nlinarith

/-! ## The matrix of a branch in closed form -/

theorem iteratedDeriv_letter (m : ℕ) (w : ℂ) (i : ℕ) : ∀ t ∈ ball (0 : ℂ) (4 / 3),
    iteratedDeriv i (fun t => (zt t + ((m : ℂ) + 1)) ^ (-w)) t =
      (-3 / 2) ^ i * (∏ l ∈ Finset.range i, (w + l)) * (zt t + ((m : ℂ) + 1)) ^ (-(w + i)) := by
  induction i with
  | zero => intro t _; simp
  | succ i ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv i (fun t => (zt t + ((m : ℂ) + 1)) ^ (-w)) =ᶠ[𝓝 t]
        fun t => (-3 / 2) ^ i * (∏ l ∈ Finset.range i, (w + l)) * (zt t + ((m : ℂ) + 1)) ^ (-(w + i)) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with u hu using ih u hu
    rw [h1.deriv_eq]
    have hz := mapsTo_zt ht
    have h2 : HasDerivAt (fun u => zt u + ((m : ℂ) + 1)) (3 / 2) t := by
      unfold zt
      simpa using (((hasDerivAt_id t).const_mul (3 / 2 : ℂ)).const_add 1).add_const ((m : ℂ) + 1)
    have h3 : zt t + ((m : ℂ) + 1) ∈ Complex.slitPlane := Or.inl (re_add_letter hz m)
    have h4 := (h2.cpow_const (c := -(w + i)) h3).const_mul ((-3 / 2) ^ i * (∏ l ∈ Finset.range i, (w + l)))
    rw [h4.deriv, Finset.prod_range_succ]
    have e : -(w + i) - 1 = -(w + (i + 1 : ℕ)) := by push_cast; ring
    rw [e]; ring

theorem taylor_letter (m : ℕ) (w : ℂ) (i : ℕ) : taylor (fun t => (zt t + ((m : ℂ) + 1)) ^ (-w)) i =
    (-3 / 2) ^ i * pc i w * ((m : ℂ) + 2) ^ (-(w + i)) := by
  rw [taylor, iteratedDeriv_letter m w i 0 (mem_ball_self (by norm_num)), pc]
  have e : zt 0 + ((m : ℂ) + 1) = (m : ℂ) + 2 := by simp [zt]; ring
  rw [e]; ring

theorem differentiableOn_letter_pow (m : ℕ) (w : ℂ) :
    DifferentiableOn ℂ (fun t => (zt t + ((m : ℂ) + 1)) ^ (-w)) (ball 0 (4 / 3)) := fun t ht =>
  (((differentiable_zt t).add_const _).cpow_const (Or.inl (re_add_letter (mapsTo_zt ht) m))).differentiableWithinAt

theorem taylor_finset_sum {ι : Type} (S : Finset ι) (c : ι → ℂ) (G : ι → ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hG : ∀ j, DifferentiableOn ℂ (G j) (ball 0 r)) (i : ℕ) :
    taylor (fun t => ∑ j ∈ S, c j * G j t) i = ∑ j ∈ S, c j * taylor (G j) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [taylor]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    have h := taylor_sub_const_mul hr (F := fun t => ∑ j ∈ S, c j * G j t) (G := G a)
      (DifferentiableOn.fun_sum fun j _ => (hG j).const_mul _) (hG a) (-c a) i
    have e : (fun t => ∑ j ∈ insert a S, c j * G j t) = fun t => ∑ j ∈ S, c j * G j t - -c a * G a t := by
      funext t; rw [Finset.sum_insert ha]; ring
    rw [e, h]; ring

theorem gphi_gtau_eq (s : ℂ) (m k : ℕ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) (4 / 3)) :
    gphi s [m] t * gtau [m] t ^ k = ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * (zt t + ((m : ℂ) + 1)) ^ (-(2 * s + j)) := by
  have h0 := ne_zero_letter (mapsTo_zt ht) m
  have e : gtau [m] t = 2 / 3 * (zt t + ((m : ℂ) + 1))⁻¹ + c₀ := by
    simp only [gtau, psi, c₀, tz]; ring
  rw [e, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : (zt t + ((m : ℂ) + 1)) ^ (-(2 * s + j)) = (zt t + ((m : ℂ) + 1)) ^ (-(2 * s)) * ((zt t + ((m : ℂ) + 1))⁻¹) ^ j := by
    rw [neg_add, Complex.cpow_add _ _ h0, Complex.cpow_neg _ (j : ℂ), Complex.cpow_natCast, inv_pow]
  rw [e2]
  simp only [gphi, phi, mul_one]
  rw [mul_pow]; ring

/-- **The matrix of a branch.** -/
theorem arr_eq (s : ℂ) (m i k : ℕ) : arr s m i k = ∑ j ∈ Finset.range (k + 1),
    ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
      ((-3 / 2) ^ i * pc i (2 * s + j) * ((m : ℂ) + 2) ^ (-(2 * s + j + i))) := by
  have h1 : (fun t => gphi s [m] t * gtau [m] t ^ k) =ᶠ[𝓝 0] fun t => ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * (zt t + ((m : ℂ) + 1)) ^ (-(2 * s + j)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 4 / 3))] with t ht
    exact gphi_gtau_eq s m k ht
  rw [arr, taylor, h1.iteratedDeriv_eq, ← taylor,
    taylor_finset_sum _ (fun j => (k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j)
      (fun j t => (zt t + ((m : ℂ) + 1)) ^ (-(2 * s + j))) (r := 4 / 3) (by norm_num) fun j => differentiableOn_letter_pow m _]
  exact Finset.sum_congr rfl fun j _ => by rw [taylor_letter]

/-! ## The regularised entries -/

/-- The factor of the row: `1/Γ(2s − 1)` for the row `0`. -/
def ug (i : ℕ) (s : ℂ) : ℂ := if i = 0 then (Complex.Gamma (2 * s - 1))⁻¹ else 1

/-- The entire function `ug i s · pc i (2s + j) · (ζ(2s + j + i) − fs(2s + j + i))`. -/
def qz (i j : ℕ) (s : ℂ) : ℂ :=
  if i = 0 then (∏ l ∈ Finset.range j, (2 * s - 1 + l)) * (Complex.Gamma (2 * s + j))⁻¹ * Ez (2 * s + j) -
    (Complex.Gamma (2 * s - 1))⁻¹ * fs (2 * s + j)
  else (∏ l ∈ Finset.range (i - 1), (2 * s + j + l)) / (Nat.factorial i : ℂ) * Ez (2 * s + j + i) -
    pc i (2 * s + j) * fs (2 * s + j + i)

theorem differentiable_ug (i : ℕ) : Differentiable ℂ (ug i) := by
  unfold ug
  split_ifs
  · exact Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s - 1)
  · exact differentiable_const _

theorem differentiable_qz (i j : ℕ) : Differentiable ℂ (qz i j) := by
  unfold qz
  split_ifs
  · refine Differentiable.sub (Differentiable.mul (Differentiable.mul ?_ ?_) ?_) (Differentiable.mul ?_ ?_)
    · exact Differentiable.fun_finsetProd fun l _ => by fun_prop
    · exact Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s + j)
    · exact differentiable_Ez.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s + j)
    · exact Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s - 1)
    · exact differentiable_fs.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s + j)
  · refine Differentiable.sub (Differentiable.mul (Differentiable.div_const ?_ _) ?_) (Differentiable.mul ?_ ?_)
    · exact Differentiable.fun_finsetProd fun l _ => by fun_prop
    · exact differentiable_Ez.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s + j + i)
    · exact (differentiable_pc i).comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s + j)
    · exact differentiable_fs.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s + j + i)

theorem inv_Gamma_shift (z : ℂ) (j : ℕ) :
    (Complex.Gamma z)⁻¹ = (∏ l ∈ Finset.range j, (z + l)) * (Complex.Gamma (z + j))⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + j), Finset.prod_range_succ]
    push_cast
    rw [show z + ((j : ℂ) + 1) = z + j + 1 by ring]; ring

theorem qz_eq {i j : ℕ} {s : ℂ} (h : 2 * s + j + i ≠ 1) :
    qz i j s = ug i s * pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i)) := by
  unfold qz ug
  rcases i with _ | i
  · simp only [if_true, Nat.cast_zero, add_zero] at h ⊢
    rw [Ez_of_ne h, inv_Gamma_shift (2 * s - 1) (j + 1), Finset.prod_range_succ]
    have e : 2 * s - 1 + ((j + 1 : ℕ) : ℂ) = 2 * s + j := by push_cast; ring
    rw [e]
    simp [pc]; ring
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Ez_of_ne h, pc, Finset.prod_range_succ]
    push_cast; ring

/-- **One bound for all entries**, on `‖s‖ ≤ R`. -/
theorem exists_qz_bound (R : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ R → ∀ i j : ℕ, ‖qz i j s‖ ≤ C * (2 / 5) ^ (i + j) := by
  obtain ⟨S, hS0, hS⟩ := exists_tail_bound
  obtain ⟨U, hU⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (differentiable_ug 0).continuous.continuousOn
  have hb : ∀ p : ℕ × ℕ, ∃ B : ℝ, ∀ s ∈ closedBall (0 : ℂ) R, ‖qz p.1 p.2 s‖ ≤ B := fun p =>
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (differentiable_qz p.1 p.2).continuous.continuousOn
  choose B hB using hb
  have hUg : ∀ s : ℂ, ‖s‖ ≤ R → ∀ i, ‖ug i s‖ ≤ |U| + 1 := fun s hs i => by
    rcases i with _ | i
    · exact (hU s (by simpa using hs)).trans (by linarith [le_abs_self U])
    · simp only [ug, Nat.succ_ne_zero, if_false, norm_one]; linarith [abs_nonneg U]
  set F := Finset.range (2 * R + 2) ×ˢ Finset.range (2 * R + 2) with hF
  set C1 : ℝ := ∑ p ∈ F, |B p| * (5 / 2) ^ (p.1 + p.2) with hC1
  set C2 : ℝ := (|U| + 1) * S * 10 ^ (2 * R) with hC2
  have h1 : 0 ≤ C1 := Finset.sum_nonneg fun p _ => by positivity
  have h2 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by linarith, fun s hs i j => ?_⟩
  have h25 : (0 : ℝ) < (2 / 5) ^ (i + j) := by positivity
  rcases lt_or_ge (i + j) (2 * R + 2) with hij | hij
  · have hm : (i, j) ∈ F := by simp [hF]; omega
    have h3 := Finset.single_le_sum (f := fun p : ℕ × ℕ => |B p| * (5 / 2 : ℝ) ^ (p.1 + p.2)) (fun p _ => by positivity) hm
    have h4 := hB (i, j) s (by simpa using hs)
    have h5 : (5 / 2 : ℝ) ^ (i + j) * (2 / 5) ^ (i + j) = 1 := by rw [← mul_pow]; norm_num
    calc ‖qz i j s‖ ≤ |B (i, j)| := h4.trans (le_abs_self _)
      _ = |B (i, j)| * (5 / 2) ^ (i + j) * (2 / 5) ^ (i + j) := by rw [mul_assoc, h5, mul_one]
      _ ≤ C1 * (2 / 5) ^ (i + j) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have h2s : ‖2 * s‖ ≤ 2 * R := by rw [norm_mul]; simpa using hs
    have hre : (i + j : ℝ) - 2 * R ≤ (2 * s + j + i).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm (2 * s)).trans h2s)).1
      have e : (2 * s + j + i).re = (2 * s).re + j + i := by simp
      rw [e]; linarith
    have hij' : (2 * R + 2 : ℝ) ≤ i + j := by exact_mod_cast hij
    have hw : 2 ≤ (2 * s + j + i).re := by linarith
    have hne : 2 * s + j + i ≠ 1 := fun h => by rw [h] at hw; norm_num at hw
    rw [qz_eq hne, norm_mul, norm_mul]
    have h3 : ‖pc i (2 * s + j)‖ ≤ 2 ^ (2 * R + j + i) := norm_pc_le (n := 2 * R + j) (by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]; push_cast; linarith) i
    have h4 : (5 : ℝ) ^ (-(2 * s + j + i).re) ≤ 5 ^ (2 * R) * (1 / 5) ^ (i + j) := by
      have : (5 : ℝ) ^ (-(2 * s + j + i).re) ≤ (5 : ℝ) ^ (((2 * R : ℕ) : ℝ) - ((i + j : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    calc ‖ug i s‖ * ‖pc i (2 * s + j)‖ * ‖riemannZeta (2 * s + j + i) - fs (2 * s + j + i)‖
        ≤ (|U| + 1) * 2 ^ (2 * R + j + i) * (S * (5 ^ (2 * R) * (1 / 5) ^ (i + j))) := by
          gcongr
          · exact hUg s hs i
          · exact (hS _ hw).trans (by gcongr)
      _ = C2 * (2 / 5) ^ (i + j) := by
          rw [hC2, show 2 * R + j + i = 2 * R + (i + j) by ring, pow_add, show (10 : ℝ) = 2 * 5 by norm_num, mul_pow,
            show (2 / 5 : ℝ) = 2 * (1 / 5) by norm_num, mul_pow]
          ring
      _ ≤ _ := by gcongr; linarith

/-! ## The regularised matrix -/

/-- `δ`. -/
def dl (i k : ℕ) : ℂ := if i = k then 1 else 0

/-- `1 +` this matrix is `1 + c L_s` with the row `0` multiplied by `1/Γ(2s − 1)`. -/
def matE (c : ℂ) (s : ℂ) (i k : ℕ) : ℂ :=
  ug i s * (dl i k + c * ∑ m ∈ Finset.range 3, arr s m i k) +
    c * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * ((-3 / 2) ^ i * qz i j s) - dl i k

/-- **For `Re s > ½`.** -/
theorem matE_eq {s : ℂ} (hs : 1 / 2 < s.re) (c : ℂ) (i k : ℕ) :
    dl i k + matE c s i k = ug i s * (dl i k + c * entry (mayerOp s) i k) := by
  have hre : ∀ j : ℕ, 1 < (2 * s + j + i).re := fun j => by
    have e : (2 * s + j + i).re = 2 * s.re + j + i := by simp
    rw [e]
    have h1 : (0 : ℝ) ≤ j := j.cast_nonneg
    have h2 : (0 : ℝ) ≤ i := i.cast_nonneg
    linarith
  have h1 : entry (mayerOp s) i k = ∑ m ∈ Finset.range 3, arr s m i k + ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
        ((-3 / 2) ^ i * pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i))) := by
    have h2 := hasSum_entry hs i k
    rw [← h2.tsum_eq, ← h2.summable.sum_add_tsum_nat_add 3]
    congr 1
    refine HasSum.tsum_eq ?_
    have h3 : HasSum (fun m : ℕ => ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
        ((-3 / 2) ^ i * pc i (2 * s + j) * ((m : ℂ) + 5) ^ (-(2 * s + j + i)))) (∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
        ((-3 / 2) ^ i * pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i)))) :=
      hasSum_sum fun j _ => ((hasSum_tail (hre j)).mul_left _).mul_left _
    refine h3.congr_fun fun m => ?_
    rw [arr_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 3; push_cast; ring
  rw [h1, matE]
  have h4 : ∀ j : ℕ, qz i j s = ug i s * pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i)) := fun j =>
    qz_eq fun h => by have := hre j; rw [h] at this; norm_num at this
  simp_rw [h4]
  have h5 : ∀ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
      ((-3 / 2) ^ i * (ug i s * pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i)))) =
      ug i s * (((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
        ((-3 / 2) ^ i * pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i)))) := fun j _ => by ring
  rw [Finset.sum_congr rfl h5, ← Finset.mul_sum]
  ring

theorem exists_arr_bound (R : ℝ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ R → ∀ i k : ℕ,
    ‖arr s m i k‖ ≤ C * (5 / 6) ^ k * (27 / 28) ^ i := by
  have hcont : ContinuousOn (fun p : ℂ × ℂ => gphi p.1 [m] p.2) (closedBall 0 R ×ˢ closedBall 0 (28 / 27)) := by
    have e : (fun p : ℂ × ℂ => gphi p.1 [m] p.2) = fun p => (zt p.2 + ((m : ℂ) + 1)) ^ (-(2 * p.1)) := by
      funext p; simp [gphi, phi]
    rw [e]
    refine ContinuousOn.cpow ?_ (by fun_prop) fun p hp => ?_
    · exact ((differentiable_zt.continuous.comp continuous_snd).add_const _).continuousOn
    · have h1 : p.2 ∈ ball (0 : ℂ) (4 / 3) := closedBall_subset_ball (by norm_num) hp.2
      exact Or.inl (re_add_letter (mapsTo_zt h1) m)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) (28 / 27))).exists_bound_of_continuousOn hcont
  refine ⟨|C|, abs_nonneg _, fun s hs i k => ?_⟩
  have h := norm_taylor_le (r := 4 / 3) (ρ := 28 / 27) (M := |C| * (5 / 6) ^ k)
    ((differentiableOn_gphi s [m]).mul ((differentiableOn_gtau [m]).pow k)) (by norm_num) (by norm_num) (fun t ht => ?_) i
  · have e : ((28 : ℝ) / 27)⁻¹ = 27 / 28 := by norm_num
    rw [e] at h
    exact h
  · show ‖gphi s [m] t * gtau [m] t ^ k‖ ≤ _
    rw [norm_mul, norm_pow]
    have h1 := (hC (s, t) ⟨by simpa using hs, by simp [ht]⟩).trans (le_abs_self C)
    have h2 := norm_gtau_le' m ht.le
    gcongr

theorem exists_matE_bound (c : ℂ) (R : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ ≤ R → ∀ i k : ℕ,
    ‖matE c s i k‖ ≤ K * (27 / 28) ^ i * (14 / 15) ^ k := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_qz_bound R
  obtain ⟨U, hU⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (differentiable_ug 0).continuous.continuousOn
  choose C hC0 hC using exists_arr_bound (R : ℝ)
  have hUg : ∀ s : ℂ, ‖s‖ ≤ R → ∀ i, ‖ug i s‖ ≤ |U| + 1 := fun s hs i => by
    rcases i with _ | i
    · exact (hU s (by simpa using hs)).trans (by linarith [le_abs_self U])
    · simp only [ug, Nat.succ_ne_zero, if_false, norm_one]; linarith [abs_nonneg U]
  have hC3 : 0 ≤ ∑ m ∈ Finset.range 3, C m := Finset.sum_nonneg fun m _ => hC0 m
  refine ⟨(|U| + 2) + (|U| + 1) * (‖c‖ * ∑ m ∈ Finset.range 3, C m) + ‖c‖ * Q, by positivity, fun s hs i k => ?_⟩
  have e : matE c s i k = (ug i s - 1) * dl i k + ug i s * (c * ∑ m ∈ Finset.range 3, arr s m i k) +
      c * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * ((-3 / 2) ^ i * qz i j s) := by
    rw [matE]; ring
  have h1 : ‖(ug i s - 1) * dl i k‖ ≤ (|U| + 2) * (27 / 28) ^ i * (14 / 15) ^ k := by
    by_cases hik : i = k
    · subst hik
      rcases i with _ | i
      · simp only [dl, if_true, mul_one, pow_zero]
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hUg s hs 0])
      · simp only [ug, Nat.succ_ne_zero, if_false, sub_self, zero_mul, norm_zero]; positivity
    · simp only [dl, hik, if_false, mul_zero, norm_zero]; positivity
  have h2 : ‖ug i s * (c * ∑ m ∈ Finset.range 3, arr s m i k)‖ ≤
      (|U| + 1) * (‖c‖ * ∑ m ∈ Finset.range 3, C m) * (27 / 28) ^ i * (14 / 15) ^ k := by
    have h3 : ‖∑ m ∈ Finset.range 3, arr s m i k‖ ≤ (∑ m ∈ Finset.range 3, C m) * ((14 / 15) ^ k * (27 / 28) ^ i) := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun m _ => (hC m s hs i k).trans ?_
      rw [mul_assoc]
      have := hC0 m
      have h9 : (5 / 6 : ℝ) ^ k ≤ (14 / 15) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      gcongr
    rw [norm_mul, norm_mul]
    calc ‖ug i s‖ * (‖c‖ * ‖∑ m ∈ Finset.range 3, arr s m i k‖)
        ≤ (|U| + 1) * (‖c‖ * ((∑ m ∈ Finset.range 3, C m) * ((14 / 15) ^ k * (27 / 28) ^ i))) := by
          have := hUg s hs i
          gcongr
      _ = _ := by ring
  have h4 : ‖c * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * ((-3 / 2) ^ i * qz i j s)‖ ≤
      ‖c‖ * Q * (27 / 28) ^ i * (14 / 15) ^ k := by
    rw [norm_mul]
    have h5 : ‖∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * ((-3 / 2) ^ i * qz i j s)‖ ≤
        ∑ j ∈ Finset.range (k + 1), Q * (3 / 5) ^ i * ((4 / 15 : ℝ) ^ j * (2 / 3) ^ (k - j) * (k.choose j : ℝ)) := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      have h6 := hQ s hs i j
      have e1 : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      have e2 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_c₀, e1, e2, Complex.norm_natCast]
      calc (k.choose j : ℝ) * (2 / 3) ^ (k - j) * (2 / 3) ^ j * ((3 / 2) ^ i * ‖qz i j s‖)
          ≤ (k.choose j : ℝ) * (2 / 3) ^ (k - j) * (2 / 3) ^ j * ((3 / 2) ^ i * (Q * (2 / 5) ^ (i + j))) := by gcongr
        _ = _ := by
          rw [pow_add, show (3 / 5 : ℝ) = 3 / 2 * (2 / 5) by norm_num, show (4 / 15 : ℝ) = 2 / 3 * (2 / 5) by norm_num,
            mul_pow, mul_pow]
          ring
    rw [← Finset.mul_sum, ← add_pow, show (4 / 15 + 2 / 3 : ℝ) = 14 / 15 by norm_num] at h5
    have h9 : (3 / 5 : ℝ) ^ i ≤ (27 / 28) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    calc _ ≤ ‖c‖ * (Q * (3 / 5) ^ i * (14 / 15) ^ k) := by gcongr
      _ ≤ ‖c‖ * (Q * (27 / 28) ^ i * (14 / 15) ^ k) := by gcongr
      _ = _ := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h4).trans (le_of_eq ?_))
  ring

theorem summable_1415 : Summable fun k : ℕ => (14 / 15 : ℝ) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem exists_rowBound_matE (c : ℂ) (R : ℕ) : ∃ B : ℕ → ℝ, ∀ s : ℂ, ‖s‖ ≤ R → RowBound (matE c s) B := by
  obtain ⟨K, _, hK⟩ := exists_matE_bound c R
  exact ⟨_, fun s hs => rowBound_of_prod (hasSum_geo.summable.mul_left K) summable_1415 (hK s hs)⟩

theorem differentiable_matE (c : ℂ) (i k : ℕ) : Differentiable ℂ fun s => matE c s i k := by
  unfold matE
  refine Differentiable.sub_const (Differentiable.add ((differentiable_ug i).mul
    ((Differentiable.const_mul (Differentiable.fun_sum fun m _ => differentiable_arr m i k) c).const_add _))
    (Differentiable.const_mul (Differentiable.fun_sum fun j _ => ((differentiable_qz i j).const_mul _).const_mul _) c)) _

/-- **The regularised determinant.** -/
def detE (c s : ℂ) : ℂ := fdet (matE c s)

/-- **It is entire.** -/
theorem differentiable_detE (c : ℂ) : Differentiable ℂ (detE c) := fun s₀ => by
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s₀‖
  obtain ⟨B, hB⟩ := exists_rowBound_matE c R
  have h := differentiableOn_fdet (A := matE c) (U := ball 0 R) isOpen_ball (fun s hs => hB s (by simpa using (mem_ball_zero_iff.1 hs).le))
    fun i k => (differentiable_matE c i k).differentiableOn
  exact h.differentiableAt (isOpen_ball.mem_nhds (by simpa using hR))

/-- Multiplying the row `0` of `1 + A`. -/
theorem fdet_row_zero {A A' : ℕ → ℕ → ℂ} {R R' : ℕ → ℝ} (h : RowBound A R) (h' : RowBound A' R') (u : ℂ)
    (h0 : ∀ k, dl 0 k + A' 0 k = u * (dl 0 k + A 0 k)) (hi : ∀ i k, i ≠ 0 → A' i k = A i k) : fdet A' = u * fdet A := by
  have h1 : ∀ N, 1 ≤ N → detN A' N = u * detN A N := fun N hN => by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have e : (1 + corner A' (n + 1)) = (1 + corner A (n + 1)).updateRow 0 (u • (1 + corner A (n + 1)) 0) := by
      ext i j
      rcases eq_or_ne i 0 with rfl | hne
      · have := h0 j
        simp only [dl] at this
        rw [Matrix.updateRow_self]
        simp only [Matrix.add_apply, Matrix.one_apply, corner, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero,
          Fin.ext_iff]
        exact this
      · rw [Matrix.updateRow_ne hne]
        simp only [Matrix.add_apply, corner, Matrix.of_apply]
        rw [hi _ _ fun h => hne (Fin.ext h)]
    rw [detN, e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, detN]
  refine tendsto_nhds_unique (tendsto_detN h') (((tendsto_detN h).const_mul u).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN using (h1 N hN).symm

theorem detE_eq {s : ℂ} (hs : 1 / 2 < s.re) (c : ℂ) :
    detE c s = (Complex.Gamma (2 * s - 1))⁻¹ * fdet fun i k => c * entry (mayerOp s) i k := by
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
  obtain ⟨B, hB⟩ := exists_rowBound_matE c R
  refine fdet_row_zero ((rowBound_mayerOp hs).smul c) (hB s hR.le) _ (fun k => ?_) fun i k hi => ?_
  · have := matE_eq hs c 0 k
    simpa only [ug, if_true] using this
  · have := matE_eq hs c i k
    rw [ug, if_neg hi, one_mul] at this
    exact add_left_cancel this

/-! ## The determinants on the plane -/

theorem isPreconnected_extU : IsPreconnected extU := by
  have hA : IsPreconnected {s : ℂ | 0 < s.re ∧ 0 < s.im} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hD : IsPreconnected {s : ℂ | 0 < s.re ∧ s.im < 0} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hB : IsPreconnected {s : ℂ | 1 / 2 < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  have hC : IsPreconnected {s : ℂ | 0 < s.re ∧ s.re < 1 / 2} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)).isPreconnected
  have h1 := hA.union' (t := {s : ℂ | 1 / 2 < s.re}) ⟨1 + Complex.I, by simp; norm_num⟩ hB
  have h2 := h1.union' (t := {s : ℂ | 0 < s.re ∧ s.im < 0}) ⟨1 - Complex.I, by simp; norm_num⟩ hD
  have h3 := h2.union' (t := {s : ℂ | 0 < s.re ∧ s.re < 1 / 2}) ⟨1 / 4 + Complex.I, by simp; norm_num⟩ hC
  convert h3 using 1
  ext s
  simp only [extU, Set.mem_sdiff, Set.mem_ofPred_eq, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨h0, h⟩
    rcases lt_trichotomy s.im 0 with h4 | h4 | h4
    · tauto
    · rcases lt_trichotomy s.re (1 / 2) with h5 | h5 | h5
      · tauto
      · exact absurd (Complex.ext (by simp [h5]) (by simp [h4])) h
      · tauto
    · tauto
  · rintro (((h | h) | h) | h)
    · exact ⟨h.1, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨lt_trans (by norm_num) h, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h.1, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h.1, fun e => by rw [e] at h; simp at h⟩

/-- Functions holomorphic on the region and equal for `Re s > ½` are equal. -/
theorem eqOn_extU {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f extU) (hg : DifferentiableOn ℂ g extU)
    (h : ∀ s : ℂ, 1 / 2 < s.re → f s = g s) : EqOn f g extU := by
  refine (hf.analyticOnNhd isOpen_extU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen_extU) isPreconnected_extU
    (z₀ := 1) ⟨by simp, by simp⟩ ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with s hs
  exact h s hs

theorem Gamma_ne_zero_extU {s : ℂ} (hs : s ∈ extU) : Complex.Gamma (2 * s - 1) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm => ?_
  have h1 := congrArg Complex.re hm
  have h0 : 0 < s.re := hs.1
  simp at h1
  have h2 : (m : ℝ) < 1 := by linarith
  have h3 : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h2)
  subst h3
  exact hs.2 (show s = 1 / 2 by simp at hm; linear_combination hm / 2)

theorem inv_Gamma_mul_detMinus {s : ℂ} (hs : s ∈ extU) : (Complex.Gamma (2 * s - 1))⁻¹ * detMinus s = detE (-1) s := by
  refine eqOn_extU (((Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s - 1)).differentiableOn).mul
    differentiableOn_detMinus) (differentiable_detE (-1)).differentiableOn (fun s hs => ?_) hs
  rw [detE_eq hs, Pi.mul_apply, detMinus_eq hs, Det]
  simp

theorem inv_Gamma_mul_detPlus {s : ℂ} (hs : s ∈ extU) : (Complex.Gamma (2 * s - 1))⁻¹ * detPlus s = detE 1 s := by
  refine eqOn_extU (((Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s - 1)).differentiableOn).mul
    differentiableOn_detPlus) (differentiable_detE 1).differentiableOn (fun s hs => ?_) hs
  rw [detE_eq hs, Pi.mul_apply, detPlus_eq hs, Det]
  simp [entry]

/-- **`det (1 − L_s) = Γ(2s − 1) ·` an entire function.** -/
theorem detMinus_eq_Gamma {s : ℂ} (hs : s ∈ extU) : detMinus s = Complex.Gamma (2 * s - 1) * detE (-1) s := by
  rw [← inv_Gamma_mul_detMinus hs, mul_inv_cancel_left₀ (Gamma_ne_zero_extU hs)]

/-- **`det (1 + L_s) = Γ(2s − 1) ·` an entire function.** -/
theorem detPlus_eq_Gamma {s : ℂ} (hs : s ∈ extU) : detPlus s = Complex.Gamma (2 * s - 1) * detE 1 s := by
  rw [← inv_Gamma_mul_detPlus hs, mul_inv_cancel_left₀ (Gamma_ne_zero_extU hs)]

/-! ## The point `s = ½` for `det (1 + L_s)` -/

theorem ptfn {t : ℂ} (ht : ‖t‖ ≤ 1) (b : W) : pt t ht b = fn b (zt t) := by simp only [fn, tz_zt, pt_apply]

theorem zt_mem_disc {t : ℂ} (ht : ‖t‖ ≤ 1) : zt t ∈ disc := by
  simp only [disc, mem_closedBall, dist_eq_norm]
  have h : ‖tz (zt t)‖ ≤ 1 := by rwa [tz_zt]
  rw [norm_tz] at h; linarith

theorem fn_e_zero (z : ℂ) : fn (e 0) z = 1 := by
  rw [fn, tsum_eq_single 0 fun j hj => by simp [e_apply, hj]]
  simp [e_apply]

theorem cpow_shift {w : ℂ} (hw : 0 < w.re) (c : ℂ) : w ^ c * (w⁻¹ + 1) ^ c = (w + 1) ^ c := by
  have h1 : 0 < (w⁻¹ + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith [inv_pos_re hw]
  have h0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h10 : w⁻¹ + 1 ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have e1 : w * (w⁻¹ + 1) = w + 1 := by field_simp; ring
  have h20 : w + 1 ≠ 0 := by rw [← e1]; exact mul_ne_zero h0 h10
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have e2 : Complex.log (w + 1) = Complex.log w + Complex.log (w⁻¹ + 1) := by
    rw [← e1]; exact Complex.log_mul h0 h10 ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h10, Complex.cpow_def_of_ne_zero h20, e2, ← Complex.exp_add]
  congr 1; ring

theorem branch_branch_zero {s : ℂ} (hs : 0 < s.re) (m : ℕ) : branch s m (branch s 0 (e 0)) = branch s (m + 1) (e 0) := by
  refine pt_injective fun t ht => ?_
  have hz := zt_mem_disc ht
  rw [ptfn, ptfn, acts_branch hs m _ _ hz, acts_branch hs 0 _ _ (psi_mem_disc hz), acts_branch hs (m + 1) _ _ hz, fn_e_zero,
    fn_e_zero]
  have h1 : 0 < (zt t + ((m : ℂ) + 1)).re := re_add_letter (by linarith [disc_re hz]) m
  have h2 := cpow_shift h1 (-(2 * s))
  simp only [phi, psi, Nat.cast_zero, zero_add, mul_one]
  rw [h2]
  congr 1; push_cast; ring

/-- The function `1 − (z + 1)^{−2s}`. -/
def nullV (s : ℂ) : W := e 0 - branch s 0 (e 0)

/-- `(1 + L_s)(1 − (z + 1)^{−2s}) = 1`. -/
theorem nullV_eq {s : ℂ} (hs : 1 / 2 < s.re) : nullV s + mayerOp s (nullV s) = e 0 := by
  have h0 : 0 < s.re := by linarith
  have h1 : ∀ a : W, HasSum (fun m => branch s m a) (mayerOp s a) := fun a =>
    (ContinuousLinearMap.apply ℂ W a).hasSum (hasSum_branch hs)
  have h2 : HasSum (fun m => branch s m (nullV s)) (mayerOp s (nullV s)) := h1 _
  have h3 : ∀ m, branch s m (nullV s) = branch s m (e 0) - branch s (m + 1) (e 0) := fun m => by
    rw [nullV, map_sub, branch_branch_zero h0]
  have h4 : HasSum (fun m => branch s (m + 1) (e 0)) (mayerOp s (e 0) - branch s 0 (e 0)) := by
    rw [hasSum_nat_add_iff (f := fun m => branch s m (e 0)) 1]
    simpa using h1 (e 0)
  have h5 := (h1 (e 0)).sub h4
  rw [show mayerOp s (nullV s) = branch s 0 (e 0) from by
    rw [h2.unique (h5.congr_fun h3)]; abel, nullV]
  abel

theorem nullV_apply {s : ℂ} (hs : 0 < s.re) (k : ℕ) : nullV s k = dl 0 k - arr s 0 k 0 := by
  have h1 : branch s 0 (e 0) k = arr s 0 k 0 := entry_branch hs 0 k 0
  show (e 0) k - branch s 0 (e 0) k = _
  rw [h1, e_apply, dl]
  simp only [eq_comm]

theorem fn_nullV {s : ℂ} (hs : 0 < s.re) {z : ℂ} (hz : z ∈ disc) : fn (nullV s) z = 1 - (z + 1) ^ (-(2 * s)) := by
  have ht := norm_tz_le hz
  have h1 := acts_branch hs 0 (e 0) z hz
  rw [fn_e_zero, fn_eq_pt _ ht] at h1
  have h2 := fn_e_zero z
  rw [fn_eq_pt _ ht] at h2
  rw [fn_eq_pt _ ht, nullV, map_sub, h1, h2]
  simp [phi]

theorem hasSum_c₀ (s : ℂ) : HasSum (fun k => c₀ ^ k * nullV s k) (fn (nullV s) 0) := by
  have hc₀ : ‖c₀‖ ≤ 1 := by rw [norm_c₀]; norm_num
  exact ((summable_pt (nullV s) hc₀).of_norm.hasSum).congr_fun fun k => mul_comm _ _

/-- The row `0` at `s = ½`. -/
theorem matE_half_zero (k : ℕ) : dl 0 k + matE 1 (1 / 2) 0 k = c₀ ^ k := by
  have h1 : ug 0 (1 / 2) = 0 := by simp [ug, Complex.Gamma_zero]
  have h2 : ∀ j : ℕ, qz 0 j (1 / 2) = if j = 0 then 1 else 0 := fun j => by
    rcases j with _ | j
    · simp [qz, Ez_one, Complex.Gamma_zero]
    · have h3 : ∏ l ∈ Finset.range (j + 1), (2 * (1 / 2 : ℂ) - 1 + l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos j)) (by norm_num)
      simp only [qz, if_true, h3, Nat.succ_ne_zero, if_false, zero_mul]
      norm_num [Complex.Gamma_zero]
  rw [matE, h1]
  simp_rw [h2]
  rw [zero_mul, zero_add, Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The rows `i ≥ 1` of `1 + L_s` kill the vector, at `s = ½` too. -/
theorem matE_half_row {i : ℕ} (hi : i ≠ 0) :
    nullV (1 / 2) i + ∑' k, matE 1 (1 / 2) i k * nullV (1 / 2) k = 0 := by
  -- the row as a function of `s`
  set Φ : ℂ → ℂ := fun s => (dl 0 i - arr s 0 i 0) + ∑' k, matE 1 s i k * (dl 0 k - arr s 0 k 0) with hΦ
  obtain ⟨K, hK0, hK⟩ := exists_matE_bound 1 2
  obtain ⟨C, hC0, hC⟩ := exists_arr_bound (2 : ℕ) 0
  have hc : ContinuousOn Φ (ball 0 (2 : ℕ)) := by
    refine ContinuousOn.add (continuous_const.sub (differentiable_arr 0 i 0).continuous).continuousOn ?_
    refine continuousOn_tsum (u := fun k => K * (27 / 28) ^ i * (1 + C) * (14 / 15) ^ k) (fun k => ?_)
      (summable_1415.mul_left _) fun k s hs => ?_
    · exact ((differentiable_matE 1 i k).continuous.mul (continuous_const.sub (differentiable_arr 0 k 0).continuous)).continuousOn
    · have hs' : ‖s‖ ≤ (2 : ℕ) := (mem_ball_zero_iff.1 hs).le
      have h1 := hK s hs' i k
      have h2 := hC s hs' k 0
      have h3 : ‖dl 0 k - arr s 0 k 0‖ ≤ 1 + C := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (h2.trans ?_))
        · unfold dl; split_ifs <;> simp
        · rw [pow_zero, mul_one]
          exact mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num))
      rw [norm_mul]
      calc _ ≤ K * (27 / 28) ^ i * (14 / 15) ^ k * (1 + C) := by gcongr
        _ = _ := by ring
  have h0 : ∀ s : ℂ, 1 / 2 < s.re → Φ s = 0 := fun s hs => by
    have hs0 : 0 < s.re := by linarith
    have h1 : nullV s i + mayerOp s (nullV s) i = e 0 i := by
      have := congrArg (fun a : W => a i) (nullV_eq hs); exact this
    rw [e_apply, if_neg hi, ← (hasSum_apply (mayerOp s) (nullV s) i).tsum_eq] at h1
    rw [hΦ, ← h1]
    simp only
    rw [nullV_apply hs0]
    congr 1
    refine tsum_congr fun k => ?_
    have h2 := matE_eq hs 1 i k
    rw [ug, if_neg hi, one_mul, one_mul] at h2
    rw [add_left_cancel h2, ← nullV_apply hs0, mul_comm]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) (2 : ℕ) := by rw [mem_ball_zero_iff]; norm_num
  have h2 : Φ (1 / 2) = 0 := by
    have hcl : (1 / 2 : ℂ) ∈ closure {s : ℂ | 1 / 2 < s.re} := by
      rw [Complex.closure_setOf_lt_re]
      show (1 / 2 : ℝ) ≤ (1 / 2 : ℂ).re
      norm_num
    have : (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h3 : Tendsto Φ (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 (Φ (1 / 2))) :=
      ((hc.continuousAt (isOpen_ball.mem_nhds hhalf)).tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h0 s hs).symm
  have hr : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  rw [nullV_apply hr, tsum_congr fun k => by rw [nullV_apply hr]]
  exact h2

/-- **The regularised determinant of `1 + L_s` vanishes at `s = ½`.** -/
theorem detE_half : detE 1 (1 / 2) = 0 := by
  obtain ⟨B, hB⟩ := exists_rowBound_matE 1 1
  have hr : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have h0disc : (0 : ℂ) ∈ disc := by simp [disc]; norm_num
  have h1disc : (1 : ℂ) ∈ disc := by simp [disc]; norm_num
  refine fdet_eq_zero (hB (1 / 2) (by norm_num)) ((summable_W (nullV (1 / 2))).of_norm.tendsto_atTop_zero) ?_ fun i => ?_
  · by_contra hcon
    push Not at hcon
    have h1 := fn_nullV hr h1disc
    rw [fn] at h1
    simp only [hcon, zero_mul, tsum_zero] at h1
    rw [show -(2 * (1 / 2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one] at h1
    norm_num at h1
  · rcases eq_or_ne i 0 with rfl | hi
    · have h1 := hasSum_c₀ (1 / 2)
      rw [fn_nullV hr h0disc] at h1
      simp only [zero_add, Complex.one_cpow, sub_self] at h1
      have h2 : HasSum (fun k => dl 0 k * nullV (1 / 2) k) (nullV (1 / 2) 0) := by
        have := hasSum_single (f := fun k => dl 0 k * nullV (1 / 2) k) 0 fun k hk => by simp [dl, hk.symm]
        simpa [dl] using this
      have h3 := h1.sub h2
      have h4 : HasSum (fun k => matE 1 (1 / 2) 0 k * nullV (1 / 2) k) (0 - nullV (1 / 2) 0) :=
        h3.congr_fun fun k => by rw [← matE_half_zero k]; ring
      rw [h4.tsum_eq]; ring
    · exact matE_half_row hi

/-- **`det (1 + L_s)` on the whole half plane `Re s > 0`**, the point `½` included. -/
def detPlusC (s : ℂ) : ℂ := Complex.Gamma (2 * s) / 2 * dslope (detE 1) (1 / 2) s

theorem differentiableOn_detPlusC : DifferentiableOn ℂ detPlusC {s | 0 < s.re} := by
  refine DifferentiableOn.mul (DifferentiableOn.div_const (fun s hs => ?_) _) ?_
  · refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.comp s (g := Complex.Gamma)
      (Complex.differentiableAt_Gamma _ fun m hm => ?_) (by fun_prop))
    have h1 := congrArg Complex.re hm
    simp at h1
    have h0 : 0 < s.re := hs
    have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  · have h := (Complex.differentiableOn_dslope (f := detE 1) (c := 1 / 2) (s := univ) univ_mem).2 (differentiable_detE 1).differentiableOn
    exact h.mono (subset_univ _)

/-- **It is `det (1 + L_s)`.** -/
theorem detPlusC_eq {s : ℂ} (hs : s ∈ extU) : detPlusC s = detPlus s := by
  have h1 : s ≠ 1 / 2 := hs.2
  have h2 : 2 * s - 1 ≠ 0 := fun h => h1 (by linear_combination h / 2)
  have h3 : s - 1 / 2 ≠ 0 := sub_ne_zero.2 h1
  have h4 := Complex.Gamma_add_one _ h2
  rw [show 2 * s - 1 + 1 = 2 * s by ring] at h4
  rw [detPlus_eq_Gamma hs, detPlusC, dslope_of_ne _ h1, slope_def_field, detE_half, h4, sub_zero]
  field_simp

/-- **The continuation of the two determinants**: both are meromorphic on `ℂ`, with no pole outside `s = ½, 0, −½, −1, …`; their
quotients by `Γ(2s − 1)` are entire; and `det (1 + L_s)` is holomorphic on all of `Re s > 0`. -/
theorem mayer_meromorphic :
    (∃ E₁ E₂ : ℂ → ℂ, Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧
      EqOn (fun s => Complex.Gamma (2 * s - 1) * E₁ s) detMinus extU ∧
      EqOn (fun s => Complex.Gamma (2 * s - 1) * E₂ s) detPlus extU ∧ E₂ (1 / 2) = 0) ∧
    ∃ D : ℂ → ℂ, DifferentiableOn ℂ D {s | 0 < s.re} ∧ EqOn D detPlus extU :=
  ⟨⟨detE (-1), detE 1, differentiable_detE _, differentiable_detE _, fun _ hs => (detMinus_eq_Gamma hs).symm,
    fun _ hs => (detPlus_eq_Gamma hs).symm, detE_half⟩, detPlusC, differentiableOn_detPlusC, fun _ hs => detPlusC_eq hs⟩

theorem meromorphic_Gamma_two_mul : MeromorphicOn (fun s : ℂ => Complex.Gamma (2 * s - 1)) univ := fun s _ => by
  have h := (Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s - 1)).analyticAt s
  have h2 := h.meromorphicAt.inv
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp

end RH.GravityLaw.ClassicalLimit
