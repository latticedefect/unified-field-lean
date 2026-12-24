import Vendor.Whole.Dec23.RotorGap.Cost

/-!
# The response of an annulus of rotors to a rotation of its inner side

* `Qf_split`: the commutator form of the family of cell functions is a gradient plus `-i · sinK`, and `sinK` is `n` times the gradient of
  the angle `ang` with an error at most `42 · 4^n / N³` on each coupling (`sinK_sub_le`).
* `ang_resp_le`: for spins with three components or more, every `β` and every `δ > 0` there is `N₀` such that on every annulus
  `N < rad < 2N`, `N ≥ N₀`, with couplings at most `β`, and for every configuration of the fixed spins, the response to the gradient of `ang` is at
  most `δ` times the partition function.

Why it is here: that response is minus the second derivative of the partition function when the spins inside the annulus are turned
together, so the partition function hardly depends on their direction.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Finset RH.RotorLeeYang

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {β : ℝ} {M : Finset V} {pos : V → ℤ × ℤ} {N : ℕ}

/-! ## The commutator form -/

/-- A real kernel as a complex one. -/
def rk (φ : V → V → ℝ) : V → V → ℂ := fun x y => (φ x y : ℂ)

/-- The overlap of the cells of the scale `2^j` at two sites. -/
noncomputable def ovl (pos : V → ℤ × ℤ) (N n j : ℕ) (x y : V) : ℝ := ∑ q ∈ cells n, cell pos N j q x * cell pos N j q y

/-- The part of the commutator form that is not a gradient. -/
noncomputable def sinK (pos : V → ℤ × ℤ) (N n : ℕ) (x y : V) : ℝ :=
  ∑ j ∈ range n, (1 / 2) ^ j * (cut pos N x * cut pos N y * ovl pos N n j x y) * Real.sin (2 ^ j * (ang pos N y - ang pos N x))

/-- Half the sum of the squares of the family. -/
noncomputable def halfSq (pos : V → ℤ × ℤ) (N n : ℕ) (v : V) : ℂ := 1 / 2 * ∑ i ∈ idx n, fam pos N i v * star (fam pos N i v)

theorem fam_cross (j : ℕ) (q : ℤ × ℤ) (x y : V) :
    1 / 2 * (fam pos N (j, q) x * star (fam pos N (j, q) y) - fam pos N (j, q) y * star (fam pos N (j, q) x))
      = -Complex.I * (((1 / 2) ^ j * (cut pos N x * cut pos N y * (cell pos N j q x * cell pos N j q y))
        * Real.sin (2 ^ j * (ang pos N y - ang pos N x)) : ℝ) : ℂ) := by
  have hstar : ∀ v, star (fam pos N (j, q) v) = ((√((1 / 2) ^ j) * (cut pos N v * cell pos N j q v) : ℝ) : ℂ)
      * Complex.exp (-(Complex.I * ((2 ^ j * ang pos N v : ℝ) : ℂ))) := fun v => by
    rw [fam, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hsq : ((√((1 / 2) ^ j) : ℝ) : ℂ) * ((√((1 / 2) ^ j) : ℝ) : ℂ) = (((1 / 2) ^ j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [hstar, hstar]
  have hfam : ∀ v, fam pos N (j, q) v = ((√((1 / 2) ^ j) * (cut pos N v * cell pos N j q v) : ℝ) : ℂ)
      * Complex.exp (Complex.I * ((2 ^ j * ang pos N v : ℝ) : ℂ)) := fun v => rfl
  rw [hfam, hfam]
  set a := 2 ^ j * ang pos N x
  set b := 2 ^ j * ang pos N y
  have e1 : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * (b : ℂ))) = Complex.cos (b - a) - Complex.sin (b - a) * Complex.I := by
    rw [← Complex.exp_add, show Complex.I * (a : ℂ) + -(Complex.I * (b : ℂ)) = (-((b : ℂ) - a)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have e2 : Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-(Complex.I * (a : ℂ))) = Complex.cos (b - a) + Complex.sin (b - a) * Complex.I := by
    rw [← Complex.exp_add, ← Complex.exp_mul_I]; congr 1; ring
  have e3 : 2 ^ j * (ang pos N y - ang pos N x) = b - a := by ring
  rw [e3]
  push_cast at hsq ⊢
  linear_combination (1 / 2 * (cut pos N x : ℂ) * cell pos N j q x * cut pos N y * cell pos N j q y
      * (Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * (b : ℂ))) - Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-(Complex.I * (a : ℂ))))) * hsq
    + (1 / 2 * (1 / 2) ^ j * (cut pos N x : ℂ) * cell pos N j q x * cut pos N y * cell pos N j q y) * (e1 - e2)

/-- **The commutator form of the family.** -/
theorem Qf_split (n : ℕ) : Qf (idx n) (fam pos N) = (-Complex.I) • rk (sinK pos N n) + grd (halfSq pos N n) := by
  funext x y
  have h1 : Qf (idx n) (fam pos N) x y = grd (halfSq pos N n) x y
      + ∑ i ∈ idx n, 1 / 2 * (fam pos N i x * star (fam pos N i y) - fam pos N i y * star (fam pos N i x)) := by
    simp only [Qf, grd, halfSq, mid, Finset.sum_apply, Pi.mul_apply, Pi.star_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ idx n, 1 / 2 * (fam pos N i x * star (fam pos N i y) - fam pos N i y * star (fam pos N i x)) = -Complex.I * rk (sinK pos N n) x y := by
    rw [idx, sum_product, rk, sinK, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [fam_cross]
    rw [← mul_sum, ← Complex.ofReal_sum]
    congr 2
    rw [ovl, mul_sum, mul_sum, sum_mul]
  rw [h1, h2, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ## The error -/

theorem abs_sin_sub_le {u : ℝ} (hu : |u| ≤ 1) : |Real.sin u - u| ≤ |u| ^ 3 / 4 := by
  have h1 := Real.sin_bound hu
  have h0 := abs_nonneg u
  have h2 : |Real.sin u - u| ≤ |Real.sin u - (u - u ^ 3 / 6)| + |u ^ 3 / 6| := by
    have := abs_sub_le (Real.sin u) (u - u ^ 3 / 6) u
    rwa [show u - u ^ 3 / 6 - u = -(u ^ 3 / 6) by ring, abs_neg] at this
  have h3 : |u ^ 3 / 6| = |u| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  have h4 : |u| ^ 5 ≤ |u| ^ 3 := pow_le_pow_of_le_one h0 hu (by norm_num)
  have h5 : 0 ≤ |u| ^ 3 := by positivity
  rw [h3] at h2
  linarith

theorem ovl_sub_le {n j : ℕ} (hj : j < n) (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) {x y : V}
    (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) (hx : rad pos x ≤ 2 * N) (hy : rad pos y ≤ 2 * N) :
    |ovl pos N n j x y - 1| ≤ 20 * (4 ^ j / N ^ 2) := by
  have h1 := sum_cell_sq hj hN hx
  have h2 := sum_cell_sq hj hN hy
  have h3 := sum_cell_diff n hN ((Nat.pow_le_pow_right (by norm_num) hj.le).trans hn) h
  have h4 : 0 ≤ ∑ q ∈ cells n, (cell pos N j q y - cell pos N j q x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ q ∈ cells n, (cell pos N j q y - cell pos N j q x) ^ 2 = 2 - 2 * ovl pos N n j x y := by
    calc _ = ∑ q ∈ cells n, (cell pos N j q y ^ 2 + cell pos N j q x ^ 2 - 2 * (cell pos N j q x * cell pos N j q y)) := sum_congr rfl fun q _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, h1, h2, ← mul_sum, ovl]; ring
  rw [e] at h3 h4
  rw [abs_le]; constructor <;> linarith

/-- The difference of `sinK` and `n` times the gradient of the angle. -/
noncomputable def errK (pos : V → ℤ × ℤ) (N n : ℕ) (x y : V) : ℝ := sinK pos N n x y - n * (ang pos N y - ang pos N x)

theorem errK_eq_zero {n : ℕ} {x y : V} (h : ang pos N x = ang pos N y) : errK pos N n x y = 0 := by
  simp [errK, sinK, h]

theorem sinK_sub_le (h : Ann J β M pos N) {n : ℕ} (hN : 8 ≤ N) (hn : 2 ^ n ≤ N) {x y : V} (hl : Lnk J M x y) :
    |errK pos N n x y| ≤ 42 * (4 ^ n / N ^ 3) := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  by_cases hne : ang pos N x = ang pos N y
  · rw [errK_eq_zero hne, abs_zero]; positivity
  have hnb := h.near' hl
  obtain ⟨c1, c2⟩ := cut_eq_one hN hnb hne
  obtain ⟨r1, r2⟩ := h.rad_le hl
  set δ := ang pos N y - ang pos N x with hδ
  have hδ2 : |δ| ≤ 2 / N := ang_sub_le hN1 hnb
  have e : errK pos N n x y = ∑ j ∈ range n, ((1 / 2) ^ j * ovl pos N n j x y * Real.sin (2 ^ j * δ) - δ) := by
    rw [errK, sinK, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [c1, c2]; ring
  clear_value δ
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have term : ∀ j ∈ range n, |(1 / 2) ^ j * ovl pos N n j x y * Real.sin (2 ^ j * δ) - δ| ≤ 42 * (4 ^ j / N ^ 3) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hjN : (2 : ℝ) ^ j * 2 ≤ N := by
      have : 2 ^ (j + 1) ≤ N := (Nat.pow_le_pow_right (by norm_num) hj').trans hn
      rw [pow_succ] at this; exact_mod_cast this
    have hu : |2 ^ j * δ| ≤ 1 := by
      rw [abs_mul, abs_of_pos h2j]
      calc 2 ^ j * |δ| ≤ 2 ^ j * (2 / N) := by gcongr
        _ = 2 ^ j * 2 / N := by ring
        _ ≤ 1 := (div_le_one hN').2 hjN
    have hhalf : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    have g1 : |(1 / 2) ^ j * Real.sin (2 ^ j * δ)| ≤ |δ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ j)]
      calc (1 / 2) ^ j * |Real.sin (2 ^ j * δ)| ≤ (1 / 2) ^ j * |2 ^ j * δ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
        _ = |δ| := by rw [abs_mul, abs_of_pos h2j, ← mul_assoc, hhalf, one_mul]
    have g2 : |(1 / 2) ^ j * Real.sin (2 ^ j * δ) - δ| ≤ 4 ^ j * |δ| ^ 3 / 4 := by
      have e1 : (1 / 2) ^ j * Real.sin (2 ^ j * δ) - δ = (1 / 2) ^ j * (Real.sin (2 ^ j * δ) - 2 ^ j * δ) := by
        rw [mul_sub, ← mul_assoc, hhalf, one_mul]
      rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ j)]
      calc (1 / 2) ^ j * |Real.sin (2 ^ j * δ) - 2 ^ j * δ| ≤ (1 / 2) ^ j * (|2 ^ j * δ| ^ 3 / 4) := by gcongr; exact abs_sin_sub_le hu
        _ = ((1 / 2) ^ j * 2 ^ j) * (2 ^ j) ^ 2 * |δ| ^ 3 / 4 := by rw [abs_mul, abs_of_pos h2j]; ring
        _ = _ := by rw [hhalf, one_mul, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have g3 := ovl_sub_le hj' hN1 hn hnb r1 r2
    have e2 : (1 / 2) ^ j * ovl pos N n j x y * Real.sin (2 ^ j * δ) - δ
        = (ovl pos N n j x y - 1) * ((1 / 2) ^ j * Real.sin (2 ^ j * δ)) + ((1 / 2) ^ j * Real.sin (2 ^ j * δ) - δ) := by ring
    rw [e2]
    have g4 : |δ| ^ 3 ≤ (2 / N) ^ 3 := by gcongr
    calc _ ≤ |ovl pos N n j x y - 1| * |(1 / 2) ^ j * Real.sin (2 ^ j * δ)| + |(1 / 2) ^ j * Real.sin (2 ^ j * δ) - δ| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 20 * (4 ^ j / N ^ 2) * (2 / N) + 4 ^ j * (2 / N) ^ 3 / 4 := by
          refine add_le_add (mul_le_mul g3 (g1.trans hδ2) (abs_nonneg _) (by positivity)) (g2.trans ?_)
          gcongr
      _ = _ := by field_simp; ring
  calc _ ≤ ∑ j ∈ range n, 42 * ((4 : ℝ) ^ j / N ^ 3) := sum_le_sum term
    _ = 42 / N ^ 3 * ∑ j ∈ range n, (4 : ℝ) ^ j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ 42 / N ^ 3 * 4 ^ n := mul_le_mul_of_nonneg_left (sum_four_pow_le n) (by positivity)
    _ = _ := by ring

/-! ## The response to the gradient of the angle -/

/-- The gradient of the angle. -/
noncomputable def dang (pos : V → ℤ × ℤ) (N : ℕ) (x y : V) : ℝ := ang pos N y - ang pos N x

theorem star_rk (φ : V → V → ℝ) : star (rk φ) = rk φ := by funext x y; simp [rk]

theorem rk_dang : rk (dang pos N) = grd fun v => (ang pos N v : ℂ) := by funext x y; simp [rk, dang, grd]

theorem rk_sinK (n : ℕ) : rk (sinK pos N n) = (n : ℂ) • rk (dang pos N) + rk (errK pos N n) := by
  funext x y; simp only [rk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, errK, dang]; push_cast; ring

/-- Off the free sites the angle does not change along a coupling. -/
theorem dang_eq_zero (h : Ann J β M pos N) (hN : 1 ≤ N) {x y : V} (hJ : J x y ≠ 0) (hx : x ∉ M) (hy : y ∉ M) : ang pos N x = ang pos N y := by
  rw [h.mem, not_and_or, not_lt, not_lt] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [ang_eq_one hN hx, ang_eq_one hN hy]
  · exact (h.split x y hJ hx hy).elim
  · exact (h.split y x (by rwa [h.symm]) hy hx).elim
  · rw [ang_eq_zero hN hx, ang_eq_zero hN hy]

theorem norm_mI_le_mR (J : V → V → ℝ) (M : Finset V) {m : ℕ} (p : V → Rotor m) {F : (V → Rotor m) → ℂ} {G : (V → Rotor m) → ℝ} (hG : Continuous G)
    (h : ∀ s, ‖F s‖ ≤ G s) : ‖mI J M p F‖ ≤ mR J M p G := by
  refine MeasureTheory.norm_integral_le_of_norm_le (integrable_mR M J p hG) (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, wt, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (h _) (Real.exp_nonneg _)

/-- **The response of an annulus, before the choice of the number of scales.** -/
theorem ang_resp (h : Ann J β M pos N) (hβ : 0 ≤ β) {n : ℕ} (hn1 : 1 ≤ n) (hN : 8 ≤ N) (hn : 2 ^ n ≤ N) (p : V → Rotor (k + 1)) :
    (resp J M p (rk (dang pos N)) (rk (dang pos N))).re
      ≤ ((121500 * β + 127545840000 * β ^ 2) / n
        + (125 * β * 944784 * 4 ^ n + 2 * n * (5250 * β * 4 ^ n * (500 * β + 1) + 10500 * β * 4 ^ n) + (5250 * β * 4 ^ n) ^ 2 + 220500 * β * 16 ^ n) / N)
        * mR J M p fun _ => 1 := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set Z := mR J M p fun _ => 1 with hZ
  have hZ0 : 0 < Z := mR_one_pos M J p
  set H := rk (dang pos N) with hH
  set D := rk (errK pos N n) with hD
  have nCC := norm_mul_le_one (norm_gC_le (k := k)) norm_gC_le
  -- the sums over the couplings
  have hdiv : ∀ {a : ℝ} (m : ℕ), 0 ≤ a → 1 ≤ m → a / (N : ℝ) ^ m ≤ a / N := fun {a} m ha hm => by
    refine div_le_div_of_nonneg_left ha hN0 ?_
    calc (N : ℝ) = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ m := pow_le_pow_right₀ hN' hm
  have errB : ∀ x y, Lnk J M x y → |errK pos N n x y| ≤ 42 * (4 ^ n / N ^ 3) := fun x y hl => sinK_sub_le h hN hn hl
  have angB : ∀ x y, Lnk J M x y → |dang pos N x y| ≤ 2 / N := fun x y hl => ang_sub_le hN1 (h.near' hl)
  have err0 : ∀ x y, J x y ≠ 0 → x ∉ M → y ∉ M → errK pos N n x y = 0 := fun x y hJ hx hy => errK_eq_zero (dang_eq_zero h hN1 hJ hx hy)
  have ang0 : ∀ x y, J x y ≠ 0 → x ∉ M → y ∉ M → dang pos N x y = 0 := fun x y hJ hx hy => by rw [dang, dang_eq_zero h hN1 hJ hx hy, sub_self]
  have w1 : (wS J fun x y => ‖H x y‖ ^ 2) ≤ 500 * β := by
    refine (h.wS_le_all hβ hN1 (B := (2 / N) ^ 2) (by positivity) (fun x y hl => ?_) fun x y _ hJ hx hy => ?_).trans (le_of_eq ?_)
    · rw [hH, rk, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (angB x y hl) 2
    · rw [hH, rk, ang0 x y hJ hx hy]; simp
    · field_simp; ring
  have w2 : (wS J fun x y => ‖D x y‖) ≤ 5250 * β * 4 ^ n / N := by
    refine (h.wS_le_all hβ hN1 (B := 42 * (4 ^ n / N ^ 3)) (by positivity) (fun x y hl => ?_) fun x y _ hJ hx hy => ?_).trans (le_of_eq ?_)
    · rw [hD, rk, Complex.norm_real, Real.norm_eq_abs]; exact errB x y hl
    · rw [hD, rk, err0 x y hJ hx hy]; simp
    · field_simp; ring
  have w3 : (wS J fun x y => ‖(H * D) x y‖) ≤ 10500 * β * 4 ^ n / N := by
    refine (h.wS_le_all hβ hN1 (B := 2 / N * (42 * (4 ^ n / N ^ 3))) (by positivity) (fun x y hl => ?_) fun x y _ hJ hx hy => ?_).trans ?_
    · rw [Pi.mul_apply, Pi.mul_apply, norm_mul, hH, hD, rk, rk, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (angB x y hl) (errB x y hl) (abs_nonneg _) (by positivity)
    · rw [Pi.mul_apply, Pi.mul_apply, hH, rk, ang0 x y hJ hx hy]; simp
    · refine le_trans (le_of_eq ?_) (hdiv (a := 10500 * β * 4 ^ n) 2 (by positivity) (by norm_num))
      field_simp; ring
  have w4 : (wS J fun x y => ‖(D * D) x y‖) ≤ 220500 * β * 16 ^ n / N := by
    refine (h.wS_le_all hβ hN1 (B := 42 * (4 ^ n / N ^ 3) * (42 * (4 ^ n / N ^ 3))) (by positivity) (fun x y hl => ?_) fun x y _ hJ hx hy => ?_).trans ?_
    · rw [Pi.mul_apply, Pi.mul_apply, norm_mul, hD, rk, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (errB x y hl) (errB x y hl) (abs_nonneg _) (by positivity)
    · rw [Pi.mul_apply, Pi.mul_apply, hD, rk, err0 x y hJ hx hy]; simp
    · refine le_trans (le_of_eq ?_) (hdiv (a := 220500 * β * 16 ^ n) 4 (by positivity) (by norm_num))
      have : (16 : ℝ) ^ n = 4 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
      rw [this]; field_simp; ring
  -- the current of `D` is small everywhere
  set E := 5250 * β * 4 ^ n / N with hE
  have hE0 : 0 ≤ E := by positivity
  have hXD : ∀ s : V → Rotor (k + 1), ‖cur J D gC s‖ ≤ E := fun s => (norm_cur_le h.nonneg (norm_ent_le norm_gC_le s)).trans w2
  -- the response to the commutator form
  have hbound := fam_bound h hβ hN1 hn p
  have hoff : ∀ v ∉ M, halfSq pos N n v = 0 := fun v hv => by
    rw [halfSq, sum_eq_zero fun i _ => by rw [fam_eq_zero h hN1 i v hv, zero_mul], mul_zero]
  have hoff' : ∀ v ∉ M, (star (halfSq pos N n)) v = 0 := fun v hv => by rw [Pi.star_apply, hoff v hv, star_zero]
  have hQ : resp J M p (Qf (idx n) (fam pos N)) (star (Qf (idx n) (fam pos N))) = resp J M p (rk (sinK pos N n)) (rk (sinK pos N n)) := by
    have e1 : star (Qf (idx n) (fam pos N)) = Complex.I • rk (sinK pos N n) + grd (star (halfSq pos N n)) := by
      rw [Qf_split, star_add, star_grd, star_smul, star_rk]; simp
    rw [e1, Qf_split, resp_add_grd J M p hoff, resp_comm, resp_add_grd J M p hoff', resp_smul_left, resp_comm, resp_smul_left, ← mul_assoc]
    simp
  rw [hQ, rk_sinK, ← hH, ← hD] at hbound
  have hexp : resp J M p ((n : ℂ) • H + D) ((n : ℂ) • H + D) = (n : ℂ) ^ 2 * resp J M p H H + 2 * n * resp J M p H D + resp J M p D D := by
    rw [resp_add_left, resp_smul_left, resp_comm J M p H, resp_comm J M p D, resp_add_left, resp_add_left, resp_smul_left, resp_smul_left,
      resp_comm J M p D H]
    ring
  rw [hexp] at hbound
  set R := (resp J M p H H).re with hR
  have hre : ((n : ℂ) ^ 2 * resp J M p H H + 2 * n * resp J M p H D + resp J M p D D).re
      = (n : ℝ) ^ 2 * R + 2 * n * (resp J M p H D).re + (resp J M p D D).re := by
    have e1 : ((n : ℂ) ^ 2 * resp J M p H H).re = (n : ℝ) ^ 2 * R := by
      rw [show ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    have e2 : (2 * (n : ℂ) * resp J M p H D).re = 2 * n * (resp J M p H D).re := by
      rw [show (2 * (n : ℂ)) = ((2 * n : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [Complex.add_re, Complex.add_re, e1, e2]
  rw [hre] at hbound
  rcases le_or_gt R 0 with hR0 | hR0
  · exact hR0.trans (mul_nonneg (by positivity) hZ0.le)
  -- the current of `H` has a bounded mean square
  have hu : mR J M p (fun s => ‖cur J H gC s‖ ^ 2) ≤ 500 * β * Z := by
    have h1 := resp_self_eq (J := J) M p H
    rw [show star H = H from star_rk _] at h1
    have h2 := abs_mI_cur_le M p h.nonneg (H * H) nCC
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (mI J M p (cur J (H * H) (gC * gC : Mat k))))).1
    have h4 : (wS J fun x y => ‖(H * H) x y‖) = wS J fun x y => ‖H x y‖ ^ 2 := by
      congr 1; funext x y; rw [Pi.mul_apply, Pi.mul_apply, norm_mul, sq]
    rw [h4] at h2
    have h5 := mul_le_mul_of_nonneg_right w1 hZ0.le
    linarith
  have hHD : -(resp J M p H D).re ≤ (E * ((500 * β + 1) / 2) + 10500 * β * 4 ^ n / N) * Z := by
    have h1 : ‖mI J M p (fun s => cur J H gC s * cur J D gC s)‖ ≤ E * ((500 * β + 1) / 2) * Z := by
      refine (norm_mI_le_mR J M p (G := fun s => E / 2 * ‖cur J H gC s‖ ^ 2 + E / 2) (by fun_prop) fun s => ?_).trans ?_
      · rw [norm_mul]
        have h2 := hXD s
        have h3 := norm_nonneg (cur J H (gC : Mat k) s)
        nlinarith [sq_nonneg (‖cur J H (gC : Mat k) s‖ - 1), mul_le_mul_of_nonneg_left h2 h3]
      · rw [mR_add M J p (F := fun s => E / 2 * ‖cur J H gC s‖ ^ 2) (by fun_prop) continuous_const, mR_mul_left, mR_const]
        have := mul_le_mul_of_nonneg_left hu (div_nonneg hE0 two_pos.le)
        nlinarith
    have h2 := (abs_mI_cur_le M p h.nonneg (H * D) nCC).trans (mul_le_mul_of_nonneg_right w3 hZ0.le)
    rw [resp, mI_add J M p (by fun_prop) (by fun_prop), Complex.neg_re, neg_neg, Complex.add_re]
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (mI J M p fun s => cur J H gC s * cur J D gC s))).2
    have h4 := (abs_le.1 (Complex.abs_re_le_norm (mI J M p (cur J (H * D) (gC * gC : Mat k))))).2
    rw [add_mul]
    linarith
  have hDD : -(resp J M p D D).re ≤ (E ^ 2 + 220500 * β * 16 ^ n / N) * Z := by
    have h1 : ‖mI J M p (fun s => cur J D gC s * cur J D gC s)‖ ≤ E ^ 2 * Z := by
      refine norm_mI_le M J p fun s => ?_
      rw [norm_mul, sq]; exact mul_le_mul (hXD s) (hXD s) (norm_nonneg _) hE0
    have h2 := (abs_mI_cur_le M p h.nonneg (D * D) nCC).trans (mul_le_mul_of_nonneg_right w4 hZ0.le)
    rw [resp, mI_add J M p (by fun_prop) (by fun_prop), Complex.neg_re, neg_neg, Complex.add_re]
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (mI J M p fun s => cur J D gC s * cur J D gC s))).2
    have h4 := (abs_le.1 (Complex.abs_re_le_norm (mI J M p (cur J (D * D) (gC * gC : Mat k))))).2
    rw [add_mul]
    linarith
  -- assembling
  have hEN : E ^ 2 ≤ (5250 * β * 4 ^ n) ^ 2 / N := by
    rw [hE, div_pow]; exact hdiv 2 (by positivity) (by norm_num)
  have h4N : (4 : ℝ) ^ n / N ^ 2 ≤ 4 ^ n / N := hdiv 2 (by positivity) (by norm_num)
  set X := 125 * β * 944784 * 4 ^ n + 2 * n * (5250 * β * 4 ^ n * (500 * β + 1) + 10500 * β * 4 ^ n) + (5250 * β * 4 ^ n) ^ 2 + 220500 * β * 16 ^ n with hX
  have hX0 : 0 ≤ X := by positivity
  have hmain : (n : ℝ) ^ 2 * R ≤ ((121500 * β + 127545840000 * β ^ 2) * n + X / N) * Z := by
    have hE2 : E * ((500 * β + 1) / 2) ≤ 5250 * β * 4 ^ n * (500 * β + 1) / N := by
      rw [hE]
      have : 0 ≤ 5250 * β * 4 ^ n / N * (500 * β + 1) := by positivity
      calc _ = (5250 * β * 4 ^ n / N * (500 * β + 1)) / 2 := by ring
        _ ≤ 5250 * β * 4 ^ n / N * (500 * β + 1) := by linarith
        _ = _ := by ring
    have h1 : 2 * n * (-(resp J M p H D).re) ≤ 2 * n * ((5250 * β * 4 ^ n * (500 * β + 1) / N + 10500 * β * 4 ^ n / N) * Z) := by
      refine mul_le_mul_of_nonneg_left (hHD.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (add_le_add hE2 le_rfl) hZ0.le
    have h2 : -(resp J M p D D).re ≤ ((5250 * β * 4 ^ n) ^ 2 / N + 220500 * β * 16 ^ n / N) * Z :=
      hDD.trans (mul_le_mul_of_nonneg_right (add_le_add hEN le_rfl) hZ0.le)
    have h3 : (121500 * β * n + 125 * β * (8 * (127545840 * β * n) + 944784 * (4 ^ n / N ^ 2))) * Z
        ≤ (121500 * β * n + 125 * β * (8 * (127545840 * β * n) + 944784 * (4 ^ n / N))) * Z := by
      refine mul_le_mul_of_nonneg_right ?_ hZ0.le
      gcongr
    have e : ((121500 * β + 127545840000 * β ^ 2) * n + X / N) * Z
        = (121500 * β * n + 125 * β * (8 * (127545840 * β * n) + 944784 * (4 ^ n / N))) * Z
          + 2 * n * ((5250 * β * 4 ^ n * (500 * β + 1) / N + 10500 * β * 4 ^ n / N) * Z)
          + ((5250 * β * 4 ^ n) ^ 2 / N + 220500 * β * 16 ^ n / N) * Z := by rw [hX]; ring
    rw [e]; linarith
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h5 : R ≤ ((121500 * β + 127545840000 * β ^ 2) * n + X / N) * Z / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ hn2]; linarith
  refine h5.trans ?_
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hZ0.le
  rw [add_div]
  refine add_le_add (le_of_eq (by field_simp)) ?_
  exact div_le_self (by positivity) (one_le_pow₀ hn')

/-- **The response of a large annulus is as small as one likes**, for every coupling bound `β`. -/
theorem ang_resp_le {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N, N₀ ≤ N → ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (M : Finset V) (pos : V → ℤ × ℤ), Ann J β M pos N → ∀ p : V → Rotor (k + 1),
      (resp J M p (rk (dang pos N)) (rk (dang pos N))).re ≤ δ * mR J M p fun _ => 1 := by
  set A := 121500 * β + 127545840000 * β ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * A / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  set X := 125 * β * 944784 * 4 ^ n + 2 * n * (5250 * β * 4 ^ n * (500 * β + 1) + 10500 * β * 4 ^ n) + (5250 * β * 4 ^ n) ^ 2 + 220500 * β * 16 ^ n with hX
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * X / δ)
  refine ⟨max 8 (max (2 ^ n) N₁), le_max_left _ _, fun N hN k V _ _ J M pos h p => ?_⟩
  have h8 : 8 ≤ N := (le_max_left _ _).trans hN
  have h2n : 2 ^ n ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNN : (N₁ : ℝ) ≤ N := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) h8 : 0 < N)
  refine (ang_resp h hβ hn1 h8 h2n p).trans (mul_le_mul_of_nonneg_right ?_ (mR_one_pos M J p).le)
  have h1 : A / n ≤ δ / 2 := by
    rw [div_lt_iff₀ hδ] at hn
    rw [div_le_iff₀ hn0]; linarith
  have h2 : X / N ≤ δ / 2 := by
    have := hN₁.trans_le hNN
    rw [div_lt_iff₀ hδ] at this
    rw [div_le_iff₀ hN0]; linarith
  linarith

end RH.RotorGap
