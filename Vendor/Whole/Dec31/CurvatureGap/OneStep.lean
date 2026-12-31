import Vendor.Whole.Dec31.CurvatureGap.Contraction

/-!
# One step of the walk: slope, two actions, and the law it keeps

* **`walk_slope`**: the slope after one step, `a (1 − (s²/8N²)(N/2 − k)) + (1 + α + 2α²) s³ M`, `α = ‖A‖`.
* **`walk_compare`**: two actions. **`walk_inv`**: the law that is kept. The estimates are in `Contraction.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix NormedSpace RH.SpectralWeight Real
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {f : Mat N → ℝ} {f' : Mat N → Mat N → ℝ} {M : ℝ}

/-- **A local bound with a quadratic error is a slope**: cut the arc into many pieces. -/
theorem slope_of_local {F : Mat N → ℝ} {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (u : SUN N) (X : Mat N) (hX : X ∈ su N), ‖X‖ ≤ 1 →
      |F ((u * ex hX : SUN N) : Mat N) - F (u : Mat N)| ≤ b * ‖X‖ + c * ‖X‖ ^ 2) : Slope F b := by
  intro u X hX
  refine le_of_small (c := c * ‖X‖ ^ 2) (by positivity) fun t ht _ => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / t + ‖X‖)
  have h1t : 0 < 1 / t := by positivity
  have hXn := norm_nonneg X
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
  have hY : (m : ℝ)⁻¹ • X ∈ su N := smul_mem_su hX _
  have hYn : ‖(m : ℝ)⁻¹ • X‖ = ‖X‖ / m := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hY1 : ‖(m : ℝ)⁻¹ • X‖ ≤ 1 := by rw [hYn, div_le_one hm0]; linarith
  have key : ∀ j : ℕ, |F ((u * ex hY ^ j : SUN N) : Mat N) - F (u : Mat N)| ≤
      j * (b * ‖(m : ℝ)⁻¹ • X‖ + c * ‖(m : ℝ)⁻¹ • X‖ ^ 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 := h (u * ex hY ^ j) _ hY hY1
      rw [pow_succ, ← mul_assoc]
      refine (abs_sub_le _ (F ((u * ex hY ^ j : SUN N) : Mat N)) _).trans ((add_le_add h2 ih).trans (le_of_eq ?_))
      push_cast; ring
  have hpow : ex hY ^ m = ex hX := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, coe_ex, coe_ex, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm0', one_smul]
  have h3 := key m
  rw [hpow, hYn] at h3
  refine h3.trans ?_
  have e : (m : ℝ) * (b * (‖X‖ / m) + c * (‖X‖ / m) ^ 2) = b * ‖X‖ + c * ‖X‖ ^ 2 * (1 / m) := by field_simp
  rw [e]
  have h4 : 1 / (m : ℝ) ≤ t := by rw [div_le_iff₀ hm0]; have := mul_le_mul_of_nonneg_left hm ht.le; rw [mul_add] at this; field_simp at this; nlinarith
  have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c * ‖X‖ ^ 2)
  linarith

theorem coe_mul_sun (u v : SUN N) : ((u * v : SUN N) : Mat N) = (u : Mat N) * (v : Mat N) := rfl

theorem integral_three (hN : N ≠ 0) (s : ℝ) {F G H : SUN N → ℝ} (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    ∫ g, (F g - G g - H g) ∂stepM hN s = ∫ g, F g ∂stepM hN s - ∫ g, G g ∂stepM hN s - ∫ g, H g ∂stepM hN s := by
  have h1 : Integrable (fun g => F g - G g) (stepM hN s) := integrable_cont _ (hF.sub hG)
  rw [integral_sub h1 (integrable_cont _ hH), integral_sub (integrable_cont _ hF) (integrable_cont _ hG)]

theorem integral_affine (hN : N ≠ 0) (s b c d : ℝ) {F : SUN N → ℝ} (hF : Continuous F) :
    ∫ g, (b - c * F g + d) ∂stepM hN s = b - c * ∫ g, F g ∂stepM hN s + d := by
  have h1 : Integrable (fun g => c * F g) (stepM hN s) := integrable_cont _ (continuous_const.mul hF)
  have h2 : Integrable (fun g => b - c * F g) (stepM hN s) := (integrable_const _).sub h1
  rw [integral_add h2 (integrable_const _), integral_sub (integrable_const _) h1, integral_const_mul]
  simp

/-- The arithmetic of `walk_local`. -/
theorem local_arith {a M x s α r k n' I B P : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hx : 0 < x) (hs : 0 ≤ s) (hα : 0 ≤ α)
    (hB : r * (2 * n' * x ^ 2) - 8 * x ^ 2 * s ^ 3 ≤ B)
    (hP : P ≤ 1 / 4 * (r * (a * (k * x)) + 2 * (α * x) * M * s ^ 3))
    (hI : x * I ≤ a * x ^ 2 - a / 16 * B + (a * α / 8 * s ^ 3 * x ^ 2 + 2 * M * x ^ 3 +
      x * (M * x * s ^ 3 * (2 * α ^ 2 + α / 4) + 5 / 4 * α * M * x ^ 2)) + x * P) :
    I ≤ (a * (1 - r / 4 * (n' / 2 - k)) + (1 + α + 2 * α ^ 2) * s ^ 3 * M) * x + 2 * (1 + α) * M * x ^ 2 := by
  have hM : 0 ≤ M := ha.trans haM
  have h1 : a / 16 * (r * (2 * n' * x ^ 2) - 8 * x ^ 2 * s ^ 3) ≤ a / 16 * B := mul_le_mul_of_nonneg_left hB (by positivity)
  have h2 : x * P ≤ x * (1 / 4 * (r * (a * (k * x)) + 2 * (α * x) * M * s ^ 3)) := mul_le_mul_of_nonneg_left hP hx.le
  have h3 : a * (x ^ 2 * s ^ 3) ≤ M * (x ^ 2 * s ^ 3) := mul_le_mul_of_nonneg_right haM (by positivity)
  have h4 : a * (α * x ^ 2 * s ^ 3) ≤ M * (α * x ^ 2 * s ^ 3) := mul_le_mul_of_nonneg_right haM (by positivity)
  have h5 : 0 ≤ M * (α * x ^ 2 * s ^ 3) := by positivity
  have h6 : 0 ≤ M * (x ^ 2 * s ^ 3) := by positivity
  have h7 : 0 ≤ M * (α * x ^ 3) := by positivity
  refine le_of_mul_le_mul_left ?_ hx
  nlinarith

/-- **One step, locally along an arc.** -/
theorem walk_local (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {A : Mat N} {k : ℝ} (hA : OpBd A k) (h : Smooth f f' M)
    {a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hsl : Slope f a) (u : SUN N) {X : Mat N} (hX : X ∈ su N) (hx1 : ‖X‖ ≤ 1) :
    |walk hN s A f ((u * ex hX : SUN N) : Mat N) - walk hN s A f (u : Mat N)| ≤
      (a * (1 - s ^ 2 / nd N / 4 * (N / 2 - k)) + (1 + ‖A‖ + 2 * ‖A‖ ^ 2) * s ^ 3 * M) * ‖X‖ + 2 * (1 + ‖A‖) * M * ‖X‖ ^ 2 := by
  have hM : 0 ≤ M := ha.trans haM
  rcases (norm_nonneg X).eq_or_lt with h0 | hx
  · have hX0 : X = 0 := norm_eq_zero.1 h0.symm
    have : ex hX = 1 := by apply Subtype.ext; rw [coe_ex, hX0, NormedSpace.exp_zero]; rfl
    rw [this, mul_one, sub_self, abs_zero, ← h0]; simp
  set q := ex (half_mem hX) with hq
  have hU : u * ex hX = u * q * q := by rw [mul_assoc, hq, ex_half_sq]
  rw [hU]
  set U := u * q * q with hUdef
  have hUm := coe_mem_dom U
  have hum := coe_mem_dom u
  have c1 : Continuous fun g : SUN N => stepV A f (U : Mat N) (q⁻¹ * g * q) := (cont_stepV h hM A hUm).comp (by fun_prop)
  have c2 := cont_stepV h hM A hum
  set Q := pull A u X with hQ
  have hl := h.lin u
  set l : Mat N → ℝ := fun H => f' (u : Mat N) ((u : Mat N) * H) with hldef
  have c3 : Continuous fun g : SUN N => 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1)) :=
    continuous_const.mul (((lin_tr Q).continuous.comp continuous_coe_sub_one).mul (hl.continuous.comp continuous_coe_sub_one))
  have c4 : Continuous fun g : SUN N => ‖br X (g : Mat N)‖ ^ 2 := (continuous_br X).norm.pow 2
  -- the first walk, carried
  have e1 : walk hN s A f (U : Mat N) = ∫ g, stepV A f (U : Mat N) (q⁻¹ * g * q) ∂stepM hN s := by
    have := stepM_conj hN s q⁻¹ (cont_stepV h hM A hUm)
    simp only [inv_inv] at this
    exact this.symm
  have e2 : walk hN s A f (U : Mat N) - walk hN s A f (u : Mat N) =
      ∫ g, (stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) ∂stepM hN s +
        1 / 4 * ∫ g : SUN N, tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) ∂stepM hN s := by
    rw [integral_three hN s c1 c2 c3, integral_const_mul, e1]
    unfold walk; ring
  set x := ‖X‖ with hx'
  set α := ‖A‖ with hα'
  have hα : 0 ≤ α := norm_nonneg A
  set K := a * α / 8 * s ^ 3 * x ^ 2 + 2 * M * x ^ 3 + x * (M * x * s ^ 3 * (2 * α ^ 2 + α / 4) + 5 / 4 * α * M * x ^ 2) with hK
  -- pointwise
  have hpt : ∀ g : SUN N, ‖(g : Mat N) - 1‖ ≤ s →
      x * |stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))| ≤
        a * x ^ 2 - a / 16 * ‖br X (g : Mat N)‖ ^ 2 + K := fun g hg => by
    obtain ⟨y, hy, hT2⟩ := ends_le h hM hsl u g hX
    have hT1 := hsl u X hX
    rw [hU] at hT1
    set W := u * q * g * q with hW
    have hWU : U * (q⁻¹ * g * q) = W := by rw [hUdef, hW]; group
    set w0 := gain A (u : Mat N) g with hw0
    set w1 := gain A (U : Mat N) (q⁻¹ * g * q) with hw1
    have hw1' : w1 = tr A ((W : Mat N) - (U : Mat N)) := by
      rw [hw1]; unfold gain; rw [← hWU, coe_mul_sun U, mul_sub, mul_one]
    have hbr : ‖br X (g : Mat N)‖ ≤ 2 * x * s := by
      have : br X (g : Mat N) = br X ((g : Mat N) - 1) := by unfold br; rw [mul_sub, sub_mul, mul_one, one_mul]; abel
      rw [this]; exact (norm_br_le X _).trans (mul_le_mul_of_nonneg_left hg (by positivity))
    have hw0b : |w0| ≤ α * s := by
      refine (abs_tr_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hα)
      rw [norm_unitary_mul]; exact hg
    have hp : 1 / 2 - 1 / 4 * (α * s) ≤ sigmoid w0 := by
      have := (abs_le.1 (sg_half w0)).1
      linarith
    have hcar := gain_carried A u g hX hg
    rw [← hw1', ← hw0] at hcar
    have hψ0 : |f ((u * g : SUN N) : Mat N) - f (u : Mat N)| ≤ M * s := by
      refine (h.diff_le hum (coe_mem_dom (u * g))).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [coe_mul_sun, mul_coe_sub_self, norm_unitary_mul]; exact hg
    have hψ : |(f (W : Mat N) - f (U : Mat N)) - (f ((u * g : SUN N) : Mat N) - f (u : Mat N))| ≤ 2 * M * x := by
      have hq1 : ‖(q : Mat N) - 1‖ ≤ 1 / 2 * x := (norm_exp_sub_one_le (half_mem hX)).trans (norm_half X).le
      have n1 : ‖(W : Mat N) - ((u * g : SUN N) : Mat N)‖ ≤ x := by
        have : (W : Mat N) - ((u * g : SUN N) : Mat N) =
            (u : Mat N) * (((q : Mat N) - 1) * (g : Mat N) * (q : Mat N) + (g : Mat N) * ((q : Mat N) - 1)) := by
          rw [hW]; simp only [coe_mul_sun]; noncomm_ring
        rw [this, norm_unitary_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul_unitary, norm_mul_unitary, norm_unitary_mul]; linarith
      have n2 : ‖(U : Mat N) - (u : Mat N)‖ ≤ x := by
        rw [← hU, coe_mul_sun, mul_coe_sub_self, norm_unitary_mul]; exact norm_exp_sub_one_le hX
      have m1 := (h.diff_le (coe_mem_dom (u * g)) (coe_mem_dom W)).trans (mul_le_mul_of_nonneg_left n1 hM)
      have m2 := (h.diff_le hum hUm).trans (mul_le_mul_of_nonneg_left n2 hM)
      have e : (f (W : Mat N) - f (U : Mat N)) - (f ((u * g : SUN N) : Mat N) - f (u : Mat N)) =
          (f (W : Mat N) - f ((u * g : SUN N) : Mat N)) - (f (U : Mat N) - f (u : Mat N)) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    have hlt : |f ((u * g : SUN N) : Mat N) - f (u : Mat N) - l ((g : Mat N) - 1)| ≤ M * s ^ 2 :=
      (h.taylor_coe hM u g).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) hM)
    have hτ : |tr Q ((g : Mat N) - 1)| ≤ α * x * s := by
      refine (abs_tr_le _ _).trans (mul_le_mul ?_ hg (norm_nonneg _) (by positivity))
      exact norm_pull_le (opBd_norm A) u X
    have b1 := t12_arith (T1 := f (U : Mat N) - f (u : Mat N)) (T2 := f (W : Mat N) - f ((u * g : SUN N) : Mat N)) ha hM hx.le hs hα
      (norm_nonneg (br X (g : Mat N))) (sigmoid_pos w0).le (sigmoid_lt_one w0).le hp hy hbr hT1 hT2
    have b2 := t3_arith (d := w1 - w0) (p0 := sigmoid w0) (p1 := sigmoid w1) hM hx.le hx1 hs hs1 hα rfl hcar hτ hw0b
      (sg_lip w1 w0) (sg_lin w1 w0) hψ hψ0 hlt
    have b3 := mul_le_mul_of_nonneg_left b2 hx.le
    have e : stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1)) =
        ((1 - sigmoid w0) * (f (U : Mat N) - f (u : Mat N)) + sigmoid w0 * (f (W : Mat N) - f ((u * g : SUN N) : Mat N))) +
          ((sigmoid w1 - sigmoid w0) * (f (W : Mat N) - f (U : Mat N)) - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) := by
      unfold stepV
      rw [← hw0, ← hw1, ← coe_mul_sun U, hWU, ← coe_mul_sun u]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le).trans ?_
    rw [mul_add, hK]
    linarith
  -- the averages
  have hB := (abs_le.1 (curvature_moment hN hs hX)).1
  have hP : |1 / 4 * ∫ g : SUN N, tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) ∂stepM hN s| ≤
      1 / 4 * (s ^ 2 / nd N * (a * (k * x)) + 2 * (α * x) * M * s ^ 3) := by
    have h1 := second_moment hN hs Q hM hl
    have h2 : |l (pr Qᴴ)| ≤ a * (k * x) := by
      refine (h.der_slope hM hsl u (pr_mem hN _)).trans (mul_le_mul_of_nonneg_left ?_ ha)
      refine (norm_pr_le hN _).trans ?_
      rw [frobenius_norm_conjTranspose]; exact norm_pull_le hA u X
    have h3 : 2 * ‖Q‖ * M * s ^ 3 ≤ 2 * (α * x) * M * s ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_pull_le (opBd_norm A) u X) (by norm_num)) hM)
        (by positivity)
    have hr : 0 ≤ s ^ 2 / nd N := div_nonneg (sq_nonneg _) (nd_pos hN).le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h4 : |s ^ 2 / nd N * l (pr Qᴴ)| ≤ s ^ 2 / nd N * (a * (k * x)) := by
      rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left h2 hr
    have h5 := abs_add_le (∫ g : SUN N, tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) ∂stepM hN s - s ^ 2 / nd N * l (pr Qᴴ))
      (s ^ 2 / nd N * l (pr Qᴴ))
    rw [sub_add_cancel] at h5
    linarith
  have hI : x * |∫ g, (stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g -
      1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) ∂stepM hN s| ≤
      a * x ^ 2 - a / 16 * ∫ g : SUN N, ‖br X (g : Mat N)‖ ^ 2 ∂stepM hN s + K := by
    have cD := (c1.sub c2).sub c3
    have h1 : x * |∫ g, (stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g -
        1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) ∂stepM hN s| ≤
        ∫ g, x * |stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g -
          1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))| ∂stepM hN s := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hx.le
    have cR : Continuous fun g : SUN N => a * x ^ 2 - a / 16 * ‖br X (g : Mat N)‖ ^ 2 + K :=
      (continuous_const.sub (continuous_const.mul c4)).add continuous_const
    refine h1.trans ((stepM_mono hN hs (continuous_const.mul cD.abs) cR hpt).trans (le_of_eq ?_))
    exact integral_affine hN s _ _ _ c4
  rw [e2]
  refine local_arith (B := ∫ g : SUN N, ‖br X (g : Mat N)‖ ^ 2 ∂stepM hN s) ha haM hx hs hα (by linarith) hP ?_
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (∫ g, (stepV A f (U : Mat N) (q⁻¹ * g * q) - stepV A f (u : Mat N) g -
    1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) ∂stepM hN s)
    (1 / 4 * ∫ g : SUN N, tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) ∂stepM hN s)) hx.le
  rw [mul_add] at h2
  linarith

/-- **One step shrinks the slope**, by the curvature `N/2` less the pull `k` of the action. -/
theorem walk_slope (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {A : Mat N} {k : ℝ} (hA : OpBd A k) (h : Smooth f f' M)
    {a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hsl : Slope f a) :
    Slope (walk hN s A f) (a * (1 - s ^ 2 / nd N / 4 * (N / 2 - k)) + (1 + ‖A‖ + 2 * ‖A‖ ^ 2) * s ^ 3 * M) := by
  have hM : 0 ≤ M := ha.trans haM
  have hAn := norm_nonneg A
  exact slope_of_local (c := 2 * (1 + ‖A‖) * M) (by positivity) fun u X hX hx1 => walk_local hN hs hs1 hA h ha haM hsl u hX hx1

/-- **Two actions**: one step tells them apart by at most `(s²/8N²) a ‖A − B‖`, up to `s³`. -/
theorem walk_compare (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (A B : Mat N) (h : Smooth f f' M) {a : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hsl : Slope f a) (u : SUN N) :
    |walk hN s A f (u : Mat N) - walk hN s B f (u : Mat N)| ≤
      s ^ 2 / nd N / 4 * (a * ‖A - B‖) + (1 + ‖A‖ + ‖B‖) * ‖A - B‖ * s ^ 3 * M := by
  have hum := coe_mem_dom u
  set Q := (A - B) * (u : Mat N) with hQ
  have hQn : ‖Q‖ = ‖A - B‖ := norm_mul_unitary _ _
  have hl := h.lin u
  set l : Mat N → ℝ := fun H => f' (u : Mat N) ((u : Mat N) * H) with hldef
  have c1 := cont_stepV h hM A hum
  have c2 := cont_stepV h hM B hum
  have c0 : Continuous fun g : SUN N => tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) :=
    ((lin_tr Q).continuous.comp continuous_coe_sub_one).mul (hl.continuous.comp continuous_coe_sub_one)
  have c3 : Continuous fun g : SUN N => 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1)) := continuous_const.mul c0
  set P := ∫ g : SUN N, tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) ∂stepM hN s with hP
  have e2 : walk hN s A f (u : Mat N) - walk hN s B f (u : Mat N) =
      ∫ g, (stepV A f (u : Mat N) g - stepV B f (u : Mat N) g - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) ∂stepM hN s +
        1 / 4 * P := by
    rw [integral_three hN s c1 c2 c3, integral_const_mul]; unfold walk; ring
  have hAn := norm_nonneg A
  have hBn := norm_nonneg B
  have hDn := norm_nonneg (A - B)
  have b1 : |∫ g, (stepV A f (u : Mat N) g - stepV B f (u : Mat N) g - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1))) ∂stepM hN s| ≤
      1 / 4 * (‖A‖ * s + ‖B‖ * s) * (‖A - B‖ * s) * (M * s) + 1 / 4 * (‖A - B‖ * s * (M * s ^ 2)) := by
    refine stepM_abs_le hN hs ((c1.sub c2).sub c3) fun g hg => ?_
    have hgain : ∀ C : Mat N, |gain C (u : Mat N) g| ≤ ‖C‖ * s := fun C => by
      refine (abs_tr_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg C))
      rw [norm_unitary_mul]; exact hg
    have hτ : gain A (u : Mat N) g - gain B (u : Mat N) g = tr Q ((g : Mat N) - 1) := by
      unfold gain tr; rw [hQ, mul_assoc (A - B), sub_mul, trace_sub, Complex.sub_re]
    have hτ2 : |tr Q ((g : Mat N) - 1)| ≤ ‖A - B‖ * s := by
      rw [← hQn]; exact (abs_tr_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg Q))
    have hψ0 : |f ((u : Mat N) * (g : Mat N)) - f (u : Mat N)| ≤ M * s := by
      refine (h.diff_le hum (mul_mem_dom hum g)).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [mul_coe_sub_self, norm_unitary_mul]; exact hg
    have hlt : |f ((u : Mat N) * (g : Mat N)) - f (u : Mat N) - l ((g : Mat N) - 1)| ≤ M * s ^ 2 :=
      (h.taylor_coe hM u g).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) hM)
    have h1 := sg_lin (gain A (u : Mat N) g) (gain B (u : Mat N) g)
    rw [hτ] at h1
    have h2 : |sigmoid (gain A (u : Mat N) g) - sigmoid (gain B (u : Mat N) g) - 1 / 4 * tr Q ((g : Mat N) - 1)| ≤
        1 / 4 * (‖A‖ * s + ‖B‖ * s) * (‖A - B‖ * s) :=
      h1.trans (mul_le_mul (by linarith [hgain A, hgain B]) hτ2 (abs_nonneg _) (by positivity))
    have e : stepV A f (u : Mat N) g - stepV B f (u : Mat N) g - 1 / 4 * (tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1)) =
        (sigmoid (gain A (u : Mat N) g) - sigmoid (gain B (u : Mat N) g) - 1 / 4 * tr Q ((g : Mat N) - 1)) *
          (f ((u : Mat N) * (g : Mat N)) - f (u : Mat N)) +
          1 / 4 * (tr Q ((g : Mat N) - 1) * (f ((u : Mat N) * (g : Mat N)) - f (u : Mat N) - l ((g : Mat N) - 1))) := by
      unfold stepV; ring
    refine le_of_eq_of_le (congrArg abs e) ?_
    refine (abs_add_le _ _).trans (add_le_add (abs_mul_le_mul h2 hψ0) ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_mul hτ2 hlt) (by norm_num)
  have hr : 0 ≤ s ^ 2 / nd N := div_nonneg (sq_nonneg _) (nd_pos hN).le
  have b2 : |P| ≤ s ^ 2 / nd N * (a * ‖A - B‖) + 2 * ‖A - B‖ * M * s ^ 3 := by
    have h1 := second_moment hN hs Q hM hl
    rw [hQn] at h1
    have h2 : |l (pr Qᴴ)| ≤ a * ‖A - B‖ := by
      refine (h.der_slope hM hsl u (pr_mem hN _)).trans (mul_le_mul_of_nonneg_left ?_ ha)
      refine (norm_pr_le hN _).trans ?_
      rw [frobenius_norm_conjTranspose, hQn]
    have h4 : |s ^ 2 / nd N * l (pr Qᴴ)| ≤ s ^ 2 / nd N * (a * ‖A - B‖) := by
      rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left h2 hr
    have h5 := abs_add_le (P - s ^ 2 / nd N * l (pr Qᴴ)) (s ^ 2 / nd N * l (pr Qᴴ))
    rw [sub_add_cancel] at h5
    linarith
  have b3 : |1 / 4 * P| ≤ 1 / 4 * (s ^ 2 / nd N * (a * ‖A - B‖) + 2 * ‖A - B‖ * M * s ^ 3) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left b2 (by norm_num)
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add b1 b3).trans ?_)
  have p1 : 0 ≤ ‖A - B‖ * s ^ 3 * M := by positivity
  have p2 : 0 ≤ ‖A‖ * (‖A - B‖ * s ^ 3 * M) := mul_nonneg hAn p1
  have p3 : 0 ≤ ‖B‖ * (‖A - B‖ * s ^ 3 * M) := mul_nonneg hBn p1
  nlinarith

/-- One step does not spread two functions apart. -/
theorem walk_sup (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (A : Mat N) {f₂ : Mat N → ℝ} {f₂' : Mat N → Mat N → ℝ} {M₂ : ℝ}
    (h : Smooth f f' M) (hM : 0 ≤ M) (h2 : Smooth f₂ f₂' M₂) (hM2 : 0 ≤ M₂) {δ : ℝ}
    (hd : ∀ u : SUN N, |f (u : Mat N) - f₂ (u : Mat N)| ≤ δ) (u : SUN N) :
    |walk hN s A f (u : Mat N) - walk hN s A f₂ (u : Mat N)| ≤ δ := by
  have c1 := cont_stepV h hM A (coe_mem_dom u)
  have c2 := cont_stepV h2 hM2 A (coe_mem_dom u)
  unfold walk
  rw [← integral_sub (integrable_cont _ c1) (integrable_cont _ c2)]
  refine stepM_abs_le hN hs (c1.sub c2) fun g _ => ?_
  have h1 := abs_mix_le (sigmoid_pos (gain A (u : Mat N) g)).le (sigmoid_lt_one (gain A (u : Mat N) g)).le (hd u) (hd (u * g))
  rw [coe_mul_sun] at h1
  refine le_of_eq_of_le (congrArg abs ?_) h1
  show stepV A f (u : Mat N) g - stepV A f₂ (u : Mat N) g = _
  unfold stepV; ring

/-- The flow from `u` to `u g`. -/
def flow (A : Mat N) (F : SUN N → ℝ) (u g : SUN N) : ℝ :=
  sigmoid (tr A ((u * g : SUN N) : Mat N) - tr A (u : Mat N)) * (F (u * g) - F u) * Real.exp (tr A (u : Mat N))

theorem continuous_tr_coe (A : Mat N) : Continuous fun u : SUN N => tr A (u : Mat N) := (lin_tr A).continuous.comp continuous_subtype_val

theorem continuous_flow (A : Mat N) {F : SUN N → ℝ} (hF : Continuous F) : Continuous (Function.uncurry (flow A F)) := by
  have m : Continuous fun p : SUN N × SUN N => p.1 * p.2 := continuous_mul
  have cT := continuous_tr_coe A
  exact ((continuous_sigmoid.comp ((cT.comp m).sub (cT.comp continuous_fst))).mul ((hF.comp m).sub (hF.comp continuous_fst))).mul
    (Real.continuous_exp.comp (cT.comp continuous_fst))

/-- **Detailed balance**: what goes by `g` comes back by `g⁻¹`. -/
theorem flow_odd (A : Mat N) (F : SUN N → ℝ) (g : SUN N) :
    ∫ u, flow A F u g⁻¹ ∂sunHaar N = -∫ u, flow A F u g ∂sunHaar N := by
  rw [← integral_mul_right_eq_self (μ := sunHaar N) (fun u => flow A F u g⁻¹) g, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show flow A F (u * g) g⁻¹ = -flow A F u g
  unfold flow
  rw [mul_inv_cancel_right]
  have := sg_balance (tr A (u : Mat N)) (tr A ((u * g : SUN N) : Mat N))
  linear_combination (F u - F (u * g)) * this

theorem swap_total (hN : N ≠ 0) (s : ℝ) {K : SUN N → SUN N → ℝ} (cK : Continuous (Function.uncurry K))
    (hodd : ∀ g, ∫ u, K u g⁻¹ ∂sunHaar N = -∫ u, K u g ∂sunHaar N) : ∫ u, ∫ g, K u g ∂stepM hN s ∂sunHaar N = 0 := by
  have hsw : ∫ u, ∫ g, K u g ∂stepM hN s ∂sunHaar N = ∫ g, ∫ u, K u g ∂sunHaar N ∂stepM hN s :=
    integral_integral_swap (integrable_cont _ cK)
  have cK' : Continuous (Function.uncurry fun g u => K u g) := cK.comp continuous_swap
  have cJ : Continuous fun g => ∫ u, K u g ∂sunHaar N := by
    have := continuous_parametric_integral_of_continuous (μ := sunHaar N) cK' isCompact_univ
    simpa using this
  have h0 := stepM_inv hN s cJ
  simp only [hodd] at h0
  rw [integral_neg] at h0
  rw [hsw]
  linarith

theorem walk_flow (hN : N ≠ 0) (s : ℝ) (A : Mat N) (h : Smooth f f' M) (hM : 0 ≤ M) (u : SUN N) :
    walk hN s A f (u : Mat N) * Real.exp (tr A (u : Mat N)) =
      f (u : Mat N) * Real.exp (tr A (u : Mat N)) + ∫ g, flow A (fun v => f (v : Mat N)) u g ∂stepM hN s := by
  have e : ∀ g : SUN N, flow A (fun v => f (v : Mat N)) u g = (stepV A f (u : Mat N) g - f (u : Mat N)) * Real.exp (tr A (u : Mat N)) :=
    fun g => by
      have : gain A (u : Mat N) g = tr A ((u * g : SUN N) : Mat N) - tr A (u : Mat N) := by
        unfold gain; rw [← (lin_tr A).sub, coe_mul_sun, mul_coe_sub_self]
      unfold flow stepV; rw [this]; simp only [coe_mul_sun]; ring
  simp only [e]
  rw [integral_mul_const, integral_sub (integrable_cont _ (cont_stepV h hM A (coe_mem_dom u))) (integrable_const _)]
  unfold walk; simp; ring

/-- **The walk keeps the law with density `e^{Re Tr (A u)}`.** -/
theorem walk_inv (hN : N ≠ 0) (s : ℝ) (A : Mat N) (h : Smooth f f' M) (hM : 0 ≤ M) :
    ∫ u : SUN N, walk hN s A f (u : Mat N) * Real.exp (tr A (u : Mat N)) ∂sunHaar N =
      ∫ u : SUN N, f (u : Mat N) * Real.exp (tr A (u : Mat N)) ∂sunHaar N := by
  have cK := continuous_flow A h.cont_coe
  have cI : Continuous fun u => ∫ g, flow A (fun v => f (v : Mat N)) u g ∂stepM hN s := by
    have := continuous_parametric_integral_of_continuous (μ := stepM hN s) cK isCompact_univ
    simpa using this
  have c1 : Continuous fun u : SUN N => f (u : Mat N) * Real.exp (tr A (u : Mat N)) :=
    h.cont_coe.mul (Real.continuous_exp.comp (continuous_tr_coe A))
  simp only [walk_flow hN s A h hM]
  rw [integral_add (integrable_cont _ c1) (integrable_cont _ cI), swap_total hN s cK (flow_odd A _), add_zero]

end RH.CurvatureGap

end
