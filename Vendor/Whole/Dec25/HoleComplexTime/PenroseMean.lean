import Vendor.Whole.Dec25.HoleComplexTime.GaussMean
import Vendor.Whole.Dec25.HoleComplexTime.DoublingHole
import Vendor.Whole.Dec23.QueensKerr.ErgoMetric
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess

/-!
# One integral of Gauss in three of Penrose's ideas: the ergosurface, the Weyl curvature of the horizon, and the aeon

Tom, 2026-12-25: "proving penroses wacky ideas".

`DoublingHole.lean` gave every spinning hole one complex time `iy` and said that no reason in physics was known for it. Here is one.

* **The ergosurface**, inside which Penrose's process takes energy from the hole. **`ergo_mean`**: over the latitudes `∫₀^π dθ/(r_E(θ) − M) = π/agm(√(M² − a²), M)`. `ergo_mean_scale`: that is `π` over the
  scale of the hole in `HasTime`. **`ergo_mean_step`**: so the step from the mass and the spin to half of the two horizons leaves it alone.
  **`time_formula`**, **`time_from_ergo`**: the complex time itself is a ratio of two such integrals, for the hole of the same mass with the spin `√(M² − a²)` over the hole.
* **Penrose's process runs the time up.** `slower_is_later`: less spin for the mass is a later time. **`penrose_process_time`**: of two holes with the same irreducible mass, the one with less angular momentum
  has the later time, which is the direction of the reversible process. (The Ricci flow of a closed universe runs it down: `universe_hole_flow`.)
* **The Weyl curvature.** For Kerr's hole its one component is `Ψ₂ = −M/(r − i a cos θ)³`. **`weyl_mean`**: over either horizon the integral of `(|Ψ₂|/M)^{1/3}` is `π/agm(√(2Mr±), r±)`.
  `meridian_shapes`: the two horizons' integrals have the shapes `r₋/2M` and `r₊/2M`, which add to one: the flip.
  **`irreducible_is_mean`**: without the absolute value, `∫₀^π dθ/(r₊ − i a cos θ) = π/(2 M_irr)`: the irreducible mass is the mean over the latitudes of Penrose's complex distance.
* **The aeon.** **`aeon_is_hole`**: an aeon of curvature `−2 < K < 2` lasts, in conformal time, exactly the ergosurface integral of the hole of mass `2` and spin `√(2 + K)`.
  `aeon_time_iff`, **`flat_aeon`**: the flat aeon is the hole at the time `1`, `M² = 2a²`; `aeon_flip`: the curvature `−K` has the time `1/y`.

**Triviality check.** Everything rests on `gauss_circle` and on `r_E − M = √(M² − a² cos²θ)`, `|r − i a cos θ|² = r² + a² cos²θ`: the integrals are elliptic by their form. What was not put in: that the
modulus of the ergosurface is the one of Jacobi's triple, so that the scale and the time of `DoublingHole.lean`, chosen there for the algebra, are averages over a surface of the hole; and that an aeon has
the same integral. `aeon_is_hole` equates two numbers; it is not a map between the space-times.

What is not here: `Ψ₂` is the formula of Newman and Penrose, a definition here, not derived from the metric; a process that takes a hole along the path of `penrose_process_time`; that aeons follow each other;
Penrose's hypothesis that the big bang had no Weyl curvature; his collapse of the wave function by gravity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleComplexTime

open RH.KerrComplexTime RH.HalphenFlow RH.GaussMean RH.QueensKerr SPPort
open scoped Real

variable {M a : ℝ}

/-! ## 1. The ergosurface -/

theorem ergo_height (h : a < M) (ha : 0 ≤ a) (θ : ℝ) :
    ergoR M a θ - M = √(RH.KerrComplexTime.D M a ^ 2 * Real.cos θ ^ 2 + M ^ 2 * Real.sin θ ^ 2) := by
  unfold ergoR
  rw [add_sub_cancel_left, D_sq h.le ha, Real.sin_sq]
  congr 1
  ring

/-- **The mean over the latitudes of one over the height of the ergosurface is one over Gauss's mean.** -/
theorem ergo_mean (h : a < M) (ha : 0 ≤ a) : ∫ θ in (0 : ℝ)..π, 1 / (ergoR M a θ - M) = π / mean (RH.KerrComplexTime.D M a) M := by
  simp only [ergo_height h ha]
  exact gauss_circle (D_pos h ha) (ha.trans_lt h)

/-- It is `π` over the scale of the hole. -/
theorem ergo_mean_scale {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (hM : M = c * mY y) (ha' : a = c * aY y) :
    ∫ θ in (0 : ℝ)..π, 1 / (ergoR M a θ - M) = π / c := by
  obtain ⟨p2, -, p3⟩ := pos_axis hy
  have h : a < M := by rw [hM, ha']; exact mul_lt_mul_of_pos_left (lt_axis hy) hc
  have ha : 0 < a := by rw [ha']; positivity
  rw [ergo_mean h ha.le, mean, scale_is_agm hy hc hM ha']

/-- **The step from the mass and the spin to half of the two horizons leaves the integral alone.** -/
theorem ergo_mean_step (h : a < M) (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..π, 1 / (ergoR (rp M a / 2) (rm M a / 2) θ - rp M a / 2) = ∫ θ in (0 : ℝ)..π, 1 / (ergoR M a θ - M) := by
  obtain ⟨y, ⟨hy, c, hc, hM, ha'⟩, -⟩ := hole_time h ha
  have hs := steps_time hy hc 1
  rw [Function.iterate_one, ← hM, ← ha', pow_one] at hs
  have e1 : rp M a / 2 = c * mY (2 * y) := congrArg Prod.fst hs
  have e2 : rm M a / 2 = c * aY (2 * y) := congrArg Prod.snd hs
  rw [ergo_mean_scale (by positivity) hc e1 e2, ergo_mean_scale hy hc hM ha']

theorem mY_inv {y : ℝ} (hy : 0 < y) : mY (1 / y) = y * mY y := by
  have hy' : 0 < 1 / y := by positivity
  obtain ⟨-, -, e⟩ := sq_axis hy
  obtain ⟨-, -, e'⟩ := sq_axis hy'
  have p := (pos_axis hy).2.2
  have p' := (pos_axis hy').2.2
  have k : mY (1 / y) ^ 2 = (y * mY y) ^ 2 := by rw [e', ax_flip H₃_S_action hy, mul_pow, e]
  exact (pow_left_inj₀ p'.le (by positivity) two_ne_zero).1 k

theorem D_D (h : a < M) (ha : 0 < a) : RH.KerrComplexTime.D M (RH.KerrComplexTime.D M a) = a := by
  have e : M ^ 2 - RH.KerrComplexTime.D M a ^ 2 = a ^ 2 := by rw [D_sq h.le ha.le]; ring
  rw [RH.KerrComplexTime.D, e, Real.sqrt_sq ha.le]

/-- **The complex time of a hole is a ratio of two of Gauss's means**: `y = agm(√(M² − a²), M)/agm(a, M)`. -/
theorem time_formula (h : a < M) (ha : 0 < a) {y : ℝ} (ht : HasTime M a y) : y = mean (RH.KerrComplexTime.D M a) M / mean a M := by
  obtain ⟨-, c', hc', hM', hD'⟩ := time_flip h ha ht
  obtain ⟨hy, c, hc, hM, ha'⟩ := ht
  have p := (pos_axis hy).2.2
  have s1 : mean (RH.KerrComplexTime.D M a) M = c := scale_is_agm hy hc hM ha'
  have s2 : mean a M = c' := by
    have := scale_is_agm (M := M) (a := RH.KerrComplexTime.D M a) (by positivity : 0 < 1 / y) hc' hM' hD'
    rwa [D_D h ha] at this
  rw [mY_inv hy] at hM'
  have k : c = c' * y := mul_right_cancel₀ p.ne' (by linarith)
  rw [s1, s2, k]
  field_simp

/-- **The complex time from the two ergosurfaces**: the integral for the hole of the same mass with the spin `√(M² − a²)`, over the integral for the hole. -/
theorem time_from_ergo (h : a < M) (ha : 0 < a) {y : ℝ} (ht : HasTime M a y) :
    y = (∫ θ in (0 : ℝ)..π, 1 / (ergoR M (RH.KerrComplexTime.D M a) θ - M)) / ∫ θ in (0 : ℝ)..π, 1 / (ergoR M a θ - M) := by
  have hpi := Real.pi_pos
  have hM : 0 < M := ha.trans h
  have p1 := mean_pos ha hM
  have p2 := mean_pos (D_pos h ha.le) hM
  rw [ergo_mean h ha.le, ergo_mean (D_lt h ha) (D_pos h ha.le).le, D_D h ha, time_formula h ha ht]
  field_simp

/-! ## 2. Penrose's process -/

theorem time_shape (h : a < M) (ha : 0 < a) {y : ℝ} (ht : HasTime M a y) : shape y = (a / M) ^ 2 := ((hasTime_iff h ha ht.1).1 ht).symm

/-- **Less spin for the mass is a later time.** -/
theorem slower_is_later {M' a' y y' : ℝ} (h : a < M) (ha : 0 < a) (h' : a' < M') (ha' : 0 < a') (ht : HasTime M a y) (ht' : HasTime M' a' y') :
    a / M < a' / M' ↔ y' < y := by
  have hM := ha.trans h
  have hM' := ha'.trans h'
  rw [← shape_strictAnti.lt_iff_gt (Set.mem_Ioi.2 ht.1) (Set.mem_Ioi.2 ht'.1), time_shape h ha ht, time_shape h' ha' ht']
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).symm

/-- **Penrose's process, along the reversible path**: of two holes with the same irreducible mass the one with less angular momentum has the later time. -/
theorem penrose_process_time {M' a' y y' : ℝ} (h : a < M) (ha : 0 < a) (h' : a' < M') (ha' : 0 < a') (ht : HasTime M a y) (ht' : HasTime M' a' y')
    (hirr : RH.PenroseProcess.irrSq M a = RH.PenroseProcess.irrSq M' a') (hJ : RH.FabricEntropy.angMom M' a' < RH.FabricEntropy.angMom M a) : y < y' := by
  have key : ∀ {M a : ℝ}, a < M → 0 < a → 0 < RH.PenroseProcess.irrSq M a ∧ 0 < RH.FabricEntropy.angMom M a ∧
      rm M a / rp M a = RH.FabricEntropy.angMom M a ^ 2 / (4 * RH.PenroseProcess.irrSq M a ^ 2) := by
    intro M a h ha
    have hM := ha.trans h
    have hp := rp_pos'' h ha
    have hm := rp_mul_rm h.le ha.le
    rw [RH.PenroseProcess.irrSq_eq ha.le h.le, RH.FabricEntropy.angMom]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [mul_pow, ← hm]
    field_simp
    ring
  obtain ⟨i1, j1, e1⟩ := key h ha
  obtain ⟨i2, j2, e2⟩ := key h' ha'
  have hlt : rm M' a' / rp M' a' < rm M a / rp M a := by
    rw [e1, e2, hirr]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hJ j2.le two_ne_zero) (by rw [← hirr]; positivity)
  have := (slower_is_later (rp_gt_rm h' ha') (rm_pos h' ha') (rp_gt_rm h ha) (rm_pos h ha) (time_doubles ht') (time_doubles ht)).1 hlt
  linarith

/-! ## 3. The Weyl curvature on the horizons -/

/-- Newman and Penrose's `Ψ₂` of Kerr's hole, its one component of the Weyl curvature: `−M/(r − i a cos θ)³`. -/
def weyl (M a r θ : ℝ) : ℂ := -(M : ℂ) / ((r : ℂ) - Complex.I * (a * Real.cos θ : ℝ)) ^ 3

theorem distance_norm (a r θ : ℝ) : ‖(r : ℂ) - Complex.I * (a * Real.cos θ : ℝ)‖ = √(r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := by
  have e : (r : ℂ) - Complex.I * (a * Real.cos θ : ℝ) = (r : ℂ) + ((-(a * Real.cos θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.norm_add_mul_I]
  congr 1
  ring

theorem weyl_root (hM : 0 < M) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (‖weyl M a r θ‖ / M) ^ ((3 : ℕ)⁻¹ : ℝ) = 1 / √((√(r ^ 2 + a ^ 2)) ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2) := by
  have hS : 0 < √(r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : ‖weyl M a r θ‖ / M = (1 / √(r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) ^ 3 := by
    rw [weyl, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hM.le, norm_pow, distance_norm]
    field_simp
  have e2 : √(r ^ 2 + a ^ 2) ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 = r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [e, Real.pow_rpow_inv_natCast (by positivity) three_ne_zero, e2]

/-- **The cube root of the Weyl curvature over a sphere `r`**: its integral over the latitudes is `π/agm(√(r² + a²), r)`. -/
theorem weyl_integral (hM : 0 < M) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..π, (‖weyl M a r θ‖ / M) ^ ((3 : ℕ)⁻¹ : ℝ) = π / mean (√(r ^ 2 + a ^ 2)) r := by
  simp only [weyl_root hM hr]
  exact gauss_circle (Real.sqrt_pos.2 (by positivity)) hr

/-- **On the two horizons**: `π/agm(√(2Mr±), r±)`. -/
theorem weyl_mean (h : a < M) (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..π, (‖weyl M a (rp M a) θ‖ / M) ^ ((3 : ℕ)⁻¹ : ℝ) = π / mean (√(2 * M * rp M a)) (rp M a) ∧
      ∫ θ in (0 : ℝ)..π, (‖weyl M a (rm M a) θ‖ / M) ^ ((3 : ℕ)⁻¹ : ℝ) = π / mean (√(2 * M * rm M a)) (rm M a) := by
  have hM := ha.trans h
  rw [weyl_integral hM a (rp_pos'' h ha), weyl_integral hM a (rm_pos h ha), rp_sq_add h.le ha.le, rm_sq_add h.le ha.le]
  exact ⟨rfl, rfl⟩

/-- **The two horizons are flips of each other**: `r² + a² cos²θ = 2Mr±(1 − k± sin²θ)` with `k₊ = r₋/2M`, `k₋ = r₊/2M`, and `k₊ + k₋ = 1`. -/
theorem meridian_shapes (h : a < M) (ha : 0 < a) (θ : ℝ) :
    rp M a ^ 2 + a ^ 2 * Real.cos θ ^ 2 = 2 * M * rp M a * (1 - rm M a / (2 * M) * Real.sin θ ^ 2) ∧
      rm M a ^ 2 + a ^ 2 * Real.cos θ ^ 2 = 2 * M * rm M a * (1 - rp M a / (2 * M) * Real.sin θ ^ 2) ∧ rm M a / (2 * M) + rp M a / (2 * M) = 1 := by
  have hM := ha.trans h
  have e1 := rp_sq_add h.le ha.le
  have e2 := rm_sq_add h.le ha.le
  have e3 := rp_mul_rm h.le ha.le
  have e4 := rp_add_rm (M := M) (a := a)
  have hcs := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination e1 + a ^ 2 * hcs + Real.sin θ ^ 2 * e3
  · field_simp
    linear_combination e2 + a ^ 2 * hcs + Real.sin θ ^ 2 * e3
  · field_simp
    linarith

/-- **The irreducible mass is the mean over the horizon's latitudes of the complex distance**: `∫₀^π dθ/(r₊ − i a cos θ) = π/(2 M_irr)`. -/
theorem irreducible_is_mean (h : a < M) (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..π, 1 / ((rp M a : ℂ) - Complex.I * (a * Real.cos θ : ℝ)) = ((π / (2 * √(RH.PenroseProcess.irrSq M a)) : ℝ) : ℂ) := by
  have hM := ha.trans h
  have hr := rp_pos'' h ha
  set r := rp M a with hrdef
  have hA : 0 < √(r ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS : ∀ θ : ℝ, 0 < r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := fun θ => by positivity
  have hsplit : ∀ θ : ℝ, 1 / ((r : ℂ) - Complex.I * (a * Real.cos θ : ℝ)) =
      ((r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ) + Complex.I * ((a * Real.cos θ / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ) := by
    intro θ
    have h1 : ((r ^ 2 + a ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hS θ).ne'
    have h2 : ((r : ℂ) - Complex.I * (a * Real.cos θ : ℝ)) * ((r : ℂ) + Complex.I * (a * Real.cos θ : ℝ)) = ((r ^ 2 + a ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(a : ℂ) ^ 2 * (Complex.cos θ) ^ 2) * Complex.I_sq
    have h3 : (r : ℂ) - Complex.I * (a * Real.cos θ : ℝ) ≠ 0 := left_ne_zero_of_mul (h2 ▸ h1)
    rw [Complex.ofReal_div, Complex.ofReal_div, ← h2]
    have h4 : (r : ℂ) + Complex.I * (a * Real.cos θ : ℝ) ≠ 0 := right_ne_zero_of_mul (h2 ▸ h1)
    field_simp
  have c1 : Continuous fun θ : ℝ => r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := continuous_const.div (by fun_prop) fun θ => (hS θ).ne'
  have c2 : Continuous fun θ : ℝ => a * Real.cos θ / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := Continuous.div (by fun_prop) (by fun_prop) fun θ => (hS θ).ne'
  have i1 : ∫ θ in (0 : ℝ)..π, r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) = π / √(r ^ 2 + a ^ 2) := by
    have e : ∀ θ : ℝ, r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) = r * (1 / ((√(r ^ 2 + a ^ 2)) ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2)) := by
      intro θ
      rw [Real.sq_sqrt (by positivity)]
      have : (r ^ 2 + a ^ 2) * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 = r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [this]
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, circle_harmonic hA hr]
    field_simp
  have i2 : ∫ θ in (0 : ℝ)..π, a * Real.cos θ / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) = 0 := by
    have k := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π) (fun θ : ℝ => a * Real.cos θ / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) π
    simp only [Real.cos_pi_sub, sub_zero, sub_self, neg_sq, mul_neg, neg_div, intervalIntegral.integral_neg] at k
    linarith
  simp only [hsplit]
  have I1 : IntervalIntegrable (fun θ : ℝ => ((r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ)) MeasureTheory.volume 0 π :=
    (Complex.continuous_ofReal.comp c1).intervalIntegrable _ _
  have I2 : IntervalIntegrable (fun θ : ℝ => Complex.I * ((a * Real.cos θ / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ)) MeasureTheory.volume 0 π :=
    (continuous_const.mul (Complex.continuous_ofReal.comp c2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add I1 I2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, i1, i2, Complex.ofReal_zero,
    mul_zero, add_zero]
  congr 2
  have e5 : r ^ 2 + a ^ 2 = 2 ^ 2 * RH.PenroseProcess.irrSq M a := by
    rw [RH.PenroseProcess.irrSq_eq ha.le h.le, rp_sq_add h.le ha.le]
    ring
  rw [e5, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-! ## 4. The aeon -/

variable {K : ℝ}

theorem aeon_hole (h1 : -2 < K) (h2 : K < 2) : 0 < √(2 + K) ∧ √(2 + K) < 2 ∧ RH.KerrComplexTime.D 2 (√(2 + K)) = √(2 - K) := by
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith
  · unfold RH.KerrComplexTime.D
    rw [Real.sq_sqrt (by linarith)]
    congr 1
    ring

/-- **An aeon lasts, in conformal time, the ergosurface integral of a hole**: the hole of mass `2` and spin `√(2 + K)`. -/
theorem aeon_is_hole (h1 : -2 < K) (h2 : K < 2) :
    ∫ t in Set.Ioi 0, RH.AeonCurve.clock K t = ∫ θ in (0 : ℝ)..π, 1 / (ergoR 2 (√(2 + K)) θ - 2) := by
  obtain ⟨p, q, e⟩ := aeon_hole h1 h2
  rw [aeon_life h2, ergo_mean q p.le, e, mean_comm]

theorem aeon_time_iff (h1 : -2 < K) (h2 : K < 2) {y : ℝ} (hy : 0 < y) : HasTime 2 (√(2 + K)) y ↔ shape y = (2 + K) / 4 := by
  obtain ⟨p, q, -⟩ := aeon_hole h1 h2
  rw [hasTime_iff q p hy, div_pow, Real.sq_sqrt (by linarith), eq_comm]
  norm_num

/-- **The flat aeon is the hole at the time `1`.** -/
theorem flat_aeon : HasTime 2 (√(2 + 0)) 1 :=
  (aeon_time_iff (by norm_num) (by norm_num) one_pos).2 (by rw [(shape_eq_half_iff one_pos).2 rfl]; norm_num)

/-- The curvature `−K` has the time `1/y`. -/
theorem aeon_flip (h1 : -2 < K) (h2 : K < 2) {y : ℝ} (ht : HasTime 2 (√(2 + K)) y) : HasTime 2 (√(2 + -K)) (1 / y) := by
  obtain ⟨p, q, e⟩ := aeon_hole h1 h2
  have := time_flip q p ht
  rwa [e, sub_eq_add_neg] at this

end RH.HoleComplexTime

#print axioms RH.HoleComplexTime.ergo_mean
#print axioms RH.HoleComplexTime.ergo_mean_scale
#print axioms RH.HoleComplexTime.ergo_mean_step
#print axioms RH.HoleComplexTime.time_formula
#print axioms RH.HoleComplexTime.time_from_ergo
#print axioms RH.HoleComplexTime.slower_is_later
#print axioms RH.HoleComplexTime.penrose_process_time
#print axioms RH.HoleComplexTime.weyl_mean
#print axioms RH.HoleComplexTime.meridian_shapes
#print axioms RH.HoleComplexTime.irreducible_is_mean
#print axioms RH.HoleComplexTime.aeon_is_hole
#print axioms RH.HoleComplexTime.aeon_time_iff
#print axioms RH.HoleComplexTime.flat_aeon
#print axioms RH.HoleComplexTime.aeon_flip
