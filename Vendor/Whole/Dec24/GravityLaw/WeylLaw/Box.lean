import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Parseval

/-!
# The free square: energy against mass, off the low modes

* `parseval_two`: two Parseval identities on the line give one on the product.
* `neumann_box`: on a square of side `h`, a function whose cosine coefficients with `m² + n² < ρ` vanish has
  `ρ(π/h)² ∫ |u|² ≤ ∫ (|u_x|² + |u_y|²)`. Nothing is asked of `u` on the boundary of the square.

On the proof path: the inequality that turns the number of modes below `ρ` in each square of the grid into an upper bound
for the number of waves (`RH.GravityLaw.WeylLaw.card_le_upper`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set Real

open scoped ENNReal

theorem enorm_sq_le_bdd {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℂ} (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : MemLp g 2 μ := MemLp.of_bound hg C (ae_of_all _ hC)

/-- **Parseval on a product.** -/
theorem parseval_two {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w v : ℕ → ℝ≥0∞} {p q : ℕ → ℝ → ℝ}
    (hp : Pars μ w p) (hq : Pars ν v q) (pc : ∀ m, Continuous (p m)) (qc : ∀ m, Continuous (q m))
    (pb : ∀ m x, |p m x| ≤ 1) (qb : ∀ m x, |q m x| ≤ 1) {g : ℝ × ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) :
    ∫⁻ z, ‖g z‖ₑ ^ 2 ∂(μ.prod ν) =
      ∑' m, ∑' n, w m * v n * ‖∫ z, g z * (p m z.1 * q n z.2 : ℝ) ∂(μ.prod ν)‖ₑ ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0))
  have hpm : ∀ m, Measurable fun x => (p m x : ℂ) := fun m => (Complex.continuous_ofReal.comp (pc m)).measurable
  have hqm : ∀ m, Measurable fun x => (q m x : ℂ) := fun m => (Complex.continuous_ofReal.comp (qc m)).measurable
  let G : ℕ → ℝ → ℂ := fun m y => ∫ x, g (x, y) * (p m x : ℂ) ∂μ
  have hGm : ∀ m, StronglyMeasurable (G m) := fun m =>
    ((hg.mul ((hpm m).comp measurable_fst)).stronglyMeasurable).integral_prod_left'
  have hint : ∀ m n, Integrable (fun z : ℝ × ℝ => g z * (p m z.1 * q n z.2 : ℝ)) (μ.prod ν) := fun m n => by
    refine Integrable.of_bound (C := C) ?_ (ae_of_all _ fun z => ?_)
    · exact (hg.mul (Complex.measurable_ofReal.comp
        (((pc m).measurable.comp measurable_fst).mul ((qc n).measurable.comp measurable_snd)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc ‖g z‖ * (|p m z.1| * |q n z.2|) ≤ C * (1 * 1) := by
            gcongr
            · exact hC z
            · exact pb m _
            · exact qb n _
        _ = C := by ring
  have hGb : ∀ m y, ‖G m y‖ ≤ C * μ.real univ := fun m y => by
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖g (x, y)‖ * |p m x| ≤ C * 1 := by gcongr; exacts [hC _, pb m x]
      _ = C := mul_one C
  rw [lintegral_prod_symm _ (hg.enorm.pow_const 2).aemeasurable]
  have h1 : ∀ y, ∫⁻ x, ‖g (x, y)‖ₑ ^ 2 ∂μ = ∑' m, w m * ‖G m y‖ₑ ^ 2 := fun y =>
    hp (fun x => g (x, y)) (enorm_sq_le_bdd (hg.comp measurable_prodMk_right).aestronglyMeasurable fun x => hC _)
  simp_rw [h1]
  rw [lintegral_tsum fun m => (((hGm m).measurable.enorm.pow_const 2).const_mul _).aemeasurable]
  refine tsum_congr fun m => ?_
  rw [lintegral_const_mul _ ((hGm m).measurable.enorm.pow_const 2),
    hq (G m) (enorm_sq_le_bdd (hGm m).aestronglyMeasurable (hGb m)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_assoc, integral_prod_symm _ (hint m n)]
  congr 4
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [G]
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; push_cast; ring

/-- **The free square off its low modes**: `ρ(π/h)² ∫ |u|² ≤ ∫ (|u_x|² + |u_y|²)` when the cosine coefficients of `u` with
`m² + n² < ρ` vanish. `u_x`, `u_y` enter only through the integration by parts against the sines. -/
theorem neumann_box {a c h : ℝ} (hh : 0 < h) {u ux uy : ℝ × ℝ → ℂ} (hu : Measurable u) (hux : Measurable ux)
    (huy : Measurable uy) {C : ℝ} (bu : ∀ z, ‖u z‖ ≤ C) (bux : ∀ z, ‖ux z‖ ≤ C) (buy : ∀ z, ‖uy z‖ ≤ C)
    (Hx : ∀ y ∈ Ioo c (c + h), ∀ m : ℕ, ∫ x in Ioo a (a + h), ux (x, y) * (sn a h m x : ℂ) =
      -((m * π / h : ℝ) : ℂ) * ∫ x in Ioo a (a + h), u (x, y) * (cs a h m x : ℂ))
    (Hy : ∀ x ∈ Ioo a (a + h), ∀ n : ℕ, ∫ y in Ioo c (c + h), uy (x, y) * (sn c h n y : ℂ) =
      -((n * π / h : ℝ) : ℂ) * ∫ y in Ioo c (c + h), u (x, y) * (cs c h n y : ℂ))
    {ρ : ℝ} (H0 : ∀ m n : ℕ, (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < ρ →
      ∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), u z * (cs a h m z.1 * cs c h n z.2 : ℝ) = 0) :
    ENNReal.ofReal (ρ * (π / h) ^ 2) * ∫⁻ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ‖u z‖ₑ ^ 2 ≤
      (∫⁻ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ‖ux z‖ₑ ^ 2) + ∫⁻ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ‖uy z‖ₑ ^ 2 := by
  set μ := (volume : Measure ℝ).restrict (Ioo a (a + h)) with hμ
  set ν := (volume : Measure ℝ).restrict (Ioo c (c + h)) with hν
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo a (a + h) ×ˢ Ioo c (c + h)) = μ.prod ν := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  simp only [hprod] at H0 ⊢
  have ccs := fun a m => continuous_cs a h m
  have csn := fun a m => continuous_sn a h m
  have bcs := fun a m x => abs_cs_le a h m x
  have bsn := fun a m x => abs_sn_le a h m x
  have intb : ∀ {g : ℝ × ℝ → ℂ} {r s : ℝ → ℝ}, Measurable g → (∀ z, ‖g z‖ ≤ C) → Continuous r → Continuous s →
      (∀ x, |r x| ≤ 1) → (∀ x, |s x| ≤ 1) → Integrable (fun z : ℝ × ℝ => g z * (r z.1 * s z.2 : ℝ)) (μ.prod ν) := by
    intro g r s hg hb hr hs hrb hsb
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb (0, 0))
    refine Integrable.of_bound (C := C) ?_ (ae_of_all _ fun z => ?_)
    · exact (hg.mul (Complex.measurable_ofReal.comp
        ((hr.measurable.comp measurable_fst).mul (hs.measurable.comp measurable_snd)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc ‖g z‖ * (|r z.1| * |s z.2|) ≤ C * (1 * 1) := by
            gcongr
            · exact hb z
            · exact hrb _
            · exact hsb _
        _ = C := by ring
  let U : ℕ → ℕ → ℂ := fun m n => ∫ z, u z * (cs a h m z.1 * cs c h n z.2 : ℝ) ∂(μ.prod ν)
  have ex : ∀ m n, ∫ z, ux z * (sn a h m z.1 * cs c h n z.2 : ℝ) ∂(μ.prod ν) = -((m * π / h : ℝ) : ℂ) * U m n := by
    intro m n
    simp only [U]
    rw [integral_prod_symm _ (intb hux bux (csn a m) (ccs c n) (bsn a m) (bcs c n)),
      integral_prod_symm _ (intb hu bu (ccs a m) (ccs c n) (bcs a m) (bcs c n)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h1 := Hx y hy m
    calc ∫ x, ux (x, y) * ((sn a h m x * cs c h n y : ℝ) : ℂ) ∂μ
        = (∫ x, ux (x, y) * (sn a h m x : ℂ) ∂μ) * (cs c h n y : ℂ) := by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only; push_cast; ring
      _ = -((m * π / h : ℝ) : ℂ) * ((∫ x, u (x, y) * (cs a h m x : ℂ) ∂μ) * (cs c h n y : ℂ)) := by
          rw [h1]; ring
      _ = _ := by
          rw [← integral_mul_const]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only; push_cast; ring
  have ey : ∀ m n, ∫ z, uy z * (cs a h m z.1 * sn c h n z.2 : ℝ) ∂(μ.prod ν) = -((n * π / h : ℝ) : ℂ) * U m n := by
    intro m n
    simp only [U]
    rw [integral_prod _ (intb huy buy (ccs a m) (csn c n) (bcs a m) (bsn c n)),
      integral_prod _ (intb hu bu (ccs a m) (ccs c n) (bcs a m) (bcs c n)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1 := Hy x hx n
    calc ∫ y, uy (x, y) * ((cs a h m x * sn c h n y : ℝ) : ℂ) ∂ν
        = (∫ y, uy (x, y) * (sn c h n y : ℂ) ∂ν) * (cs a h m x : ℂ) := by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only; push_cast; ring
      _ = -((n * π / h : ℝ) : ℂ) * ((∫ y, u (x, y) * (cs c h n y : ℂ) ∂ν) * (cs a h m x : ℂ)) := by
          rw [h1]; ring
      _ = _ := by
          rw [← integral_mul_const]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only; push_cast; ring
  rw [parseval_two (pars_cos hh) (pars_cos hh) (ccs a) (ccs c) (bcs a) (bcs c) hu bu,
    parseval_two (pars_sin hh) (pars_cos hh) (csn a) (ccs c) (bsn a) (bcs c) hux bux,
    parseval_two (pars_cos hh) (pars_sin hh) (ccs a) (csn c) (bcs a) (bsn c) huy buy,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [ex, ey]
  have en : ∀ k : ℕ, ‖-((k * π / h : ℝ) : ℂ) * U m n‖ₑ ^ 2 = ENNReal.ofReal ((k * π / h) ^ 2) * ‖U m n‖ₑ ^ 2 := by
    intro k
    rw [enorm_mul, enorm_neg, mul_pow, ← ofReal_norm (((k * π / h : ℝ) : ℂ)), Complex.norm_real,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [en, en]
  by_cases hmn : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < ρ
  · have : U m n = 0 := H0 m n hmn
    have h2 : ∫ z, u z * (cs a h m z.1 * cs c h n z.2 : ℝ) ∂(μ.prod ν) = 0 := this
    rw [h2]; simp
  · push Not at hmn
    show _ * (_ * ‖U m n‖ₑ ^ 2) ≤ _
    set A := ENNReal.ofReal (wt h m) * ENNReal.ofReal (wt h n) * ‖U m n‖ₑ ^ 2 with hA
    calc ENNReal.ofReal (ρ * (π / h) ^ 2) * A
        ≤ (ENNReal.ofReal ((m * π / h) ^ 2) + ENNReal.ofReal ((n * π / h) ^ 2)) * A := by
          gcongr
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ρ * (π / h) ^ 2 ≤ ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (π / h) ^ 2 := by gcongr
            _ = _ := by ring
      _ = _ := by rw [hA]; ring

end RH.GravityLaw.WeylLaw
