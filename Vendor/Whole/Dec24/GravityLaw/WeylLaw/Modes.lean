import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Upper

/-!
# The walled modes of a square

On the open square `(a, a + h) × (c, c + h)` the functions `sin(mπ(x − a)/h) sin(nπ(y − c)/h)`, `m, n ≥ 1`.

* `sn_orth`, `cs_orth`: the sines, and the cosines with `m ≥ 1`, are orthogonal on `(a, a + h)` with norm `h/2`.
* `orth_two`: so their products are orthogonal on the square with norm `h²/4`.
* `sum_orth`: `∫ |∑ vₐ Pₐ|² = ∑ |vₐ|² Nₐ` for a finite orthogonal family.
* `walled_parts`: `∫ (e_x f̄_x + e_y f̄_y) = −∫ e (f̄_xx + f̄_yy)` on the square, `e` a walled mode and `f` of class `C²`.

On the proof path: the test functions of the lower half of Weyl's law on the tile (`RH.GravityLaw.WeylLaw.lower_le_card`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set RH.BilliardBound

open scoped ENNReal Real ComplexConjugate

theorem int_cos {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    ∫ x in Ioo a (a + h), Real.cos (j * π / h * (x - a)) = if j = 0 then h else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hj
  · subst hj; simp
  · have hc : (j * π / h : ℝ) ≠ 0 := by
      have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      have := Real.pi_pos.ne'
      have := hh.ne'
      positivity
    rw [intervalIntegral.integral_comp_sub_right (fun x => Real.cos (j * π / h * x)) a,
      intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    rw [show j * π / h * (a + h - a) = j * π by field_simp; ring, Real.sin_int_mul_pi]
    simp

theorem intble_cos (a h : ℝ) (j : ℤ) : IntegrableOn (fun x => Real.cos (j * π / h * (x - a))) (Ioo a (a + h)) :=
  ((by fun_prop : Continuous fun x => Real.cos (j * π / h * (x - a))).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem sn_orth {a h : ℝ} (hh : 0 < h) (m k : ℕ) :
    ∫ x in Ioo a (a + h), sn a h (m + 1) x * sn a h (k + 1) x = if m = k then h / 2 else 0 := by
  have e : ∀ x, sn a h (m + 1) x * sn a h (k + 1) x = 1 / 2 * (Real.cos (((m - k : ℤ) : ℝ) * π / h * (x - a)) -
      Real.cos (((m + k + 2 : ℤ) : ℝ) * π / h * (x - a))) := by
    intro x
    unfold sn
    push_cast
    rw [show ((m : ℝ) - k) * π / h * (x - a) = (m + 1) * π / h * (x - a) - (k + 1) * π / h * (x - a) by ring,
      show ((m : ℝ) + k + 2) * π / h * (x - a) = (m + 1) * π / h * (x - a) + (k + 1) * π / h * (x - a) by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub (intble_cos a h _) (intble_cos a h _), int_cos hh, int_cos hh,
    if_neg (show ((m : ℤ) + k + 2) ≠ 0 by omega)]
  by_cases hmk : m = k
  · subst hmk; simp; ring
  · rw [if_neg (show ((m : ℤ) - k) ≠ 0 by omega), if_neg hmk]; ring

theorem cs_orth {a h : ℝ} (hh : 0 < h) (m k : ℕ) :
    ∫ x in Ioo a (a + h), cs a h (m + 1) x * cs a h (k + 1) x = if m = k then h / 2 else 0 := by
  have e : ∀ x, cs a h (m + 1) x * cs a h (k + 1) x = 1 / 2 * (Real.cos (((m - k : ℤ) : ℝ) * π / h * (x - a)) +
      Real.cos (((m + k + 2 : ℤ) : ℝ) * π / h * (x - a))) := by
    intro x
    unfold cs
    push_cast
    rw [show ((m : ℝ) - k) * π / h * (x - a) = (m + 1) * π / h * (x - a) - (k + 1) * π / h * (x - a) by ring,
      show ((m : ℝ) + k + 2) * π / h * (x - a) = (m + 1) * π / h * (x - a) + (k + 1) * π / h * (x - a) by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_add (intble_cos a h _) (intble_cos a h _), int_cos hh, int_cos hh,
    if_neg (show ((m : ℤ) + k + 2) ≠ 0 by omega)]
  by_cases hmk : m = k
  · subst hmk; simp; ring
  · rw [if_neg (show ((m : ℤ) - k) ≠ 0 by omega), if_neg hmk]; ring

/-- Products of two orthogonal families are orthogonal on the square. -/
theorem orth_two {a c h : ℝ} {p q : ℕ → ℝ → ℝ}
    (hp : ∀ m k, ∫ x in Ioo a (a + h), p m x * p k x = if m = k then h / 2 else 0)
    (hq : ∀ m k, ∫ y in Ioo c (c + h), q m y * q k y = if m = k then h / 2 else 0) (r r' : ℕ × ℕ) :
    ∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), (p r.1 z.1 * q r.2 z.2) * (p r'.1 z.1 * q r'.2 z.2) =
      if r = r' then h ^ 2 / 4 else 0 := by
  have e : ∀ z : ℝ × ℝ, (p r.1 z.1 * q r.2 z.2) * (p r'.1 z.1 * q r'.2 z.2) =
      (p r.1 z.1 * p r'.1 z.1) * (q r.2 z.2 * q r'.2 z.2) := fun z => by ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul (fun x => p r.1 x * p r'.1 x)
    (fun y => q r.2 y * q r'.2 y), hp, hq]
  by_cases h1 : r = r'
  · subst h1; simp; ring
  · rw [if_neg h1]
    by_cases h2 : r.1 = r'.1
    · rw [if_neg fun h3 => h1 (Prod.ext h2 h3), mul_zero]
    · rw [if_neg h2, zero_mul]

/-- **The square norm of a finite combination of an orthogonal family.** -/
theorem sum_orth {X A : Type*} [MeasurableSpace X] {μ : Measure X} [DecidableEq A] {P : A → X → ℝ} {N : A → ℝ}
    (hi : ∀ α β, Integrable (fun z => P α z * P β z) μ) (ho : ∀ α β, ∫ z, P α z * P β z ∂μ = if α = β then N α else 0)
    (s : Finset A) (v : A → ℂ) :
    ∫ z, ‖∑ α ∈ s, v α * (P α z : ℂ)‖ ^ 2 ∂μ = ∑ α ∈ s, ‖v α‖ ^ 2 * N α := by
  have e : ∀ z, ((‖∑ α ∈ s, v α * (P α z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ s, ∑ β ∈ s, conj (v α) * v β * ((P α z * P β z : ℝ) : ℂ) := by
    intro z
    push_cast
    rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, Complex.conj_ofReal]; ring
  have h1 : ((∫ z, ‖∑ α ∈ s, v α * (P α z : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) = ((∑ α ∈ s, ‖v α‖ ^ 2 * N α : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [e]
    have hc : ∀ α β, Integrable (fun z => conj (v α) * v β * ((P α z * P β z : ℝ) : ℂ)) μ := fun α β =>
      (hi α β).ofReal.const_mul _
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hc α β]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_finsetSum _ fun β _ => hc α β]
    simp_rw [integral_const_mul, integral_complex_ofReal, ho]
    rw [Finset.sum_eq_single α (fun β _ hβ => by rw [if_neg (Ne.symm hβ)]; simp) (fun h => absurd hα h), if_pos rfl,
      Complex.conj_mul']
    push_cast; ring
  exact_mod_cast h1

/-- On one line: `∫ (mπ/h) cos(mπ(x − a)/h) w = −∫ sin(mπ(x − a)/h) w′`. -/
theorem line_parts {a h : ℝ} (hh : 0 < h) {w w' : ℝ → ℂ} (hw : ∀ x ∈ Icc a (a + h), HasDerivAt w (w' x) x)
    (hc : ContinuousOn w' (Icc a (a + h))) (m : ℕ) :
    ∫ x in Ioo a (a + h), ((m * π / h * cs a h m x : ℝ) : ℂ) * w x = -∫ x in Ioo a (a + h), (sn a h m x : ℂ) * w' x := by
  have h1 := by_parts hh countable_empty (fun x hx => (hw x hx).continuousAt.continuousWithinAt)
    (fun x hx => hw x (Ioo_subset_Icc_self hx.1)) (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) m
  have e1 : ∫ x in Ioo a (a + h), (sn a h m x : ℂ) * w' x = ∫ x in Ioo a (a + h), w' x * (sn a h m x : ℂ) :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [e1, h1, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; push_cast; ring

/-- **A walled mode against a `C²` function**: `∫ (e_x f̄_x + e_y f̄_y) = −∫ e (f̄_xx + f̄_yy)` on the square. -/
theorem walled_parts {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f upper) {a c h : ℝ} (hh : 0 < h) (hc : 0 < c) (m n : ℕ) :
    ∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), (((m * π / h * cs a h m z.1 * sn c h n z.2 : ℝ) : ℂ) * conj (px f z) +
      ((sn a h m z.1 * (n * π / h * cs c h n z.2) : ℝ) : ℂ) * conj (py f z)) =
    -∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ((sn a h m z.1 * sn c h n z.2 : ℝ) : ℂ) * conj (pxx f z + pyy f z) := by
  have hK : IsCompact (Icc a (a + h) ×ˢ Icc c (c + h)) := isCompact_Icc.prod isCompact_Icc
  have hKu : Icc a (a + h) ×ˢ Icc c (c + h) ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => lt_of_lt_of_le hc hp.2.1
  have hBK : Ioo a (a + h) ×ˢ Ioo c (c + h) ⊆ Icc a (a + h) ×ˢ Icc c (c + h) :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hf1 : ContDiffOn ℝ 1 f upper := hf.of_le (by norm_num)
  have ig : ∀ {G : ℝ × ℝ → ℂ} {r : ℝ × ℝ → ℝ}, ContinuousOn G {p | 0 < p.2} → Continuous r →
      IntegrableOn (fun z => (r z : ℂ) * conj (G z)) (Ioo a (a + h) ×ˢ Ioo c (c + h)) := by
    intro G r hG hr
    refine ContinuousOn.integrableOn_compact hK ?_ |>.mono_set hBK
    exact (Complex.continuous_ofReal.comp hr).continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn (hG.mono hKu))
  have csc := continuous_cs
  have snc := continuous_sn
  have r1 : Continuous fun z : ℝ × ℝ => m * π / h * cs a h m z.1 * sn c h n z.2 :=
    (continuous_const.mul ((csc a h m).comp continuous_fst)).mul ((snc c h n).comp continuous_snd)
  have r2 : Continuous fun z : ℝ × ℝ => sn a h m z.1 * (n * π / h * cs c h n z.2) :=
    ((snc a h m).comp continuous_fst).mul (continuous_const.mul ((csc c h n).comp continuous_snd))
  have r3 : Continuous fun z : ℝ × ℝ => sn a h m z.1 * sn c h n z.2 :=
    ((snc a h m).comp continuous_fst).mul ((snc c h n).comp continuous_snd)
  have i1 := ig (continuousOn_px hf1) r1
  have i2 := ig (continuousOn_py hf1) r2
  have i3 := ig (continuousOn_pxx hf) r3
  have i4 := ig (continuousOn_pyy hf) r3
  have x1 : ∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ((m * π / h * cs a h m z.1 * sn c h n z.2 : ℝ) : ℂ) * conj (px f z) =
      -∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ((sn a h m z.1 * sn c h n z.2 : ℝ) : ℂ) * conj (pxx f z) := by
    unfold IntegrableOn at i1 i3
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at i1 i3 ⊢
    rw [integral_prod_symm _ i1, integral_prod_symm _ i3, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hy0 : 0 < y := hc.trans hy.1
    have h1 := line_parts (a := a) hh (w := fun x : ℝ => conj (px f (x, y))) (w' := fun x : ℝ => conj (pxx f (x, y)))
      (fun x _ => (hasDerivAt_pxx hf hy0 x).star) (Complex.continuous_conj.comp_continuousOn
        ((continuousOn_pxx hf).comp (by fun_prop) fun x _ => hy0)) m
    have e1 : ∀ x : ℝ, ((m * π / h * cs a h m x * sn c h n y : ℝ) : ℂ) * conj (px f (x, y)) =
        (sn c h n y : ℂ) * (((m * π / h * cs a h m x : ℝ) : ℂ) * conj (px f (x, y))) := fun x => by push_cast; ring
    have e2 : ∀ x : ℝ, ((sn a h m x * sn c h n y : ℝ) : ℂ) * conj (pxx f (x, y)) =
        (sn c h n y : ℂ) * ((sn a h m x : ℂ) * conj (pxx f (x, y))) := fun x => by push_cast; ring
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul, h1, mul_neg]
  have x2 : ∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ((sn a h m z.1 * (n * π / h * cs c h n z.2) : ℝ) : ℂ) * conj (py f z) =
      -∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h), ((sn a h m z.1 * sn c h n z.2 : ℝ) : ℂ) * conj (pyy f z) := by
    unfold IntegrableOn at i2 i4
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at i2 i4 ⊢
    rw [integral_prod _ i2, integral_prod _ i4, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    have h1 := line_parts (a := c) hh (w := fun y : ℝ => conj (py f (x, y))) (w' := fun y : ℝ => conj (pyy f (x, y)))
      (fun y hy => (hasDerivAt_pyy hf (lt_of_lt_of_le hc hy.1) x).star) (Complex.continuous_conj.comp_continuousOn
        ((continuousOn_pyy hf).comp (by fun_prop) fun y hy => lt_of_lt_of_le hc hy.1)) n
    have e1 : ∀ y : ℝ, ((sn a h m x * (n * π / h * cs c h n y) : ℝ) : ℂ) * conj (py f (x, y)) =
        (sn a h m x : ℂ) * (((n * π / h * cs c h n y : ℝ) : ℂ) * conj (py f (x, y))) := fun y => by push_cast; ring
    have e2 : ∀ y : ℝ, ((sn a h m x * sn c h n y : ℝ) : ℂ) * conj (pyy f (x, y)) =
        (sn a h m x : ℂ) * ((sn c h n y : ℂ) * conj (pyy f (x, y))) := fun y => by push_cast; ring
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul, h1, mul_neg]
  rw [integral_add i1 i2, x1, x2, ← neg_add, ← integral_add i3 i4]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_add]; ring

end RH.GravityLaw.WeylLaw
