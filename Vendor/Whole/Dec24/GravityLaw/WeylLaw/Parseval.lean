import Mathlib

/-!
# Parseval for the cosines and for the sines of an interval

* `Pars μ w p`: `∫ |g|² dμ = ∑ₘ wₘ |∫ g pₘ dμ|²` for every `g` in `L²(μ)`.
* `pars_cos`, `pars_sin`: it holds on `(a, a + h)` for `cos(mπ(x − a)/h)` and for `sin(mπ(x − a)/h)`, with the weights
  `1/h, 2/h, 2/h, …`, from Mathlib's Parseval identity on the circle applied to the even and odd extensions.
* `by_parts`: `∫ u′ sin(mπ(x − a)/h) = −(mπ/h) ∫ u cos(mπ(x − a)/h)` for a continuous `u` with a derivative off a countable
  set.

On the proof path: the free eigenfunctions of a square of the grid in the upper bound of Weyl's law on the tile
(`RH.GravityLaw.WeylLaw.box_ineq`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set Real

open scoped ENNReal

/-- `∫ |g|² dμ = ∑ₘ wₘ |∫ g pₘ dμ|²` for every `g` in `L²(μ)`. -/
def Pars (μ : Measure ℝ) (w : ℕ → ℝ≥0∞) (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℂ, MemLp g 2 μ → ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ∑' m, w m * ‖∫ x, g x * (p m x : ℂ) ∂μ‖ₑ ^ 2

/-- The weights `1/h, 2/h, 2/h, …`. -/
noncomputable def wt (h : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 / h else 2 / h

/-- `cos(mπ(x − a)/h)`. -/
noncomputable def cs (a h : ℝ) (m : ℕ) (x : ℝ) : ℝ := cos (m * π / h * (x - a))

/-- `sin(mπ(x − a)/h)`. -/
noncomputable def sn (a h : ℝ) (m : ℕ) (x : ℝ) : ℝ := sin (m * π / h * (x - a))

theorem wt_nonneg {h : ℝ} (hh : 0 < h) (m : ℕ) : 0 ≤ wt h m := by
  unfold wt; split_ifs <;> positivity

theorem continuous_cs (a h : ℝ) (m : ℕ) : Continuous (cs a h m) := by unfold cs; fun_prop

theorem continuous_sn (a h : ℝ) (m : ℕ) : Continuous (sn a h m) := by unfold sn; fun_prop

theorem abs_cs_le (a h : ℝ) (m : ℕ) (x : ℝ) : |cs a h m x| ≤ 1 := abs_cos_le_one _

theorem abs_sn_le (a h : ℝ) (m : ℕ) (x : ℝ) : |sn a h m x| ≤ 1 := abs_sin_le_one _

section Reflect

variable {h : ℝ} {G : ℝ → ℂ} {ε : ℝ}

/-- The extension of `G`, supported on `(0, h]`, with parity `ε`. -/
def refl (G : ℝ → ℂ) (ε : ℝ) (x : ℝ) : ℂ := G x + ε * G (-x)

theorem memLp_refl (hG : MemLp G 2 volume) : MemLp (refl G ε) 2 volume := by
  have h1 : MemLp (fun x => G (-x)) 2 volume := hG.comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact hG.add (h1.const_mul (ε : ℂ))

theorem refl_support (hh : 0 < h) (hs : ∀ x, x ∉ Ioc 0 h → G x = 0) {x : ℝ} (hx : x ∉ Icc (-h) h) : refl G ε x = 0 := by
  have h1 : x ∉ Ioc 0 h := fun hc => hx ⟨by linarith [hc.1], hc.2⟩
  have h2 : -x ∉ Ioc 0 h := fun hc => hx ⟨by linarith [hc.2], by linarith [hc.1]⟩
  simp [refl, hs _ h1, hs _ h2]

theorem int_refl (hh : 0 < h) (hs : ∀ x, x ∉ Ioc 0 h → G x = 0) (φ : ℝ → ℂ) :
    ∫ x in (-h)..h, φ x * refl G ε x = ∫ x, φ x * refl G ε x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [refl_support hh hs hx, mul_zero]

theorem memLp_one (hG : MemLp G 2 volume) (hs : ∀ x, x ∉ Ioc 0 h → G x = 0) : Integrable G := by
  have h1 : IntegrableOn G (Ioc 0 h) := by
    have := hG.restrict (Ioc 0 h)
    exact this.integrable (by norm_num)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra hc
  exact hx (hs x hc)

theorem norm_refl_sq (hs : ∀ x, x ∉ Ioc 0 h → G x = 0) (hε : ε ^ 2 = 1) (x : ℝ) :
    ‖refl G ε x‖ ^ 2 = ‖G x‖ ^ 2 + ‖G (-x)‖ ^ 2 := by
  have he : |ε| = 1 := by
    have h1 := sq_abs ε
    rw [hε] at h1
    nlinarith [abs_nonneg ε]
  by_cases hx : 0 < x
  · have : G (-x) = 0 := hs _ fun hc => by linarith [hc.1]
    simp [refl, this]
  · have : G x = 0 := hs _ fun hc => hx hc.1
    simp [refl, this, he]

theorem hasSum_refl (hh : 0 < h) (hG : MemLp G 2 volume) (hs : ∀ x, x ∉ Ioc 0 h → G x = 0) (hε : ε ^ 2 = 1) :
    HasSum (fun n : ℤ => ‖(1 / (2 * h) : ℝ) • ∫ x, (Complex.exp (-(n * π / h * x : ℝ) * Complex.I) +
      ε * Complex.exp ((n * π / h * x : ℝ) * Complex.I)) * G x‖ ^ 2) (1 / h * ∫ x, ‖G x‖ ^ 2) := by
  have hlt : -h < h := by linarith
  have hi := memLp_one hG hs
  have key := hasSum_sq_fourierCoeffOn hlt ((memLp_refl (ε := ε) hG).restrict (Ioc (-h) h))
  have e1 : (h - -h)⁻¹ • ∫ x in (-h)..h, ‖refl G ε x‖ ^ 2 = 1 / h * ∫ x, ‖G x‖ ^ 2 := by
    have h1 : ∫ x in (-h)..h, ‖refl G ε x‖ ^ 2 = ∫ x, ‖refl G ε x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [refl_support hh hs hx]; simp
    have hsq : Integrable fun x => ‖G x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hG.1).1 hG
    rw [h1]
    simp_rw [norm_refl_sq hs hε]
    rw [integral_add hsq (hsq.comp_neg), integral_neg_eq_self (fun x => ‖G x‖ ^ 2), smul_eq_mul]
    field_simp
    ring
  rw [e1] at key
  refine key.congr_fun fun n => ?_
  congr 2
  rw [fourierCoeffOn_eq_integral]
  have hc : (1 / (h - -h) : ℝ) = 1 / (2 * h) := by ring
  rw [hc]
  congr 1
  simp only [smul_eq_mul]
  rw [int_refl hh hs]
  have hexp : ∀ x : ℝ, (fourier (-n) (x : AddCircle (h - -h)) : ℂ) = Complex.exp (-(n * π / h * x : ℝ) * Complex.I) := by
    intro x
    rw [fourier_coe_apply]
    congr 1
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
    ring
  simp_rw [hexp]
  have hb : ∀ c : ℝ, Integrable fun x : ℝ => Complex.exp ((c * x : ℝ) * Complex.I) * G x := fun c =>
    hi.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  have hb1 : Integrable fun x : ℝ => Complex.exp (-(n * π / h * x : ℝ) * Complex.I) * G x := by
    refine (hb (-(n * π / h))).congr (ae_of_all _ fun x => ?_)
    simp only; congr 2; push_cast; ring
  have hb2 : Integrable fun x : ℝ => (ε : ℂ) * (Complex.exp ((n * π / h * x : ℝ) * Complex.I) * G x) :=
    (hb (n * π / h)).const_mul _
  have hb3 : Integrable fun x : ℝ => (ε : ℂ) * (Complex.exp (-(n * π / h * x : ℝ) * Complex.I) * G (-x)) := by
    refine hb2.comp_neg.congr (ae_of_all _ fun x => ?_)
    simp only; congr 3; push_cast; ring
  have e2 : ∫ x, Complex.exp (-(n * π / h * x : ℝ) * Complex.I) * refl G ε x =
      (∫ x, Complex.exp (-(n * π / h * x : ℝ) * Complex.I) * G x) +
        ∫ x : ℝ, (ε : ℂ) * (Complex.exp (-(n * π / h * x : ℝ) * Complex.I) * G (-x)) := by
    rw [← integral_add hb1 hb3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [refl]; ring
  have e3 : ∫ x : ℝ, (ε : ℂ) * (Complex.exp (-(n * π / h * x : ℝ) * Complex.I) * G (-x)) =
      ∫ x : ℝ, (ε : ℂ) * (Complex.exp ((n * π / h * x : ℝ) * Complex.I) * G x) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [neg_neg]; congr 3; push_cast; ring
  rw [e2, e3, ← integral_add hb1 hb2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; ring

end Reflect

/-- From a sum over `ℤ` with `|c₋ₙ| = |cₙ|` to the weighted sum over `ℕ`, in `[0, ∞]`. -/
theorem weighted_sum {h A : ℝ} (hh : 0 < h) {C : ℤ → ℂ} (hC : ∀ n, ‖C (-n)‖ = ‖C n‖)
    (hs : HasSum (fun n : ℤ => ‖(1 / h : ℝ) • C n‖ ^ 2) (1 / h * A)) :
    ENNReal.ofReal A = ∑' m : ℕ, ENNReal.ofReal (wt h m) * ‖C m‖ₑ ^ 2 := by
  have h1 := hs.nat_add_neg
  have h0 : HasSum (fun m : ℕ => if m = 0 then ‖(1 / h : ℝ) • C 0‖ ^ 2 else 0) (‖(1 / h : ℝ) • C 0‖ ^ 2) := by
    simpa using hasSum_ite_eq (0 : ℕ) (‖(1 / h : ℝ) • C 0‖ ^ 2)
  have h2 := (h1.sub h0).mul_left h
  have h3 : HasSum (fun m : ℕ => wt h m * ‖C m‖ ^ 2) A := by
    rw [show h * (1 / h * A + ‖(1 / h : ℝ) • C 0‖ ^ 2 - ‖(1 / h : ℝ) • C 0‖ ^ 2) = A by field_simp; ring] at h2
    refine h2.congr_fun fun m => ?_
    simp only [norm_smul, hC, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hh), wt]
    split_ifs with hm
    · subst hm; simp only [Nat.cast_zero]; field_simp; ring
    · field_simp; ring
  rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (wt_nonneg hh m) (by positivity)) h3.summable]
  refine tsum_congr fun m => ?_
  rw [ENNReal.ofReal_mul (wt_nonneg hh m), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem pars_aux {a h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : ε ^ 2 = 1) (T : ℤ → ℝ → ℝ) (c : ℂ)
    (hc : ‖c‖ = 1) (hT : ∀ (n : ℤ) (x : ℝ), Complex.exp (-(n * π / h * x : ℝ) * Complex.I) +
      ε * Complex.exp ((n * π / h * x : ℝ) * Complex.I) = 2 * c * T n x)
    (hneg : ∀ n x, T (-n) x = ε * T n x) (p : ℕ → ℝ → ℝ) (hp : ∀ m x, p m x = T m (x - a)) :
    Pars (volume.restrict (Ioo a (a + h))) (fun m => ENNReal.ofReal (wt h m)) p := by
  intro g hg
  have he : |ε| = 1 := by
    have h1 := sq_abs ε
    rw [hε] at h1
    nlinarith [abs_nonneg ε]
  let G : ℝ → ℂ := (Ioc 0 h).indicator fun x => g (x + a)
  have hpre : (fun x : ℝ => x + a) ⁻¹' Ioo a (a + h) = Ioo 0 h := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have mp : MeasurePreserving (fun x : ℝ => x + a) (volume.restrict (Ioo 0 h)) (volume.restrict (Ioo a (a + h))) := by
    have := (measurePreserving_add_right volume a).restrict_preimage (measurableSet_Ioo (a := a) (b := a + h))
    rwa [hpre] at this
  have hemb : MeasurableEmbedding fun x : ℝ => x + a := measurableEmbedding_addRight a
  have hG : MemLp G 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
    exact hg.comp_measurePreserving mp
  have hs : ∀ x, x ∉ Ioc 0 h → G x = 0 := fun x hx => indicator_of_notMem hx _
  have key := hasSum_refl hh hG hs hε
  have hswap : ∀ φ : ℝ → ℂ, ∫ x, φ x * G x = ∫ x in Ioo a (a + h), φ (x - a) * g x := by
    intro φ
    rw [← mp.integral_comp hemb, restrict_Ioo_eq_restrict_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioc 0 h
    · simp only [G]; rw [indicator_of_mem hx, indicator_of_mem hx]; simp
    · simp only [G]; rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have e : (fun n : ℤ => ‖(1 / (2 * h) : ℝ) • ∫ x, (Complex.exp (-(n * π / h * x : ℝ) * Complex.I) +
      ε * Complex.exp ((n * π / h * x : ℝ) * Complex.I)) * G x‖ ^ 2) =
      fun n : ℤ => ‖(1 / h : ℝ) • (c * ∫ x, (T n x : ℂ) * G x)‖ ^ 2 := by
    funext n
    congr 2
    simp_rw [hT, mul_assoc, integral_const_mul]
    simp only [Complex.real_smul]
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
  rw [e] at key
  have hfin := weighted_sum hh (C := fun n : ℤ => c * ∫ x, (T n x : ℂ) * G x) (fun n => by
    simp_rw [hneg, Complex.ofReal_mul, mul_assoc, integral_const_mul]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, he, one_mul]) key
  have hl : ENNReal.ofReal (∫ x, ‖G x‖ ^ 2) = ∫⁻ x in Ioo a (a + h), ‖g x‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hG.1).1 hG)
      (ae_of_all _ fun x => by positivity), ← mp.lintegral_comp_emb hemb, restrict_Ioo_eq_restrict_Ioc,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    by_cases hx : x ∈ Ioc 0 h
    · simp only [G]; rw [indicator_of_mem hx, indicator_of_mem hx]
    · simp only [G]; rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [← hl, hfin]
  refine tsum_congr fun m => ?_
  congr 2
  rw [enorm_mul, ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul, hswap]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hp, mul_comm]

/-- **Parseval for the cosines of `(a, a + h)`.** -/
theorem pars_cos {a h : ℝ} (hh : 0 < h) :
    Pars (volume.restrict (Ioo a (a + h))) (fun m => ENNReal.ofReal (wt h m)) (cs a h) := by
  refine pars_aux hh (ε := 1) (by norm_num) (fun n x => cos (n * π / h * x)) 1 (by simp)
    (fun n x => ?_) (fun n x => ?_) _ fun m x => ?_
  · rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring
  · rw [one_mul, ← cos_neg]; congr 1; push_cast; ring
  · simp [cs]

/-- **Parseval for the sines of `(a, a + h)`.** -/
theorem pars_sin {a h : ℝ} (hh : 0 < h) :
    Pars (volume.restrict (Ioo a (a + h))) (fun m => ENNReal.ofReal (wt h m)) (sn a h) := by
  refine pars_aux hh (ε := -1) (by norm_num) (fun n x => sin (n * π / h * x)) (-Complex.I)
    (by simp) (fun n x => ?_) (fun n x => ?_) _ fun m x => ?_
  · rw [Complex.ofReal_sin, Complex.sin]; push_cast
    linear_combination (Complex.exp (-(n * π / h * x) * Complex.I) - Complex.exp (n * π / h * x * Complex.I)) *
      Complex.I_sq
  · rw [neg_one_mul, ← sin_neg]; congr 1; push_cast; ring
  · simp [sn]

/-- **By parts against a sine**: `∫ u′ sin(mπ(x − a)/h) = −(mπ/h) ∫ u cos(mπ(x − a)/h)` on `(a, a + h)`, for `u` continuous
with derivative `u′` off a countable set. -/
theorem by_parts {a h : ℝ} (hh : 0 < h) {u u' : ℝ → ℂ} {s : Set ℝ} (hs : s.Countable)
    (hu : ContinuousOn u (Icc a (a + h))) (hd : ∀ x ∈ Ioo a (a + h) \ s, HasDerivAt u (u' x) x)
    (hi : IntegrableOn u' (Ioo a (a + h))) (m : ℕ) :
    ∫ x in Ioo a (a + h), u' x * (sn a h m x : ℂ) = -((m * π / h : ℝ) : ℂ) * ∫ x in Ioo a (a + h), u x * (cs a h m x : ℂ) := by
  have hle : a ≤ a + h := by linarith
  have hsd : ∀ x, HasDerivAt (fun x => (sn a h m x : ℂ)) ((m * π / h * cs a h m x : ℝ) : ℂ) x := fun x => by
    refine HasDerivAt.ofReal_comp ?_
    have h1 : HasDerivAt (fun x => m * π / h * (x - a)) (m * π / h) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (m * π / h)
    have h2 := (hasDerivAt_sin (m * π / h * (x - a))).comp x h1
    refine h2.congr_deriv ?_
    unfold cs; ring
  have hsc : Continuous fun x => (sn a h m x : ℂ) := Complex.continuous_ofReal.comp (continuous_sn a h m)
  have hcc : Continuous fun x => (cs a h m x : ℂ) := Complex.continuous_ofReal.comp (continuous_cs a h m)
  have i1 : IntegrableOn (fun x => u' x * (sn a h m x : ℂ)) (Ioo a (a + h)) :=
    hi.mul_bdd (c := 1) hsc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Complex.norm_real]; exact abs_sn_le a h m x)
  have i2 : IntegrableOn (fun x => u x * ((m * π / h * cs a h m x : ℝ) : ℂ)) (Ioo a (a + h)) :=
    ((hu.mul (by unfold cs; fun_prop)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => u x * (sn a h m x : ℂ))
    (fun x => u' x * (sn a h m x : ℂ) + u x * ((m * π / h * cs a h m x : ℝ) : ℂ)) hle hs
    (hu.mul hsc.continuousOn) (fun x hx => (hd x hx).mul (hsd x)) (by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact i1.add i2)
  have z1 : sn a h m (a + h) = 0 := by
    unfold sn
    rw [show m * π / h * (a + h - a) = m * π by field_simp; ring, sin_nat_mul_pi]
  have z0 : sn a h m a = 0 := by simp [sn]
  rw [z1, z0, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, integral_add i1 i2] at key
  have e : ∫ x in Ioo a (a + h), u x * ((m * π / h * cs a h m x : ℝ) : ℂ) =
      ((m * π / h : ℝ) : ℂ) * ∫ x in Ioo a (a + h), u x * (cs a h m x : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only; push_cast; ring
  rw [e] at key
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at key
  linear_combination key

end RH.GravityLaw.WeylLaw
