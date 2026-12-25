import Vendor.Whole.Dec25.SymSqEntire.Shimura.UnfoldDomain
import Vendor.Whole.Dec22.HartnollAdelic.RankinAverage
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# The sizes in Shimura's integral: `θ` near the real line and `ψ(4z)` at the cusps of `Γ₀(4)`

* `norm_theta_le`: `|θ(z)| ≤ C (1 + y^{−1/2})`;
* `norm_psi_le`: `|ψ(w)| ≤ D e^{−2 Im w}` on all of `ℍ`;
* `norm_psi_four_le`: `|ψ(4z)| ≤ D e^{−(y + 1/y)/8}` on `F4`: `ψ(4z)` decays at every cusp of `Γ₀(4)`. High up this is
  `norm_psi_le`; at the cusps `0, ±½` one of `−1/(4z)`, `−1/(4z ∓ 2)` is at height at least `1/(8y)`;
* `rpow_le_exp`: every power of `y` is `≤ K e^{(y + 1/y)/32}`;
* `integrable_strip`: `ψ(4z) θ̄(z) y^{u+1/2}` is integrable on the strip `0 < x < 1` for `Re u > 1`.

**Used by name.** `RH.BilliardBound.HeckeWave.cusp_decay`, `HeckeWave.bounded`
(`Vendor/Whole/Dec22/HartnollAdelic/RankinAverage.lean`); Mathlib's `Real.tsum_exp_neg_mul_int_sq` (Poisson summation for
the Gaussian). **New**: the bounds at the cusps of `Γ₀(4)`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

open MeasureTheory Set RH.BilliardBound

open scoped MatrixGroups

/-! ## Theta -/

/-- `∑_n e^{−π a n²}`. -/
noncomputable def gaussS (a : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)

theorem norm_term (n : ℤ) (τ : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ)‖ = Real.exp (-Real.pi * τ.im * (n : ℝ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ = ((Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp
  ring

theorem summable_sq {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ) := by
  have h := (summable_jacobiTheta₂_term_iff 0 τ).2 hτ
  simpa [jacobiTheta₂_term] using h

theorem summable_gaussS {a : ℝ} (ha : 0 < a) : Summable fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  have h := (summable_sq (τ := (a : ℂ) * Complex.I) (by simpa using ha)).norm
  simp only [norm_term] at h
  simpa using h

theorem gaussS_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : gaussS b ≤ gaussS a := by
  refine (summable_gaussS (ha.trans_le hab)).tsum_le_tsum (fun n => ?_) (summable_gaussS ha)
  refine Real.exp_le_exp.2 ?_
  have : Real.pi * a * (n : ℝ) ^ 2 ≤ Real.pi * b * (n : ℝ) ^ 2 := by gcongr
  linarith

theorem gaussS_nonneg (a : ℝ) : 0 ≤ gaussS a := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem gaussS_le {a : ℝ} (ha : 0 < a) : gaussS a ≤ gaussS 1 * (1 + a ^ (-(1 / 2) : ℝ)) := by
  have h1 := gaussS_nonneg 1
  have hp : 0 ≤ a ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ha.le _
  rcases le_total 1 a with h | h
  · have := gaussS_anti one_pos h
    nlinarith
  · have e : gaussS a = a ^ (-(1 / 2) : ℝ) * gaussS (1 / a) := by
      have := Real.tsum_exp_neg_mul_int_sq ha
      rw [gaussS, this, Real.rpow_neg ha.le, one_div, gaussS]
      congr 1
      refine tsum_congr fun n => ?_
      congr 1
      ring
    have h2 := gaussS_anti one_pos ((one_le_div ha).2 h)
    rw [e]
    nlinarith

theorem norm_theta_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → ‖theta z‖ ≤ C * (1 + z.im ^ (-(1 / 2) : ℝ)) := by
  refine ⟨gaussS 1, gaussS_nonneg 1, fun z hz => ?_⟩
  have him : (2 * z).im = 2 * z.im := by simp
  have h2 : 0 < (2 * z).im := by rw [him]; linarith
  have h1 : ‖theta z‖ ≤ gaussS (2 * z.im) := by
    rw [theta, jacobiTheta]
    refine (norm_tsum_le_tsum_norm (summable_sq h2).norm).trans (le_of_eq ?_)
    rw [gaussS]
    refine tsum_congr fun n => ?_
    rw [norm_term, him]
  have h3 := gaussS_anti hz (by linarith : z.im ≤ 2 * z.im)
  exact h1.trans (h3.trans (gaussS_le hz))

theorem continuousOn_theta : ContinuousOn theta upper := by
  intro z hz
  have h2 : 0 < (2 * z).im := by simpa using (show 0 < z.im from hz)
  exact ((continuousAt_jacobiTheta h2).comp (f := fun z : ℂ => 2 * z) (by fun_prop)).continuousWithinAt

/-! ## The wave -/

section wave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

theorem norm_psi_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, 0 < w.im → ‖ψ w‖ ≤ D * Real.exp (-2 * w.im) := by
  obtain ⟨D, hD0, hD⟩ := h.cusp_decay
  obtain ⟨B, hB0, hB⟩ := h.bounded
  refine ⟨D + B * Real.exp 2, by positivity, fun w hw => ?_⟩
  have he := Real.exp_pos (-2 * w.im)
  rcases le_total 1 w.im with h1 | h1
  · have a := hD w.re w.im h1
    rw [Complex.re_add_im] at a
    have b : √w.im * Real.exp (-Real.pi * w.im) ≤ Real.exp (-2 * w.im) := by
      have c : √w.im ≤ Real.exp w.im := by
        have : √w.im ≤ w.im := Real.sqrt_le_iff.2 ⟨hw.le, by nlinarith⟩
        linarith [Real.add_one_le_exp w.im]
      calc √w.im * Real.exp (-Real.pi * w.im) ≤ Real.exp w.im * Real.exp (-Real.pi * w.im) := by gcongr
        _ = Real.exp (w.im + -Real.pi * w.im) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    calc ‖ψ w‖ ≤ D * (√w.im * Real.exp (-Real.pi * w.im)) := a
      _ ≤ D * Real.exp (-2 * w.im) := by gcongr
      _ ≤ _ := by gcongr; linarith [mul_nonneg hB0 (Real.exp_pos 2).le]
  · have a := hB ⟨w, hw⟩
    have b : 1 ≤ Real.exp 2 * Real.exp (-2 * w.im) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖ψ w‖ ≤ B := a
      _ ≤ B * (Real.exp 2 * Real.exp (-2 * w.im)) := le_mul_of_one_le_right hB0 b
      _ = B * Real.exp 2 * Real.exp (-2 * w.im) := by ring
      _ ≤ _ := by gcongr; linarith

/-- `ψ(w) = ψ(−1/(w − t))`. -/
theorem psi_flip (t : ℤ) {w : ℂ} (hw : 0 < w.im) :
    ψ w = ψ (-1 / (w - t)) ∧ (-1 / (w - t)).im = w.im / ((w.re - t) ^ 2 + w.im ^ 2) := by
  let g : SL(2, ℤ) := ⟨!![0, -1; 1, -t], by simp [Matrix.det_fin_two]⟩
  have e := coe_sl g ⟨w, hw⟩
  have i := im_sl g ⟨w, hw⟩
  have e' : ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = -1 / (w - t) := by
    rw [e]; simp [g, sub_eq_add_neg]
  constructor
  · rw [← e', h.inv g ⟨w, hw⟩]
  · rw [← e']
    change (g • (⟨w, hw⟩ : UpperHalfPlane)).im = _
    rw [i]
    have : Complex.normSq (((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ)) = (w.re - t) ^ 2 + w.im ^ 2 := by
      simp [g, Complex.normSq_apply]; ring
    exact congrArg (fun r => w.im / r) this

/-- **`ψ(4z)` decays at every cusp of `Γ₀(4)`.** -/
theorem norm_psi_four_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ F4, ‖ψ (4 * z)‖ ≤ D * Real.exp (-(1 / 8) * (z.im + 1 / z.im)) := by
  obtain ⟨D, hD0, hD⟩ := norm_psi_le h
  refine ⟨D * Real.exp (1 / 2), by positivity, fun z hz => ?_⟩
  obtain ⟨hy, hx, h1, h2⟩ := hz
  rw [normSq_sub] at h1
  rw [normSq_add] at h2
  have him : (4 * z).im = 4 * z.im := by simp
  have hre : (4 * z).re = 4 * z.re := by simp
  have hw : 0 < (4 * z).im := by rw [him]; linarith
  suffices H : ∃ v : ℂ, 0 < v.im ∧ ψ (4 * z) = ψ v ∧ 1 / 8 * (z.im + 1 / z.im) ≤ 2 * v.im + 1 / 2 by
    obtain ⟨v, hv, e, hle⟩ := H
    rw [e]
    refine (hD v hv).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  rcases le_total (1 / 4) z.im with hb | hb
  · refine ⟨4 * z, hw, rfl, ?_⟩
    have : 1 / z.im ≤ 4 := by rw [div_le_iff₀ hy]; linarith
    rw [him]; linarith
  · -- near the cusps `0`, `±½`
    have key : ∀ t : ℤ, |4 * z.re - t| ≤ 1 → 1 ≤ (|4 * z.re - t| - 1) ^ 2 + (4 * z.im) ^ 2 →
        ∃ v : ℂ, 0 < v.im ∧ ψ (4 * z) = ψ v ∧ 1 / 8 * (z.im + 1 / z.im) ≤ 2 * v.im + 1 / 2 := by
      intro t h3 h4
      obtain ⟨e1, e2⟩ := psi_flip h t hw
      rw [him, hre] at e2
      set a := |4 * z.re - t| with ha
      have ha0 : 0 ≤ a := abs_nonneg _
      have hsq : (4 * z.re - t) ^ 2 = a ^ 2 := (sq_abs _).symm
      have hY : (4 * z.im) ^ 2 ≤ 1 := by nlinarith
      have h5 : a ≤ (4 * z.im) ^ 2 := by nlinarith
      have h6 : a ^ 2 ≤ (4 * z.im) ^ 2 := by nlinarith
      have hlow : 1 / (8 * z.im) ≤ (-1 / (4 * z - t)).im := by
        rw [e2, hsq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine ⟨-1 / (4 * z - t), lt_of_lt_of_le (by positivity) hlow, e1, ?_⟩
      have e8 : 1 / (8 * z.im) = 1 / 8 * (1 / z.im) := by ring
      have : 0 < 1 / z.im := by positivity
      rw [e8] at hlow
      linarith
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rcases le_total (4 * z.re) (-1) with h3 | h3
    · refine key (-2) ?_ ?_
      · rw [abs_le]; constructor <;> push_cast <;> linarith
      · rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; nlinarith
    · rcases le_total (4 * z.re) 1 with h4 | h4
      · refine key 0 ?_ ?_
        · rw [abs_le]; constructor <;> push_cast <;> linarith
        · rcases abs_cases (4 * z.re - ((0 : ℤ) : ℝ)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> push_cast <;> nlinarith
      · refine key 2 ?_ ?_
        · rw [abs_le]; constructor <;> push_cast <;> linarith
        · rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; nlinarith

end wave

/-! ## Powers against the decay -/

theorem rpow_le_exp (B : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 < y → y ^ B ≤ K * Real.exp (1 / 32 * (y + 1 / y)) := by
  set δ : ℝ := 1 / (32 * (|B| + 1)) with hδ
  have hB := abs_nonneg B
  have hδ0 : 0 < δ := by positivity
  refine ⟨Real.exp (|B| * -Real.log δ), (Real.exp_pos _).le, fun y hy => ?_⟩
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have l : ∀ x : ℝ, 0 < x → Real.log x ≤ δ * x - Real.log δ := fun x hx => by
    have := Real.log_le_sub_one_of_pos (mul_pos hδ0 hx)
    rw [Real.log_mul hδ0.ne' hx.ne'] at this
    linarith
  have l1 := l y hy
  have l2 := l (1 / y) (by positivity)
  rw [one_div, Real.log_inv, ← one_div] at l2
  have p1 : 0 < δ * y := by positivity
  have p2 : 0 < δ * (1 / y) := by positivity
  have l3 : |Real.log y| ≤ δ * (y + 1 / y) - Real.log δ := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have l4 : |B| * δ ≤ 1 / 32 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hW : 0 < y + 1 / y := by positivity
  calc Real.log y * B ≤ |Real.log y * B| := le_abs_self _
    _ = |B| * |Real.log y| := by rw [abs_mul, mul_comm]
    _ ≤ |B| * (δ * (y + 1 / y) - Real.log δ) := by gcongr
    _ = |B| * δ * (y + 1 / y) + |B| * -Real.log δ := by ring
    _ ≤ 1 / 32 * (y + 1 / y) + |B| * -Real.log δ := by gcongr
    _ = _ := by ring

theorem toC_im (p : ℝ × ℝ) : (toC p).im = p.2 := by simp [toC]

theorem toC_re (p : ℝ × ℝ) : (toC p).re = p.1 := by simp [toC]

theorem continuous_toC : Continuous toC := by unfold toC; fun_prop

/-- A function of `y` integrable on `y > 0` is integrable on `s × (0, ∞)` for `s` of finite length. -/
theorem integrableOn_snd {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {t : Set ℝ} (ht : volume t ≠ ⊤) :
    IntegrableOn (fun p : ℝ × ℝ => g p.2) (t ×ˢ Ioi 0) := by
  have : IsFiniteMeasure (volume.restrict t) := ⟨by simpa using ht.lt_top⟩
  have h := (integrable_const (μ := volume.restrict t) (1 : ℝ)).mul_prod hg
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  simp only [one_mul] at h
  exact h

/-- The integrand of the unfolded integral. -/
noncomputable def stripFun (ψ : ℂ → ℂ) (u : ℂ) (p : ℝ × ℝ) : ℂ :=
  ψ (4 * toC p) * (starRingEnd ℂ) (theta (toC p)) * ((p.2 : ℂ) ^ (u + 1 / 2))

theorem continuousOn_psiTheta {ψ : ℂ → ℂ} (hc : ContinuousOn ψ upper) :
    ContinuousOn (fun p : ℝ × ℝ => ψ (4 * toC p) * (starRingEnd ℂ) (theta (toC p))) {p | 0 < p.2} := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => ψ (4 * toC p)) {p | 0 < p.2} :=
    hc.comp (continuous_const.mul continuous_toC).continuousOn fun p (hp : 0 < p.2) => by
      show 0 < (4 * toC p).im
      simpa [toC_im] using hp
  have h2 : ContinuousOn (fun p : ℝ × ℝ => theta (toC p)) {p | 0 < p.2} :=
    continuousOn_theta.comp continuous_toC.continuousOn fun p (hp : 0 < p.2) => by
      show 0 < (toC p).im
      rwa [toC_im]
  exact h1.mul (Complex.continuous_conj.comp_continuousOn h2)

theorem integrable_strip {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {u : ℂ} (hu : 1 < u.re) :
    IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • stripFun ψ u p) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  obtain ⟨D, hD0, hD⟩ := norm_psi_le h
  obtain ⟨C, hC0, hC⟩ := norm_theta_le
  have hms : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioo.prod measurableSet_Ioi
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => hp.2
  have gi : ∀ r : ℝ, -1 < r → IntegrableOn (fun y : ℝ => y ^ r * Real.exp (-8 * y)) (Ioi 0) := fun r hr => by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := r) (p := 1) (b := 8) hr one_pos (by norm_num)
    simpa using this
  have hg : IntegrableOn (fun y : ℝ => D * C * (y ^ (u.re - 3 / 2) * Real.exp (-8 * y) +
      y ^ (u.re - 2) * Real.exp (-8 * y))) (Ioi 0) :=
    ((gi _ (by linarith)).add (gi _ (by linarith))).const_mul _
  refine Integrable.mono' (integrableOn_snd hg (t := Ioo (0 : ℝ) 1) (by simp)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ hms
    refine ContinuousOn.smul (f := fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹) (g := stripFun ψ u) ?_
      (ContinuousOn.mul (g := fun p : ℝ × ℝ => (p.2 : ℂ) ^ (u + 1 / 2)) ((continuousOn_psiTheta (h.smooth 0).continuousOn).mono hsub) ?_)
    · exact ((continuous_snd.pow 2).continuousOn).inv₀ fun p hp => pow_ne_zero 2 (ne_of_gt hp.2)
    · intro p hp
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) p := by fun_prop
      exact h1.cpow continuousAt_const (Or.inl (by simpa using hp.2))
  · refine (ae_restrict_iff' hms).2 (ae_of_all _ fun p hp => ?_)
    have hy : 0 < p.2 := hp.2
    have a := hD (4 * toC p) (by simpa [toC_im] using hy)
    have b := hC (toC p) (by rwa [toC_im])
    have e4 : (4 * toC p).im = 4 * p.2 := by simp [toC_im]
    rw [e4, show -2 * (4 * p.2) = -8 * p.2 by ring] at a
    rw [toC_im] at b
    rw [norm_smul, stripFun, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_inv,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < p.2 ^ 2)]
    have hr : (u + 1 / 2).re = u.re + 1 / 2 := by simp
    rw [hr]
    have e1 : (p.2 ^ 2)⁻¹ * p.2 ^ (u.re + 1 / 2) = p.2 ^ (u.re - 3 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]; congr 1; push_cast; ring
    have e2 : p.2 ^ (u.re - 3 / 2) * p.2 ^ (-(1 / 2) : ℝ) = p.2 ^ (u.re - 2) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    calc (p.2 ^ 2)⁻¹ * (‖ψ (4 * toC p)‖ * ‖theta (toC p)‖ * p.2 ^ (u.re + 1 / 2))
        ≤ (p.2 ^ 2)⁻¹ * (D * Real.exp (-8 * p.2) * (C * (1 + p.2 ^ (-(1 / 2) : ℝ))) * p.2 ^ (u.re + 1 / 2)) := by
          gcongr
      _ = D * C * Real.exp (-8 * p.2) * (((p.2 ^ 2)⁻¹ * p.2 ^ (u.re + 1 / 2)) * (1 + p.2 ^ (-(1 / 2) : ℝ))) := by ring
      _ = _ := by rw [e1, mul_add, mul_one, e2]; ring

end RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.Unfold.norm_psi_four_le
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.Unfold.integrable_strip
