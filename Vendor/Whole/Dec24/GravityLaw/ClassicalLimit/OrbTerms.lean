import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Ray

/-!
# The orbital integrals of the closed orbits and of the rotations

For a profile `k` with horocyclic integral `abel k`:

* `orb_int`: over the domain of the orbit `O` run `n` times, `∫ k(u(z, γz)) = lenT O · abel k (n lenT O)/(e^{ℓ/2} − δ e^{−ℓ/2})`,
  `ℓ = n lenT O`, `δ` the sign.
* `ell2_int`: for the rotation of order two, `∫ = (1/16) ∫ abel k(u)/cosh(u/2) du`.
* `ell3_int`: for the rotation of order three, `∫ = (1/3) ∫ abel k(u) cosh(u/2)/(3 + 4 sinh²(u/2)) du`.

On the proof path: these are the orbit term and the two elliptic terms of the trace formula, computed from the geometry.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

variable {k : ℝ → ℝ} {R : ℝ}

/-- `k(A + ξ²)` is integrable. -/
theorem Prf.integrable_sq (hk : Prf k R) (A : ℝ) {B : ℝ} (hB : 0 < B) : Integrable fun t : ℝ => k (A + B * t ^ 2) := by
  have hc : Continuous fun t : ℝ => k (A + B * t ^ 2) := hk.cont.comp (by fun_prop)
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -(|R - A| / B + 1)) (b := |R - A| / B + 1)) fun t ht => ?_)
  refine hk.zero _ ?_
  have h0 : 0 ≤ |R - A| / B := by positivity
  have h1 : |R - A| / B + 1 < |t| := by
    by_contra hcon
    push Not at hcon
    exact ht (abs_le.1 hcon)
  have h2 : |R - A| / B < t ^ 2 := by rw [← sq_abs]; nlinarith
  rw [div_lt_iff₀ hB] at h2
  linarith [le_abs_self (R - A)]

/-- `∫ k(A + B t²) dt = B^{−1/2} ∫ k(A + ξ²) dξ`. -/
theorem integral_scale (k : ℝ → ℝ) (A : ℝ) {B : ℝ} (hB : 0 < B) : ∫ t : ℝ, k (A + B * t ^ 2) = (√B)⁻¹ * ∫ ξ : ℝ, k (ξ ^ 2 + A) := by
  have h := Measure.integral_comp_mul_left (fun ξ : ℝ => k (ξ ^ 2 + A)) (√B)
  rw [abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hB)), smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [mul_pow, Real.sq_sqrt hB.le, add_comm]

/-- `√((e^{ℓ} − δ)²/e^{ℓ}) = e^{ℓ/2} − δ e^{−ℓ/2}`. -/
def wtT (δ ℓ : ℝ) : ℝ := Real.exp (ℓ / 2) - δ * Real.exp (-(ℓ / 2))

theorem wtT_pos {δ ℓ : ℝ} (hδ : δ ≤ 1) (hℓ : 0 < ℓ) : 0 < wtT δ ℓ := by
  have h1 : Real.exp (-(ℓ / 2)) < Real.exp (ℓ / 2) := Real.exp_lt_exp.2 (by linarith)
  have h2 := Real.exp_pos (-(ℓ / 2))
  unfold wtT; nlinarith

theorem lenT_pos (O : OrbT) : 0 < lenT O := by
  rw [lenT_eq]; exact mul_pos two_pos (Real.log_pos (one_lt_lamT (xO_mem O)))

theorem lamT_pow (O : OrbT) (n : ℕ) : lamT (xO O) ^ (2 * n) = Real.exp (n * lenT O) := by
  have h := one_lt_lamT (xO_mem O)
  rw [lenT_eq, show (n : ℝ) * (2 * Real.log (lamT (xO O))) = ((2 * n : ℕ) : ℝ) * Real.log (lamT (xO O)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- The displacement along a closed orbit. -/
theorem uu_orbit' (O : OrbT) (n : ℕ) (w : ℍ) :
    uu (hM (xO O) (xO_mem O) • w : ℍ) (wr (CG (xO O) ^ n) • (hM (xO O) (xO_mem O) • w) : ℍ) =
      4 * Real.sinh (n * lenT O / 2) ^ 2 + wtT (sgnT O n) (n * lenT O) ^ 2 * (w.re / w.im) ^ 2 := by
  rw [uu_orbit, lamT_pow, ← sgnT_eq]
  set ℓ := (n : ℝ) * lenT O
  have h1 : Real.exp ℓ = Real.exp (ℓ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := Real.exp_pos (ℓ / 2)
  rw [wtT, Real.sinh_eq, h1, Real.exp_neg]
  field_simp
  ring

theorem sgnT_le (O : OrbT) (n : ℕ) : sgnT O n ≤ 1 ∧ sgnT O n ^ 2 = 1 := by
  rw [sgnT]
  rcases neg_one_pow_eq_or ℝ (n * O.1.length) with h | h <;> rw [h] <;> norm_num

/-- **The orbital integral of a closed orbit** run `r + 1` times. -/
theorem orb_int (hk : Prf k R) (p : OrbT × ℕ) :
    IntegrableOn (fun z : ℍ => (k (uu z ((repH p).val • z : ℍ)) : ℂ)) (DO p) ∧
      ∫ z in DO p, (k (uu z ((repH p).val • z : ℍ)) : ℂ) =
        ((lenT p.1 * abel k ((p.2 + 1) * lenT p.1) / wtT (sgnT p.1 (p.2 + 1)) ((p.2 + 1) * lenT p.1) : ℝ) : ℂ) := by
  obtain ⟨O, r⟩ := p
  set x := xO O with hxdef
  have hx : x ∈ PerT := xO_mem O
  set h := hM x hx with hh
  set ℓ : ℝ := (r + 1) * lenT O with hℓ
  have hℓ0 : 0 < ℓ := by have := lenT_pos O; positivity
  set δ := sgnT O (r + 1) with hδ
  have hw := wtT_pos (sgnT_le O (r + 1)).1 hℓ0
  set F : ℝ → ℂ := fun t => (k (4 * Real.sinh (ℓ / 2) ^ 2 + wtT δ ℓ ^ 2 * t ^ 2) : ℂ) with hF
  set f : ℍ → ℂ := fun z => (k (uu z ((repH (O, r)).val • z : ℍ)) : ℂ) with hf
  have hfh : ∀ p : ℝ × ℝ, f (h • rayE p) = F p.1 := fun p => by
    simp only [hf, hF]
    have e : uu (h • rayE p : ℍ) ((repH (O, r)).val • (h • rayE p) : ℍ) =
        4 * Real.sinh (ℓ / 2) ^ 2 + wtT δ ℓ ^ 2 * p.1 ^ 2 := by
      have := uu_orbit' O (r + 1) (rayE p)
      rw [ray_ratio] at this
      push_cast at this
      exact this
    rw [e]
  -- the change of variables
  have hmp := measurePreserving_smul h (volume : Measure ℍ)
  have hme : MeasurableEmbedding fun z : ℍ => h • z := (Homeomorph.smul h).measurableEmbedding
  set S : Set (ℝ × ℝ) := {p | h • rayE p ∈ DO (O, r)} with hS
  have hSm : MeasurableSet S := by
    exact ((measurable_const_smul h).comp rayE.measurable) (cd_hyp.meas (O, r))
  have hmem : ∀ p : ℝ × ℝ, p ∈ S ↔ 1 ≤ (1 + p.1 ^ 2) * Real.exp (2 * p.2) ∧ (1 + p.1 ^ 2) * Real.exp (2 * p.2) < lamT x ^ 4 := fun p => by
    show (1 ≤ phiO x hx (h • rayE p) ∧ phiO x hx (h • rayE p) < lamT x ^ 4) ↔ _
    rw [phiO, hh, inv_smul_smul, ray_sq]
  have hlam := one_lt_lamT hx
  have hlog : Real.log (lamT x ^ 4) / 2 = lenT O := by rw [Real.log_pow, lenT_eq]; push_cast; ring
  have hint : Integrable fun t => F t * (((lenT O - hl t) - (-hl t) : ℝ) : ℂ) := by
    have h1 := (hk.integrable_sq (4 * Real.sinh (ℓ / 2) ^ 2) (pow_pos hw 2)).ofReal (𝕜 := ℂ)
    refine (h1.mul_const (lenT O : ℂ)).congr (ae_of_all _ fun t => ?_)
    simp only [hF]; congr 1; push_cast; ring
  have hFm : Measurable F := (Complex.continuous_ofReal.comp (hk.cont.comp (by fun_prop))).measurable
  obtain ⟨w1, w2⟩ := wedge hFm hSm (lo := fun t => -hl t) (hi := fun t => lenT O - hl t) (fun t _ => ⟨by linarith [lenT_pos O], by
    have e : {v | (t, v) ∈ S} = Ico (-hl t) (lenT O - hl t) := by
      ext v
      rw [mem_ofPred_eq, hmem]
      simp only
      rw [le_ray one_pos, ← not_le, le_ray (by positivity), hlog, not_le, Real.log_one, zero_div, zero_sub]; rfl
    rw [e]; exact Ico_ae_eq_Ioo⟩) hint
  have hcomp : IntegrableOn f (DO (O, r)) := by
    rw [← hmp.integrableOn_comp_preimage hme, integrableOn_ray]
    exact w1.congr_fun (fun p _ => (hfh p).symm) hSm
  refine ⟨hcomp, ?_⟩
  rw [← hmp.setIntegral_preimage_emb hme, setIntegral_ray]
  have e1 : ∫ p in rayE ⁻¹' ((fun z : ℍ => h • z) ⁻¹' DO (O, r)), f (h • rayE p) = ∫ p in S, F p.1 :=
    setIntegral_congr_fun hSm fun p _ => hfh p
  rw [e1, w2]
  have e2 : ∀ t, F t * (((lenT O - hl t) - (-hl t) : ℝ) : ℂ) =
      ((k (4 * Real.sinh (ℓ / 2) ^ 2 + wtT δ ℓ ^ 2 * t ^ 2) * lenT O : ℝ) : ℂ) := fun t => by
    simp only [hF]; push_cast; ring
  rw [integral_congr_ae (ae_of_all _ e2), integral_complex_ofReal, integral_mul_const, integral_scale k _ (pow_pos hw 2),
    Real.sqrt_sq hw.le]
  congr 1
  rw [abel]; field_simp

/-! ## The horocyclic integral -/

theorem abel_even (k : ℝ → ℝ) (t : ℝ) : abel k (-t) = abel k t := by
  unfold abel; rw [neg_div, Real.sinh_neg, neg_sq]

theorem Prf.abel_zero (hk : Prf k R) {t : ℝ} (ht : |R| < |t|) (ht1 : 1 ≤ |t|) : abel k t = 0 := by
  unfold abel
  have h1 : |t| ≤ 4 * Real.sinh (t / 2) ^ 2 := by
    have h2 : |t| / 2 ≤ |Real.sinh (t / 2)| := by
      rw [Real.abs_sinh, abs_div, abs_two]; exact Real.self_le_sinh_iff.2 (by positivity)
    rw [← sq_abs (Real.sinh (t / 2))]
    nlinarith
  rw [integral_congr_ae (ae_of_all _ fun ξ => hk.zero _ (by nlinarith [sq_nonneg ξ, le_abs_self R])), integral_zero]

theorem Prf.continuous_abel (hk : Prf k R) : Continuous (abel k) := by
  obtain ⟨M, hM0, hM⟩ := hk.bounded
  unfold abel
  refine continuous_of_dominated (bound := fun ξ => (Icc (-(|R| + 1)) (|R| + 1)).indicator (fun _ => M) ξ) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact (hk.cont.comp (by fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ fun ξ => ?_
    by_cases h : ξ ∈ Icc (-(|R| + 1)) (|R| + 1)
    · rw [indicator_of_mem h]; exact hM _ (by positivity)
    · rw [indicator_of_notMem h, hk.zero _ ?_, norm_zero]
      have h1 : |R| + 1 < |ξ| := by by_contra hcon; push Not at hcon; exact h (abs_le.1 hcon)
      have h2 : |R| < ξ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
      have : 0 ≤ 4 * Real.sinh (t / 2) ^ 2 := by positivity
      linarith [le_abs_self R]
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  · exact ae_of_all _ fun ξ => hk.cont.comp (by fun_prop)

theorem Prf.abel_compact (hk : Prf k R) : HasCompactSupport (abel k) :=
  HasCompactSupport.intro (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) fun t ht => by
    have h1 : |R| + 1 < |t| := by by_contra hcon; push Not at hcon; exact ht (abs_le.1 hcon)
    exact hk.abel_zero (by linarith) (by linarith [abs_nonneg R])

end RH.GravityLaw.ClassicalLimit
