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
  have hw : 0 < wtT δ ℓ := wtT_pos (sgnT_le O (r + 1)).1 hℓ0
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
    rw [e]; exact Ioo_ae_eq_Ico.symm⟩) hint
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
  rw [abel]
  show (wtT δ ℓ)⁻¹ * (∫ ξ : ℝ, k (ξ ^ 2 + 4 * Real.sinh (ℓ / 2) ^ 2)) * lenT O = lenT O * (∫ ξ : ℝ, k (ξ ^ 2 + 4 * Real.sinh (ℓ / 2) ^ 2)) / wtT δ ℓ
  field_simp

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

/-! ## The rotations -/

/-- The point at distance `|w| = e^τ` from `0` on the ray `x = t y`. -/
def pol (p : ℝ × ℝ) : ℍ := rayE (p.1, p.2 - hl p.1)

theorem mp_pol : MeasurePreserving pol (volume : Measure (ℝ × ℝ)) (volume : Measure ℍ) := by
  refine mp_ray.comp ?_
  have h : MeasurePreserving (fun p : ℝ × ℝ => (id p.1, p.2 - hl p.1)) ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    MeasurePreserving.skew_product (g := fun t v => v - hl t) (MeasurePreserving.id _)
      (by exact measurable_snd.sub (measurable_hl.comp measurable_fst))
      (ae_of_all _ fun t => (measurePreserving_sub_right volume (hl t)).map_eq)
  exact h

theorem emb_pol : MeasurableEmbedding pol := by
  refine rayE.measurableEmbedding.comp ?_
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (p.1, p.2 - hl p.1)
      invFun := fun p => (p.1, p.2 + hl p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (measurable_hl.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add (measurable_hl.comp measurable_fst)) }
  exact e.measurableEmbedding

theorem pol_ratio (p : ℝ × ℝ) : (pol p).re = p.1 * (pol p).im := by
  have := ray_ratio (p.1, p.2 - hl p.1)
  rw [div_eq_iff (UpperHalfPlane.im_pos _).ne'] at this
  exact this

theorem pol_sq (p : ℝ × ℝ) : (pol p).re ^ 2 + (pol p).im ^ 2 = Real.exp (2 * p.2) := by
  have h1 : (0 : ℝ) < 1 + p.1 ^ 2 := by positivity
  rw [pol, ray_sq]
  simp only
  rw [show 2 * (p.2 - hl p.1) = 2 * p.2 - Real.log (1 + p.1 ^ 2) by rw [hl]; ring, Real.exp_sub, Real.exp_log h1]
  field_simp

/-- The displacement of the rotation of order two. -/
theorem uu_S0 (p : ℝ × ℝ) : uu (pol p) (wr S0 • pol p : ℍ) = 4 * Real.sinh p.2 ^ 2 + (2 * Real.cosh p.2) ^ 2 * p.1 ^ 2 := by
  obtain ⟨-, s1, s2⟩ := coord_of S0 0 (-1) 1 0 rfl (pol p)
  norm_num at s1 s2
  have hy := (pol p).im_pos
  have h1 := pol_ratio p
  have h2 := pol_sq p
  set x := (pol p).re
  set y := (pol p).im
  have h3 : Real.exp (2 * p.2) = Real.exp p.2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_pos p.2
  rw [h3] at h2
  simp only [uu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coe_re, coe_im, s1, s2]
  rw [h2]
  show ((x - -x / Real.exp p.2 ^ 2) * (x - -x / Real.exp p.2 ^ 2) + (y - y / Real.exp p.2 ^ 2) * (y - y / Real.exp p.2 ^ 2)) / (y * (y / Real.exp p.2 ^ 2)) = _
  rw [h1, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

theorem compact_ell (hk : Prf k R) {a : ℝ} (ha : 1 ≤ a) :
    Continuous (fun p : ℝ × ℝ => (k (a * Real.sinh p.2 ^ 2 + a * Real.cosh p.2 ^ 2 * p.1 ^ 2) : ℂ)) ∧
      HasCompactSupport fun p : ℝ × ℝ => (k (a * Real.sinh p.2 ^ 2 + a * Real.cosh p.2 ^ 2 * p.1 ^ 2) : ℂ) := by
  refine ⟨Complex.continuous_ofReal.comp (hk.cont.comp (by fun_prop)), ?_⟩
  refine HasCompactSupport.intro ((isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)).prod (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)))
    fun p hp => ?_
  rw [hk.zero _ ?_, Complex.ofReal_zero]
  have h0 := abs_nonneg R
  have hR := le_abs_self R
  have h1 : p.2 ^ 2 ≤ Real.sinh p.2 ^ 2 := by
    rw [← sq_abs p.2, ← sq_abs (Real.sinh p.2), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.2 (abs_nonneg _)) 2
  have h2 : 1 ≤ Real.cosh p.2 ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
  have h3 : p.1 ^ 2 ≤ Real.cosh p.2 ^ 2 * p.1 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h2
  have h4 : |R| < p.1 ^ 2 + p.2 ^ 2 := by
    by_contra hcon
    push Not at hcon
    refine hp ⟨abs_le.1 (abs_le_of_sq_le_sq' ?_ (by linarith) |> abs_le.2), abs_le.1 (abs_le_of_sq_le_sq' ?_ (by linarith) |> abs_le.2)⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  nlinarith [mul_nonneg (by linarith : 0 ≤ a - 1) (by positivity : 0 ≤ Real.sinh p.2 ^ 2 + Real.cosh p.2 ^ 2 * p.1 ^ 2)]

/-- The integral in `t` at a fixed distance. -/
theorem inner_ell (k : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    ∫ t : ℝ, (k (a * Real.sinh τ ^ 2 + a * Real.cosh τ ^ 2 * t ^ 2) : ℂ) =
      (((√a * Real.cosh τ)⁻¹ * ∫ ξ : ℝ, k (ξ ^ 2 + a * Real.sinh τ ^ 2) : ℝ) : ℂ) := by
  have hc := Real.cosh_pos τ
  rw [integral_complex_ofReal, integral_scale k _ (by positivity : 0 < a * Real.cosh τ ^ 2), Real.sqrt_mul ha.le, Real.sqrt_sq hc.le]

theorem half_line {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) : ∫ x in Ioi (0 : ℝ), (f x : ℂ) = ((1 / 2 * ∫ x, f x : ℝ) : ℂ) := by
  have h := integral_comp_abs (f := f)
  have e : ∀ x : ℝ, f |x| = f x := fun x => by
    rcases abs_choice x with h | h <;> rw [h]; exact hf x
  simp_rw [e] at h
  rw [integral_complex_ofReal, h]; congr 1; ring

/-- **The orbital integral of the rotation of order two.** -/
theorem ell2_int (hk : Prf k R) :
    IntegrableOn (fun z : ℍ => (k (uu z (wr S0 • z : ℍ)) : ℂ)) DQ ∧
      ∫ z in DQ, (k (uu z (wr S0 • z : ℍ)) : ℂ) = ((∫ u : ℝ, abel k u / (16 * Real.cosh (u / 2)) : ℝ) : ℂ) := by
  set f : ℍ → ℂ := fun z => (k (uu z (wr S0 • z : ℍ)) : ℂ) with hf
  set G : ℝ × ℝ → ℂ := fun p => (k (4 * Real.sinh p.2 ^ 2 + 4 * Real.cosh p.2 ^ 2 * p.1 ^ 2) : ℂ) with hG
  have hfG : ∀ p, f (pol p) = G p := fun p => by
    simp only [hf, hG]; rw [uu_S0]; congr 3; ring
  obtain ⟨hGc, hGs⟩ := compact_ell hk (by norm_num : (1 : ℝ) ≤ 4)
  have hGi : Integrable G (volume.prod volume) := hGc.integrable_of_hasCompactSupport hGs
  have hS : pol ⁻¹' DQ = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext p
    simp only [DQ, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioi]
    rw [pol_sq, pol_ratio, mul_pos_iff_of_pos_right (UpperHalfPlane.im_pos _), ← Real.exp_zero, Real.exp_lt_exp]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hcomp : IntegrableOn f DQ := by
    rw [← mp_pol.integrableOn_comp_preimage emb_pol]
    exact (hGi.integrableOn (s := pol ⁻¹' DQ)).congr_fun (fun p _ => (hfG p).symm) (emb_pol.measurable measurableSet_DQ)
  refine ⟨hcomp, ?_⟩
  have hsw : IntegrableOn (fun z : ℝ × ℝ => G z.swap) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := hGi.swap.integrableOn
  rw [← mp_pol.setIntegral_preimage_emb emb_pol, setIntegral_congr_fun (emb_pol.measurable measurableSet_DQ) fun p _ => hfG p, hS,
    Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hsw]
  simp only [Prod.swap]
  have h1 : ∀ τ : ℝ, ∫ t in Ioi (0 : ℝ), G (t, τ) = ((abel k (2 * τ) / (4 * Real.cosh τ) : ℝ) : ℂ) := fun τ => by
    have h9 := inner_ell k (by norm_num : (0 : ℝ) < 4) τ
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h9
    simp only [hG]
    rw [half_line (f := fun t => k (4 * Real.sinh τ ^ 2 + 4 * Real.cosh τ ^ 2 * t ^ 2)) (fun t => by rw [neg_sq]), h9,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num), abel,
      show 2 * τ / 2 = τ by ring]
    have := (Real.cosh_pos τ).ne'
    congr 1; field_simp; ring
  simp_rw [h1]
  rw [half_line (f := fun τ => abel k (2 * τ) / (4 * Real.cosh τ)) (fun τ => by rw [mul_neg, abel_even, Real.cosh_neg])]
  have h2 := Measure.integral_comp_mul_left (fun u : ℝ => abel k u / (4 * Real.cosh (u / 2))) 2
  simp only [show ∀ τ : ℝ, 2 * τ / 2 = τ from fun τ => by ring] at h2
  have h3 : ∫ u : ℝ, abel k u / (16 * Real.cosh (u / 2)) = 1 / 4 * ∫ u : ℝ, abel k u / (4 * Real.cosh (u / 2)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by simp only; have := (Real.cosh_pos (u / 2)).ne'; field_simp; ring)
  rw [h2, h3, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  congr 1; ring

/-! ## The rotation of order three -/

theorem wr_U2 : wr U2 = wr U0 * wr U0 := by
  rw [← map_mul]; exact wr_of_val (Or.inl (by decide))

theorem U0_cube : wr U0 * wr U0 * wr U0 = 1 := by
  rw [← map_mul, ← map_mul, ← map_one wr]; exact wr_of_val (Or.inl (by decide))

/-- Almost every point is taken into the domain by exactly one of the three rotations. -/
theorem third_cov : ∀ᵐ z : ℍ, DT.indicator (fun _ => (1 : ℂ)) z + DT.indicator (fun _ => (1 : ℂ)) (wr U0 • z) +
    DT.indicator (fun _ => (1 : ℂ)) (wr U2 • z) = 1 := by
  have key : ∀ z : ℍ, z ∈ DT → wr U0 • z ∉ DT ∧ wr U2 • z ∉ DT := fun z hz => by
    obtain ⟨a0, a1, -⟩ := U0_act z
    obtain ⟨b0, b1, -⟩ := U2_act z
    constructor
    · rintro ⟨h7, -⟩; rw [a1] at h7; linarith [inv_lt_one_of_one_lt₀ hz.2]
    · rintro ⟨-, h7⟩; rw [b1] at h7; linarith [inv_lt_one_of_one_lt₀ hz.1]
  filter_upwards [ae_circle 0 1, ae_circle 1 1, ae_re_ne (1 / 2)] with z h1 h2 h3
  rw [sub_zero, one_pow] at h1; rw [one_pow] at h2
  obtain ⟨a0, a1, a2⟩ := U0_act z
  obtain ⟨b0, b1, b2⟩ := U2_act z
  have hU : wr U0 • wr U0 • z = wr U2 • z := by rw [smul_smul, wr_U2]
  have hU' : wr U0 • wr U2 • z = z := by rw [smul_smul, wr_U2, ← mul_assoc, U0_cube, one_smul]
  by_cases h : z ∈ DT
  · obtain ⟨k1, k2⟩ := key z h
    rw [indicator_of_mem h, indicator_of_notMem k1, indicator_of_notMem k2]; simp
  · have hor : wr U0 • z ∈ DT ∨ wr U2 • z ∈ DT := by
      rcases lt_or_gt_of_ne h3 with hx | hx
      · have hz1 : z.re ^ 2 + z.im ^ 2 < 1 := by
          by_contra hcon
          exact h ⟨lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h1), by nlinarith [lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h1)]⟩
        right
        refine ⟨?_, ?_⟩
        · rw [b2, one_lt_div b0]; nlinarith
        · rw [b1]; exact (one_lt_inv₀ b0).2 hz1
      · have hz1 : (z.re - 1) ^ 2 + z.im ^ 2 < 1 := by
          by_contra hcon
          exact h ⟨by nlinarith [lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h2)], lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h2)⟩
        left
        refine ⟨?_, ?_⟩
        · rw [a1]; exact (one_lt_inv₀ a0).2 hz1
        · rw [a2, one_lt_div a0]; nlinarith
    rcases hor with h4 | h4
    · have := (key _ h4).1
      rw [hU] at this
      rw [indicator_of_notMem h, indicator_of_mem h4, indicator_of_notMem this]; simp
    · have h5 : wr U0 • z ∉ DT := fun h5 => by
        have := (key _ h5).1; rw [hU] at this; exact this h4
      rw [indicator_of_notMem h, indicator_of_notMem h5, indicator_of_mem h4]; simp

theorem integral_third {f : ℍ → ℂ} (hf : Integrable f) (hinv : ∀ z, f (wr U0 • z) = f z) :
    ∫ z in DT, f z = (1 / 3 : ℂ) * ∫ z, f z := by
  have hinv2 : ∀ z, f (wr U2 • z) = f z := fun z => by rw [wr_U2, mul_smul, hinv, hinv]
  set g : ℍ → ℂ := fun z => DT.indicator (fun _ => (1 : ℂ)) z * f z with hg
  have hgi : Integrable g := by
    refine (hf.indicator measurableSet_DT).congr (ae_of_all _ fun z => ?_)
    simp only [hg]
    by_cases h : z ∈ DT
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  have e1 : ∀ A : BilliardBound.W, ∫ z, g (A • z) = ∫ z, g z := fun A => integral_smul_eq_self (μ := (volume : Measure ℍ)) g
  have hgA : ∀ A : BilliardBound.W, Integrable (fun z => g (A • z)) (volume : Measure ℍ) := fun A => by
    have h := (measurePreserving_smul A (volume : Measure ℍ)).integrable_comp_of_integrable hgi
    exact h
  have h1 : ∫ z, f z = ∫ z, (g z + g (wr U0 • z) + g (wr U2 • z)) := by
    refine integral_congr_ae ?_
    filter_upwards [third_cov] with z hz
    simp only [hg, hinv, hinv2]
    rw [← add_mul, ← add_mul, hz, one_mul]
  have h2 : ∫ z, (g z + g (wr U0 • z) + g (wr U2 • z)) = 3 * ∫ z, g z := by
    have i1 : Integrable (fun z => g z + g (wr U0 • z)) (volume : Measure ℍ) := hgi.add (hgA _)
    have h8 := integral_add i1 (hgA (wr U2))
    have h9 := integral_add hgi (hgA (wr U0))
    rw [h8, h9, e1, e1]; ring
  have h3 : ∫ z, g z = ∫ z in DT, f z := by
    rw [← integral_indicator measurableSet_DT]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hg]
    by_cases h : z ∈ DT
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [h1, h2, h3]; ring

/-- `w ↦ ½ + (√3/2) w`, taking `i` to the fixed point. -/
def g3 : GL (Fin 2) ℝ := affM (1 / 2) (√3 / 2) (by positivity)

theorem lemA (X : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ((X - (1 + -X) / ((X + -1) ^ 2 + Y ^ 2)) * (X - (1 + -X) / ((X + -1) ^ 2 + Y ^ 2)) +
      (Y - Y / ((X + -1) ^ 2 + Y ^ 2)) * (Y - Y / ((X + -1) ^ 2 + Y ^ 2))) / (Y * (Y / ((X + -1) ^ 2 + Y ^ 2))) =
      ((X ^ 2 - Y ^ 2 - X + 1) ^ 2 + (2 * X * Y - Y) ^ 2) / Y ^ 2 := by
  have hM : 0 < (X + -1) ^ 2 + Y ^ 2 := by positivity
  field_simp
  ring

theorem lemB (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((x - -x / (x ^ 2 + y ^ 2)) * (x - -x / (x ^ 2 + y ^ 2)) + (y - y / (x ^ 2 + y ^ 2)) * (y - y / (x ^ 2 + y ^ 2))) /
      (y * (y / (x ^ 2 + y ^ 2))) = ((x ^ 2 - y ^ 2 + 1) ^ 2 + (2 * x * y) ^ 2) / y ^ 2 := by
  have hM : 0 < x ^ 2 + y ^ 2 := by positivity
  field_simp
  ring

theorem uu_U0 (p : ℝ × ℝ) : uu (g3 • pol p : ℍ) (wr U0 • (g3 • pol p) : ℍ) =
    3 * Real.sinh p.2 ^ 2 + 3 * Real.cosh p.2 ^ 2 * p.1 ^ 2 := by
  have h0 := uu_S0 p
  obtain ⟨-, s1, s2⟩ := coord_of S0 0 (-1) 1 0 rfl (pol p)
  obtain ⟨h5, u1, u2⟩ := coord_of U0 0 (-1) 1 (-1) rfl (g3 • pol p)
  norm_num at s1 s2 u1 u2 h5
  have hs3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy := (pol p).im_pos
  have hy3 : 0 < √(3 : ℝ) := by positivity
  have e1 : (g3 • pol p : ℍ).re = √3 / 2 * (pol p).re + 1 / 2 := affM_re _ _ _ _
  have e2 : (g3 • pol p : ℍ).im = √3 / 2 * (pol p).im := affM_im _ _ _ _
  rw [e1, e2] at u1 u2
  simp only [uu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coe_re, coe_im, s1, s2] at h0
  simp only [uu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coe_re, coe_im, u1, u2, e1, e2]
  have h6 : 3 * Real.sinh p.2 ^ 2 + 3 * Real.cosh p.2 ^ 2 * p.1 ^ 2 = 3 / 4 * (4 * Real.sinh p.2 ^ 2 + (2 * Real.cosh p.2) ^ 2 * p.1 ^ 2) := by ring
  rw [h6, ← h0]
  generalize (pol p).re = x at *
  generalize (pol p).im = y at *
  have hN : 0 < x ^ 2 + y ^ 2 := by positivity
  have hY : 0 < √3 / 2 * y := by positivity
  rw [lemA _ hY, lemB _ hy]
  have e3 : (√3 / 2 * x + 1 / 2) ^ 2 - (√3 / 2 * y) ^ 2 - (√3 / 2 * x + 1 / 2) + 1 = 3 / 4 * (x ^ 2 - y ^ 2 + 1) := by
    linear_combination (x ^ 2 / 4 - y ^ 2 / 4) * hs3
  have e4 : 2 * (√3 / 2 * x + 1 / 2) * (√3 / 2 * y) - √3 / 2 * y = 3 / 4 * (2 * x * y) := by
    linear_combination (x * y / 2) * hs3
  have e5 : (√3 / 2 * y) ^ 2 = 3 / 4 * y ^ 2 := by linear_combination (y ^ 2 / 4) * hs3
  rw [e3, e4, e5]
  field_simp

theorem integral_arsinh (k : ℝ → ℝ) :
    ∫ τ : ℝ, (√3 * Real.cosh τ)⁻¹ * ∫ ξ : ℝ, k (ξ ^ 2 + 3 * Real.sinh τ ^ 2) =
      ∫ u : ℝ, abel k u * Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2) := by
  have hs3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy3 : 0 < √(3 : ℝ) := by positivity
  set φ : ℝ → ℝ := fun u => Real.arsinh (2 / √3 * Real.sinh (u / 2)) with hφ
  have hd : ∀ u, HasDerivAt φ ((√(1 + (2 / √3 * Real.sinh (u / 2)) ^ 2))⁻¹ * (2 / √3 * (Real.cosh (u / 2) * (1 / 2)))) u := fun u =>
    (Real.hasDerivAt_arsinh _).comp u (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).div_const 2)).const_mul _)
  have hinj : Function.Injective φ := Real.arsinh_injective.comp ((mul_right_injective₀ (by positivity)).comp
    (Real.sinh_injective.comp fun a b h => by simpa using h))
  have hsurj : Function.Surjective φ := fun y => by
    refine ⟨2 * Real.arsinh (√3 / 2 * Real.sinh y), ?_⟩
    simp only [hφ]
    rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.sinh_arsinh, ← mul_assoc, div_mul_div_comm, mul_comm (2 : ℝ), div_self (by positivity),
      one_mul, Real.arsinh_sinh]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun u _ => (hd u).hasDerivWithinAt) hinj.injOn
    fun τ => (√3 * Real.cosh τ)⁻¹ * ∫ ξ : ℝ, k (ξ ^ 2 + 3 * Real.sinh τ ^ 2)
  rw [image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hc := Real.cosh_pos (u / 2)
  have h1 : Real.sinh (φ u) = 2 / √3 * Real.sinh (u / 2) := Real.sinh_arsinh _
  have h2 : 3 * Real.sinh (φ u) ^ 2 = 4 * Real.sinh (u / 2) ^ 2 := by rw [h1, mul_pow, div_pow, hs3]; ring
  have hq : 0 < 1 + (2 / √3 * Real.sinh (u / 2)) ^ 2 := by positivity
  have h3 : Real.cosh (φ u) = √(1 + (2 / √3 * Real.sinh (u / 2)) ^ 2) := by
    rw [← h1, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
  simp only [smul_eq_mul]
  rw [h2, h3, abs_of_pos (by positivity), abel]
  have h4 : √(1 + (2 / √3 * Real.sinh (u / 2)) ^ 2) ^ 2 = 1 + 4 / 3 * Real.sinh (u / 2) ^ 2 := by
    rw [Real.sq_sqrt hq.le, mul_pow, div_pow, hs3]; ring
  have h5 : 0 < 3 + 4 * Real.sinh (u / 2) ^ 2 := by positivity
  set q := √(1 + (2 / √3 * Real.sinh (u / 2)) ^ 2)
  have hq0 : 0 < q := Real.sqrt_pos.2 hq
  have h6 : q⁻¹ * (2 / √3 * (Real.cosh (u / 2) * (1 / 2))) * (√3 * q)⁻¹ = Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2) := by
    have h7 : 3 + 4 * Real.sinh (u / 2) ^ 2 = 3 * q ^ 2 := by rw [h4]; ring
    rw [h7]
    field_simp
    rw [hs3]
  rw [← mul_assoc, h6]; ring

/-- **The orbital integral of the rotation of order three.** -/
theorem ell3_int (hk : Prf k R) :
    IntegrableOn (fun z : ℍ => (k (uu z (wr U0 • z : ℍ)) : ℂ)) DT ∧
      ∫ z in DT, (k (uu z (wr U0 • z : ℍ)) : ℂ) =
        ((1 / 3 * ∫ u : ℝ, abel k u * Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2) : ℝ) : ℂ) := by
  set f : ℍ → ℂ := fun z => (k (uu z (wr U0 • z : ℍ)) : ℂ) with hf
  set G : ℝ × ℝ → ℂ := fun p => (k (3 * Real.sinh p.2 ^ 2 + 3 * Real.cosh p.2 ^ 2 * p.1 ^ 2) : ℂ) with hG
  have hfG : ∀ p, f (g3 • pol p) = G p := fun p => by simp only [hf, hG]; rw [uu_U0]
  obtain ⟨hGc, hGs⟩ := compact_ell hk (by norm_num : (1 : ℝ) ≤ 3)
  have hGi : Integrable G (volume.prod volume) := hGc.integrable_of_hasCompactSupport hGs
  have hmp : MeasurePreserving (fun p => g3 • pol p) (volume : Measure (ℝ × ℝ)) (volume : Measure ℍ) :=
    (measurePreserving_smul g3 (volume : Measure ℍ)).comp mp_pol
  have hme : MeasurableEmbedding fun p => g3 • pol p := (Homeomorph.smul g3).measurableEmbedding.comp emb_pol
  have hfi : Integrable f := by
    rw [← hmp.integrable_comp_emb hme]
    exact hGi.congr (ae_of_all _ fun p => (hfG p).symm)
  refine ⟨hfi.integrableOn, ?_⟩
  rw [integral_third hfi (fun z => by simp only [hf]; rw [uu_smul]), ← hmp.integral_comp hme, integral_congr_ae (ae_of_all _ hfG),
    Measure.volume_eq_prod, integral_prod_symm _ hGi]
  simp_rw [hG, inner_ell k (by norm_num : (0 : ℝ) < 3)]
  rw [integral_complex_ofReal, integral_arsinh]
  push_cast; ring

end RH.GravityLaw.ClassicalLimit
