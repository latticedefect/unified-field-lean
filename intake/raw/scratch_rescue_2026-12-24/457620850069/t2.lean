import Mathlib

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Real Filter Topology

open scoped ENNReal

/-! ## 4. A row of the lattice against its integral -/

theorem indicator_Ioi_comp_add (f : ℝ → ℝ) (c t : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun u => f (u + c)) t = (Ioi c).indicator f (t + c) := by
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
      indicator_of_mem (show t + c ∈ Ioi c by rw [mem_Ioi]; linarith)]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
      indicator_of_notMem (show t + c ∉ Ioi c by rw [mem_Ioi]; linarith)]

theorem integrableOn_Ioi_comp_add {f : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f (Ioi c)) :
    IntegrableOn (fun u => f (u + c)) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  exact (hf.comp_add_right c).congr (Eventually.of_forall fun t => (indicator_Ioi_comp_add f c t).symm)

theorem integral_Ioi_comp_add (f : ℝ → ℝ) (c : ℝ) : ∫ u in Ioi 0, f (u + c) = ∫ t in Ioi c, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  simp_rw [indicator_Ioi_comp_add f c]
  exact integral_add_right_eq_self _ c

/-- For `f ≥ 0` antitone on `[0, ∞)` and integrable on `(0, ∞)`, and `0 ≤ c ≤ 1`:
`∫_{(0,∞)} f − f(0) ≤ ∑_{k ≥ 0} f(k + c) ≤ f(0) + ∫_{(0,∞)} f`. -/
theorem tsum_shift_half {f : ℝ → ℝ} (hnn : ∀ t, 0 ≤ f t) (hanti : AntitoneOn f (Ici 0))
    (hint : IntegrableOn f (Ioi 0)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Summable (fun k : ℕ => f (k + c)) ∧ (∫ t in Ioi 0, f t) - f 0 ≤ ∑' k : ℕ, f (k + c) ∧
      ∑' k : ℕ, f (k + c) ≤ f 0 + ∫ t in Ioi 0, f t := by
  set g : ℝ → ℝ := fun u => f (u + c) with hg
  have hganti : AntitoneOn g (Ici 0) := fun a ha b hb hab =>
    hanti (show a + c ∈ Ici 0 by rw [mem_Ici] at ha ⊢; linarith)
      (show b + c ∈ Ici 0 by rw [mem_Ici] at hb ⊢; linarith) (by linarith)
  have hgint : IntegrableOn g (Ioi 0) := integrableOn_Ioi_comp_add (hint.mono_set (Ioi_subset_Ioi hc0))
  have hgnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t _ => hnn _
  have hsum := hganti.summable_of_integrableOn_Ioi_zero hgint hgnn
  have hup := hganti.tsum_le_integral hgint hgnn
  have hlo := hganti.integral_le_tsum hsum hgnn
  rw [hg, integral_Ioi_comp_add] at hup hlo
  have hsplit : ∫ t in Ioi 0, f t = (∫ t in Ioc 0 c, f t) + ∫ t in Ioi c, f t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hc0)), Ioc_union_Ioi_eq_Ioi hc0]
  have hIoc : ∫ t in Ioc 0 c, f t ≤ f 0 := by
    calc ∫ t in Ioc 0 c, f t ≤ ∫ _ in Ioc 0 c, f 0 :=
          setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
            fun t ht => hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show t ∈ Ici (0 : ℝ) from ht.1.le) ht.1.le
      _ = c * f 0 := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
            sub_zero, smul_eq_mul]
      _ ≤ f 0 := by nlinarith [hnn 0]
  have hIoc0 : 0 ≤ ∫ t in Ioc 0 c, f t := setIntegral_nonneg measurableSet_Ioc fun t _ => hnn t
  have hfc : f c ≤ f 0 := hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show c ∈ Ici (0 : ℝ) from hc0) hc0
  have hle : ∫ t in Ioi c, f t ≤ ∫ t in Ioi 0, f t := by linarith
  refine ⟨hsum, ?_, ?_⟩
  · have : ∫ t in Ioi c, f t ≤ ∑' k : ℕ, f (k + c) := hlo
    linarith
  · have : ∑' k : ℕ, f (k + c) ≤ f (0 + c) + ∫ t in Ioi c, f t := hup
    rw [zero_add] at this
    linarith

/-- **A two-sided row against its integral**: for `f` even, nonnegative, antitone on `[0, ∞)` and integrable on
`(0, ∞)`, and every shift `θ`, `∑_{n ∈ ℤ} f(n + θ)` converges and
`2 ∫_{(0,∞)} f − 2 f(0) ≤ ∑_n f(n + θ) ≤ 2 f(0) + 2 ∫_{(0,∞)} f`. -/
theorem tsum_int_shift_bounds {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) (hnn : ∀ t, 0 ≤ f t)
    (hanti : AntitoneOn f (Ici 0)) (hint : IntegrableOn f (Ioi 0)) (θ : ℝ) :
    Summable (fun n : ℤ => f (n + θ)) ∧
      2 * (∫ t in Ioi 0, f t) - 2 * f 0 ≤ ∑' n : ℤ, f (n + θ) ∧
      ∑' n : ℤ, f (n + θ) ≤ 2 * f 0 + 2 * ∫ t in Ioi 0, f t := by
  have h0 : 0 ≤ Int.fract θ := Int.fract_nonneg θ
  have h1 : Int.fract θ < 1 := Int.fract_lt_one θ
  obtain ⟨hs₀, hl₀, hu₀⟩ := tsum_shift_half hnn hanti hint h0 h1.le
  obtain ⟨hs₁, hl₁, hu₁⟩ := tsum_shift_half hnn hanti hint (by linarith : 0 ≤ 1 - Int.fract θ)
    (by linarith : 1 - Int.fract θ ≤ 1)
  set F : ℤ → ℝ := fun n => f (n + Int.fract θ) with hFd
  have hpos : ∀ k : ℕ, F k = f (k + Int.fract θ) := fun k => by simp [hFd]
  have hneg : ∀ k : ℕ, F (-(k + 1 : ℤ)) = f (k + (1 - Int.fract θ)) := fun k => by
    simp only [hFd]
    rw [← heven]
    congr 1
    push_cast
    ring
  have hF : HasSum F (∑' k : ℕ, f (k + Int.fract θ) + ∑' k : ℕ, f (k + (1 - Int.fract θ))) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa only [hpos] using hs₀.hasSum
    · simpa only [hneg] using hs₁.hasSum
  have hθ : ∀ n : ℤ, F (n + ⌊θ⌋) = f (n + θ) := fun n => by
    simp only [hFd]
    congr 1
    rw [Int.cast_add, add_assoc, Int.floor_add_fract]
  have hF' : HasSum (fun n : ℤ => f (n + θ))
      (∑' k : ℕ, f (k + Int.fract θ) + ∑' k : ℕ, f (k + (1 - Int.fract θ))) := by
    have := (Equiv.addRight ⌊θ⌋).hasSum_iff.2 hF
    simpa only [Function.comp_def, Equiv.coe_addRight, hθ] using this
  refine ⟨hF'.summable, ?_, ?_⟩ <;> rw [hF'.tsum_eq] <;> linarith

/-! ## 5. One row of the Epstein sum -/

/-- `J(σ) = ∫_0^∞ (u² + 1)^{−σ} du`. -/
noncomputable def halfJ (σ : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-σ)

theorem continuous_rpow_neg_sq_add_one (σ : ℝ) : Continuous fun u : ℝ => (u ^ 2 + 1) ^ (-σ) :=
  ((continuous_pow 2).add continuous_const).rpow_const fun u =>
    Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg u) one_pos).ne'

theorem rpow_neg_sq_add_one_le {σ : ℝ} (hσ : 1 ≤ σ) (u : ℝ) : (u ^ 2 + 1) ^ (-σ) ≤ (1 + u ^ 2)⁻¹ := by
  rw [add_comm (u ^ 2), ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)

theorem integrable_rpow_neg_sq_add_one {σ : ℝ} (hσ : 1 ≤ σ) :
    Integrable fun u : ℝ => (u ^ 2 + 1) ^ (-σ) := by
  refine integrable_inv_one_add_sq.mono' (continuous_rpow_neg_sq_add_one σ).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact rpow_neg_sq_add_one_le hσ u

theorem halfJ_one : halfJ 1 = π / 2 := by
  have e : ∀ u : ℝ, (u ^ 2 + 1) ^ (-(1 : ℝ)) = (1 + u ^ 2)⁻¹ := fun u => by
    rw [Real.rpow_neg_one, add_comm]
  rw [halfJ]
  simp_rw [e]
  rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

theorem halfJ_nonneg (σ : ℝ) : 0 ≤ halfJ σ :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => Real.rpow_nonneg (by positivity) _

theorem halfJ_le {σ : ℝ} (hσ : 1 ≤ σ) : halfJ σ ≤ π / 2 := by
  rw [← halfJ_one]
  refine setIntegral_mono (integrable_rpow_neg_sq_add_one hσ).integrableOn
    (integrable_rpow_neg_sq_add_one le_rfl).integrableOn fun u => ?_
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)

/-- `J(σ) → J(1) = π/2` as `σ → 1⁺`. -/
theorem tendsto_halfJ : Tendsto halfJ (𝓝[>] 1) (𝓝 (π / 2)) := by
  rw [← halfJ_one]
  show Tendsto (fun σ : ℝ => ∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-σ)) (𝓝[>] 1)
    (𝓝 (∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-(1 : ℝ))))
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => (1 + u ^ 2)⁻¹)
    (Eventually.of_forall fun σ => (continuous_rpow_neg_sq_add_one σ).aestronglyMeasurable) ?_
    integrable_inv_one_add_sq.integrableOn (Eventually.of_forall fun u => ?_)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact rpow_neg_sq_add_one_le (le_of_lt hσ) u
  · exact (continuousAt_const.rpow continuousAt_id.neg (Or.inl (by positivity))).tendsto.mono_left
      nhdsWithin_le_nhds

theorem rowF_comp_mul (σ : ℝ) {A : ℝ} (hA : 0 < A) (u : ℝ) :
    ((A * u) ^ 2 + A ^ 2) ^ (-σ) = A ^ (-(2 * σ)) * (u ^ 2 + 1) ^ (-σ) := by
  rw [show (A * u) ^ 2 + A ^ 2 = A ^ 2 * (u ^ 2 + 1) by ring, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
  push_cast
  ring_nf

theorem integrableOn_rowF {σ : ℝ} (hσ : 1 ≤ σ) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) 0 hA).1
  rw [mul_zero] at h
  refine h ?_
  simp only [rowF_comp_mul σ hA]
  exact (integrable_rpow_neg_sq_add_one hσ).integrableOn.const_mul _

theorem integral_rowF (σ : ℝ) {A : ℝ} (hA : 0 < A) :
    ∫ t in Ioi (0 : ℝ), (t ^ 2 + A ^ 2) ^ (-σ) = A ^ (1 - 2 * σ) * halfJ σ := by
  have hA0 := hA.ne'
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) 0 hA
  rw [mul_zero] at h
  simp only [rowF_comp_mul σ hA, integral_const_mul, smul_eq_mul] at h
  rw [halfJ, show 1 - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hA, Real.rpow_one, mul_assoc, h]
  field_simp

/-- **One row of the Epstein sum against its integral**: for `σ ≥ 1`, `A > 0` and every `θ`,
`2 A^{1−2σ} J(σ) − 2 A^{−2σ} ≤ ∑_n ((n + θ)² + A²)^{−σ} ≤ 2 A^{−2σ} + 2 A^{1−2σ} J(σ)`. -/
theorem row_bounds {σ : ℝ} (hσ : 1 ≤ σ) {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    Summable (fun n : ℤ => (((n : ℝ) + θ) ^ 2 + A ^ 2) ^ (-σ)) ∧
      2 * (A ^ (1 - 2 * σ) * halfJ σ) - 2 * A ^ (-(2 * σ)) ≤ ∑' n : ℤ, (((n : ℝ) + θ) ^ 2 + A ^ 2) ^ (-σ) ∧
      ∑' n : ℤ, (((n : ℝ) + θ) ^ 2 + A ^ 2) ^ (-σ) ≤ 2 * A ^ (-(2 * σ)) + 2 * (A ^ (1 - 2 * σ) * halfJ σ) := by
  have hanti : AntitoneOn (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) (Ici 0) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [mem_Ici.1 ha]) (by linarith)
  have h0 : ((0 : ℝ) ^ 2 + A ^ 2) ^ (-σ) = A ^ (-(2 * σ)) := by
    have := rowF_comp_mul σ hA 0
    simpa using this
  obtain ⟨hs, hl, hu⟩ := tsum_int_shift_bounds (f := fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ))
    (fun t => by simp only [neg_sq]) (fun t => Real.rpow_nonneg (by positivity) _) hanti
    (integrableOn_rowF hσ hA) θ
  simp only [integral_rowF σ hA, h0] at hl hu
  exact ⟨hs, hl, hu⟩

/-! ## 6. The Epstein sum near `σ = 1` -/

/-- `ζ(p) = ∑_n n^{−p}` as a real series. -/
noncomputable def zetaR (p : ℝ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ p

theorem hasSum_succ_rpow {p : ℝ} (hp : 1 < p) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) (zetaR p) := by
  have hs := Real.summable_one_div_nat_rpow.2 hp
  rw [zetaR, hs.tsum_eq_zero_add]
  have h0 : 1 / ((0 : ℕ) : ℝ) ^ p = 0 := by simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rw [h0, zero_add]
  refine ((summable_nat_add_iff 1).2 hs).hasSum.congr_fun fun k => ?_
  push_cast
  rw [Real.rpow_neg (by positivity), one_div]

theorem one_le_zetaR {p : ℝ} (hp : 1 < p) : 1 ≤ zetaR p := by
  have h := (Real.summable_one_div_nat_rpow.2 hp).le_tsum 1 fun j _ => by positivity
  simpa [zetaR] using h

theorem zetaR_le {p : ℝ} (hp : 1 < p) : zetaR p ≤ 1 + 1 / (p - 1) := by
  rw [← (hasSum_succ_rpow hp).tsum_eq]
  have hanti : AntitoneOn (fun t : ℝ => (t + 1) ^ (-p)) (Ici 0) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.1 ha]) (by linarith) (by linarith)
  have hint : IntegrableOn (fun t : ℝ => (t + 1) ^ (-p)) (Ioi 0) :=
    integrableOn_Ioi_comp_add (f := fun t : ℝ => t ^ (-p)) (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
  have h := hanti.tsum_le_integral hint fun t ht => Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
  have hI : ∫ u in Ioi (0 : ℝ), (u + 1) ^ (-p) = ∫ t in Ioi (1 : ℝ), t ^ (-p) :=
    integral_Ioi_comp_add (fun t : ℝ => t ^ (-p)) 1
  beta_reduce at h
  rw [hI, integral_Ioi_rpow_of_lt (by linarith) one_pos, zero_add, Real.one_rpow, Real.one_rpow] at h
  have e : -(1 : ℝ) / (-p + 1) = 1 / (p - 1) := by
    rw [show -p + 1 = -(p - 1) by ring, div_neg, neg_div, neg_neg]
  linarith [e]

theorem hasSum_int_natAbs {w : ℕ → ℝ} {a : ℝ} (hw : HasSum (fun k : ℕ => w (k + 1)) a) :
    HasSum (fun m : ℤ => w m.natAbs) (w 0 + 2 * a) := by
  have h1 : HasSum (fun k : ℕ => w ((k : ℤ).natAbs)) (w 0 + a) := by
    simp only [Int.natAbs_natCast]
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one, add_sub_cancel_left]
    exact hw
  have h2 : HasSum (fun k : ℕ => w (-((k : ℤ) + 1)).natAbs) a := by
    have e : ∀ k : ℕ, (-((k : ℤ) + 1)).natAbs = k + 1 := fun k => by omega
    simp only [e]
    exact hw
  have := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => w m.natAbs) h1 h2
  rwa [add_assoc, ← two_mul] at this

/-- The row `m = 0`: `∑_{n ∈ ℤ} (n²)^{−σ} = 2ζ(2σ)`. -/
theorem hasSum_row_zero {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℤ => ((n : ℝ) ^ 2) ^ (-σ)) (2 * zetaR (2 * σ)) := by
  have hw : HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2) ^ (-σ)) (zetaR (2 * σ)) := by
    refine (hasSum_succ_rpow (by linarith : 1 < 2 * σ)).congr_fun fun k => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    ring_nf
  have h := hasSum_int_natAbs (w := fun j : ℕ => ((j : ℝ) ^ 2) ^ (-σ)) hw
  have e0 : ((0 : ℝ) ^ 2) ^ (-σ) = 0 := by simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  simp only [Nat.cast_zero, e0, zero_add] at h
  refine h.congr_fun fun n => ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The real Epstein sum `∑_{(m, n) ∈ ℤ²} (Im z/|mz + n|²)^σ`. -/
noncomputable def epsteinR (σ : ℝ) (z : ℍ) : ℝ :=
  ∑' v : Fin 2 → ℤ, (z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ σ

theorem normSq_lattice (z : ℍ) (m n : ℤ) :
    Complex.normSq ((m : ℂ) * z + n) = ((n : ℝ) + m * z.re) ^ 2 + (m * z.im) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.add_im,
    Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem div_rpow_eq {y q : ℝ} (hy : 0 ≤ y) (hq : 0 ≤ q) (σ : ℝ) : (y / q) ^ σ = y ^ σ * q ^ (-σ) := by
  rw [Real.div_rpow hy hq, Real.rpow_neg hq, div_eq_mul_inv]

/-- **The Epstein sum, row by row**: for `σ > 1`, with `y = Im z`,
`y^σ (2ζ(2σ) + 4ζ(2σ−1) y^{1−2σ} J(σ) − 4ζ(2σ) y^{−2σ}) ≤ ∑_{(m,n)} (y/|mz + n|²)^σ
≤ y^σ (2ζ(2σ) + 4ζ(2σ) y^{−2σ} + 4ζ(2σ−1) y^{1−2σ} J(σ))`. -/
theorem epsteinR_bounds {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    z.im ^ σ * (2 * zetaR (2 * σ) + 2 * (2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ) -
        2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ))))) ≤ epsteinR σ z ∧
      epsteinR σ z ≤ z.im ^ σ * (2 * zetaR (2 * σ) + 2 * (2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ))) +
        2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ))) := by
  have hy : 0 < z.im := z.im_pos
  have hσ1 : 1 ≤ σ := hσ.le
  set R : ℤ × ℤ → ℝ := fun p => (((p.2 : ℝ) + p.1 * z.re) ^ 2 + (p.1 * z.im) ^ 2) ^ (-σ) with hR
  have hR0 : ∀ p, 0 ≤ R p := fun p => Real.rpow_nonneg (by positivity) _
  set WU : ℕ → ℝ := fun k => if k = 0 then 2 * zetaR (2 * σ) else
    2 * ((k : ℝ) * z.im) ^ (-(2 * σ)) + 2 * (((k : ℝ) * z.im) ^ (1 - 2 * σ) * halfJ σ) with hWU
  set WL : ℕ → ℝ := fun k => if k = 0 then 2 * zetaR (2 * σ) else
    2 * (((k : ℝ) * z.im) ^ (1 - 2 * σ) * halfJ σ) - 2 * ((k : ℝ) * z.im) ^ (-(2 * σ)) with hWL
  have hp2 : HasSum (fun k : ℕ => (((k : ℝ) + 1) * z.im) ^ (-(2 * σ))) (zetaR (2 * σ) * z.im ^ (-(2 * σ))) := by
    refine ((hasSum_succ_rpow (by linarith : 1 < 2 * σ)).mul_right (z.im ^ (-(2 * σ)))).congr_fun fun k => ?_
    rw [Real.mul_rpow (by positivity) hy.le]
  have hp1 : HasSum (fun k : ℕ => (((k : ℝ) + 1) * z.im) ^ (1 - 2 * σ))
      (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ)) := by
    refine ((hasSum_succ_rpow (by linarith : 1 < 2 * σ - 1)).mul_right (z.im ^ (1 - 2 * σ))).congr_fun fun k => ?_
    rw [Real.mul_rpow (by positivity) hy.le, neg_sub]
  have hU1 : HasSum (fun k : ℕ => WU (k + 1)) (2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ))) +
      2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ)) := by
    refine ((hp2.mul_left 2).add ((hp1.mul_right (halfJ σ)).mul_left 2)).congr_fun fun k => ?_
    simp only [hWU, Nat.add_one_ne_zero, if_false]
    push_cast
    ring
  have hL1 : HasSum (fun k : ℕ => WL (k + 1)) (2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ) -
      2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ)))) := by
    refine (((hp1.mul_right (halfJ σ)).mul_left 2).sub (hp2.mul_left 2)).congr_fun fun k => ?_
    simp only [hWL, Nat.add_one_ne_zero, if_false]
    push_cast
    ring
  have hU0 : WU 0 = 2 * zetaR (2 * σ) := by simp [hWU]
  have hL0 : WL 0 = 2 * zetaR (2 * σ) := by simp [hWL]
  have hsU := hasSum_int_natAbs (w := WU) hU1
  have hsL := hasSum_int_natAbs (w := WL) hL1
  rw [hU0] at hsU
  rw [hL0] at hsL
  -- the rows
  have hrow : ∀ m : ℤ, Summable (fun n : ℤ => R (m, n)) ∧ WL m.natAbs ≤ ∑' n : ℤ, R (m, n) ∧
      ∑' n : ℤ, R (m, n) ≤ WU m.natAbs := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : HasSum (fun n : ℤ => R (0, n)) (2 * zetaR (2 * σ)) := by
        refine (hasSum_row_zero hσ).congr_fun fun n => ?_
        simp only [hR, Int.cast_zero, zero_mul, add_zero]
        ring_nf
      rw [Int.natAbs_zero, hU0, hL0, h0.tsum_eq]
      exact ⟨h0.summable, le_rfl, le_rfl⟩
    · have hA : 0 < |(m : ℝ)| * z.im := mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hm)) hy
      obtain ⟨hs, hl, hu⟩ := row_bounds hσ1 hA (m * z.re)
      have hk : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
      have hkA : ((m.natAbs : ℕ) : ℝ) * z.im = |(m : ℝ)| * z.im := by rw [Nat.cast_natAbs, Int.cast_abs]
      have hRm : (fun n : ℤ => R (m, n)) =
          fun n : ℤ => (((n : ℝ) + m * z.re) ^ 2 + (|(m : ℝ)| * z.im) ^ 2) ^ (-σ) := by
        funext n
        simp only [hR]
        rw [mul_pow, mul_pow, sq_abs]
      have eU : WU m.natAbs = 2 * (|(m : ℝ)| * z.im) ^ (-(2 * σ)) +
          2 * ((|(m : ℝ)| * z.im) ^ (1 - 2 * σ) * halfJ σ) := by
        simp only [hWU, hk, if_false, hkA]
      have eL : WL m.natAbs = 2 * ((|(m : ℝ)| * z.im) ^ (1 - 2 * σ) * halfJ σ) -
          2 * (|(m : ℝ)| * z.im) ^ (-(2 * σ)) := by
        simp only [hWL, hk, if_false, hkA]
      rw [hRm, eU, eL]
      exact ⟨hs, hl, hu⟩
  have hRowS : Summable fun m : ℤ => ∑' n : ℤ, R (m, n) :=
    Summable.of_nonneg_of_le (fun m => tsum_nonneg fun n => hR0 _) (fun m => (hrow m).2.2) hsU.summable
  have hRS : Summable R := (summable_prod_of_nonneg (fun p => hR0 p)).2 ⟨fun m => (hrow m).1, hRowS⟩
  have hprod : ∑' p : ℤ × ℤ, R p = ∑' m : ℤ, ∑' n : ℤ, R (m, n) := hRS.tsum_prod' fun m => (hrow m).1
  have hZ : epsteinR σ z = z.im ^ σ * ∑' p : ℤ × ℤ, R p := by
    rw [epsteinR, ← tsum_mul_left, ← (finTwoArrowEquiv ℤ).symm.tsum_eq
      (fun v : Fin 2 → ℤ => (z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ σ)]
    refine tsum_congr fun p => ?_
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [normSq_lattice, div_rpow_eq hy.le (by positivity)]
  have hlo := hsL.summable.tsum_le_tsum (fun m => (hrow m).2.1) hRowS
  have hup := hRowS.tsum_le_tsum (fun m => (hrow m).2.2) hsU.summable
  rw [hZ, hprod]
  constructor
  · rw [← hsL.tsum_eq]
    exact mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hy.le _)
  · rw [← hsU.tsum_eq]
    exact mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hy.le _)

/-! ## 7. The residue of the Epstein sum -/

/-- `ζ(2σ) → ζ(2) = π²/6` as `σ → 1⁺`. -/
theorem tendsto_zetaR_two_mul : Tendsto (fun σ : ℝ => zetaR (2 * σ)) (𝓝[>] 1) (𝓝 (π ^ 2 / 6)) := by
  rw [← hasSum_zeta_two.tsum_eq]
  show Tendsto (fun σ : ℝ => ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * σ)) (𝓝[>] 1) (𝓝 (∑' n : ℕ, 1 / (n : ℝ) ^ 2))
  refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => 1 / (n : ℝ) ^ 2)
    hasSum_zeta_two.summable (fun n => ?_) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have h2 : (2 : ℝ) * σ ≠ 0 := by have : (1 : ℝ) < σ := hσ; positivity
      simp [Real.zero_rpow h2]
    · have hc : ContinuousAt (fun σ : ℝ => 1 / (n : ℝ) ^ (2 * σ)) 1 :=
        continuousAt_const.div (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
          (Or.inl (by positivity))) (by positivity)
      have h1 : Tendsto (fun σ : ℝ => 1 / (n : ℝ) ^ (2 * σ)) (𝓝 1) (𝓝 (1 / (n : ℝ) ^ 2)) := by
        simpa using hc.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by positivity : (2 : ℝ) * σ ≠ 0)]
    · apply one_div_le_one_div_of_le (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast; linarith)

/-- `(σ − 1) ζ(2σ − 1) → ½` as `σ → 1⁺`. -/
theorem tendsto_sub_mul_zetaR : Tendsto (fun σ : ℝ => (σ - 1) * zetaR (2 * σ - 1)) (𝓝[>] 1) (𝓝 (1 / 2)) := by
  have hmap : Tendsto (fun σ : ℝ => 2 * σ - 1) (𝓝[>] 1) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ => 2 * σ - 1) (𝓝 1) (𝓝 (2 * 1 - 1)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto 1
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ1 : (1 : ℝ) < σ := hσ
      show (1 : ℝ) < 2 * σ - 1
      linarith
  have h := (tendsto_sub_mul_tsum_nat_rpow.comp hmap).const_mul (1 / 2)
  rw [mul_one] at h
  refine h.congr fun σ => ?_
  simp only [Function.comp_apply, zetaR]
  ring

theorem rpow_le_rpow_add_rpow {y a b e : ℝ} (hy : 0 < y) (ha : a ≤ e) (hb : e ≤ b) :
    y ^ e ≤ y ^ a + y ^ b := by
  rcases le_or_gt 1 y with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h hb).trans (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hy h.le ha).trans (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))

theorem zetaR_sub_mul_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) : (σ - 1) * zetaR (2 * σ - 1) ≤ 3 / 2 := by
  have h := zetaR_le (by linarith : 1 < 2 * σ - 1)
  have hs : 0 < σ - 1 := by linarith
  have hs' : σ - 1 ≠ 0 := hs.ne'
  calc (σ - 1) * zetaR (2 * σ - 1) ≤ (σ - 1) * (1 + 1 / (2 * σ - 1 - 1)) := mul_le_mul_of_nonneg_left h hs.le
    _ = σ - 1 + 1 / 2 := by rw [show 2 * σ - 1 - 1 = 2 * (σ - 1) by ring]; field_simp
    _ ≤ 3 / 2 := by linarith

/-- The two sides of `epsteinR_bounds`, times `σ − 1`, over `2ζ(2σ)`. -/
theorem epsteinR_sandwich {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    ((σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) + (-4) * (z.im ^ (-σ) * zetaR (2 * σ))) +
        4 * (z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)))) / (2 * zetaR (2 * σ)) ≤
      (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ)) ∧
    (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ)) ≤
      ((σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) + 4 * (z.im ^ (-σ) * zetaR (2 * σ))) +
        4 * (z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)))) / (2 * zetaR (2 * σ)) := by
  have hy : 0 < z.im := z.im_pos
  obtain ⟨hl, hu⟩ := epsteinR_bounds hσ z
  have e1 : z.im ^ σ * z.im ^ (1 - 2 * σ) = z.im ^ (1 - σ) := by rw [← Real.rpow_add hy]; ring_nf
  have e2 : z.im ^ σ * z.im ^ (-(2 * σ)) = z.im ^ (-σ) := by rw [← Real.rpow_add hy]; ring_nf
  have hZ : 0 < 2 * zetaR (2 * σ) := by linarith [one_le_zetaR (by linarith : 1 < 2 * σ)]
  have hs : 0 ≤ σ - 1 := by linarith
  have hlo := mul_le_mul_of_nonneg_left hl hs
  have hup := mul_le_mul_of_nonneg_left hu hs
  set Z2 := zetaR (2 * σ)
  set Z1 := zetaR (2 * σ - 1)
  set J := halfJ σ
  have eL : (σ - 1) * (z.im ^ σ * (2 * Z2 + 2 * (2 * (Z1 * z.im ^ (1 - 2 * σ) * J) -
      2 * (Z2 * z.im ^ (-(2 * σ)))))) = (σ - 1) * (2 * z.im ^ σ * Z2 + (-4) * (z.im ^ (-σ) * Z2)) +
        4 * (z.im ^ (1 - σ) * J * ((σ - 1) * Z1)) := by
    rw [← e1, ← e2]; ring
  have eU : (σ - 1) * (z.im ^ σ * (2 * Z2 + 2 * (2 * (Z2 * z.im ^ (-(2 * σ))) +
      2 * (Z1 * z.im ^ (1 - 2 * σ) * J)))) = (σ - 1) * (2 * z.im ^ σ * Z2 + 4 * (z.im ^ (-σ) * Z2)) +
        4 * (z.im ^ (1 - σ) * J * ((σ - 1) * Z1)) := by
    rw [← e1, ← e2]; ring
  rw [eL] at hlo
  rw [eU] at hup
  exact ⟨div_le_div_of_nonneg_right hlo hZ.le, div_le_div_of_nonneg_right hup hZ.le⟩

/-- **The residue of the Epstein sum**: `(σ − 1) ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ)) → 3/π` as `σ → 1⁺`. -/
theorem tendsto_epsteinR (z : ℍ) :
    Tendsto (fun σ : ℝ => (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ))) (𝓝[>] 1) (𝓝 (3 / π)) := by
  have hy : 0 < z.im := z.im_pos
  have t1 : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => σ - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have tY : Tendsto (fun σ : ℝ => z.im ^ σ) (𝓝[>] 1) (𝓝 (z.im ^ (1 : ℝ))) :=
    (continuousAt_const.rpow continuousAt_id (Or.inl hy.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have tYn : Tendsto (fun σ : ℝ => z.im ^ (-σ)) (𝓝[>] 1) (𝓝 (z.im ^ (-(1 : ℝ)))) :=
    (continuousAt_const.rpow continuousAt_id.neg (Or.inl hy.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have tY1 : Tendsto (fun σ : ℝ => z.im ^ (1 - σ)) (𝓝[>] 1) (𝓝 (z.im ^ ((1 : ℝ) - 1))) :=
    (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hy.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [sub_self, Real.rpow_zero] at tY1
  have hlim : ∀ c : ℝ, Tendsto (fun σ : ℝ => ((σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) +
      c * (z.im ^ (-σ) * zetaR (2 * σ))) + 4 * (z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)))) /
      (2 * zetaR (2 * σ))) (𝓝[>] 1) (𝓝 (3 / π)) := by
    intro c
    have h := ((t1.mul (((tY.const_mul 2).mul tendsto_zetaR_two_mul).add
      ((tYn.mul tendsto_zetaR_two_mul).const_mul c))).add
      (((tY1.mul tendsto_halfJ).mul tendsto_sub_mul_zetaR).const_mul 4)).div
      (tendsto_zetaR_two_mul.const_mul 2) (by positivity)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hv : (0 * (2 * z.im ^ (1 : ℝ) * (π ^ 2 / 6) + c * (z.im ^ (-(1 : ℝ)) * (π ^ 2 / 6))) +
        4 * (1 * (π / 2) * (1 / 2))) / (2 * (π ^ 2 / 6)) = 3 / π := by
      field_simp
      ring
    rw [hv] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-4)) (hlim 4) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (epsteinR_sandwich hσ z).1
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (epsteinR_sandwich hσ z).2

/-- **A bound uniform near `σ = 1`**: for `σ ∈ (1, 2]` and `Im z > ½`,
`(σ − 1) ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ)) ≤ 29 + y²`. -/
theorem epsteinR_pole_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) {z : ℍ} (hy : 1 / 2 < z.im) :
    (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ)) ≤ 29 + z.im ^ 2 := by
  have hy0 : 0 < z.im := z.im_pos
  have hu := (epsteinR_sandwich hσ z).2
  refine hu.trans ?_
  have hZ2 : 1 ≤ zetaR (2 * σ) := one_le_zetaR (by linarith)
  have hZ1 : 0 ≤ (σ - 1) * zetaR (2 * σ - 1) :=
    mul_nonneg (by linarith) (by linarith [one_le_zetaR (by linarith : 1 < 2 * σ - 1)])
  have hZ1' := zetaR_sub_mul_le hσ hσ2
  have hJ0 := halfJ_nonneg σ
  have hJ : halfJ σ ≤ 2 := (halfJ_le hσ.le).trans (by linarith [Real.pi_lt_four])
  have hyσ : z.im ^ σ ≤ 1 + z.im ^ 2 := by
    have := rpow_le_rpow_add_rpow hy0 (show (0 : ℝ) ≤ σ by linarith) hσ2
    rwa [Real.rpow_zero, Real.rpow_two] at this
  have h2 : z.im ^ (-2 : ℝ) ≤ 4 := by
    rw [Real.rpow_neg hy0.le, Real.rpow_two, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : z.im ^ (-1 : ℝ) ≤ 2 := by
    rw [Real.rpow_neg_one, inv_le_comm₀ hy0 (by norm_num)]
    linarith
  have hyn : z.im ^ (-σ) ≤ 5 := by
    have := rpow_le_rpow_add_rpow hy0 (show (-2 : ℝ) ≤ -σ by linarith) (show -σ ≤ 0 by linarith)
    rw [Real.rpow_zero] at this
    linarith
  have hy1 : z.im ^ (1 - σ) ≤ 3 := by
    have := rpow_le_rpow_add_rpow hy0 (show (-1 : ℝ) ≤ 1 - σ by linarith) (show 1 - σ ≤ 0 by linarith)
    rw [Real.rpow_zero] at this
    linarith
  have hyσ0 := Real.rpow_nonneg hy0.le σ
  have hyn0 := Real.rpow_nonneg hy0.le (-σ)
  have hy10 := Real.rpow_nonneg hy0.le (1 - σ)
  have a1 : (σ - 1) * z.im ^ σ ≤ 1 + z.im ^ 2 := by nlinarith
  have a2 : (σ - 1) * z.im ^ (-σ) ≤ 5 := by nlinarith
  have a3 : z.im ^ (1 - σ) * halfJ σ ≤ 6 := by nlinarith
  have a4 : z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)) ≤ 9 := by
    have := mul_le_mul a3 hZ1' hZ1 (by norm_num)
    linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) + 4 * (z.im ^ (-σ) * zetaR (2 * σ))) =
      2 * zetaR (2 * σ) * ((σ - 1) * z.im ^ σ) + 4 * zetaR (2 * σ) * ((σ - 1) * z.im ^ (-σ)) := by ring
  rw [e]
  nlinarith

end RH.BilliardBound
