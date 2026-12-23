import Vendor.Whole.Dec23.RotorLeeYang.RotorProof

/-!
# One rotor in a strong real field

* `concentration`: in a real field `h ≥ h₀(η)` along the first component the mean distance of a rotor to that direction is at most `η`.
* `site_compare`: the law of one rotor with weight `exp e` changes little, against any observable `f`, when `e` changes by a function whose
  variation is bounded by the distance to the field: by at most `2 b c e^{8K} ρ`, `b` the oscillation of `f`, `ρ` the mean distance.

Why it is here: it makes the law of one spin given the others depend weakly on them, the input of the decay of correlations at strong
field.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Filter Topology MeasureTheory

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-! ## One spin in a strong field -/

/-- The direction of the field. -/
noncomputable def north : Rotor m := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The distance of a spin to the direction of the field. -/
noncomputable def gap (t : Rotor m) : ℝ := ‖(t : EuclideanSpace ℝ (Fin (m + 2))) - (north : Rotor m)‖

theorem gap_nonneg (t : Rotor m) : 0 ≤ gap t := norm_nonneg _

theorem gap_sq (t : Rotor m) : gap t ^ 2 = 2 - 2 * fst t := by
  have h1 : ‖(t : EuclideanSpace ℝ (Fin (m + 2)))‖ = 1 := mem_sphere_zero_iff_norm.1 t.2
  have h2 : ‖((north : Rotor m) : EuclideanSpace ℝ (Fin (m + 2)))‖ = 1 := mem_sphere_zero_iff_norm.1 (north : Rotor m).2
  have h3 : inner ℝ (t : EuclideanSpace ℝ (Fin (m + 2))) ((north : Rotor m) : EuclideanSpace ℝ (Fin (m + 2))) = fst t := by
    simp [north, fst, EuclideanSpace.inner_single_right]
  rw [gap, norm_sub_sq_real, h1, h2, h3]; ring

theorem gap_le_two (t : Rotor m) : gap t ≤ 2 := by
  have h := gap_sq t
  have h1 := (abs_le.1 (abs_fst_le t)).1
  nlinarith [gap_nonneg t]

theorem continuous_gap : Continuous (gap : Rotor m → ℝ) := (continuous_subtype_val.sub continuous_const).norm

theorem continuous_fst0 : Continuous (fst : Rotor m → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val

theorem continuous_dotR_left (s : Rotor m) : Continuous fun t : Rotor m => dotR t s := by
  simp only [dotR_eq_inner]; exact continuous_subtype_val.inner continuous_const

/-- Changing the neighbour changes the energy by at most twice the distance to the field, up to a constant. -/
theorem dotR_sub_le (t s s' : Rotor m) : |(dotR t s' - dotR t s) - (dotR north s' - dotR north s)| ≤ 2 * gap t := by
  have e : (dotR t s' - dotR t s) - (dotR north s' - dotR north s)
      = inner ℝ ((t : EuclideanSpace ℝ (Fin (m + 2))) - (north : Rotor m)) ((s' : EuclideanSpace ℝ (Fin (m + 2))) - s) := by
    simp only [dotR_eq_inner, inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ‖(s' : EuclideanSpace ℝ (Fin (m + 2))) - s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 s'.2, mem_sphere_zero_iff_norm.1 s.2]; norm_num
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

theorem integrableR {f : Rotor m → ℝ} (hf : Continuous f) : Integrable f (rotorMeasure m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem abs_int_sub_le {f g h : Rotor m → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hle : ∀ t, |f t - g t| ≤ h t) :
    |∫ t, f t ∂rotorMeasure m - ∫ t, g t ∂rotorMeasure m| ≤ ∫ t, h t ∂rotorMeasure m := by
  rw [← integral_sub (integrableR hf) (integrableR hg)]
  exact abs_integral_le_integral_abs.trans (integral_mono (integrableR (hf.sub hg).abs) (integrableR hh) hle)

theorem int_split (c : ℝ) {f φ ψ : Rotor m → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ t, f t = c * φ t + ψ t) :
    ∫ t, f t ∂rotorMeasure m = c * ∫ t, φ t ∂rotorMeasure m + ∫ t, ψ t ∂rotorMeasure m := by
  simp only [h]
  rw [integral_add ((integrableR hφ).const_mul c) (integrableR hψ), integral_const_mul]

theorem cap_pos {a : ℝ} (ha : a < 1) : 0 < (rotorMeasure m).real {t | a < fst t} := by
  have hopen : IsOpen {t : Rotor m | a < fst t} := isOpen_lt continuous_const continuous_fst0
  have hne : {t : Rotor m | a < fst t}.Nonempty := ⟨north, by simpa [north, fst] using ha⟩
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere {t | a < fst t} ≠ 0 := (hopen.measure_pos _ hne).ne'
  have h2 : rotorMeasure m {t | a < fst t} ≠ 0 := by
    rw [rotorMeasure, Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) h1
  exact ENNReal.toReal_pos h2 (measure_ne_top _ _)

/-- **Concentration in the direction of a strong field.** -/
theorem concentration {η : ℝ} (hη : 0 < η) : ∃ h₀ : ℝ, 0 ≤ h₀ ∧ ∀ h, h₀ ≤ h →
    ∫ t : Rotor m, gap t * Real.exp (h * fst t) ∂rotorMeasure m ≤ η * ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m := by
  set M := (rotorMeasure m).real {t | 1 - η ^ 2 / 16 < fst t} with hM
  have hMpos : 0 < M := cap_pos (by have := pow_pos hη 2; linarith)
  refine ⟨64 / (η ^ 3 * M), by positivity, fun h hh => ?_⟩
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  have hexpc : Continuous fun t : Rotor m => Real.exp (h * fst t) := Real.continuous_exp.comp (continuous_const.mul continuous_fst0)
  -- the pointwise bound
  have hpt : ∀ t : Rotor m, gap t * Real.exp (h * fst t) ≤ η / 2 * Real.exp (h * fst t) + 2 * Real.exp (h * (1 - η ^ 2 / 8)) := by
    intro t
    rcases le_or_gt (gap t) (η / 2) with hg | hg
    · have h1 := mul_le_mul_of_nonneg_right hg (Real.exp_nonneg (h * fst t))
      have h2 := Real.exp_nonneg (h * (1 - η ^ 2 / 8))
      linarith
    · have h1 : fst t ≤ 1 - η ^ 2 / 8 := by
        have h2 := gap_sq t
        have h3 : (η / 2) ^ 2 < gap t ^ 2 := pow_lt_pow_left₀ hg (by positivity) two_ne_zero
        linarith
      have h2 : Real.exp (h * fst t) ≤ Real.exp (h * (1 - η ^ 2 / 8)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hh0)
      have h3 := mul_le_mul (gap_le_two t) h2 (Real.exp_nonneg _) (by norm_num)
      have h4 : 0 ≤ η / 2 * Real.exp (h * fst t) := by positivity
      linarith
  have hupper : ∫ t : Rotor m, gap t * Real.exp (h * fst t) ∂rotorMeasure m
      ≤ η / 2 * ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m + 2 * Real.exp (h * (1 - η ^ 2 / 8)) := by
    have h1 := integral_mono (integrableR (continuous_gap.mul hexpc))
      (((integrableR hexpc).const_mul (η / 2)).add (integrable_const (2 * Real.exp (h * (1 - η ^ 2 / 8))))) hpt
    refine h1.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add ((integrableR hexpc).const_mul _) (integrable_const _), integral_const_mul]; simp
  -- the partition function is at least the contribution of the cap
  have hlower : M * Real.exp (h * (1 - η ^ 2 / 16)) ≤ ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m := by
    have hmeas : MeasurableSet {t : Rotor m | 1 - η ^ 2 / 16 < fst t} := (isOpen_lt continuous_const continuous_fst0).measurableSet
    have h1 := integral_mono ((integrable_const (Real.exp (h * (1 - η ^ 2 / 16)))).indicator hmeas) (integrableR hexpc) (fun t => by
      by_cases ht : t ∈ {t : Rotor m | 1 - η ^ 2 / 16 < fst t}
      · rw [Set.indicator_of_mem ht]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt ht) hh0)
      · rw [Set.indicator_of_notMem ht]; exact Real.exp_nonneg _)
    rw [integral_indicator_const _ hmeas, smul_eq_mul] at h1
    exact h1
  -- compare the exponentials
  have hcmp : 2 * Real.exp (h * (1 - η ^ 2 / 8)) ≤ η / 2 * (M * Real.exp (h * (1 - η ^ 2 / 16))) := by
    have e : Real.exp (h * (1 - η ^ 2 / 16)) = Real.exp (h * (1 - η ^ 2 / 8)) * Real.exp (h * (η ^ 2 / 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 4 / (η * M) ≤ Real.exp (h * (η ^ 2 / 16)) := by
      have h2 := Real.add_one_le_exp (h * (η ^ 2 / 16))
      have h3 : 4 / (η * M) ≤ h * (η ^ 2 / 16) := by
        have := mul_le_mul_of_nonneg_right hh (show 0 ≤ η ^ 2 / 16 by positivity)
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [e]
    nlinarith [Real.exp_pos (h * (1 - η ^ 2 / 8))]
  have h4 := mul_le_mul_of_nonneg_left hlower (show 0 ≤ η / 2 by positivity)
  linarith

/-- The mean of `f` with weight `exp e`. -/
noncomputable def siteMean (e f : Rotor m → ℝ) : ℝ :=
  (∫ t, f t * Real.exp (e t) ∂rotorMeasure m) / ∫ t, Real.exp (e t) ∂rotorMeasure m

theorem exp_int_pos {e : Rotor m → ℝ} (he : Continuous e) : 0 < ∫ t, Real.exp (e t) ∂rotorMeasure m := by
  refine (integral_pos_iff_support_of_nonneg (fun t => Real.exp_nonneg _) (integrableR (Real.continuous_exp.comp he))).2 ?_
  have : Function.support (fun t => Real.exp (e t)) = Set.univ := Set.eq_univ_of_forall fun t => (Real.exp_pos _).ne'
  rw [this, measure_univ]; exact one_pos

/-- **The law of one spin depends little on the energy when it is concentrated.** -/
theorem site_compare {e κ f f' : Rotor m → ℝ} (he : Continuous e) (hκ : Continuous κ) (hf : Continuous f) (hf' : Continuous f')
    {a b c K ρ : ℝ} (hc : 0 ≤ c) (hcK : c ≤ 2 * K) (hff : ∀ t, |f' t - f t| ≤ a) (hb : ∀ t, |f t - f north| ≤ b)
    (hκc : ∀ t, |κ t - κ north| ≤ c * gap t)
    (hρ : ∫ t, gap t * Real.exp (e t) ∂rotorMeasure m ≤ ρ * ∫ t, Real.exp (e t) ∂rotorMeasure m) :
    |siteMean (fun t => e t + κ t) f' - siteMean e f| ≤ a + 2 * b * c * Real.exp (8 * K) * ρ := by
  set W := ∫ t, Real.exp (e t) ∂rotorMeasure m with hW
  have hWpos : 0 < W := exp_int_pos he
  have hEc : Continuous fun t => Real.exp (e t) := Real.continuous_exp.comp he
  let g : Rotor m → ℝ := fun t => Real.exp (κ t - κ north)
  have hg : Continuous g := Real.continuous_exp.comp (hκ.sub continuous_const)
  have hκ4 : ∀ t, |κ t - κ north| ≤ 4 * K := fun t => (hκc t).trans (by
    have := gap_le_two t; have := gap_nonneg t; nlinarith)
  have hK : 0 ≤ K := by linarith
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb north)
  -- the normalisation
  set W' := ∫ t, g t * Real.exp (e t) ∂rotorMeasure m with hW'
  have hW'1 : Real.exp (-(4 * K)) * W ≤ W' := by
    rw [hW, ← integral_const_mul]
    refine integral_mono ((integrableR hEc).const_mul _) (integrableR (hg.mul hEc)) fun t => ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by have := (abs_le.1 (hκ4 t)).1; linarith)) (Real.exp_nonneg _)
  have hW'pos : 0 < W' := lt_of_lt_of_le (by positivity) hW'1
  have hform : ∀ F : Rotor m → ℝ, Continuous F → siteMean (fun t => e t + κ t) F = (∫ t, F t * (g t * Real.exp (e t)) ∂rotorMeasure m) / W' := by
    intro F _
    have h1 : ∀ t, Real.exp (e t + κ t) = Real.exp (κ north) * (g t * Real.exp (e t)) := fun t => by
      simp only [g]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    unfold siteMean
    simp only [h1]
    have h2 : ∀ t, F t * (Real.exp (κ north) * (g t * Real.exp (e t))) = Real.exp (κ north) * (F t * (g t * Real.exp (e t))) := fun t => by ring
    simp only [h2]
    rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  -- the change of the observable
  have hstep1 : |siteMean (fun t => e t + κ t) f' - siteMean (fun t => e t + κ t) f| ≤ a := by
    rw [hform f' hf', hform f hf, ← sub_div, abs_div, abs_of_pos hW'pos, div_le_iff₀ hW'pos, hW', ← integral_const_mul]
    refine abs_int_sub_le (hf'.mul (hg.mul hEc)) (hf.mul (hg.mul hEc)) (continuous_const.mul (hg.mul hEc)) fun t => ?_
    have h0 : 0 ≤ g t * Real.exp (e t) := by positivity
    rw [← sub_mul, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hff t) h0
  -- the change of the law
  let f0 : Rotor m → ℝ := fun t => f t - f north
  have hf0 : Continuous f0 := hf.sub continuous_const
  have hgap : ∀ t, |g t - 1| ≤ c * Real.exp (4 * K) * gap t := by
    intro t
    set x := κ t - κ north with hx
    have h1 : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
      have h2 := Real.add_one_le_exp x
      have h3 := Real.add_one_le_exp (-x)
      have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
        nlinarith [Real.exp_pos x]
      · rw [abs_of_nonpos h0, abs_of_nonpos (by have := Real.exp_le_one_iff.2 h0; linarith)]
        have h5 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
        nlinarith
    refine h1.trans ?_
    calc |x| * Real.exp |x| ≤ (c * gap t) * Real.exp (4 * K) :=
          mul_le_mul (hκc t) (Real.exp_le_exp.2 (hκ4 t)) (Real.exp_nonneg _) (mul_nonneg hc (gap_nonneg t))
      _ = _ := by ring
  have hI : ∫ t, |g t - 1| * Real.exp (e t) ∂rotorMeasure m ≤ c * Real.exp (4 * K) * (ρ * W) := by
    calc _ ≤ ∫ t, c * Real.exp (4 * K) * (gap t * Real.exp (e t)) ∂rotorMeasure m := by
          refine integral_mono (integrableR ((hg.sub continuous_const).abs.mul hEc)) ((integrableR (continuous_gap.mul hEc)).const_mul _) fun t => ?_
          have := mul_le_mul_of_nonneg_right (hgap t) (Real.exp_nonneg (e t))
          simp only; linarith
      _ = c * Real.exp (4 * K) * ∫ t, gap t * Real.exp (e t) ∂rotorMeasure m := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hρ (by positivity)
  set I := ∫ t, |g t - 1| * Real.exp (e t) ∂rotorMeasure m with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun t => by positivity
  -- numerators
  set A := ∫ t, f0 t * Real.exp (e t) ∂rotorMeasure m with hA
  set A' := ∫ t, f0 t * (g t * Real.exp (e t)) ∂rotorMeasure m with hA'
  have hAA : |A' - A| ≤ b * I := by
    rw [hA', hA, hIdef, ← integral_const_mul]
    refine abs_int_sub_le (hf0.mul (hg.mul hEc)) (hf0.mul hEc) (continuous_const.mul ((hg.sub continuous_const).abs.mul hEc)) fun t => ?_
    rw [show f0 t * (g t * Real.exp (e t)) - f0 t * Real.exp (e t) = f0 t * ((g t - 1) * Real.exp (e t)) by ring, abs_mul, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb t) (by positivity)
  have hAb : |A| ≤ b * W := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [hW, ← integral_const_mul]
    refine integral_mono (integrableR ((hf0.mul hEc).abs)) ((integrableR hEc).const_mul _) fun t => ?_
    simp only
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb t) (Real.exp_nonneg _)
  have hWW : |W' - W| ≤ I := by
    rw [hW', hW, hIdef]
    refine abs_int_sub_le (hg.mul hEc) hEc ((hg.sub continuous_const).abs.mul hEc) fun t => ?_
    rw [show g t * Real.exp (e t) - Real.exp (e t) = (g t - 1) * Real.exp (e t) by ring, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hstep2 : |siteMean (fun t => e t + κ t) f - siteMean e f| ≤ 2 * b * I / W' := by
    have e1 : siteMean (fun t => e t + κ t) f = f north + A' / W' := by
      have : ∫ t, f t * (g t * Real.exp (e t)) ∂rotorMeasure m = f north * W' + ∫ t, f0 t * (g t * Real.exp (e t)) ∂rotorMeasure m := by
        rw [hW']; exact int_split (f north) (hg.mul hEc) (hf0.mul (hg.mul hEc)) fun t => by simp only [f0]; ring
      rw [hform f hf, this, ← hA']; field_simp
    have e2 : siteMean e f = f north + A / W := by
      have : ∫ t, f t * Real.exp (e t) ∂rotorMeasure m = f north * W + A := by
        rw [hW, hA]; exact int_split (f north) hEc (hf0.mul hEc) fun t => by simp only [f0]; ring
      rw [siteMean, this, ← hW]; field_simp
    rw [e1, e2]
    have e3 : f north + A' / W' - (f north + A / W) = (A' - A) / W' + A / W * ((W - W') / W') := by field_simp; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(A' - A) / W'| ≤ b * I / W' := by rw [abs_div, abs_of_pos hW'pos]; exact div_le_div_of_nonneg_right hAA hW'pos.le
    have h2 : |A / W| ≤ b := by rw [abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]; exact hAb
    have h3 : |(W - W') / W'| ≤ I / W' := by
      rw [abs_div, abs_of_pos hW'pos, abs_sub_comm]; exact div_le_div_of_nonneg_right hWW hW'pos.le
    have h4 : |A / W * ((W - W') / W')| ≤ b * (I / W') := by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hb0
    calc _ ≤ b * I / W' + b * (I / W') := add_le_add h1 h4
      _ = _ := by ring
  have hstep3 : 2 * b * I / W' ≤ 2 * b * c * Real.exp (8 * K) * ρ := by
    have hρ0 : 0 ≤ ρ * W := le_trans (integral_nonneg fun t => mul_nonneg (gap_nonneg t) (Real.exp_nonneg _)) hρ
    have hρ1 : 0 ≤ ρ := nonneg_of_mul_nonneg_left hρ0 hWpos
    rw [div_le_iff₀ hW'pos]
    have h1 : 2 * b * I ≤ 2 * b * (c * Real.exp (4 * K) * (ρ * W)) := mul_le_mul_of_nonneg_left hI (by positivity)
    have h2 : 2 * b * c * Real.exp (8 * K) * ρ * (Real.exp (-(4 * K)) * W) ≤ 2 * b * c * Real.exp (8 * K) * ρ * W' :=
      mul_le_mul_of_nonneg_left hW'1 (by positivity)
    have h3 : Real.exp (8 * K) * Real.exp (-(4 * K)) = Real.exp (4 * K) := by rw [← Real.exp_add]; congr 1; ring
    have h4 : 2 * b * c * Real.exp (8 * K) * ρ * (Real.exp (-(4 * K)) * W) = 2 * b * (c * Real.exp (4 * K) * (ρ * W)) := by
      rw [← h3]; ring
    linarith
  calc _ ≤ |siteMean (fun t => e t + κ t) f' - siteMean (fun t => e t + κ t) f| + |siteMean (fun t => e t + κ t) f - siteMean e f| := abs_sub_le _ _ _
    _ ≤ a + 2 * b * c * Real.exp (8 * K) * ρ := add_le_add hstep1 (hstep2.trans hstep3)

end RH.RotorLeeYang
