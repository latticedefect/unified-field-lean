import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The sum over all directions of the sky

For `EnergyLoss.lean`: what a source sends out is added up over the unit sphere of directions.

* `sky F`: the integral of `F` over the unit sphere of space, with the usual area.
* **`polar`**: an integral over space of a function of the distance times a function of the direction is the product of the two integrals.
* **`sky_one`**, **`sky_two`**, **`sky_four`**: `4π`, `(4π/3) δ`, `(4π/15)(δδ + δδ + δδ)`: the means of 1, `n_i n_j` and `n_i n_j n_k n_l`.
* `lam n M`: the square of the part of `M` that is across `n` and has no trace, twice the square of each of a gravitational wave's two shapes. **`lam_nonneg`**; **`sky_lam`**: over the sky it is `(8π/5)(Σ M_ij² − ⅓ (Σ M_ii)²)`. The `1/5` of Einstein's formula is this.

**How.** The moments are those of `e^{−|y|²}`, which is a product over the three axes.

**Triviality check.** All of it is known. The tree had sphere averages in dimension 24 (`SphereAvgMoments`), and not in 3.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open MeasureTheory Set WithLp

/-! ## 1. Space as distance and direction -/

/-- The directions. -/
abbrev Dirs := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **The integral over all directions.** -/
def sky (F : (Fin 3 → ℝ) → ℝ) : ℝ := ∫ n : Dirs, F (ofLp n.1) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

theorem dim3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp

/-- **Distance and direction.** -/
theorem polar (g : ℝ → ℝ) (F : (Fin 3 → ℝ) → ℝ) :
    ∫ y : Fin 3 → ℝ, g ‖toLp 2 y‖ * F (‖toLp 2 y‖⁻¹ • y) = (∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * g ρ) * sky F := by
  have h1 : ∫ y : Fin 3 → ℝ, g ‖toLp 2 y‖ * F (‖toLp 2 y‖⁻¹ • y) = ∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * F (‖x‖⁻¹ • ofLp x) :=
    (PiLp.volume_preserving_toLp (Fin 3)).integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding fun x : EuclideanSpace ℝ (Fin 3) => g ‖x‖ * F (‖x‖⁻¹ • ofLp x)
  have h2 : ∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * F (‖x‖⁻¹ • ofLp x) = ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), g ‖x.1‖ * F (‖x.1‖⁻¹ • ofLp x.1) ∂(Measure.comap Subtype.val volume) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun x : EuclideanSpace ℝ (Fin 3) => g ‖x‖ * F (‖x‖⁻¹ • ofLp x), restrict_compl_singleton]
  have h3 : ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), g ‖x.1‖ * F (‖x.1‖⁻¹ • ofLp x.1) ∂(Measure.comap Subtype.val volume) =
      ∫ p : Dirs × Ioi (0 : ℝ), F (ofLp p.1.1) * g p.2.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod (.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1)) := by
    rw [← (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _) fun p : Dirs × Ioi (0 : ℝ) => F (ofLp p.1.1) * g p.2.1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [mul_comm]
  have h4 : ∫ ρ : Ioi (0 : ℝ), g ρ.1 ∂(Measure.volumeIoiPow 2) = ∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * g ρ := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ 2) • g a, setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
    · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  rw [h1, h2, h3, dim3, integral_prod_mul (fun n : Dirs => F (ofLp n.1)) fun ρ : Ioi (0 : ℝ) => g ρ.1, h4, sky, mul_comm]

/-! ## 2. The moments -/

/-- The moments of `e^{−x²}`. -/
def bell (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k * Real.exp (-x ^ 2)

theorem bell_int (k : ℕ) : Integrable fun x : ℝ => x ^ k * Real.exp (-x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq one_pos (s := (k : ℝ)) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  simpa using h

theorem bell_zero : bell 0 = √Real.pi := by
  have h := integral_gaussian 1
  simpa [bell] using h

theorem bell_one : bell 1 = 0 := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x : ℝ => Real.exp (-x ^ 2)) (f' := fun x => -2 * (x ^ 1 * Real.exp (-x ^ 2))) (fun x => by
    refine ((hasDerivAt_pow 2 x).fun_neg.exp).congr_deriv ?_; push_cast; ring) ((bell_int 1).const_mul _) (by simpa using bell_int 0)
  rw [integral_const_mul] at h
  have : bell 1 = ∫ x : ℝ, x ^ 1 * Real.exp (-x ^ 2) := rfl
  rw [this]; linarith

theorem bell_step (k : ℕ) : bell (k + 2) = (k + 1) / 2 * bell k := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x : ℝ => x ^ (k + 1) * Real.exp (-x ^ 2)) (f' := fun x => (k + 1) * (x ^ k * Real.exp (-x ^ 2)) - 2 * (x ^ (k + 2) * Real.exp (-x ^ 2))) (fun x => by
    refine ((hasDerivAt_pow (k + 1) x).fun_mul (hasDerivAt_pow 2 x).fun_neg.exp).congr_deriv ?_; push_cast; ring) (((bell_int k).const_mul _).sub ((bell_int (k + 2)).const_mul _)) (bell_int (k + 1))
  rw [integral_sub ((bell_int k).const_mul _) ((bell_int (k + 2)).const_mul _), integral_const_mul, integral_const_mul] at h
  have e1 : bell k = ∫ x : ℝ, x ^ k * Real.exp (-x ^ 2) := rfl
  have e2 : bell (k + 2) = ∫ x : ℝ, x ^ (k + 2) * Real.exp (-x ^ 2) := rfl
  rw [e1, e2]; linarith

theorem bells : bell 2 = √Real.pi / 2 ∧ bell 3 = 0 ∧ bell 4 = 3 * √Real.pi / 4 ∧ bell 6 = 15 * √Real.pi / 8 := by
  have h2 := bell_step 0; have h3 := bell_step 1; have h4 := bell_step 2; have h6 := bell_step 4
  rw [bell_zero] at h2; rw [bell_one] at h3; norm_num at h2 h3 h4 h6
  rw [h2] at h4; rw [h4] at h6
  exact ⟨by rw [h2]; ring, h3, by rw [h4]; ring, by rw [h6]; ring⟩

theorem norm_sq3 (y : Fin 3 → ℝ) : ‖toLp 2 y‖ ^ 2 = ∑ a, y a ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp

/-- The product of the powers `c a` of the coordinates. -/
def mono (c : Fin 3 → ℕ) (y : Fin 3 → ℝ) : ℝ := ∏ a, y a ^ c a

theorem mono_smul (c : Fin 3 → ℕ) (s : ℝ) (y : Fin 3 → ℝ) : mono c (s • y) = s ^ (∑ a, c a) * mono c y := by
  simp only [mono, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Every moment of the sky.** -/
theorem sky_mono (c : Fin 3 → ℕ) (he : Even (∑ a, c a)) : bell (∑ a, c a + 2) / 2 * sky (mono c) = ∏ a, bell (c a) := by
  have l : ∫ y : Fin 3 → ℝ, ∏ a, (y a ^ c a * Real.exp (-y a ^ 2)) = ∏ a, bell (c a) := integral_fintype_prod_volume_eq_prod fun a x => x ^ c a * Real.exp (-x ^ 2)
  have p := polar (fun ρ => ρ ^ (∑ a, c a) * Real.exp (-ρ ^ 2)) (mono c)
  have r : ∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * (ρ ^ (∑ a, c a) * Real.exp (-ρ ^ 2)) = bell (∑ a, c a + 2) / 2 := by
    have h := integral_comp_abs (f := fun x : ℝ => x ^ (∑ a, c a + 2) * Real.exp (-x ^ 2))
    have e : ∀ x : ℝ, |x| ^ (∑ a, c a + 2) * Real.exp (-|x| ^ 2) = x ^ (∑ a, c a + 2) * Real.exp (-x ^ 2) := fun x => by rw [(he.add even_two).pow_abs, sq_abs]
    simp only [e] at h
    rw [bell, h, mul_div_cancel_left₀ _ two_ne_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => by ring
  rw [r] at p
  rw [← p, ← l]
  refine integral_congr_ae ?_
  have n0 : ∀ᵐ y : Fin 3 → ℝ, y ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [n0] with y hy
  have q : ‖toLp 2 y‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact fun h => hy (by simpa using congrArg ofLp h)
  rw [mono_smul, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← norm_sq3, inv_pow]
  show _ = mono c y * _
  field_simp

/-- How often `i` is `a`. -/
def tick (i a : Fin 3) : ℕ := if a = i then 1 else 0

theorem mono_tick (i : Fin 3) (y : Fin 3 → ℝ) : y i = mono (tick i) y := by
  rw [mono, Finset.prod_eq_single i (fun a _ h => by rw [tick, if_neg h, pow_zero]) (fun h => absurd (Finset.mem_univ i) h), tick, if_pos rfl, pow_one]

theorem mono_add (c d : Fin 3 → ℕ) (y : Fin 3 → ℝ) : mono c y * mono d y = mono (c + d) y := by simp only [mono, ← Finset.prod_mul_distrib, ← pow_add]; rfl

/-- One where the two are the same. -/
def one3 (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem one3_table : one3 0 0 = 1 ∧ one3 1 1 = 1 ∧ one3 2 2 = 1 ∧ one3 0 1 = 0 ∧ one3 0 2 = 0 ∧ one3 1 0 = 0 ∧ one3 1 2 = 0 ∧ one3 2 0 = 0 ∧ one3 2 1 = 0 := by simp [one3]

theorem sky_one : sky (fun _ => 1) = 4 * Real.pi := by
  have h := sky_mono 0 (by simp)
  have e : mono 0 = fun _ => 1 := funext fun y => by simp [mono]
  have s : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have s0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [e] at h
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, bells.1, bell_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h2 : √Real.pi * (sky (fun _ => 1) - 4 * √Real.pi ^ 2) = 0 := by linear_combination 4 * h
  have := (mul_eq_zero.1 h2).resolve_left s0
  rw [s] at this; linarith

theorem sky_two (i j : Fin 3) : sky (fun n => n i * n j) = 4 * Real.pi / 3 * one3 i j := by
  have e : (fun n : Fin 3 → ℝ => n i * n j) = mono (tick i + tick j) := funext fun n => by rw [← mono_add, ← mono_tick, ← mono_tick]
  have t : ∑ a, (tick i + tick j) a = 2 := by fin_cases i <;> fin_cases j <;> decide
  have h := sky_mono (tick i + tick j) (by rw [t]; exact even_two)
  have s : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have s0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [t, ← e, bells.2.2.1] at h
  have p : ∏ a, bell ((tick i + tick j) a) = √Real.pi ^ 3 / 2 * one3 i j := by
    fin_cases i <;> fin_cases j <;> simp [Fin.prod_univ_three, tick, one3, bell_zero, bell_one, bells.1] <;> ring
  rw [p] at h
  have h2 : √Real.pi * (sky (fun n => n i * n j) - 4 * √Real.pi ^ 2 / 3 * one3 i j) = 0 := by linear_combination 8 / 3 * h
  have := (mul_eq_zero.1 h2).resolve_left s0
  rw [s] at this; linarith

theorem sky_four (i j k l : Fin 3) : sky (fun n => n i * n j * (n k * n l)) = 4 * Real.pi / 15 * (one3 i j * one3 k l + one3 i k * one3 j l + one3 i l * one3 j k) := by
  have e : (fun n : Fin 3 → ℝ => n i * n j * (n k * n l)) = mono (tick i + tick j + (tick k + tick l)) := funext fun n => by rw [← mono_add, ← mono_add, ← mono_add, ← mono_tick, ← mono_tick, ← mono_tick, ← mono_tick]
  have t : ∑ a, (tick i + tick j + (tick k + tick l)) a = 4 := by
    have u : ∀ i, ∑ a, tick i a = 1 := by decide
    simp only [Pi.add_apply, Finset.sum_add_distrib, u]; norm_num
  have h := sky_mono (tick i + tick j + (tick k + tick l)) (by rw [t]; decide)
  have s : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have s0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [t, ← e, bells.2.2.2] at h
  have p : ∏ a, bell ((tick i + tick j + (tick k + tick l)) a) = √Real.pi ^ 3 / 4 * (one3 i j * one3 k l + one3 i k * one3 j l + one3 i l * one3 j k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fin.prod_univ_three, tick, one3, bell_zero, bell_one, bells.1, bells.2.1, bells.2.2.1] <;> ring
  rw [p] at h
  have h2 : √Real.pi * (sky (fun n => n i * n j * (n k * n l)) - 4 * √Real.pi ^ 2 / 15 * (one3 i j * one3 k l + one3 i k * one3 j l + one3 i l * one3 j k)) = 0 := by linear_combination 16 / 15 * h
  have := (mul_eq_zero.1 h2).resolve_left s0
  rw [s] at this; linarith

/-! ## 3. Sums -/

theorem sky_int {F : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) : Integrable (fun n : Dirs => F (ofLp n.1)) (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  (hF.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sky_add {F G : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) (hG : Continuous G) : sky (fun n => F n + G n) = sky F + sky G := integral_add (sky_int hF) (sky_int hG)

theorem sky_mul (c : ℝ) (F : (Fin 3 → ℝ) → ℝ) : sky (fun n => c * F n) = c * sky F := integral_const_mul _ _

theorem sky_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {F : ι → (Fin 3 → ℝ) → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) : sky (fun n => ∑ i ∈ s, c i * F i n) = ∑ i ∈ s, c i * sky (F i) := by
  rw [sky, integral_finsetSum s fun i hi => (sky_int (hF i hi)).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem dir_sq_sum (n : Dirs) : ∑ a, ofLp n.1 a ^ 2 = 1 := by rw [← norm_sq3, toLp_ofLp, mem_sphere_zero_iff_norm.1 n.2, one_pow]

theorem sky_mono_le {F G : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ∀ n, ∑ a, n a ^ 2 = 1 → F n ≤ G n) : sky F ≤ sky G :=
  integral_mono (sky_int hF) (sky_int hG) fun n => h _ (dir_sq_sum n)

theorem sky_congr {F G : (Fin 3 → ℝ) → ℝ} (h : ∀ n, ∑ a, n a ^ 2 = 1 → F n = G n) : sky F = sky G := integral_congr_ae (.of_forall fun n => h _ (dir_sq_sum n))

/-! ## 4. The part of a stress that a wave carries -/

/-- **The square of the part of `M` across `n` and without trace.** -/
def lam (n : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (∑ i, ∑ j, M i j ^ 2) - 2 * ∑ i, (∑ j, M i j * n j) ^ 2 + (∑ i, ∑ j, n i * M i j * n j) ^ 2 / 2 - (∑ i, M i i) ^ 2 / 2 + (∑ i, M i i) * ∑ i, ∑ j, n i * M i j * n j

/-- What is left of `M` across `n`. -/
def cut (n : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ := M i j - n i * (∑ k, M j k * n k) - n j * (∑ k, M i k * n k) + n i * n j * ∑ k, ∑ l, n k * M k l * n l

/-- **No direction gets less than nothing.** -/
theorem lam_nonneg {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) {M : Fin 3 → Fin 3 → ℝ} (hM : ∀ i j, M i j = M j i) : 0 ≤ lam n M := by
  have h10 := hM 1 0; have h20 := hM 2 0; have h21 := hM 2 1
  rw [Fin.sum_univ_three] at hn
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, ∀ i, v i = ∑ k, M i k * n k := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ i, n i * v i := ⟨_, rfl⟩
  have hs' : ∑ k, ∑ l, n k * M k l * n l = s := by rw [hs]; exact Finset.sum_congr rfl fun k _ => by rw [hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) (fun p => cut n M p.1 p.2) fun p => one3 p.1 p.2 - n p.1 * n p.2
  have e1 : ∑ p : Fin 3 × Fin 3, (one3 p.1 p.2 - n p.1 * n p.2) ^ 2 = 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, one3_table]
    linear_combination (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 - 1) * hn
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  rw [Fin.sum_univ_three] at v0 v1 v2 hs
  have e2 : ∑ p : Fin 3 × Fin 3, cut n M p.1 p.2 * (one3 p.1 p.2 - n p.1 * n p.2) = (∑ i, M i i) - s := by
    simp only [Fintype.sum_prod_type, cut, hs', ← hv]
    simp only [Fin.sum_univ_three, one3_table]
    rw [h10, h20, h21]; rw [h10] at v1; rw [h20, h21] at v2
    linear_combination n 0 * v0 + n 1 * v1 + n 2 * v2 - s * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 - 2) * hn - (2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) - 3) * hs
  have e3 : ∑ p : Fin 3 × Fin 3, cut n M p.1 p.2 ^ 2 = (∑ i, ∑ j, M i j ^ 2) - 2 * ∑ i, v i ^ 2 + s ^ 2 := by
    simp only [Fintype.sum_prod_type, cut, hs', ← hv]
    simp only [Fin.sum_univ_three]
    rw [h10, h20, h21]; rw [h10] at v1; rw [h20, h21] at v2
    linear_combination (4 * v 0 - 2 * s * n 0) * v0 + (4 * v 1 - 2 * s * n 1) * v1 + (4 * v 2 - 2 * s * n 2) * v2 + (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + s ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 - 3)) * hn - (2 * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) + 4 * s - 4 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * s) * hs
  rw [e1, e2, e3] at cs
  have l : lam n M = (∑ i, ∑ j, M i j ^ 2) - 2 * ∑ i, v i ^ 2 + s ^ 2 / 2 - (∑ i, M i i) ^ 2 / 2 + (∑ i, M i i) * s := by simp only [lam, hs', ← hv]
  rw [l]; nlinarith [cs]

/-- **The sum over the sky.** -/
theorem sky_lam {M : Fin 3 → Fin 3 → ℝ} (hM : ∀ i j, M i j = M j i) : sky (fun n => lam n M) = 8 * Real.pi / 5 * ((∑ i, ∑ j, M i j ^ 2) - (∑ i, M i i) ^ 2 / 3) := by
  have h10 := hM 1 0; have h20 := hM 2 0; have h21 := hM 2 1
  have e : ∀ n : Fin 3 → ℝ, lam n M = ((∑ i, ∑ j, M i j ^ 2) - (∑ i, M i i) ^ 2 / 2) * 1 + ((∑ p : Fin 3 × Fin 3, ((∑ i, M i i) * M p.1 p.2 - 2 * ∑ i, M i p.1 * M i p.2) * (n p.1 * n p.2)) + ∑ p : (Fin 3 × Fin 3) × Fin 3 × Fin 3, (M p.1.1 p.1.2 * M p.2.1 p.2.2 / 2) * (n p.1.1 * n p.1.2 * (n p.2.1 * n p.2.2))) := fun n => by
    simp only [lam, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
  have c2 : ∀ i j : Fin 3, Continuous fun n : Fin 3 → ℝ => n i * n j := fun i j => by fun_prop
  have c4 : ∀ i j k l : Fin 3, Continuous fun n : Fin 3 → ℝ => n i * n j * (n k * n l) := fun i j k l => by fun_prop
  simp only [e]
  rw [sky_add (by fun_prop) (by fun_prop), sky_add (by fun_prop) (by fun_prop), sky_mul, sky_sum _ _ fun p _ => c2 _ _, sky_sum _ _ fun p _ => c4 _ _ _ _, sky_one]
  simp only [sky_two, sky_four, Fintype.sum_prod_type, Fin.sum_univ_three, one3_table]
  rw [h10, h20, h21]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.polar
#print axioms RH.PairWaves.sky_four
#print axioms RH.PairWaves.lam_nonneg
#print axioms RH.PairWaves.sky_lam
