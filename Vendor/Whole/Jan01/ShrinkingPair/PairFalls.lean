import Vendor.Whole.Jan01.ShrinkingPair.LimitEnds
import Vendor.Whole.Jan01.ShrinkingPair.FiveBodies

/-!
# The speed limit takes the flight away and brings in a fall

Tom, 2027-01-01: "nothing to join or anything exciting". `flight_iff_no_limit`: six bodies can fly off to infinity exactly when there is no speed limit. This is the other side. Under Newton's law two bodies almost never meet: with any motion across they swing past each other. With a speed limit that is no longer so.

* **`pair_falls`**: two bodies of any masses, Newton's force, any speed limit `c = 1/√k`. If the well is deeper than the rest energy, the energy of motion and `c` times the total momentum together (`Deep`), the two meet after a finite time, whatever their motion across. `short_life`: and no later than `2 m₀m₁/(c a)`, where `a` is how much deeper.
* **`fall_has_volume`**: such starts have positive volume. `newton_never_meets`: under Newton's law the starts from which two bodies meet have volume zero (from `bs1A_through_five`).
* **`fall_iff_limit`**: so for two bodies the starts that end in a collision have positive volume exactly when there is a speed limit, `k ≠ 0`. Beside `flight_iff_no_limit`: Newton's mechanics has the flight and not the fall, and every mechanics with a speed limit has the fall and not the flight.
* `deep_inside_horizon`: with `c = 1` the starts used here are closer than the pair's own horizon.

**Why.** Motion across costs the energy `L²/r²` in Newton's mechanics, and that beats the well `1/r`. With a speed limit it costs only as much as `cL/r`, which grows no faster than the well. The proof is one number, `D = ⟨x₁ − x₀, p₁⟩`. It falls at least at the rate `a`, and it cannot pass `−m₀m₁/c`.

**Triviality check.** The proof is a page once the number is found, and that a particle with a speed limit falls into `1/r` is known for one body and a fixed centre. New here are the two bodies, the volume, and the two-sided statement with the flight.

**Not here.** The sharp condition. Numbers say that a bound pair falls in exactly when its angular momentum is below `m₀m₁/2c`; what is proved is the part with a deep well. More than two bodies. The force is Newton's, at once at any distance, so this is not Einstein's gravity; in the starts used here the pair is inside its own horizon.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.PairFalls

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies RH.ShrinkingPair.LightLimit RH.ShrinkingPair.LimitEnds
open scoped InnerProductSpace

variable {m : Fin 2 → ℝ} {k : ℝ}

instance haar_places (N : ℕ) : (volume : Measure (Fin N → E3)).IsAddHaarMeasure := inferInstanceAs (Measure.pi fun _ : Fin N => (volume : Measure E3)).IsAddHaarMeasure

instance haar_states (N : ℕ) : (volume : Measure ((Fin N → E3) × (Fin N → E3))).IsAddHaarMeasure := by
  have : SigmaFinite (volume : Measure (Fin N → E3)) := inferInstanceAs (SigmaFinite (Measure.pi fun _ : Fin N => (volume : Measure E3)))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin N → E3)) (volume : Measure (Fin N → E3))

/-! ## 1. Energy and momentum of the pair -/

/-- The energy of motion and rest of one body, `c √(m²c² + p²)`, with `k = 1/c²`. -/
def rest (k μ : ℝ) (p : E3) : ℝ := √(μ ^ 2 + k * ‖p‖ ^ 2) / k

/-- The energy of the pair, rest energy included. -/
def total (k : ℝ) (m : Fin 2 → ℝ) (x p : Fin 2 → E3) : ℝ := rest k (m 0) (p 0) + rest k (m 1) (p 1) - m 0 * m 1 * ‖x 1 - x 0‖⁻¹

/-- The well is deeper than all the energy of rest and motion and `c` times the total momentum. -/
def Deep (k : ℝ) (m : Fin 2 → ℝ) (z : (Fin 2 → E3) × (Fin 2 → E3)) : Prop := total k m z.1 z.2 + (√k)⁻¹ * ‖z.2 0 + z.2 1‖ < 0

theorem accel_zero (m : Fin 2 → ℝ) (x : Fin 2 → E3) : accel m x 0 = (m 1 * ‖x 1 - x 0‖⁻¹ ^ 3) • (x 1 - x 0) := by simp [accel, Fin.sum_univ_two]

theorem accel_one (m : Fin 2 → ℝ) (x : Fin 2 → E3) : accel m x 1 = -((m 0 * ‖x 1 - x 0‖⁻¹ ^ 3) • (x 1 - x 0)) := by
  simp only [accel, Fin.sum_univ_two, zero_ne_one, if_false, if_true, add_zero]
  rw [norm_sub_rev, ← smul_neg, neg_sub]

theorem rest_pos (hk : 0 < k) {μ : ℝ} (hμ : 0 < μ) (p : E3) : 0 < rest k μ p := div_pos (Real.sqrt_pos.2 (by positivity)) hk

theorem hasDeriv_rest (hk : 0 < k) {μ : ℝ} (hμ : 0 < μ) {p : ℝ → E3} {p' : E3} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt p p' s t) : HasDerivWithinAt (fun t => rest k μ (p t)) ⟪velocity k μ (p t), p'⟫_ℝ s t := by
  have h0 : 0 < μ ^ 2 + k * ‖p t‖ ^ 2 := by positivity
  have hs : √(μ ^ 2 + k * ‖p t‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine (((h.norm_sq.const_mul k).const_add (μ ^ 2)).sqrt h0.ne' |>.div_const k).congr_deriv ?_
  rw [velocity, real_inner_smul_left]
  field_simp

/-- Speed along the momentum costs at most the energy. -/
theorem inner_velocity_le (hk : 0 < k) {μ : ℝ} (hμ : 0 < μ) (p : E3) : ⟪velocity k μ p, p⟫_ℝ ≤ rest k μ p := by
  have h0 : 0 < μ ^ 2 + k * ‖p‖ ^ 2 := by positivity
  have hs : 0 < √(μ ^ 2 + k * ‖p‖ ^ 2) := Real.sqrt_pos.2 h0
  rw [velocity, real_inner_smul_left, real_inner_self_eq_norm_sq, rest, inv_mul_eq_div, div_le_div_iff₀ hs hk, Real.mul_self_sqrt h0.le]
  nlinarith [sq_nonneg μ]

theorem momentum_le (hk : 0 < k) (μ : ℝ) (p : E3) : ‖p‖ ≤ √k * rest k μ p := by
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have h1 : √k * ‖p‖ ≤ √(μ ^ 2 + k * ‖p‖ ^ 2) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt hk.le]; nlinarith [sq_nonneg μ])
  have h2 : √k * √k = k := Real.mul_self_sqrt hk.le
  rw [rest, mul_div_assoc', le_div_iff₀ hk]
  calc ‖p‖ * k = √k * (√k * ‖p‖) := by rw [← mul_assoc, h2, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hsk.le

section motion
variable {T : ℝ} {x₀ p₀ : Fin 2 → E3} {q p : ℝ → Fin 2 → E3}

theorem dq (h : IsBodies k m T x₀ p₀ q p) {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin 2) : HasDerivWithinAt (fun t => q t i) (velocity k (m i) (p t i)) (Ici 0) t := hasDerivWithinAt_pi.1 (h.1.2.2 t ht).1 i

theorem dp (h : IsBodies k m T x₀ p₀ q p) {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin 2) : HasDerivWithinAt (fun t => p t i) (m i • accel m (q t) i) (Ici 0) t := hasDerivWithinAt_pi.1 (h.1.2.2 t ht).2 i

theorem apart_ne (h : IsBodies k m T x₀ p₀ q p) {t : ℝ} (ht : t ∈ Ico 0 T) : q t 1 - q t 0 ≠ 0 := sub_ne_zero.2 (h.2 t ht 1 0 one_ne_zero)

theorem total_conserved (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : IsBodies k m T x₀ p₀ q p) {t : ℝ} (ht : t ∈ Ico 0 T) : total k m (q t) (p t) = total k m x₀ p₀ := by
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun t => total k m (q t) (p t)) 0 (Ici 0) s := fun s hs => by
    refine (((hasDeriv_rest hk (hm 0) (dp h hs 0)).add (hasDeriv_rest hk (hm 1) (dp h hs 1))).sub ((hasDeriv_inv_norm ((dq h hs 1).sub (dq h hs 0)) (apart_ne h hs)).const_mul (m 0 * m 1))).congr_deriv ?_
    simp only [accel_zero, accel_one, Pi.sub_apply, inner_smul_right, inner_neg_right, inner_sub_right, real_inner_comm (velocity k (m 0) (p s 0)), real_inner_comm (velocity k (m 1) (p s 1)), smul_neg]
    ring
  have := constant_of_has_deriv_right_zero (a := 0) (b := t) (fun s hs => (hd s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self) (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht.1)
  rw [this, h.1.1, h.1.2.1]

theorem momentum_conserved (h : IsBodies k m T x₀ p₀ q p) {t : ℝ} (ht : t ∈ Ico 0 T) : p t 0 + p t 1 = p₀ 0 + p₀ 1 := by
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun t => p t 0 + p t 1) 0 (Ici 0) s := fun s hs => by
    refine ((dp h hs 0).add (dp h hs 1)).congr_deriv ?_
    have := sum_accel m (q s)
    rwa [Fin.sum_univ_two] at this
  have := constant_of_has_deriv_right_zero (a := 0) (b := t) (fun s hs => (hd s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self) (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht.1)
  rw [this, h.1.2.1]

/-! ## 2. The one number -/

/-- `D = ⟨x₁ − x₀, p₁⟩` stays within `m₀m₁/c`. -/
theorem number_le (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : IsBodies k m T x₀ p₀ q p) (hE : total k m x₀ p₀ ≤ 0) {t : ℝ} (ht : t ∈ Ico 0 T) : |⟪q t 1 - q t 0, p t 1⟫_ℝ| ≤ √k * (m 0 * m 1) := by
  have hr : 0 < ‖q t 1 - q t 0‖ := norm_pos_iff.2 (apart_ne h ht)
  have h1 := momentum_le hk (m 1) (p t 1)
  have h2 := rest_pos hk (hm 0) (p t 0)
  have h3 := total_conserved hk hm h ht
  have h4 : rest k (m 1) (p t 1) ≤ m 0 * m 1 * ‖q t 1 - q t 0‖⁻¹ := by unfold total at h3 hE; linarith
  calc |⟪q t 1 - q t 0, p t 1⟫_ℝ| ≤ ‖q t 1 - q t 0‖ * ‖p t 1‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖q t 1 - q t 0‖ * (√k * (m 0 * m 1 * ‖q t 1 - q t 0‖⁻¹)) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg k))) hr.le
    _ = _ := by field_simp

/-- And it falls at least as fast as the well is deeper. -/
theorem number_falls (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : IsBodies k m T x₀ p₀ q p) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ d, HasDerivWithinAt (fun t => ⟪q t 1 - q t 0, p t 1⟫_ℝ) d (Ici 0) t ∧ d ≤ total k m x₀ p₀ + (√k)⁻¹ * ‖p₀ 0 + p₀ 1‖ := by
  refine ⟨_, ((dq h ht 1).sub (dq h ht 0)).inner ℝ (dp h ht 1), ?_⟩
  have hr : ‖q t 1 - q t 0‖ ≠ 0 := norm_ne_zero_iff.2 (apart_ne h ht)
  have a1 : ⟪q t 1 - q t 0, m 1 • accel m (q t) 1⟫_ℝ = -(m 0 * m 1 * ‖q t 1 - q t 0‖⁻¹) := by
    rw [accel_one, smul_neg, inner_neg_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have a2 := inner_velocity_le hk (hm 1) (p t 1)
  have a3 : -⟪velocity k (m 0) (p t 0), p t 1⟫_ℝ ≤ rest k (m 0) (p t 0) + (√k)⁻¹ * ‖p₀ 0 + p₀ 1‖ := by
    have e : p t 1 = (p₀ 0 + p₀ 1) - p t 0 := by rw [← momentum_conserved h ht]; abel
    rw [e, inner_sub_right]
    have b1 := inner_velocity_le hk (hm 0) (p t 0)
    have b2 := (abs_le.1 (abs_real_inner_le_norm (velocity k (m 0) (p t 0)) (p₀ 0 + p₀ 1))).1
    have b3 := mul_le_mul_of_nonneg_right (LightLimit.speed_le hk (m 0) (p t 0)) (norm_nonneg (p₀ 0 + p₀ 1))
    linarith
  have a4 := total_conserved hk hm h ht
  simp only [Pi.sub_apply, inner_sub_left (velocity k (m 1) (p t 1))]
  rw [a1, ← a4, total]
  linarith

/-- **The pair does not last longer than `2 m₀m₁/(c a)`**, with `a` the depth of the well beyond everything else. -/
theorem short_life (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : IsBodies k m T x₀ p₀ q p) (hd : Deep k m (x₀, p₀)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    -(total k m x₀ p₀ + (√k)⁻¹ * ‖p₀ 0 + p₀ 1‖) * t ≤ 2 * (√k * (m 0 * m 1)) := by
  set a := total k m x₀ p₀ + (√k)⁻¹ * ‖p₀ 0 + p₀ 1‖ with ha
  have hE : total k m x₀ p₀ ≤ 0 := by
    have h1 : 0 ≤ (√k)⁻¹ * ‖p₀ 0 + p₀ 1‖ := by positivity
    have h2 : a < 0 := hd
    linarith
  have hI : ∀ s ∈ Icc 0 t, s ∈ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  choose! d hd1 hd2 using fun s (hs : s ∈ Ico 0 T) => number_falls hk hm h hs
  have key := image_le_of_deriv_right_le_deriv_boundary (f := fun t => ⟪q t 1 - q t 0, p t 1⟫_ℝ) (f' := d) (B := fun t => ⟪q 0 1 - q 0 0, p 0 1⟫_ℝ + a * t) (B' := fun _ => a) (a := 0) (b := t)
    (fun s hs => (hd1 s (hI s hs)).continuousWithinAt.mono Icc_subset_Ici_self) (fun s hs => (hd1 s (hI s ⟨hs.1, hs.2.le⟩)).mono (Ici_subset_Ici.2 hs.1)) (by simp) (by fun_prop)
    (fun s _ => by simpa using (((hasDerivAt_id s).const_mul a).const_add (⟪q 0 1 - q 0 0, p 0 1⟫_ℝ)).hasDerivWithinAt) (fun s hs => hd2 s (hI s ⟨hs.1, hs.2.le⟩)) (right_mem_Icc.2 ht.1)
  have h1 := (abs_le.1 (number_le hk hm h hE ht)).1
  have h2 := (abs_le.1 (number_le hk hm h hE ⟨le_rfl, ht.1.trans_lt ht.2⟩)).2
  linarith

end motion

/-! ## 3. The fall -/

/-- **With a speed limit a deep pair falls together**, whatever its motion across. -/
theorem pair_falls (hk : 0 < k) (hm : ∀ i, 0 < m i) {z : (Fin 2 → E3) × (Fin 2 → E3)} (hz : Apart z) (hd : Deep k m z) : Meets k m z := by
  refine (limit_every_start hk hm hz).resolve_left ?_
  rintro ⟨q, p, h⟩
  set a := -(total k m z.1 z.2 + (√k)⁻¹ * ‖z.2 0 + z.2 1‖) with ha
  have ha0 : 0 < a := by have : total k m z.1 z.2 + (√k)⁻¹ * ‖z.2 0 + z.2 1‖ < 0 := hd; linarith
  have hg : 0 ≤ 2 * (√k * (m 0 * m 1)) := by have := hm 0; have := hm 1; positivity
  have h1 := short_life hk hm (h (2 * (√k * (m 0 * m 1)) / a + 2)) hd (t := 2 * (√k * (m 0 * m 1)) / a + 1) ⟨by positivity, by linarith⟩
  rw [← ha, mul_add, mul_div_cancel₀ _ ha0.ne'] at h1
  linarith

theorem isOpen_deep (k : ℝ) (m : Fin 2 → ℝ) : IsOpen {z : (Fin 2 → E3) × (Fin 2 → E3) | Apart z ∧ Deep k m z} := by
  have hc : ContinuousOn (fun z : (Fin 2 → E3) × (Fin 2 → E3) => total k m z.1 z.2 + (√k)⁻¹ * ‖z.2 0 + z.2 1‖) {z | Apart z} := by
    have h1 : ContinuousOn (fun z : (Fin 2 → E3) × (Fin 2 → E3) => ‖z.1 1 - z.1 0‖⁻¹) {z | Apart z} := ContinuousOn.inv₀ (by fun_prop) fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz 1 0 one_ne_zero))
    have h2 : Continuous fun z : (Fin 2 → E3) × (Fin 2 → E3) => rest k (m 0) (z.2 0) + rest k (m 1) (z.2 1) := by unfold rest; fun_prop
    exact (h2.continuousOn.sub (continuousOn_const.mul h1)).add (by fun_prop)
  exact hc.isOpen_inter_preimage isOpen_apart isOpen_Iio

theorem exists_deep (hk : 0 < k) (hm : ∀ i, 0 < m i) : ∃ z : (Fin 2 → E3) × (Fin 2 → E3), Apart z ∧ Deep k m z := by
  have h0 := hm 0
  have h1 := hm 1
  set δ := k * (m 0 * m 1) / (2 * (m 0 + m 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hn : ‖δ • (EuclideanSpace.single 0 1 : E3)‖ = δ := by rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hδ0.le]
  have hne : δ • (EuclideanSpace.single 0 1 : E3) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact hδ0.ne')
  refine ⟨(![0, δ • EuclideanSpace.single 0 1], 0), fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hne.symm
    · simpa using hne
    · exact absurd rfl hij
  · simp only [Deep, total, rest, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Pi.zero_apply, norm_zero, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_sq h0.le, Real.sqrt_sq h1.le, hn]
    have e : m 0 * m 1 * δ⁻¹ = 2 * (m 0 / k + m 1 / k) := by rw [hδ]; field_simp
    rw [e]
    have : 0 < m 0 / k + m 1 / k := by positivity
    linarith

/-- **With a speed limit the starts from which two bodies fall together have positive volume.** -/
theorem fall_has_volume (hk : 0 < k) (hm : ∀ i, 0 < m i) : 0 < volume {z : (Fin 2 → E3) × (Fin 2 → E3) | Apart z ∧ Meets k m z} :=
  ((isOpen_deep k m).measure_pos volume (exists_deep hk hm)).trans_le (measure_mono fun _ hz => ⟨hz.1, pair_falls hk hm hz.1 hz.2⟩)

/-- **Under Newton's law they have volume zero**, for up to five bodies. The states are places and momenta. -/
theorem newton_never_meets {N : ℕ} {m : Fin N → ℝ} (h5 : N ≤ 5) (hm : ∀ i, 0 < m i) : volume {z : (Fin N → E3) × (Fin N → E3) | Apart z ∧ Meets 0 m z} = 0 := by
  let φ : ((Fin N → E3) × (Fin N → E3)) ≃L[ℝ] ((Fin N → E3) × (Fin N → E3)) :=
    (ContinuousLinearEquiv.refl ℝ (Fin N → E3)).prodCongr (ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.smulLeft (Units.mk0 (m i)⁻¹ (inv_ne_zero (hm i).ne')))
  have hφ : ∀ z, φ z = (z.1, fun i => (m i)⁻¹ • z.2 i) := fun z => rfl
  refine measure_mono_null (t := φ ⁻¹' {z | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z}) ?_ ?_
  · rintro z ⟨hz, T, hT, q, p, h, L, hL, hc⟩
    rw [mem_preimage, hφ]
    exact ⟨hz, no_global_of_collision (z := (z.1, fun i => (m i)⁻¹ • z.2 i)) hT (solution_of_bodies hm h) hL hc⟩
  · rw [Measure.addHaar_preimage_continuousLinearEquiv, bs1A_through_five h5 hm, mul_zero]

/-- **Two bodies fall together from a set of positive volume exactly when there is a speed limit.** With `flight_iff_no_limit`: the flight is there at `k = 0` and nowhere else, and the fall everywhere else and not at `k = 0`. -/
theorem fall_iff_limit (hk : 0 ≤ k) (hm : ∀ i, 0 < m i) : 0 < volume {z : (Fin 2 → E3) × (Fin 2 → E3) | Apart z ∧ Meets k m z} ↔ k ≠ 0 := by
  refine ⟨?_, fun h => fall_has_volume (lt_of_le_of_ne hk (Ne.symm h)) hm⟩
  rintro h rfl
  exact h.ne' (newton_never_meets (by norm_num) hm)

/-- **The exchange.** For one and the same speed limit `c = 1/√k`, `c` infinite at `k = 0`: six bodies can fly off to infinity exactly when two bodies almost never fall together. -/
theorem flight_or_fall {N : ℕ} {M : Fin N → ℝ} (hN : 6 ≤ N) (hM : ∀ i, 0 < M i) (hk : 0 ≤ k) (hm : ∀ i, 0 < m i) :
    (∃ T ∈ Ioo (0 : ℝ) 1, ∃ x₀ p₀ q p, IsBodies k M T x₀ p₀ q p ∧ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop) ↔
      volume {z : (Fin 2 → E3) × (Fin 2 → E3) | Apart z ∧ Meets k m z} = 0 := by
  rw [flight_iff_no_limit hN hM hk, ← not_iff_not, ← ne_eq, ← fall_iff_limit hk hm, pos_iff_ne_zero]

/-- With `c = 1`, a deep pair is inside its own horizon. -/
theorem deep_inside_horizon (hm : ∀ i, 0 < m i) {z : (Fin 2 → E3) × (Fin 2 → E3)} (hz : Apart z) (hd : Deep 1 m z) : ‖z.1 1 - z.1 0‖ < RH.KerrComplexTime.rp (m 0 + m 1) 0 := by
  have h0 := hm 0
  have h1 := hm 1
  have hr : 0 < ‖z.1 1 - z.1 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz 1 0 one_ne_zero))
  have b : ∀ μ > 0, ∀ p : E3, μ ≤ rest 1 μ p := fun μ hμ p => by rw [rest, div_one]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  have h2 := b _ h0 (z.2 0)
  have h3 := b _ h1 (z.2 1)
  have h4 : 0 ≤ (√1)⁻¹ * ‖z.2 0 + z.2 1‖ := by positivity
  have h5 : m 0 + m 1 < m 0 * m 1 * ‖z.1 1 - z.1 0‖⁻¹ := by unfold Deep total at hd; linarith
  rw [← div_eq_mul_inv, lt_div_iff₀ hr] at h5
  rw [pair_horizon hm]
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (add_pos h0 h1).le, sq_nonneg (m 0 - m 1), mul_pos h0 h1]

end RH.ShrinkingPair.PairFalls

end

#print axioms RH.ShrinkingPair.PairFalls.short_life
#print axioms RH.ShrinkingPair.PairFalls.pair_falls
#print axioms RH.ShrinkingPair.PairFalls.fall_has_volume
#print axioms RH.ShrinkingPair.PairFalls.newton_never_meets
#print axioms RH.ShrinkingPair.PairFalls.fall_iff_limit
#print axioms RH.ShrinkingPair.PairFalls.flight_or_fall
#print axioms RH.ShrinkingPair.PairFalls.deep_inside_horizon
