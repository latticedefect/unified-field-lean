import Vendor.Whole.Jan01.Pauli.Exclusion
import Vendor.Whole.Jan01.TorsionForms.Bounce
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Packed electrons: what exclusion does to the universe that spin turns round

**In plain words.** Electrons of one spin cannot all be at rest: each needs a momentum of its own. The least energy they can have at a given density fills a ball of momenta (`fermi_least`). Put that energy in the place of the dust of `RH.TorsionForms.electron_turns`. The universe still cannot reach zero size, but it turns elsewhere: not where the electron's mass says, but where the momenta are those of Planck, whatever the mass (`packed_turns`).

* `gas m k`: the energy density of electrons of one spin with all momenta up to `k`. `gas_ge`, `gas_le`: it is `k⁴/8π²`, up to `m k³/6π²`.
* **`fermi_least`**: each momentum at most once (`0 ≤ f ≤ 1`, which is `no_two_in_state`), and the density that of the ball: no energy is less than the ball's.
* `turn_at`: there is exactly one momentum at which the energy of the gas and the torsion's are equal, and below it the gas is the larger.
* **`packed_turns`**: for every universe whose `tt` equation holds with that gas and the torsion of its spin.

**What it teaches.** Exclusion makes matter stiffer: its energy grows as `1/a⁴` and no longer as `1/a³`. The torsion's grows as `1/a⁶` and still wins. So the turn stands, and the `48 m²` of `electron_turns` is for electrons that do not feel each other. With exclusion the electron's mass drops out, and what is left is Newton's constant: `k² ≥ 9π/4Gs²`, that is `9π/G` for the whole spin `s = ½`.

**What it is not.** The `tt` equation alone is used, and that such a universe exists is not proved. The torsion is taken as that of a spin at rest, with the mean spin `s` along one direction for each electron; for fast electrons `s` is less than `½`, and its value is left free. The energy is that of free electrons at zero temperature. At Planck's momenta quantum gravity should enter, and it does not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open MeasureTheory Set Real RH.GravityLaw RH.GravityLaw.Covariance RH.TorsionForms RH.TorsionBounce

/-! ## 1. The gas -/

/-- **The energy density of the filled ball of momenta**, one spin: `(1/2π²) ∫₀ᵏ r² √(m² + r²) dr`. -/
def gas (m k : ℝ) : ℝ := 1 / (2 * π ^ 2) * ∫ r in (0 : ℝ)..k, r ^ 2 * √(m ^ 2 + r ^ 2)

theorem gas_int (m a b : ℝ) : IntervalIntegrable (fun r : ℝ => r ^ 2 * √(m ^ 2 + r ^ 2)) volume a b := (by fun_prop : Continuous fun r : ℝ => r ^ 2 * √(m ^ 2 + r ^ 2)).intervalIntegrable _ _

theorem gas_cont (m : ℝ) : Continuous (gas m) := continuous_const.mul (intervalIntegral.continuous_primitive (gas_int m) 0)

theorem gas_ge (m : ℝ) {k : ℝ} (hk : 0 ≤ k) : k ^ 4 / (8 * π ^ 2) ≤ gas m k := by
  have h : ∫ r in (0 : ℝ)..k, r ^ 3 ≤ ∫ r in (0 : ℝ)..k, r ^ 2 * √(m ^ 2 + r ^ 2) := by
    refine intervalIntegral.integral_mono_on hk ((continuous_pow 3).intervalIntegrable _ _) (gas_int m _ _) fun r hr => ?_
    have : r ≤ √(m ^ 2 + r ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])
    nlinarith [sq_nonneg r]
  rw [integral_pow] at h
  have hp := pi_pos
  rw [gas]
  calc k ^ 4 / (8 * π ^ 2) = 1 / (2 * π ^ 2) * ((k ^ (3 + 1) - 0 ^ (3 + 1)) / ((3 : ℕ) + 1)) := by push_cast; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem gas_le {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) : gas m k ≤ k ^ 4 / (8 * π ^ 2) + m * k ^ 3 / (6 * π ^ 2) := by
  have h : ∫ r in (0 : ℝ)..k, r ^ 2 * √(m ^ 2 + r ^ 2) ≤ ∫ r in (0 : ℝ)..k, (r ^ 3 + m * r ^ 2) := by
    refine intervalIntegral.integral_mono_on hk (gas_int m _ _) ((by fun_prop : Continuous fun r : ℝ => r ^ 3 + m * r ^ 2).intervalIntegrable _ _) fun r hr => ?_
    have : √(m ^ 2 + r ^ 2) ≤ m + r := sqrt_le_iff.2 ⟨by linarith [hr.1], by nlinarith [mul_nonneg hm hr.1]⟩
    nlinarith [sq_nonneg r]
  rw [intervalIntegral.integral_add ((continuous_pow 3).intervalIntegrable _ _) ((by fun_prop : Continuous fun r : ℝ => m * r ^ 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_pow, integral_pow] at h
  have hp := pi_pos
  rw [gas]
  calc _ ≤ 1 / (2 * π ^ 2) * ((k ^ (3 + 1) - 0 ^ (3 + 1)) / ((3 : ℕ) + 1) + m * ((k ^ (2 + 1) - 0 ^ (2 + 1)) / ((2 : ℕ) + 1))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by push_cast; field_simp; ring

/-- A ball `l` times as wide holds at most `l⁴` times the energy. -/
theorem gas_scale (m : ℝ) {k l : ℝ} (hk : 0 ≤ k) (hl : 1 ≤ l) : gas m (l * k) ≤ l ^ 4 * gas m k := by
  have l0 : 0 < l := by linarith
  have e : ∫ r in (0 : ℝ)..(l * k), r ^ 2 * √(m ^ 2 + r ^ 2) = l * ∫ r in (0 : ℝ)..k, (l * r) ^ 2 * √(m ^ 2 + (l * r) ^ 2) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := k) (f := fun r : ℝ => r ^ 2 * √(m ^ 2 + r ^ 2)) l
    rw [mul_zero] at this; exact this.symm
  have h : ∫ r in (0 : ℝ)..k, (l * r) ^ 2 * √(m ^ 2 + (l * r) ^ 2) ≤ ∫ r in (0 : ℝ)..k, l ^ 3 * (r ^ 2 * √(m ^ 2 + r ^ 2)) := by
    refine intervalIntegral.integral_mono_on hk ((by fun_prop : Continuous fun r : ℝ => (l * r) ^ 2 * √(m ^ 2 + (l * r) ^ 2)).intervalIntegrable _ _) ((gas_int m _ _).const_mul _) fun r _ => ?_
    have : √(m ^ 2 + (l * r) ^ 2) ≤ l * √(m ^ 2 + r ^ 2) := by
      rw [sqrt_le_left (by positivity), mul_pow l (√(m ^ 2 + r ^ 2)), sq_sqrt (by positivity), mul_pow l r]
      nlinarith [mul_nonneg (sq_nonneg m) (by nlinarith : (0 : ℝ) ≤ l ^ 2 - 1)]
    calc (l * r) ^ 2 * √(m ^ 2 + (l * r) ^ 2) ≤ (l * r) ^ 2 * (l * √(m ^ 2 + r ^ 2)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at h
  rw [gas, gas, e]
  calc _ ≤ 1 / (2 * π ^ 2) * (l * (l ^ 3 * ∫ r in (0 : ℝ)..k, r ^ 2 * √(m ^ 2 + r ^ 2))) := by gcongr
    _ = _ := by ring

/-! ## 2. It is the least energy -/

/-- Space of momenta. -/
abbrev Mo3 := EuclideanSpace ℝ (Fin 3)

theorem ball_vol {k : ℝ} (hk : 0 ≤ k) : volume.real (Metric.ball (0 : Mo3) k) = 4 / 3 * π * k ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal (by positivity)]; ring

/-- The energy of the filled ball, as a sum over momenta. -/
theorem ball_energy (m : ℝ) {k : ℝ} (hk : 0 ≤ k) : ∫ p in Metric.ball (0 : Mo3) k, √(m ^ 2 + ‖p‖ ^ 2) = (2 * π) ^ 3 * gas m k := by
  have hp := pi_pos
  let F : ℝ → ℝ := (Iio k).indicator fun r => √(m ^ 2 + r ^ 2)
  have e1 : ∫ p in Metric.ball (0 : Mo3) k, √(m ^ 2 + ‖p‖ ^ 2) = ∫ p : Mo3, F ‖p‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : ‖p‖ < k
    · simp [F, h, indicator]
    · simp [F, h, indicator]
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Mo3 - 1) • F y = ∫ r in (0 : ℝ)..k, r ^ 2 * √(m ^ 2 + r ^ 2) := by
    have : ∀ y, y ^ (Module.finrank ℝ Mo3 - 1) • F y = (Iio k).indicator (fun r => r ^ 2 * √(m ^ 2 + r ^ 2)) y := fun y => by
      by_cases h : y < k <;> simp [F, h, indicator]
    simp only [this]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le hk, integral_Ioc_eq_integral_Ioo]
  rw [e1, integral_fun_norm_addHaar volume F, e2, ball_vol zero_le_one, gas]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast; field_simp; ring

/-- **The least energy with each momentum at most once** is that of the filled ball. `f p` is how far the momentum `p` is filled. -/
theorem fermi_least (m : ℝ) {k : ℝ} (hk : 0 ≤ k) {f : Mo3 → ℝ} (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1) (hf : Integrable f) (hE : Integrable fun p => f p * √(m ^ 2 + ‖p‖ ^ 2))
    (same : ∫ p, f p = volume.real (Metric.ball (0 : Mo3) k)) : (2 * π) ^ 3 * gas m k ≤ ∫ p, f p * √(m ^ 2 + ‖p‖ ^ 2) := by
  have mB : MeasurableSet (Metric.ball (0 : Mo3) k) := Metric.isOpen_ball.measurableSet
  have cE : Continuous fun p : Mo3 => √(m ^ 2 + ‖p‖ ^ 2) := by fun_prop
  have iB : IntegrableOn (fun p : Mo3 => √(m ^ 2 + ‖p‖ ^ 2)) (Metric.ball 0 k) := (cE.continuousOn.integrableOn_compact (isCompact_closedBall 0 k)).mono_set Metric.ball_subset_closedBall
  have i1 : IntegrableOn (fun _ : Mo3 => √(m ^ 2 + k ^ 2)) (Metric.ball 0 k) := integrableOn_const (by exact measure_ball_lt_top.ne)
  have key : 0 ≤ ∫ p : Mo3, ((f p * √(m ^ 2 + ‖p‖ ^ 2) - f p * √(m ^ 2 + k ^ 2)) - ((Metric.ball (0 : Mo3) k).indicator (fun p => √(m ^ 2 + ‖p‖ ^ 2)) p - (Metric.ball (0 : Mo3) k).indicator (fun _ => √(m ^ 2 + k ^ 2)) p)) := by
    refine integral_nonneg fun p => ?_
    show (0 : ℝ) ≤ _
    by_cases h : ‖p‖ < k
    · have : √(m ^ 2 + ‖p‖ ^ 2) ≤ √(m ^ 2 + k ^ 2) := sqrt_le_sqrt (by nlinarith [norm_nonneg p])
      rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]
      nlinarith [mul_nonneg (sub_nonneg.2 (h1 p)) (sub_nonneg.2 this)]
    · have : √(m ^ 2 + k ^ 2) ≤ √(m ^ 2 + ‖p‖ ^ 2) := sqrt_le_sqrt (by nlinarith [not_lt.1 h])
      rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h)]
      nlinarith [mul_nonneg (h0 p) (sub_nonneg.2 this)]
  have i3 : Integrable fun p => f p * √(m ^ 2 + ‖p‖ ^ 2) - f p * √(m ^ 2 + k ^ 2) := hE.sub (hf.mul_const _)
  have i4 : Integrable fun p => (Metric.ball (0 : Mo3) k).indicator (fun p => √(m ^ 2 + ‖p‖ ^ 2)) p - (Metric.ball (0 : Mo3) k).indicator (fun _ => √(m ^ 2 + k ^ 2)) p :=
    (iB.integrable_indicator mB).sub (i1.integrable_indicator mB)
  rw [integral_sub i3 i4, integral_sub hE (hf.mul_const _), integral_sub (iB.integrable_indicator mB) (i1.integrable_indicator mB),
    integral_indicator mB, integral_indicator mB, integral_mul_const, same, setIntegral_const, ball_energy m hk, smul_eq_mul] at key
  linarith

/-! ## 3. The turn -/

/-- **Where the gas and the torsion balance.** `c k⁶` is the torsion's energy; there is one momentum `K` at which the gas has as much, below it the gas has more, and above it less. -/
theorem turn_at {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c) : ∃ K, 0 < K ∧ gas m K = c * K ^ 6 ∧ 1 / (8 * π ^ 2 * c) ≤ K ^ 2 ∧ K ^ 2 ≤ 1 / (8 * π ^ 2 * c) + m / (6 * π ^ 2 * c * K) ∧
    (∀ k, 0 < k → k < K → c * k ^ 6 < gas m k) ∧ ∀ k, K < k → gas m k < c * k ^ 6 := by
  have hp := pi_pos
  set q := 1 / (8 * π ^ 2 * c) with hq
  have q0 : 0 < q := by positivity
  set a := √q
  have a0 : 0 < a := sqrt_pos.2 q0
  have a2 : a ^ 2 = q := sq_sqrt q0.le
  have cq : c * q = 1 / (8 * π ^ 2) := by rw [hq]; field_simp
  set b := a + m / (6 * π ^ 2 * c * q)
  have ab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have b0 : 0 < b := a0.trans_le ab
  have ha : c * a ^ 6 ≤ gas m a := by
    refine le_trans (le_of_eq ?_) (gas_ge m a0.le)
    calc c * a ^ 6 = a ^ 4 * (c * a ^ 2) := by ring
      _ = _ := by rw [a2, cq]; ring
  have hb : gas m b ≤ c * b ^ 6 := by
    refine (gas_le hm b0.le).trans ?_
    have h1 : m / (6 * π ^ 2) ≤ c * b * (b ^ 2 - q) := by
      have hx : m / (6 * π ^ 2) = c * q * (b - a) := by simp only [b]; field_simp; ring
      rw [hx, ← a2]
      nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 ab) (by nlinarith : (0 : ℝ) ≤ b * (b + a) - a ^ 2))]
    calc b ^ 4 / (8 * π ^ 2) + m * b ^ 3 / (6 * π ^ 2) = b ^ 4 * (c * q) + b ^ 3 * (m / (6 * π ^ 2)) := by rw [cq]; ring
      _ ≤ b ^ 4 * (c * q) + b ^ 3 * (c * b * (b ^ 2 - q)) := by gcongr
      _ = _ := by ring
  obtain ⟨K, hK, hz⟩ := intermediate_value_Icc' ab (f := fun k => gas m k - c * k ^ 6) ((gas_cont m).sub (by fun_prop)).continuousOn ⟨sub_nonpos.2 hb, sub_nonneg.2 ha⟩
  have K0 : 0 < K := a0.trans_le hK.1
  have hz : gas m K = c * K ^ 6 := sub_eq_zero.1 hz
  refine ⟨K, K0, hz, ?_, ?_, fun k k0 hk => ?_, fun k hk => ?_⟩
  · rw [← a2]; exact pow_le_pow_left₀ a0.le hK.1 2
  · have := gas_le hm K0.le
    rw [hz] at this
    have e : q + m / (6 * π ^ 2 * c * K) = (K ^ 4 / (8 * π ^ 2) + m * K ^ 3 / (6 * π ^ 2)) / (c * K ^ 4) := by rw [hq]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  · have h := gas_scale m k0.le ((one_le_div k0).2 hk.le)
    rw [div_mul_cancel₀ _ k0.ne', hz, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    have h2 : c * K ^ 2 * k ^ 4 ≤ gas m k := by
      refine le_of_mul_le_mul_left ?_ (pow_pos K0 4); linarith
    have : k ^ 2 < K ^ 2 := pow_lt_pow_left₀ hk k0.le two_ne_zero
    have := mul_lt_mul_of_pos_left this (mul_pos hc (pow_pos k0 4))
    linarith
  · have k0 := K0.trans hk
    have h := gas_scale m K0.le ((one_le_div K0).2 hk.le)
    rw [div_mul_cancel₀ _ K0.ne', hz] at h
    have e : (k / K) ^ 4 * (c * K ^ 6) = c * k ^ 4 * K ^ 2 := by field_simp
    rw [e] at h
    have : K ^ 2 < k ^ 2 := pow_lt_pow_left₀ hk K0.le two_ne_zero
    have := mul_lt_mul_of_pos_left this (mul_pos hc (pow_pos k0 4))
    linarith

/-- **Packed electrons turn the universe too, and not where their mass says.** A flat universe with the scale `a` and the spin `w` in the volume `1`, one way, from electrons of the mass `m` with the mean spin `s` each. Each momentum is taken once, so they fill all momenta up to `k`, with `k³ = 6π² n` and `n = |w|/(s a³)`. Let the `tt` part of Einstein's equation hold for the connection with the torsion of that spin and the energy of that gas.
There is one momentum `K`, which depends on `G`, `s` and `m` alone, that `k` never passes: the volume is never less than `6π²|w|/(s K³)`. The universe stands still exactly when `k = K`. And `K² = 9π/(4Gs²)` up to a part that vanishes with the mass. -/
theorem packed_turns {G m s : ℝ} (hG : 0 < G) (hm : 0 ≤ m) (hs : 0 < s) : ∃ K, 0 < K ∧ 9 * π / (4 * G * s ^ 2) ≤ K ^ 2 ∧ K ^ 2 ≤ 9 * π / (4 * G * s ^ 2) + 3 * π * m / (G * s ^ 2 * K) ∧
    ∀ {a a' a'' : ℝ → ℝ}, (∀ t, 0 < a t) → (∀ t, HasDerivAt a (a' t) t) → (∀ t, HasDerivAt a' (a'' t) t) → ∀ {w : Fin 3 → ℝ} {k : ℝ → ℝ}, (∀ t, 0 < k t) →
      (∀ t, k t ^ 3 = 6 * π ^ 2 * (√(sq3 w) / (s * a t ^ 3))) → (∀ p : Coord 4, einA (uni a) (spinConn3 (8 * π * G) w a a') p 0 0 = 8 * π * G * gas m (k (p 0))) →
      ∀ t, k t ≤ K ∧ 6 * π ^ 2 * √(sq3 w) / (s * K ^ 3) ≤ a t ^ 3 ∧ (a' t = 0 ↔ k t = K) := by
  have hp := pi_pos
  have hc : 0 < G * s ^ 2 / (18 * π ^ 3) := by positivity
  obtain ⟨K, K0, hz, lo, hi, below, above⟩ := turn_at hm hc
  refine ⟨K, K0, ?_, ?_, fun {a a' a''} ha h1 h2 {w k} k0 hk ein t => ?_⟩
  · refine le_trans (le_of_eq ?_) lo; field_simp; ring
  · refine hi.trans (le_of_eq ?_); field_simp; ring
  have a0 := ha t
  have hE := ein fun _ => t
  rw [uni_ein_entries ha h1 h2] at hE
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hE
  have q : 0 ≤ sq3 w := by unfold sq3; positivity
  have tors : (8 * π * G) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a t ^ 6) = 8 * π * G * (G * s ^ 2 / (18 * π ^ 3) * k t ^ 6) := by
    have e : k t ^ 6 = (6 * π ^ 2 * (√(sq3 w) / (s * a t ^ 3))) ^ 2 := by rw [← hk]; ring
    have e2 : (6 * π ^ 2 * (√(sq3 w) / (s * a t ^ 3))) ^ 2 = 36 * π ^ 4 * sq3 w / (s ^ 2 * a t ^ 6) := by
      rw [mul_pow, div_pow, sq_sqrt q]; ring
    rw [e, e2, sq3]; field_simp; ring
  rw [tors] at hE
  have hE : 3 * (a' t / a t) ^ 2 = 8 * π * G * (gas m (k t) - G * s ^ 2 / (18 * π ^ 3) * k t ^ 6) := by linear_combination hE
  have g0 : 0 < 8 * π * G := by positivity
  have hle : k t ≤ K := by
    by_contra h
    have := mul_neg_of_pos_of_neg g0 (sub_neg.2 (above _ (not_le.1 h)))
    rw [← hE] at this
    exact absurd this (not_lt.2 (by positivity))
  refine ⟨hle, ?_, fun h => ?_, fun h => ?_⟩
  · have h3 : k t ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (k0 t).le hle 3
    rw [hk, mul_div_assoc', div_le_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [h, zero_div] at hE
    by_contra hne
    have := mul_pos g0 (sub_pos.2 (below _ (k0 t) (lt_of_le_of_ne hle hne)))
    rw [← hE] at this; norm_num at this
  · rw [h, hz, sub_self, mul_zero] at hE
    have : a' t / a t = 0 := by
      have : (a' t / a t) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact (div_eq_zero_iff.1 this).resolve_right a0.ne'

end RH.Pauli

#print axioms RH.Pauli.fermi_least
#print axioms RH.Pauli.turn_at
#print axioms RH.Pauli.packed_turns
