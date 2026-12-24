import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Mixing
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Birkhoff
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.NumberTheory.Real.Irrational

/-!
# Lévy's constant along almost every orbit

* `levy_orbit`: for almost every `x` of the Gauss measure, `(1/n) ∑_{k < n} −2 log (gaussMap^[k] x) → π²/(6 log 2)`.
* `dens_identity`: for `x ∈ (0, 1)` irrational, with `q_n` the denominators of Mathlib's continued fraction
  `GenContFract.of x`, `(q_{n+1} + q_n · gaussMap^[n+1] x) · ∏_{k ≤ n} gaussMap^[k] x = 1`.
* `levy_denominators`: for almost every `x`, `(1/n) log q_n(x) → π²/(12 log 2)`.

On the path: the stretch per era of the billiard, `levy_mean`, holds along almost every history and not only in the mean.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound

theorem integrable_log : Integrable (fun x => -2 * Real.log x) gaussMeasure := by
  by_contra h
  have h1 := levy_mean
  rw [integral_undef h] at h1
  have := gauss_log_two_pos
  have : 0 < Real.pi ^ 2 / (6 * Real.log 2) := by positivity
  linarith

/-- **Lévy's constant along orbits**: for almost every `x`, `(1/n) ∑_{k < n} −2 log (gaussMap^[k] x) → π²/(6 log 2)`. -/
theorem levy_orbit : ∀ᵐ x ∂gaussMeasure, Tendsto
    (fun n : ℕ => (1 / n : ℝ) * ∑ k ∈ Finset.range n, -2 * Real.log (gaussMap^[k] x)) atTop
      (𝓝 (Real.pi ^ 2 / (6 * Real.log 2))) := by
  have h := birkhoff_ae gauss_ergodic (Real.measurable_log.const_mul (-2)) integrable_log
  rw [levy_mean] at h
  exact h

/-! ## The orbit of an irrational point -/

theorem gaussMap_irrational {x : ℝ} (hx : Irrational x) : Irrational (gaussMap x) := by
  unfold gaussMap Int.fract
  exact hx.inv.sub_intCast _

theorem gaussMap_mem {x : ℝ} (hx : Irrational x) : gaussMap x ∈ Ioo (0 : ℝ) 1 := by
  have h := gaussMap_irrational hx
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) h.ne_zero.symm, Int.fract_lt_one _⟩

theorem orbit_irrational {x : ℝ} (hx : Irrational x) (n : ℕ) : Irrational (gaussMap^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact gaussMap_irrational ih

theorem orbit_mem {x : ℝ} (hx : Irrational x) (h : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    gaussMap^[n] x ∈ Ioo (0 : ℝ) 1 := by
  cases n with
  | zero => exact h
  | succ n => rw [Function.iterate_succ_apply']; exact gaussMap_mem (orbit_irrational hx n)

/-- The Mathlib stream of `x` carries the Gauss orbit as its fractional parts. -/
theorem stream_fr {x : ℝ} (hx : Irrational x) (h : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ∃ p : GenContFract.IntFractPair ℝ, GenContFract.IntFractPair.stream x n = some p ∧ p.fr = gaussMap^[n] x := by
  induction n with
  | zero => exact ⟨_, rfl, Int.fract_eq_self.2 ⟨h.1.le, h.2⟩⟩
  | succ n ih =>
    obtain ⟨p, hp, hf⟩ := ih
    have h0 : p.fr ≠ 0 := by rw [hf]; exact (orbit_mem hx h n).1.ne'
    refine ⟨_, GenContFract.IntFractPair.stream_succ_of_some hp h0, ?_⟩
    rw [Function.iterate_succ_apply', hf]
    rfl

theorem of_get {x : ℝ} (hx : Irrational x) (h : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (GenContFract.of x).s.get? n = some ⟨1, ((⌊(gaussMap^[n] x)⁻¹⌋ : ℤ) : ℝ)⟩ := by
  obtain ⟨p, hp, hf⟩ := stream_fr hx h n
  have h0 : p.fr ≠ 0 := by rw [hf]; exact (orbit_mem hx h n).1.ne'
  rw [GenContFract.get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero hp h0, hf]
  rfl

theorem floor_add_gaussMap (y : ℝ) : ((⌊y⁻¹⌋ : ℤ) : ℝ) + gaussMap y = y⁻¹ := Int.floor_add_fract _

/-- **The denominators and the orbit**: `(q_{n+1} + q_n · gaussMap^[n+1] x) · ∏_{k ≤ n} gaussMap^[k] x = 1`. -/
theorem dens_identity {x : ℝ} (hx : Irrational x) (h : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ((GenContFract.of x).dens (n + 1) + (GenContFract.of x).dens n * gaussMap^[n + 1] x) *
      ∏ k ∈ Finset.range (n + 1), gaussMap^[k] x = 1 := by
  induction n with
  | zero =>
    rw [GenContFract.first_den_eq (of_get hx h 0), GenContFract.zeroth_den_eq_one]
    simp only [Function.iterate_zero, id, zero_add, one_mul, Function.iterate_one, Finset.range_one,
      Finset.prod_singleton]
    rw [floor_add_gaussMap, inv_mul_cancel₀ h.1.ne']
  | succ n ih =>
    have hy := (orbit_mem hx h (n + 1)).1.ne'
    rw [GenContFract.dens_recurrence (of_get hx h (n + 1)) rfl rfl, Finset.prod_range_succ,
      Function.iterate_succ_apply' gaussMap (n + 1)]
    have e := floor_add_gaussMap (gaussMap^[n + 1] x)
    have e2 := mul_inv_cancel₀ hy
    set y := gaussMap^[n + 1] x
    set P := ∏ k ∈ Finset.range (n + 1), gaussMap^[k] x
    set q1 := (GenContFract.of x).dens (n + 1)
    set q0 := (GenContFract.of x).dens n
    linear_combination ih + q1 * P * y * e + q1 * P * e2

theorem one_le_dens (x : ℝ) (n : ℕ) (hx : Irrational x) (h : x ∈ Ioo (0 : ℝ) 1) :
    1 ≤ (GenContFract.of x).dens n := by
  induction n with
  | zero => rw [GenContFract.zeroth_den_eq_one]
  | succ n ih => exact ih.trans GenContFract.of_den_mono

/-- `log q_{n+1}` is within `log 2` of `−∑_{k ≤ n} log (gaussMap^[k] x)`. -/
theorem log_dens_near {x : ℝ} (hx : Irrational x) (h : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    |Real.log ((GenContFract.of x).dens (n + 1)) - ∑ k ∈ Finset.range (n + 1), -Real.log (gaussMap^[k] x)| ≤
      Real.log 2 := by
  have hid := dens_identity hx h n
  have hq1 := one_le_dens x (n + 1) hx h
  have hq0 := one_le_dens x n hx h
  have hmono : (GenContFract.of x).dens n ≤ (GenContFract.of x).dens (n + 1) := GenContFract.of_den_mono
  have hy := orbit_mem hx h (n + 1)
  have hne : ∀ k ∈ Finset.range (n + 1), gaussMap^[k] x ≠ 0 := fun k _ => (orbit_mem hx h k).1.ne'
  set y := gaussMap^[n + 1] x
  set q1 := (GenContFract.of x).dens (n + 1)
  set q0 := (GenContFract.of x).dens n
  have hs : 0 < q1 + q0 * y := by nlinarith [hy.1]
  have hle : q1 + q0 * y ≤ 2 * q1 := by nlinarith [hy.1, hy.2]
  have hge : q1 ≤ q1 + q0 * y := by nlinarith [hy.1]
  have e : ∑ k ∈ Finset.range (n + 1), -Real.log (gaussMap^[k] x) = Real.log (q1 + q0 * y) := by
    rw [Finset.sum_neg_distrib, ← Real.log_prod hne, ← Real.log_inv, eq_inv_of_mul_eq_one_left hid]
  rw [e]
  have h1 := Real.log_le_log (by linarith) hge
  have h2 := Real.log_le_log hs hle
  rw [Real.log_mul two_ne_zero (by linarith)] at h2
  rw [abs_le]
  constructor <;> linarith [gauss_log_two_pos]

theorem ae_irrational : ∀ᵐ x : ℝ, Irrational x := (countable_range ((↑) : ℚ → ℝ)).ae_notMem volume

/-- **Lévy's theorem for the denominators**: for almost every `x`, `(1/n) log q_n(x) → π²/(12 log 2)`, `q_n` the
denominators of the continued fraction of `x`. -/
theorem levy_denominators : ∀ᵐ x ∂gaussMeasure, Tendsto
    (fun n : ℕ => (1 / n : ℝ) * Real.log ((GenContFract.of x).dens n)) atTop
      (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  filter_upwards [levy_orbit, gauss_ae_mem, gauss_ac_volume.ae_le ae_irrational] with x h1 h2 h3
  have hl := gauss_log_two_pos
  have h4 := h1.const_mul (1 / 2 : ℝ)
  have e0 : (1 / 2 : ℝ) * (Real.pi ^ 2 / (6 * Real.log 2)) = Real.pi ^ 2 / (12 * Real.log 2) := by
    field_simp; ring
  rw [e0] at h4
  have h5 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h6 : Tendsto (fun n : ℕ => (1 / n : ℝ) * Real.log ((GenContFract.of x).dens n) -
      1 / 2 * ((1 / n : ℝ) * ∑ k ∈ Finset.range n, -2 * Real.log (gaussMap^[k] x))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hnear := log_dens_near h3 h2 m
    have hn' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have e : (1 / ((m + 1 : ℕ) : ℝ)) * Real.log ((GenContFract.of x).dens (m + 1)) -
        1 / 2 * ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), -2 * Real.log (gaussMap^[k] x)) =
        (Real.log ((GenContFract.of x).dens (m + 1)) -
          ∑ k ∈ Finset.range (m + 1), -Real.log (gaussMap^[k] x)) / ((m + 1 : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right hnear hn'.le
  have := h6.add h4
  simpa using this

end RH.GravityLaw.GaussErgodic
