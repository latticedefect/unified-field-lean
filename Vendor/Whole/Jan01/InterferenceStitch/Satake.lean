import Vendor.Whole.Dec24.DensityFunctional.HohenbergKohn
import Vendor.Whole.Dec30.ThesisCh7.PairInterference
import Vendor.Whole.Jan01.SchrodingerJoin.Interference

/-!
# A Hecke value is two waves that meet

Tom, 2027-01-01: "wave cancelingation", "interferences".

**What the tree had**, used by name. A wave inside the cone has at `p` the two Satake phases `√p e^{±iθ}`, and its Hecke value is their sum (`RH.DensityFunctional.cos_angle`). The pair's factor `1 − a t + q t²` never goes below `1 − a²/4q` (`RH.ThesisCh7.pair_min`, 30 December). Two ways to one place have a third term (`RH.SchrodingerJoin.two_ways`, join 835).
`PairInterference.lean` says that the two phases interfere; it did not have that law.

* `phase q θ = √q e^{iθ}`. **`hecke_is_two_ways`**: the strength of `phase q θ + phase q (−θ)` is `q + q + 2q cos 2θ`.
* **`wave_is_two_ways`**: so for a table wave inside the cone at `p`, `λ_p² = p + p + 2p cos 2θ_p`. **`wave_dark_iff`**: `λ_p = 0` exactly when the two phases are opposite.
* **`depth_is_darkness`**: the lowest value of the pair's factor is the share of the brightest strength, `4q`, that the interference takes away.

**Triviality check.** `(2√q cos θ)² = 2q + 2q cos 2θ`. The content is that one law reads the three files.

**What it is not.** A statement on how often `λ_p = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InterferenceStitch

open Real RH.DensityFunctional

/-- One Satake phase, of size `√q`. -/
def phase (q θ : ℝ) : ℂ := (√q : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_phase_sq {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) : ‖phase q θ‖ ^ 2 = q := by
  rw [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (sqrt_nonneg q), sq_sqrt hq]

theorem phase_sum (q θ : ℝ) : phase q θ + phase q (-θ) = ((2 * √q * cos θ : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [phase, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg, Complex.ofReal_re]; ring
  · simp only [phase, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, sin_neg, Complex.ofReal_im]; ring

/-- **A Hecke value is two waves that meet**: two strengths `q` and their third term. -/
theorem hecke_is_two_ways {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) : ‖phase q θ + phase q (-θ)‖ ^ 2 = q + q + 2 * (q * cos (2 * θ)) := by
  have e : phase q θ * star (phase q (-θ)) = (q : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    have hs : (√q : ℂ) * (√q : ℂ) = q := by rw [← Complex.ofReal_mul, mul_self_sqrt hq]
    have c : star (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) = Complex.exp (θ * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    rw [phase, phase, star_mul', c, Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, hs, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [RH.SchrodingerJoin.two_ways, norm_phase_sq hq, norm_phase_sq hq, e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The Hecke value of a wave inside the cone is the sum of its two phases. -/
theorem wave_phases {lam : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hc : (lam p).re ^ 2 ≤ 4 * p) :
    phase p (angle lam p) + phase p (-angle lam p) = ((lam p).re : ℂ) := by
  have h : √(p : ℝ) ≠ 0 := (sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  rw [phase_sum, cos_angle hp.pos hc]
  congr 1; field_simp

/-- **For a wave inside the cone**: `λ_p² = p + p + 2p cos 2θ_p`. -/
theorem wave_is_two_ways {lam : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hc : (lam p).re ^ 2 ≤ 4 * p) :
    (lam p).re ^ 2 = p + p + 2 * (p * cos (2 * angle lam p)) := by
  have h := hecke_is_two_ways (q := (p : ℝ)) (Nat.cast_nonneg p) (angle lam p)
  rwa [wave_phases hp hc, Complex.norm_real, norm_eq_abs, sq_abs] at h

/-- **The Hecke value is zero exactly when the two phases cancel.** -/
theorem wave_dark_iff {lam : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hc : (lam p).re ^ 2 ≤ 4 * p) :
    (lam p).re = 0 ↔ phase p (angle lam p) = -phase p (-angle lam p) := by
  rw [← add_eq_zero_iff_eq_neg, wave_phases hp hc, Complex.ofReal_eq_zero]

/-- **The pair's depth is its darkness**: the lowest value of `1 − a t + q t²` is the share of the brightest strength `4q` that is taken away. -/
theorem depth_is_darkness {q : ℝ} (hq : 0 < q) (θ t : ℝ) :
    (4 * q - ‖phase q θ + phase q (-θ)‖ ^ 2) / (4 * q) = sin θ ^ 2 ∧
      (4 * q - ‖phase q θ + phase q (-θ)‖ ^ 2) / (4 * q) ≤ 1 - 2 * √q * cos θ * t + q * t ^ 2 := by
  have e : (4 * q - ‖phase q θ + phase q (-θ)‖ ^ 2) / (4 * q) = 1 - (2 * √q * cos θ) ^ 2 / (4 * q) := by
    rw [phase_sum, Complex.norm_real, norm_eq_abs, sq_abs, sub_div, div_self (by positivity)]
  rw [e]
  exact ⟨(RH.ThesisCh7.depth_eq_sin_sq q θ hq).1, RH.ThesisCh7.pair_min _ q t hq⟩

end RH.InterferenceStitch
