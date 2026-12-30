import Vendor.Whole.Dec30.WaveSystem.TrackK1.Above

/-!
# Wave system, Track K1, module 2c: every bound state is real

## Hits used

* Module 1: **`fk_prod`** (the secular form off the closed modes), `fk_ofReal`.
* Module 2: `CellData`.
* `OpenEnd/Echo.lean`: `energy_real` (`E = t(z + z⁻¹)` is real on `|z| = 1`) and `echo_unit` (probability kept): the same
  conjugation symmetry, here used inside the disc.
* `Nov01/Ramanujan167.lean`: `ihara_root_on_circle_vendored` (`λ² ≤ 8`, `2u² − λu + 1 = 0` ⇒ `|u|² = ½`); here its every-`q`
  form for a non-real root, **`normSq_of_Q_zero`**, which needs no bound on `λ` at all.

## This module

**`real_of_zero`**: a zero `u` of the opened determinant with `q|u|² < 1` (a bound state, `|z| < 1`) is real.

**The proof** (the flux through the lead). If `Im u ≠ 0`, no Ihara factor vanishes at `u` (`normSq_of_Q_zero`), so the secular
form gives `1 + Σ_i w_i s/Q_i = 0`; times `u/s = (1 − qu)⁻¹` this is `(1 − qu)⁻¹ + Σ_i w_i u/Q_i = 0`. Its imaginary part is
`Im u · (q/|1 − qu|² + (1 − q|u|²) Σ_i w_i/|Q_i|²)`, and the bracket is positive inside the circle. In the lead's variables
`Im(u/Q_i) = Im u (1 − q|u|²)/|Q_i|²` is the current `Im E · |ψ|²` leaving the network, and `q Im u/|1 − qu|²` the current the
lead takes in: a bound state carries no current, so its energy is real.

What it teaches: inside the disc the opened network behaves as a self-adjoint one; non-real zeros can only sit outside (the
resonances), where the lead's current is outgoing.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Finset Complex

theorem Qk_re (q l : ℝ) (u : ℂ) : (Qk (q : ℂ) (l : ℂ) u).re = 1 - l * u.re + q * (u.re ^ 2 - u.im ^ 2) := by
  simp [Qk, pow_two]

theorem Qk_im (q l : ℝ) (u : ℂ) : (Qk (q : ℂ) (l : ℂ) u).im = -(l * u.im) + 2 * q * u.re * u.im := by
  simp [Qk, pow_two]
  ring

/-- **A non-real root of a real Ihara factor lies on `q|u|² = 1`.** -/
theorem normSq_of_Q_zero {q l : ℝ} {u : ℂ} (hb : u.im ≠ 0) (h : Qk (q : ℂ) (l : ℂ) u = 0) : q * normSq u = 1 := by
  have hre := Qk_re q l u
  have him := Qk_im q l u
  rw [h, zero_re] at hre
  rw [h, zero_im] at him
  have h2 : 2 * q * u.re = l := by
    have : u.im * (2 * q * u.re - l) = 0 := by linear_combination -him
    linarith [(mul_eq_zero.1 this).resolve_left hb]
  rw [normSq_apply]
  linear_combination hre + u.re * h2

/-- `Im(u/Q) = Im u (1 − q|u|²)/|Q|²`: the current through one mode. -/
theorem im_div_Q (q l : ℝ) (u : ℂ) :
    (u / Qk (q : ℂ) (l : ℂ) u).im = u.im * (1 - q * normSq u) / normSq (Qk (q : ℂ) (l : ℂ) u) := by
  rw [div_im, Qk_re, Qk_im, ← sub_div]
  congr 1
  rw [normSq_apply u]
  ring

namespace CellData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : CellData ι)

/-- The opened determinant over `ℂ`. -/
def fC (u : ℂ) : ℂ := fk (d.q : ℂ) (fun i => (d.lam i : ℂ)) (fun i => (d.w i : ℂ)) u

theorem fC_ofReal (x : ℝ) : d.fC x = (d.f x : ℂ) := fk_ofReal _ _ _ _

/-- **Every bound state is real**: a zero of the opened determinant with `q|u|² < 1` has `Im u = 0`. -/
theorem real_of_zero {u : ℂ} (hu : d.fC u = 0) (hn : d.q * normSq u < 1) : u.im = 0 := by
  by_contra hb
  have hq := d.q_pos
  have hQ : ∀ i, Qk (d.q : ℂ) (d.lam i : ℂ) u ≠ 0 := fun i h => by
    have := normSq_of_Q_zero hb h
    linarith
  have hs1 : (1 : ℂ) - d.q * u ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_sub, zero_im, neg_eq_zero] at this
    exact hb ((mul_eq_zero.1 this).resolve_left hq.ne')
  have hF : 1 + ∑ i, (d.w i : ℂ) * (sk (d.q : ℂ) u / Qk (d.q : ℂ) (d.lam i : ℂ) u) = 0 := by
    have e := fk_prod (q := (d.q : ℂ)) (lam := fun i => (d.lam i : ℂ)) (w := fun i => (d.w i : ℂ)) hQ
    unfold fC at hu
    rw [e] at hu
    exact (mul_eq_zero.1 hu).resolve_left (prod_ne_zero_iff.2 fun i _ => hQ i)
  have hs : sk (d.q : ℂ) u = u * (1 - d.q * u) := by unfold sk; ring
  have hG : (1 - d.q * u)⁻¹ + ∑ i, (d.w i : ℂ) * (u / Qk (d.q : ℂ) (d.lam i : ℂ) u) = 0 := by
    have e : (1 - d.q * u)⁻¹ * (1 + ∑ i, (d.w i : ℂ) * (sk (d.q : ℂ) u / Qk (d.q : ℂ) (d.lam i : ℂ) u)) =
        (1 - d.q * u)⁻¹ + ∑ i, (d.w i : ℂ) * (u / Qk (d.q : ℂ) (d.lam i : ℂ) u) := by
      rw [mul_add, mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hs]
      field_simp [hQ i]
    rw [← e, hF, mul_zero]
  have him := congrArg Complex.im hG
  rw [add_im, im_sum, zero_im] at him
  have h1 : ((1 - d.q * u)⁻¹).im = d.q * u.im / normSq (1 - d.q * u) := by
    rw [inv_im]
    congr 1
    simp
  have h2 : ∀ i, ((d.w i : ℂ) * (u / Qk (d.q : ℂ) (d.lam i : ℂ) u)).im =
      d.w i * (u.im * (1 - d.q * normSq u) / normSq (Qk (d.q : ℂ) (d.lam i : ℂ) u)) := fun i => by
    rw [im_ofReal_mul, im_div_Q]
  rw [h1, sum_congr rfl fun i _ => h2 i] at him
  have e : ∑ i, d.w i * (u.im * (1 - d.q * normSq u) / normSq (Qk (d.q : ℂ) (d.lam i : ℂ) u)) =
      u.im * (1 - d.q * normSq u) * ∑ i, d.w i / normSq (Qk (d.q : ℂ) (d.lam i : ℂ) u) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e] at him
  have hN0 : 0 < normSq (1 - d.q * u) := normSq_pos.2 hs1
  have hS : 0 ≤ ∑ i, d.w i / normSq (Qk (d.q : ℂ) (d.lam i : ℂ) u) :=
    sum_nonneg fun i _ => div_nonneg (d.w_nonneg i) (normSq_nonneg _)
  have hc : 0 < 1 - d.q * normSq u := by linarith
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have t1 : d.q * u.im / normSq (1 - d.q * u) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq hneg) hN0
    have t2 : u.im * (1 - d.q * normSq u) * ∑ i, d.w i / normSq (Qk (d.q : ℂ) (d.lam i : ℂ) u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le hc.le) hS
    linarith
  · have t1 : 0 < d.q * u.im / normSq (1 - d.q * u) := div_pos (mul_pos hq hpos) hN0
    have t2 : 0 ≤ u.im * (1 - d.q * normSq u) * ∑ i, d.w i / normSq (Qk (d.q : ℂ) (d.lam i : ℂ) u) :=
      mul_nonneg (mul_nonneg hpos.le hc.le) hS
    linarith

end CellData

end RH.WaveSystem.TrackK1
