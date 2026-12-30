import Vendor.Whole.Dec30.WindowAverage.CurvedPhase
import Vendor.Whole.Dec29.TrappedLight.TiePrimes

/-!
# The window is a Wick rotation of the clock

Tom, 2026-12-30: "are we back to the wick rottaion, magic flu and the frobeius", "you should try".

A Gaussian window of spectral parameters, the regulator of Kuznetsov's formula in `evenwindow.py`, acts on the light of the tree
through its clock. Every Hecke frequency `p^σ = e^{σ log p}` (`RH.TrappedLight.pow_exp`) is multiplied by `exp(ε² H² (log p)²/2)`,
where `ε` is the direction in which the window moves `σ`. Along the trapped line (`σ = ½ + iγ`, `ε = i`) the window damps by
`exp(−H² log² p/2)`; along the real axis, the light that gets away (`ε = 1`), it amplifies by `exp(+H² log² p/2)`. One formula, and
the passage from one to the other is the tree's Wick rotation of the clock: the rate `(2σ − 1) i` is real exactly for trapped light
and `± i` for the vacuum (`RH.TrappedLight.clock_rate`, `beam_clock`).

**What was there**, used by name: `RH.LightCone.lam` (`p^s + p^{1−s}`), `RH.TrappedLight.pow_exp`, `latitude`, `beam_latitude`
(a trapped beam stands at the latitude `γ log p`), `clock_rate`, `beam_clock`; Mathlib's `integral_cexp_quadratic`,
`integrable_cexp_quadratic'`; `RH.WindowAverage.ofReal_mul_cpow'`.

* `window_exp`: over a Gaussian window of width `H`, `exp(c s)` averages to `exp(c² H²/2)`, for every complex `c`.
* **`window_hecke`**: `E[λ_p(σ₀ + ε s)] = exp(ε² H² (log p)²/2) λ_p(σ₀)`.
* **`window_trapped`**, **`window_escaping`**: along the trapped line the factor is `exp(−H² log² p/2)` and the beam's value
  `2√p cos(γ₀ log p)` is damped by it; along the real axis it is `exp(+H² log² p/2)`; **`window_wick`**: the two factors are
  `exp(ε² H² log² p/2)` at `ε = i` and `ε = 1`, and multiply to 1.
* **`window_pair`**: for two primes the product of the beam's values splits into the slow part, at `log(q/p)`, damped by
  `exp(−H² log²(q/p)/2)`, and the fast part, at `log(pq)`, damped by `exp(−H² log²(pq)/2)`. This is the Eisenstein term of the
  even sector, and the step by which `evenwindow.py` keeps the slow part and drops the fast one.

**What did not join.** The magic angle (`magic_is_latitude`, the Wick angle of 2) does not appear in the window: no prime-2 angle and
no `√2` enters the averages. The Frobenius latitudes of a cusp form are fixed by the form; the window moves the spectral parameter,
so it acts on the beam's latitudes `γ log p`, the Eisenstein series' Satake angles, not on a cusp form's.

**Triviality.** `window_exp` is the Gaussian integral; the rest is bookkeeping of exponentials. The content is the join: the
regulator's damping and amplification are one factor, rotated by the tree's clock.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WindowAverage

open Real MeasureTheory
open Complex hiding exp continuous_exp

/-- The Gaussian density of width `H`, as a complex number. -/
def dens (H : ℝ) (s : ℝ) : ℂ := (((√(2 * π) * H)⁻¹ : ℝ) : ℂ) * cexp (-(s : ℂ) ^ 2 / (2 * H ^ 2))

theorem integrable_dens_exp {H : ℝ} (hH : 0 < H) (c : ℂ) : Integrable fun s : ℝ => dens H s * cexp (c * s) := by
  have hb : ((-1 / (2 * H ^ 2) : ℝ) : ℂ).re < 0 := by
    rw [ofReal_re]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have e : ∀ s : ℝ, dens H s * cexp (c * s) = (((√(2 * π) * H)⁻¹ : ℝ) : ℂ) * cexp (((-1 / (2 * H ^ 2) : ℝ) : ℂ) * (s : ℂ) ^ 2 + c * s + 0) := by
    intro s; rw [dens, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [e]
  exact (integrable_cexp_quadratic' hb c 0).const_mul _

/-- **The window of an exponential**: over a Gaussian window of width `H`, `exp(c s)` averages to `exp(c² H²/2)`. -/
theorem window_exp {H : ℝ} (hH : 0 < H) (c : ℂ) : ∫ s : ℝ, dens H s * cexp (c * s) = cexp (c ^ 2 * H ^ 2 / 2) := by
  have hb : ((-1 / (2 * H ^ 2) : ℝ) : ℂ).re < 0 := by
    rw [ofReal_re]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have e : ∀ s : ℝ, dens H s * cexp (c * s) = (((√(2 * π) * H)⁻¹ : ℝ) : ℂ) * cexp (((-1 / (2 * H ^ 2) : ℝ) : ℂ) * (s : ℂ) ^ 2 + c * s + 0) := by
    intro s; rw [dens, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, integral_cexp_quadratic hb c 0]
  have hH0 : (H : ℂ) ≠ 0 := ofReal_ne_zero.mpr hH.ne'
  have hpos : 0 < 2 * π * H ^ 2 := by positivity
  have e1 : (π / -((-1 / (2 * H ^ 2) : ℝ) : ℂ) : ℂ) = ((2 * π * H ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ← ofReal_cpow hpos.le]
  have hs : (2 * π * H ^ 2) ^ (1 / 2 : ℝ) = √(2 * π) * H := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul' _ (sq_nonneg H), Real.sqrt_sq hH.le]
  rw [hs, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (by positivity : (√(2 * π) * H : ℝ) ≠ 0), ofReal_one, one_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- `λ_p(σ₀ + ε s)` as two exponentials in `s`. -/
theorem lam_shift {p : ℝ} (hp : 0 < p) (σ₀ ε : ℂ) (s : ℝ) :
    RH.LightCone.lam p (σ₀ + ε * s) = (p : ℂ) ^ σ₀ * cexp ((ε * (Real.log p : ℝ)) * s)
      + (p : ℂ) ^ (1 - σ₀) * cexp ((-(ε * (Real.log p : ℝ))) * s) := by
  rw [RH.LightCone.lam, RH.TrappedLight.pow_exp hp, RH.TrappedLight.pow_exp hp, RH.TrappedLight.pow_exp hp,
    RH.TrappedLight.pow_exp hp, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> ring

/-- **The window multiplies every Hecke value by one factor**: `E[λ_p(σ₀ + ε s)] = exp(ε² H² (log p)²/2) λ_p(σ₀)`. -/
theorem window_hecke {H : ℝ} (hH : 0 < H) {p : ℝ} (hp : 0 < p) (σ₀ ε : ℂ) :
    ∫ s : ℝ, dens H s * RH.LightCone.lam p (σ₀ + ε * s)
      = cexp (ε ^ 2 * H ^ 2 * (Real.log p : ℝ) ^ 2 / 2) * RH.LightCone.lam p σ₀ := by
  simp_rw [lam_shift hp, mul_add]
  have i1 := (integrable_dens_exp hH (ε * (Real.log p : ℝ))).const_mul ((p : ℂ) ^ σ₀)
  have i2 := (integrable_dens_exp hH (-(ε * (Real.log p : ℝ)))).const_mul ((p : ℂ) ^ (1 - σ₀))
  have e : ∀ s : ℝ, dens H s * ((p : ℂ) ^ σ₀ * cexp (ε * (Real.log p : ℝ) * s)) + dens H s * ((p : ℂ) ^ (1 - σ₀) * cexp (-(ε * (Real.log p : ℝ)) * s))
      = (p : ℂ) ^ σ₀ * (dens H s * cexp (ε * (Real.log p : ℝ) * s)) + (p : ℂ) ^ (1 - σ₀) * (dens H s * cexp (-(ε * (Real.log p : ℝ)) * s)) := by
    intro s; ring
  simp_rw [e]
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, window_exp hH, window_exp hH, RH.LightCone.lam]
  have : (-(ε * (Real.log p : ℝ))) ^ 2 = (ε * (Real.log p : ℝ)) ^ 2 := by ring
  rw [this]
  ring_nf

/-- **Along the trapped line the window damps**: moving `γ` (`ε = i`) multiplies `λ_p` by `exp(−H² log² p/2)`, and the trapped
beam's value `2√p cos(γ₀ log p)` (`beam_latitude`) by the same factor. -/
theorem window_trapped {H : ℝ} (hH : 0 < H) {p : ℝ} (hp : 0 < p) (γ₀ : ℝ) :
    ∫ s : ℝ, dens H s * RH.LightCone.lam p (1 / 2 + ((γ₀ + s : ℝ) : ℂ) * I)
      = ((Real.exp (-(H ^ 2 * Real.log p ^ 2) / 2) * (2 * √p * Real.cos (γ₀ * Real.log p)) : ℝ) : ℂ) := by
  have e : ∀ s : ℝ, (1 / 2 + ((γ₀ + s : ℝ) : ℂ) * I : ℂ) = (1 / 2 + (γ₀ : ℂ) * I) + I * s := by intro s; push_cast; ring
  simp_rw [e]
  rw [window_hecke hH hp, RH.TrappedLight.beam_latitude hp, I_sq]
  push_cast
  congr 1
  congr 1
  ring

/-- **Along the real axis the window amplifies**: moving `σ` itself (`ε = 1`), the light that gets away, multiplies `λ_p` by
`exp(+H² log² p/2)`. -/
theorem window_escaping {H : ℝ} (hH : 0 < H) {p : ℝ} (hp : 0 < p) (σ₀ : ℝ) :
    ∫ s : ℝ, dens H s * RH.LightCone.lam p (((σ₀ + s : ℝ) : ℂ))
      = cexp (((H ^ 2 * Real.log p ^ 2 / 2 : ℝ) : ℂ)) * RH.LightCone.lam p σ₀ := by
  have e : ∀ s : ℝ, (((σ₀ + s : ℝ) : ℂ)) = (σ₀ : ℂ) + 1 * s := by intro s; push_cast; ring
  simp_rw [e]
  rw [window_hecke hH hp]
  congr 2
  push_cast; ring

/-- **The window's Wick rotation**: the factors along the trapped line and along the real axis are `exp(ε² H² log² p/2)` at
`ε = i` and `ε = 1`; they multiply to 1. With `clock_rate`: the clock's rate `(2σ − 1) i` is real exactly for trapped light. -/
theorem window_wick (H L : ℝ) :
    cexp (I ^ 2 * H ^ 2 * L ^ 2 / 2) = ((Real.exp (-(H ^ 2 * L ^ 2) / 2) : ℝ) : ℂ) ∧
      cexp ((1 : ℂ) ^ 2 * H ^ 2 * L ^ 2 / 2) = ((Real.exp (H ^ 2 * L ^ 2 / 2) : ℝ) : ℂ) ∧
      Real.exp (-(H ^ 2 * L ^ 2) / 2) * Real.exp (H ^ 2 * L ^ 2 / 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [I_sq, ofReal_exp]; congr 1; push_cast; ring
  · rw [one_pow, ofReal_exp]; congr 1; push_cast; ring
  · rw [← Real.exp_add, show -(H ^ 2 * L ^ 2) / 2 + H ^ 2 * L ^ 2 / 2 = 0 by ring, Real.exp_zero]

/-- **Two primes: the slow part and the fast part**. For the trapped line windowed in `γ`, the product of the Hecke values at
`p` and `q` averages to `exp(−H² log²(pq)/2) (p^σ₀ q^σ₀ + p^(1−σ₀) q^(1−σ₀)) + exp(−H² log²(q/p)/2) (p^σ₀ q^(1−σ₀) + p^(1−σ₀) q^σ₀)`
with `σ₀ = ½ + i γ₀`; the second bracket is `2√(pq) cos(γ₀ log(q/p))`, the beam's turn between the primes. -/
theorem window_affine {H : ℝ} (hH : 0 < H) (K c : ℂ) :
    ∫ s : ℝ, dens H s * cexp (K + c * s) = cexp (K) * cexp (c ^ 2 * H ^ 2 / 2) := by
  have e : ∀ s : ℝ, dens H s * cexp (K + c * s) = cexp K * (dens H s * cexp (c * s)) := by
    intro s; rw [Complex.exp_add]; ring
  simp_rw [e]
  rw [integral_const_mul, window_exp hH]

theorem window_pair {H : ℝ} (hH : 0 < H) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (σ₀ : ℂ) :
    ∫ s : ℝ, dens H s * (RH.LightCone.lam p (σ₀ + I * s) * RH.LightCone.lam q (σ₀ + I * s))
      = cexp (-(H ^ 2 * (Real.log p + Real.log q : ℝ) ^ 2) / 2) * ((p : ℂ) ^ σ₀ * (q : ℂ) ^ σ₀ + (p : ℂ) ^ (1 - σ₀) * (q : ℂ) ^ (1 - σ₀))
        + cexp (-(H ^ 2 * (Real.log p - Real.log q : ℝ) ^ 2) / 2) * ((p : ℂ) ^ σ₀ * (q : ℂ) ^ (1 - σ₀) + (p : ℂ) ^ (1 - σ₀) * (q : ℂ) ^ σ₀) := by
  set Lp : ℂ := ((Real.log p : ℝ) : ℂ) with hLp
  set Lq : ℂ := ((Real.log q : ℝ) : ℂ) with hLq
  let K : Fin 4 → ℂ := ![(Lp + Lq) * σ₀, Lp * σ₀ + Lq * (1 - σ₀), Lp * (1 - σ₀) + Lq * σ₀, (Lp + Lq) * (1 - σ₀)]
  let c : Fin 4 → ℂ := ![I * (Lp + Lq), I * (Lp - Lq), -(I * (Lp - Lq)), -(I * (Lp + Lq))]
  have hx : ∀ x y z w : ℂ, (cexp x + cexp y) * (cexp z + cexp w) = cexp (x + z) + cexp (x + w) + cexp (y + z) + cexp (y + w) := by
    intro x y z w; simp only [Complex.exp_add]; ring
  have e : ∀ s : ℝ, dens H s * (RH.LightCone.lam p (σ₀ + I * s) * RH.LightCone.lam q (σ₀ + I * s))
      = ∑ i : Fin 4, dens H s * cexp (K i + c i * s) := by
    intro s
    rw [RH.LightCone.lam, RH.LightCone.lam, RH.TrappedLight.pow_exp hp, RH.TrappedLight.pow_exp hp,
      RH.TrappedLight.pow_exp hq, RH.TrappedLight.pow_exp hq, hx, Fin.sum_univ_four]
    simp only [K, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← hLp, ← hLq]
    simp only [mul_add]
    congr 3 <;> ring_nf
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => by
    have h := (integrable_dens_exp hH (c i)).const_mul (cexp (K i))
    refine h.congr (Filter.Eventually.of_forall fun s => ?_)
    show cexp (K i) * (dens H s * cexp (c i * s)) = dens H s * cexp (K i + c i * s)
    rw [Complex.exp_add]; ring)]
  simp only [window_affine hH, Fin.sum_univ_four]
  simp only [K, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  have q1 : (I * (Lp + Lq)) ^ 2 = -(Lp + Lq) ^ 2 := by ring_nf; rw [I_sq]; ring
  have q2 : (I * (Lp - Lq)) ^ 2 = -(Lp - Lq) ^ 2 := by ring_nf; rw [I_sq]; ring
  rw [neg_sq (I * (Lp - Lq)), neg_sq (I * (Lp + Lq)), q1, q2]
  rw [RH.TrappedLight.pow_exp hp, RH.TrappedLight.pow_exp hq, RH.TrappedLight.pow_exp hp, RH.TrappedLight.pow_exp hq, ← hLp, ← hLq]
  simp only [← Complex.exp_add]
  push_cast
  rw [← hLp, ← hLq]
  rw [mul_add, mul_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have a1 : (Lp + Lq) * σ₀ + -(Lp + Lq) ^ 2 * (H : ℂ) ^ 2 / 2 = -((H : ℂ) ^ 2 * (Lp + Lq) ^ 2) / 2 + (Lp * σ₀ + Lq * σ₀) := by ring
  have a2 : Lp * σ₀ + Lq * (1 - σ₀) + -(Lp - Lq) ^ 2 * (H : ℂ) ^ 2 / 2
      = -((H : ℂ) ^ 2 * (Lp - Lq) ^ 2) / 2 + (Lp * σ₀ + Lq * (1 - σ₀)) := by ring
  have a3 : Lp * (1 - σ₀) + Lq * σ₀ + -(Lp - Lq) ^ 2 * (H : ℂ) ^ 2 / 2
      = -((H : ℂ) ^ 2 * (Lp - Lq) ^ 2) / 2 + (Lp * (1 - σ₀) + Lq * σ₀) := by ring
  have a4 : (Lp + Lq) * (1 - σ₀) + -(Lp + Lq) ^ 2 * (H : ℂ) ^ 2 / 2
      = -((H : ℂ) ^ 2 * (Lp + Lq) ^ 2) / 2 + (Lp * (1 - σ₀) + Lq * (1 - σ₀)) := by ring
  rw [a1, a2, a3, a4]
  ring

end RH.WindowAverage
