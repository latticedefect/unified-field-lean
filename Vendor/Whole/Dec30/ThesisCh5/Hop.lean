import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The hopping of chapter 5: `hop q t = t/(1 + qt²)`, the exponent object inverted, and the photon first

Tom, 2026-12-30: "see what we need and see how it builds in the tree more elegantly". This is join 533's algebra, moved out of
`Hagedorn.lean` so that it needs only Mathlib: `Pow.Real` and `Trigonometric.Basic`, about 0.4 GB of compiled modules, where
Hagedorn's Serre chain is about 10 GB. `Hagedorn.lean` imports this file, so every name is where it was.

* `hop q t = t/(1 + qt²)`, the hopping at which a mode condenses, in the pencil variable.
* `pencil_split`: `(1 + qt²)(1 − a·hop) = 1 − at + qt²`.
* `hop_exponent`, `hop_symm`: `1/(q^s + q^{1−s})`, invariant under `s ↦ 1 − s`.
* `hop_le`, `hop_edge`: at most `1/(2√q)` at real `t`, reached at `s = ½`.
* `hop_photon`: `1/(q + 1)`.
* `critical_hop`: real on the critical circle.
* `photon_first`: every mode in the band `|a| ≤ 2√q` keeps the margin `(√q − 1)²/(q + 1)` at the photon's point.
* `pencil_pos`: the pencil is positive on the band for `√q|t| < 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh5

open Real

/-- The hopping at which a mode condenses, in the pencil variable `t`. -/
def hop (q t : ℝ) : ℝ := t / (1 + q * t ^ 2)

/-- **The linear kernel is the Ihara pencil over `1 + qt²`.** -/
theorem pencil_split {q t : ℝ} (hq : 0 ≤ q) (a : ℝ) : (1 + q * t ^ 2) * (1 - a * hop q t) = 1 - a * t + q * t ^ 2 := by
  have h : 0 < 1 + q * t ^ 2 := by positivity
  unfold hop
  field_simp
  ring

/-- **The Hagedorn hopping is the exponent object inverted**: `hop q (q^{−s}) = 1/(q^s + q^{1−s})`. -/
theorem hop_exponent {q : ℝ} (hq : 0 < q) (s : ℝ) : hop q (q ^ (-s)) = 1 / (q ^ s + q ^ (1 - s)) := by
  have ha : 0 < q ^ s := rpow_pos_of_pos hq s
  unfold hop
  rw [rpow_neg hq.le, rpow_sub hq, rpow_one]
  field_simp

/-- **The functional equation**: `hop` is invariant under `t ↦ 1/(qt)`. -/
theorem hop_symm {q t : ℝ} (hq : 0 < q) (ht : t ≠ 0) : hop q (1 / (q * t)) = hop q t := by
  have h1 : 0 < 1 + q * t ^ 2 := by positivity
  unfold hop
  field_simp
  ring

/-- **Real hopping never passes the Ramanujan edge**: `|hop q t| ≤ 1/(2√q)`. -/
theorem hop_le {q : ℝ} (hq : 0 < q) (t : ℝ) : |hop q t| ≤ 1 / (2 * √q) := by
  have h1 : 0 < 1 + q * t ^ 2 := by positivity
  have hs : 0 < √q := sqrt_pos.2 hq
  unfold hop
  rw [abs_div, abs_of_pos h1, div_le_div_iff₀ h1 (by positivity)]
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  have ht : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg (√q * |t| - 1), abs_nonneg t]

/-- The edge is reached at `t = 1/√q`, that is `s = ½`. -/
theorem hop_edge {q : ℝ} (hq : 0 < q) : hop q (1 / √q) = 1 / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  unfold hop
  field_simp
  rw [hsq]
  ring

/-- The photon's Hagedorn hopping: `t = 1/q`, that is `s = 1`, gives `1/(q + 1)`. -/
theorem hop_photon {q : ℝ} (hq : 0 < q) : hop q (1 / q) = 1 / (q + 1) := by
  unfold hop
  field_simp

/-- **On the critical circle the hopping is real**: for `t = e^{iθ}/√q`, `t/(1 + qt²) = 1/(2√q cos θ)`, the Hagedorn point of the
mode `2√q cos θ`. -/
theorem critical_hop {q θ : ℝ} (hq : 0 < q) (hc : Real.cos θ ≠ 0) :
    let t : ℂ := Complex.exp (θ * Complex.I) / (√q : ℂ)
    t / (1 + (q : ℂ) * t ^ 2) = 1 / (2 * (√q : ℂ) * (Real.cos θ : ℂ)) := by
  intro t
  have hs : (√q : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 hq).ne'
  have hsq : (√q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast sq_sqrt hq.le
  have he : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : ((Real.cos θ : ℝ) : ℂ) = (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 2
    ring_nf
  have hinv : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hc' : ((Real.cos θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have key : 1 + (q : ℂ) * t ^ 2 = Complex.exp (θ * Complex.I) * (2 * ((Real.cos θ : ℝ) : ℂ)) := by
    simp only [t]
    rw [div_pow, hsq, mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0), hcos]
    linear_combination (-1 : ℂ) * hinv
  rw [key]
  simp only [t]
  field_simp

/-- **The photon condenses first.** At the photon's Hagedorn hopping `1/(q + 1)` every mode with `|a| ≤ 2√q` has Hessian
`1 − a/(q + 1)` at least `(√q − 1)²/(q + 1)`, which is positive. -/
theorem photon_first {q a : ℝ} (hq : 1 < q) (ha : |a| ≤ 2 * √q) :
    (√q - 1) ^ 2 / (q + 1) ≤ 1 - a / (q + 1) ∧ 0 < (√q - 1) ^ 2 / (q + 1) := by
  have hq1 : 0 < q + 1 := by linarith
  have hs1 : 1 < √q := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) hq
  have hsq : √q ^ 2 = q := sq_sqrt (by linarith)
  refine ⟨?_, div_pos (by nlinarith) hq1⟩
  rw [div_le_iff₀ hq1, sub_mul, div_mul_cancel₀ _ hq1.ne']
  nlinarith [le_abs_self a]

/-- `1 − λt + qt² > 0` on the band when `√q|t| < 1`. -/
theorem pencil_pos {q t θ : ℝ} (hq : 0 < q) (ht : |√q * t| < 1) : 0 < 1 - 2 * √q * Real.cos θ * t + q * t ^ 2 := by
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  have hc := Real.abs_cos_le_one θ
  have h1 : |2 * √q * Real.cos θ * t| ≤ 2 * |√q * t| := by
    rw [show 2 * √q * Real.cos θ * t = 2 * Real.cos θ * (√q * t) by ring, abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (√q * t)]
  have h2 : q * t ^ 2 = |√q * t| ^ 2 := by rw [sq_abs, mul_pow, hsq]
  nlinarith [le_abs_self (2 * √q * Real.cos θ * t), abs_nonneg (√q * t)]

end RH.ThesisCh5
