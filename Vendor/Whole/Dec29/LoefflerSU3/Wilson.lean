import Vendor.Whole.Dec29.LoefflerSU3.Statement
import Vendor.Whole.Dec25.HurwitzGauge.WeightKernel

/-!
# Loeffler's primes sample the one-plaquette law of the `SU(3)` lattice theory

Tom, 2026-12-29: "Wire the SU(3) Wilson law", "Like wilson_of_wave, on a named Sato–Tate statement for this form; conditional".

The `SU(2)` version is `RH.GLnGalois.wilson_of_wave`: a wave's Frobenius elements, weighted by Wilson's `e^{β tr U_p}`, sample the
one-link law of `SU(2)`. Waves reach only the principal `SU(2)` of `SU(N)` (`principal_of_wave`). Here the classes are those of a form
whose group is `SU(3)` itself: Loeffler's weight-`(3,3)` eigenform on `U3` over `ℚ(√−7)` (`Statement.lean`; joins record §356). The weight
is the tree's own `SU(3)` plaquette weight, `RH.HurwitzGauge.wilson 3`, `e^{−β(1 − Re tr U/3)}`. It is the weight whose four-dimensional
lattice theory has a uniform gap for `β ≤ 3/20` (`RH.SU3Floor.uniformGap_three_twentieths`, join 362). The measure is the tree's Haar probability on `SU(3)`,
`StatementsV3.sunHaar 3`.

* `SU3Classes.tiltedMean_tendsto`: on `SatoTateSU3`, the prime average of `F(g_p)` weighted by `w(g_p) p^{−σ}` tends to
  `∫ F w / ∫ w`, for continuous class functions `F` and `w`.
* `wilson_of_satoTate3`: with Wilson's `SU(3)` weight, the limit is `wilsonLaw3 β F = ∫ F e^{−β plaq} dU / ∫ e^{−β plaq} dU`, the
  one-plaquette law of the `SU(3)` lattice theory, at every coupling `β ≥ 0`. `wilson_of_loeffler`: the same for Loeffler's form.
* `energy_of_loeffler`: the plaquette energy `⟨1 − Re tr U/3⟩_β` is the limit of sums of Loeffler's Hecke eigenvalues alone,
  `Σ_p (1 − Re(t_p/p)/3) e^{−β(1 − Re(t_p/p)/3)} p^{−σ} / Σ_p e^{−β(1 − Re(t_p/p)/3)} p^{−σ}` over the split primes.
* At 2, from Loeffler's value alone, with no Sato–Tate: `trace_two` gives `tr g_2 = (−7 + √−259)/16`. `trace_inv_two` gives
  `tr g_2⁻¹ = (−7 − √−259)/16`, which is Loeffler's `t_{2,2}/2`. `trace_two_im` gives `Im tr g_2 = √259/16 ≠ 0`. So by
  `not_conj_inv_two` the class at 2 is not conjugate to its inverse. Every element of `SO(3)` and of a principal `SU(2)` in `SU(3)` is
  conjugate to its inverse, since its eigenvalues are `{1, e^{iθ}, e^{−iθ}}`. So that class lies in no such subgroup. `plaq_two` gives
  `plaq g_2 = 55/48`.

Triviality. `SatoTateSU3` does not mention Wilson's weight. The conclusions are about that weight at every `β`, and the integrals are over
the tree's `sunHaar 3`. The proof is a ratio of two limits, together with the positivity of `∫ e^{−β plaq}`. What it says is that the
tree's `SU(3)` plaquette law and Loeffler's Hecke eigenvalues are one limit, provided `SatoTateSU3` holds. `SatoTateSU3` is open. It says
nothing about the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LoefflerSU3

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.HurwitzGauge

/-! ## 1. Tilted prime averages on `SU(3)` -/

namespace SU3Classes

variable (C : SU3Classes)

/-- The prime average of `F(g_p)` weighted by `w(g_p) p^{−σ}`. -/
def tiltedMean (w F : SUN 3 → ℝ) (σ : ℝ) : ℝ := C.classMean (fun g => F g * w g) σ / C.classMean w σ

/-- **Under Sato–Tate on `SU(3)` the tilted prime averages converge to the tilted Haar law.** -/
theorem tiltedMean_tendsto (hST : SatoTateSU3 C) {w F : SUN 3 → ℝ} (hw : Continuous w) (hwc : IsClassFun w) (hF : Continuous F)
    (hFc : IsClassFun F) (h0 : (∫ g, w g ∂sunHaar 3) ≠ 0) :
    Tendsto (C.tiltedMean w F) (𝓝[>] 1) (𝓝 ((∫ g, F g * w g ∂sunHaar 3) / ∫ g, w g ∂sunHaar 3)) :=
  (hST _ (hF.mul hw) fun g h => by
    show F (g * h * g⁻¹) * w (g * h * g⁻¹) = F h * w h
    rw [hwc g h, hFc g h]).div (hST _ hw hwc) h0

end SU3Classes

/-! ## 2. The one-plaquette law of the `SU(3)` lattice theory -/

/-- **The one-plaquette law of the tree's `SU(3)` lattice theory**: `⟨F⟩_β = ∫ F e^{−β plaq} dU / ∫ e^{−β plaq} dU`, with
`plaq U = 1 − Re tr U/3` and `dU` the Haar probability. -/
def wilsonLaw3 {β : ℝ} (hβ : 0 ≤ β) (F : SUN 3 → ℝ) : ℝ :=
  (∫ g, F g * (wilson 3 hβ).w g ∂sunHaar 3) / ∫ g, (wilson 3 hβ).w g ∂sunHaar 3

/-- `∫ e^{−β plaq} dU > 0`. -/
theorem wilsonZ_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < ∫ g, (wilson 3 hβ).w g ∂sunHaar 3 :=
  (wilson 3 hβ).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun g => ((wilson 3 hβ).w_pos g).le) (x := 1) ((wilson 3 hβ).w_pos 1).ne'

/-- **The classes sample the `SU(3)` one-plaquette law**, for every continuous class function and every coupling `β ≥ 0`, under
Sato–Tate on `SU(3)`. -/
theorem wilson_of_satoTate3 (C : SU3Classes) (hST : SatoTateSU3 C) {β : ℝ} (hβ : 0 ≤ β) {F : SUN 3 → ℝ} (hF : Continuous F)
    (hFc : IsClassFun F) : Tendsto (C.tiltedMean (wilson 3 hβ).w F) (𝓝[>] 1) (𝓝 (wilsonLaw3 hβ F)) :=
  C.tiltedMean_tendsto hST (wilson 3 hβ).cont (wilson 3 hβ).conj hF hFc (wilsonZ_pos hβ).ne'

/-! ## 3. Loeffler's form -/

namespace LoefflerForm

variable (L : LoefflerForm)

/-- **Loeffler's Frobenius classes sample the one-plaquette law of `SU(3)` lattice gauge theory**, on Sato–Tate for the form. -/
theorem wilson_of_loeffler (hST : SatoTateSU3 L.toSU3Classes) {β : ℝ} (hβ : 0 ≤ β) {F : SUN 3 → ℝ} (hF : Continuous F)
    (hFc : IsClassFun F) : Tendsto (L.tiltedMean (wilson 3 hβ).w F) (𝓝[>] 1) (𝓝 (wilsonLaw3 hβ F)) :=
  wilson_of_satoTate3 L.toSU3Classes hST hβ hF hFc

theorem two_mem : 2 ∈ L.S := by
  rw [L.S_eq]
  exact ⟨Nat.prime_two, by norm_num⟩

/-- The prime sum over the split primes is positive for `σ > 1`. -/
theorem primeSum_pos {σ : ℝ} (hσ : 1 < σ) : 0 < ∑' p : L.Pr, ((p.1 : ℕ) : ℝ) ^ (-σ) := by
  have hs : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := Nat.Primes.summable_rpow.2 (by linarith)
  have hs' : Summable fun p : L.Pr => ((p.1 : ℕ) : ℝ) ^ (-σ) := hs.subtype {p : Nat.Primes | (p : ℕ) ∈ L.S}
  exact hs'.tsum_pos (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) ⟨⟨2, Nat.prime_two⟩, L.two_mem⟩
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- The plaquette density of the class at a split prime, from the Hecke eigenvalue: `plaq g_p = 1 − Re(t_p/p)/3`. -/
theorem plaq_eq {p : ℕ} (hp : p ∈ L.S) : plaq 3 (L.g p) = 1 - (L.t p / p).re / 3 := by
  unfold plaq
  rw [L.trace_eq p hp]
  norm_num

/-- **The plaquette energy of the `SU(3)` lattice theory from Loeffler's Hecke eigenvalues alone**: on Sato–Tate for the form,
`⟨1 − Re tr U/3⟩_β` is the limit as `σ → 1⁺` of
`Σ_p (1 − Re(t_p/p)/3) e^{−β(1 − Re(t_p/p)/3)} p^{−σ} / Σ_p e^{−β(1 − Re(t_p/p)/3)} p^{−σ}` over the split primes. -/
theorem energy_of_loeffler (hST : SatoTateSU3 L.toSU3Classes) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun σ : ℝ =>
      (∑' p : L.Pr, (1 - (L.t (p.1 : ℕ) / ((p.1 : ℕ) : ℂ)).re / 3) *
          Real.exp (-(β * (1 - (L.t (p.1 : ℕ) / ((p.1 : ℕ) : ℂ)).re / 3))) * ((p.1 : ℕ) : ℝ) ^ (-σ)) /
        ∑' p : L.Pr, Real.exp (-(β * (1 - (L.t (p.1 : ℕ) / ((p.1 : ℕ) : ℂ)).re / 3))) * ((p.1 : ℕ) : ℝ) ^ (-σ))
      (𝓝[>] 1) (𝓝 (wilsonLaw3 hβ (plaq 3))) := by
  refine (L.wilson_of_loeffler hST hβ (continuous_plaq 3) (plaq_conj 3)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [SU3Classes.tiltedMean, SU3Classes.classMean, SU3Classes.classMean,
    div_div_div_cancel_right₀ (L.primeSum_pos (show (1 : ℝ) < σ from hσ)).ne']
  congr 1
  · refine tsum_congr fun p => ?_
    show plaq 3 (L.g p.1) * Real.exp (-(β * plaq 3 (L.g p.1))) * _ = _
    rw [L.plaq_eq p.2]
  · refine tsum_congr fun p => ?_
    show Real.exp (-(β * plaq 3 (L.g p.1))) * _ = _
    rw [L.plaq_eq p.2]

/-! ## 4. The class at 2, from Loeffler's value alone -/

theorem trace_two : Matrix.trace (L.g 2 : Matrix (Fin 3) (Fin 3) ℂ) = (-7 + sqrtNeg259) / 16 := by
  rw [L.trace_eq 2 L.two_mem, L.at_two]
  push_cast
  ring

theorem trace_two_im : (Matrix.trace (L.g 2 : Matrix (Fin 3) (Fin 3) ℂ)).im = Real.sqrt 259 / 16 := by
  rw [L.trace_two, sqrtNeg259]
  simp

theorem trace_two_im_ne : (Matrix.trace (L.g 2 : Matrix (Fin 3) (Fin 3) ℂ)).im ≠ 0 := by
  rw [L.trace_two_im]
  positivity

/-- `tr g_2⁻¹ = (−7 − √−259)/16`, Loeffler's `t_{2,2}/2`: the trace of the inverse of a unitary class is the conjugate of its trace. -/
theorem trace_inv_two : Matrix.trace (((L.g 2)⁻¹ : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) = (-7 - sqrtNeg259) / 16 := by
  have h : (((L.g 2)⁻¹ : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) = star (L.g 2 : Matrix (Fin 3) (Fin 3) ℂ) := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, L.trace_two, sqrtNeg259]
  apply Complex.ext <;> simp

/-- **The class at 2 is not conjugate to its inverse**, so it lies in no subgroup of self-dual elements (`SO(3)`, a principal
`SU(2)`). -/
theorem not_conj_inv_two (h : SUN 3) : h * L.g 2 * h⁻¹ ≠ (L.g 2)⁻¹ := by
  intro e
  have t := congrArg (fun x : SUN 3 => (Matrix.trace (x : Matrix (Fin 3) (Fin 3) ℂ)).im) e
  simp only [trace_conj_SUN] at t
  rw [L.trace_inv_two, L.trace_two_im] at t
  rw [sqrtNeg259] at t
  simp at t
  have : 0 < Real.sqrt 259 := by positivity
  linarith

/-- `plaq g_2 = 1 − Re tr g_2 / 3 = 55/48`. -/
theorem plaq_two : plaq 3 (L.g 2) = 55 / 48 := by
  rw [L.plaq_eq L.two_mem, L.at_two, sqrtNeg259]
  simp
  norm_num

end LoefflerForm

end RH.LoefflerSU3
