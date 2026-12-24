import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# OpenAI's RankCircuits `ξ_K` is the completed Dedekind zeta function, and their `RH K` from their ERH

For a Galois number field `K`, OpenAI's RankCircuits `ξ_K` (built from their degree measure `Zeta.charge`) has Euler
form `regular K s · (s − 1) · exp (logits K s)` on `Re s > 1` (`Zeta.formula`). Their Mellin computation
(`Zeta.moment_mellin`) and Euler evaluation (`Zeta.moment_form`) together say `exp (logits K σ) = ∑_{I ≠ 0} N(I)^{−σ}`
for real `σ > 1` (`exp_logits_real`); OpenAI's ERH tree's `Artin.Dedekind.weight_sum` makes this Mathlib's
`dedekindZeta K σ`, and the identity theorem gives `exp (logits K s) = ζ_K(s)` on `Re s > 1`
(`exp_logits_eq_dedekindZeta`), so `ξ_K(s) = regular K s · (s − 1) ζ_K(s)` there (`xi_eq_dedekindZeta`). OpenAI's
`CriticalLine` (their ERH) supplies an entire `g` with `g = (s − 1) ζ_K` on `Re s > 1`; then `ξ_K = regular K · g` on
`Re s > 0` and every point of their `Spectrum K` is a strip zero of `g`, so `CriticalLine` gives their `RH K`
(`rh_of_criticalLine`), and their theorem `dedekindZeta_criticalLine` proves it (`rh_galois`), with it their prime-power
bound `|ψ_K(t) − eᵗ| ≤ C e^{t/2} (1 + t)²` (`psi_effective_galois`).
-/

set_option autoImplicit false

namespace RH.RankCircuitsRH

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.Transcendence
open Complex Filter
open scoped Topology

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- For real `σ > 1`, `exp (logits K σ) = ∑_{I ≠ 0} N(I)^{−σ}`, the sum over the nonzero ideals of `𝓞_K`: OpenAI's
Mellin computation `Zeta.moment_mellin` against their Euler evaluation `Zeta.moment_form`. On the path it is the real
identity that ties their `logits K` to Mathlib's `dedekindZeta K`. -/
theorem exp_logits_real {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun I : Zeta.II K ↦ Real.exp (-σ * Real.log (Ideal.absNorm I.val)))
      (Real.exp (Zeta.logits K σ).re) := by
  have h0 : 0 < σ := by linarith
  have hf := Zeta.moment_form K hσ
  rw [Zeta.moment_mellin K h0, ENNReal.ofReal_mul (Zeta.infFactor_pos K h0).le] at hf
  have hT := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Zeta.infFactor_pos K h0)).ne'
    ENNReal.ofReal_ne_top).mp hf
  have hne : (∑' I : Zeta.II K, Zeta.ep (-σ * Real.log (Ideal.absNorm I.val))) ≠ ⊤ := by
    rw [hT]
    exact ENNReal.ofReal_ne_top
  have hs := ENNReal.summable_toReal hne
  have ht := ENNReal.tsum_toReal_eq (f := fun I : Zeta.II K ↦ Zeta.ep (-σ * Real.log (Ideal.absNorm I.val)))
    (fun I ↦ ENNReal.ofReal_ne_top)
  rw [hT, ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht
  simp only [Zeta.ep, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hs ht
  rw [ht]
  exact hs.hasSum

/-- For real `σ > 1`, Mathlib's `ζ_K(σ) = exp (logits K σ)`. On the path it is `exp_logits_real` with OpenAI's
`Artin.Dedekind.weight_sum` (`ζ_K(s) = ∑_I N(I)^{−s}`, the zero ideal contributing `0`). -/
theorem dedekindZeta_eq_exp_logits_real {σ : ℝ} (hσ : 1 < σ) :
    NumberField.dedekindZeta K σ = Complex.exp (Zeta.logits K σ) := by
  have hR := exp_logits_real K hσ
  have hσ0 : (-(σ : ℂ)) ≠ 0 := by
    rw [neg_ne_zero]
    exact_mod_cast (show σ ≠ 0 by linarith)
  have hC : HasSum (fun I : Zeta.II K ↦ Artin.Dedekind.weight K σ I.val)
      ((Real.exp (Zeta.logits K σ).re : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr hR).congr_fun fun I ↦ ?_
    have hI : I.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    have hN : (0 : ℝ) < Ideal.absNorm I.val := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ hI (Ideal.absNorm_eq_zero_iff.mp h))
    rw [Artin.Dedekind.weight, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hN.le,
      Real.rpow_def_of_pos hN]
    ring_nf
  have hW : HasSum (Artin.Dedekind.weight K σ) ((Real.exp (Zeta.logits K σ).re : ℝ) : ℂ) := by
    refine (Subtype.val_injective.hasSum_iff fun I hI ↦ ?_).mp hC
    have hb : I = ⊥ := by
      by_contra hb
      exact hI ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩, rfl⟩
    rw [hb, Artin.Dedekind.weight, Ideal.absNorm_bot, Nat.cast_zero, Complex.zero_cpow hσ0]
  rw [(Artin.Dedekind.weight_sum K (s := σ) (by simpa using hσ)).unique hW, Complex.ofReal_exp,
    (Zeta.sum_real_logits K hσ).2]

/-- For `Re s > 1`, OpenAI's `exp (logits K s)` is Mathlib's `dedekindZeta K s`. Both are analytic there and agree on the
real axis (`dedekindZeta_eq_exp_logits_real`). On the path it is the `exp (logits)` factor of `Zeta.formula` read as `ζ_K`. -/
theorem exp_logits_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (Zeta.logits K s) = NumberField.dedekindZeta K s := by
  have hd : DifferentiableOn ℂ (fun z ↦ Complex.exp (Zeta.logits K z)) {z | 1 < z.re} :=
    fun z hz ↦ (Zeta.deriv_logits K hz).cexp.differentiableAt.differentiableWithinAt
  have hab : LSeries.abscissaOfAbsConv (fun n ↦ (Artin.Dedekind.count K n : ℂ)) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      Artin.Dedekind.lsum K (by simpa using hy)
  have hζ : AnalyticOnNhd ℂ (NumberField.dedekindZeta K) {z | 1 < z.re} :=
    (LSeries_analyticOnNhd (fun n ↦ (Artin.Dedekind.count K n : ℂ))).mono fun z hz ↦
      lt_of_le_of_lt hab (by exact_mod_cast hz)
  refine (hd.analyticOnNhd (DirSeries.half_open 1)).eqOn_of_preconnected_of_frequently_eq hζ
    (DirSeries.half_conn 1) (z₀ := ((2 : ℝ) : ℂ)) (by norm_num) (Zeta.axis_freq _ 2 fun y hy ↦ ?_) hs
  exact (dedekindZeta_eq_exp_logits_real K (by linarith)).symm

/-- For `Re s > 1`, OpenAI's `ξ_K(s) = regular K s · (s − 1) · ζ_K(s)`, Mathlib's Dedekind zeta function completed by
their archimedean factor `regular K s = s e^{C s} (Γ(s/k)/2)^{#places}`. On the path it is `Zeta.formula` with
`exp_logits_eq_dedekindZeta`. -/
theorem xi_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    Zeta.xi K s = Zeta.regular K s * ((s - 1) * NumberField.dedekindZeta K s) := by
  rw [Zeta.formula K hs, Zeta.form, exp_logits_eq_dedekindZeta K hs]
  ring

/-- Given an entire `g` with `g = (s − 1) ζ_K` on `Re s > 1` (as in OpenAI's `CriticalLine`), OpenAI's
`ξ_K = regular K · g` on all of `Re s > 0`. On the path it carries the strip zeros of `ξ_K` to those of `g`. -/
theorem xi_eq_regular_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgz : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) {s : ℂ} (hs : 0 < s.re) :
    Zeta.xi K s = Zeta.regular K s * g s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hreg : DifferentiableOn ℂ (Zeta.regular K) {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (Zeta.regular_jet K hz).hd.differentiableAt.differentiableWithinAt
  have hR : AnalyticOnNhd ℂ (fun z ↦ Zeta.regular K z * g z) {z : ℂ | 0 < z.re} :=
    (hreg.mul hg.differentiableOn).analyticOnNhd hU
  have hX : AnalyticOnNhd ℂ (Zeta.xi K) {z : ℂ | 0 < z.re} :=
    (Zeta.xi_entire K).differentiableOn.analyticOnNhd hU
  have heq : Zeta.xi K =ᶠ[𝓝 (2 : ℂ)] (fun z ↦ Zeta.regular K z * g z) := by
    filter_upwards [(DirSeries.half_open 1).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [xi_eq_dedekindZeta K hz, hgz z hz]
  exact hX.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) heq hs

/-- OpenAI's `CriticalLine` (their ERH for every number field) gives their RankCircuits `RH K` for every Galois `K`:
every point of `Spectrum K` has real part `½`. On the path it joins their two constructions, the entire `(s − 1) ζ_K`
of the ERH tree and the `ξ_K` of RankCircuits built from their degree measure. -/
theorem rh_of_criticalLine (hCL : OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine) :
    OAI.NumberTheory.RankCircuits.Zeta.RH K := fun w ↦ by
  obtain ⟨g, hg, -, hgz, hline⟩ := hCL K
  obtain ⟨h0, h1⟩ := w.strip
  have hx := w.root
  rw [xi_eq_regular_mul K hg hgz h0] at hx
  exact hline w.z h0 h1 ((mul_eq_zero.mp hx).resolve_left (Zeta.regular_jet K h0).nz)

/-- OpenAI's RankCircuits `RH K` for every Galois number field `K`, from their theorem `dedekindZeta_criticalLine`. -/
theorem rh_galois : OAI.NumberTheory.RankCircuits.Zeta.RH K :=
  rh_of_criticalLine K OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine

/-- For every Galois number field `K`, OpenAI's prime-power sum `ψ_K(t) = ∑_{k log p ≤ t} c_K(p, k) log p` (each prime
power weighted by the number and degree of the primes of `K` above it) satisfies
`|ψ_K(t) − eᵗ| ≤ C e^{t/2} (1 + t)²` for `t ≥ 0`: the prime ideal theorem with square-root error. On the path it is their
`Zeta.psi_effective` with its hypothesis supplied by `rh_galois`. -/
theorem psi_effective_galois :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |Zeta.psi K t - Real.exp t| ≤ C * Real.exp (t / 2) * (1 + t) ^ 2 :=
  Zeta.psi_effective K (rh_galois K)

end RH.RankCircuitsRH
