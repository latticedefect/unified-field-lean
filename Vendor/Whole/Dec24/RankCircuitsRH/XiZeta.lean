import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT
import Theorems.Thm_RH_riemann_hypothesis
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# OpenAI's RankCircuits `ξ` at `ℚ` is Riemann's `ξ`

OpenAI's RankCircuits builds, for a Galois number field `K`, an entire symmetric `ξ_K` from their degree measure
`Zeta.charge` on fractional ideals and archimedean coordinates (`OAI.NumberTheory.RankCircuits.Zeta.xi`), with Euler product form `regular · (s − 1) · exp (logits)` on
`Re s > 1` (`Zeta.formula`). At `K = ℚ` the logarithm `logits ℚ` is `∑_p −log (1 − p^{−s})`, so `exp (logits ℚ) = ζ`
(`exp_logits_rat`), the archimedean factor is `s/2 · Γ_ℝ(s)` (`regular_rat`), and by the identity theorem
`ξ_ℚ(s) = s (s − 1)/2 · Λ₀(s) + 1/2` on all of `ℂ` (`xi_rat`), which is Riemann's `ξ(s) = s (s − 1)/2 · Λ(s)` off
`0, 1` (`xi_rat_completed`). The residue constant is `pole ℚ = 1/2` (`pole_rat`). Every point of their `Spectrum ℚ` is a
nontrivial zero of `ζ` and every nontrivial zero is one (`spectrum_iff`), so `RiemannHypothesis` gives their `RH ℚ`
(`rh_rat_of`) and the root `RH.riemann_hypothesis` proves it (`rh_rat`).
-/

set_option autoImplicit false

namespace RH.RankCircuitsRH

open OAI.NumberTheory.RankCircuits
open Complex Filter
open scoped Topology

attribute [local instance] OAI.NumberTheory.RankCircuits.Zeta.ratGal

/-- At `ℚ` the series `logits ℚ s = ∑_{p, k ≥ 1} p^{−ks}/k` sums prime by prime to `∑_p −log (1 − p^{−s})` for
`Re s > 1`. On the path it is the first step of identifying OpenAI's `ξ_ℚ` with Mathlib's `ζ`. -/
theorem logits_rat_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-s))) (Zeta.logits ℚ s) := by
  have hA : HasSum (DirSeries.term (fun q ↦ (Zeta.lc ℚ q : ℂ)) s) (Zeta.logits ℚ s) :=
    (Zeta.abs_lc ℚ (σ := s.re) hs).hasSum
  refine hA.prod_fiberwise fun p ↦ ?_
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
  have hz : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h := Complex.hasSum_taylorSeries_neg_log hz
  rw [← (PNat.coe_injective.hasSum_iff (fun n hn ↦ ?_))] at h
  · refine h.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, DirSeries.term, Zeta.lc, Zeta.coeff_rat, DirSeries.PP.y, DirSeries.PP.k,
      DirSeries.PP.p, PNT.logp]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero), ← Complex.exp_nat_mul,
      ← Complex.ofReal_natCast (p : ℕ), ← Complex.ofReal_log hp0.le]
    push_cast
    ring_nf
  · have : n = 0 := by
      by_contra hn0
      exact hn ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩
    simp [this]

/-- `exp (logits ℚ s) = ζ(s)` for `Re s > 1`: OpenAI's Euler logarithm at `ℚ` is that of Mathlib's `riemannZeta`
(`riemannZeta_eulerProduct_exp_log`). On the path it ties the `exp (logits)` factor of `Zeta.formula` to `ζ`. -/
theorem exp_logits_rat {s : ℂ} (hs : 1 < s.re) : Complex.exp (Zeta.logits ℚ s) = riemannZeta s := by
  rw [← (logits_rat_hasSum hs).tsum_eq]
  exact riemannZeta_eulerProduct_exp_log hs

/-- At `ℚ` there is one infinite place. On the path it evaluates the exponent `copies ℚ` of `Zeta.regular`. -/
theorem copies_rat : Zeta.copies ℚ = 1 := by
  have h := Zeta.copies_eq ℚ
  rw [Zeta.d_rat, Zeta.k_rat] at h
  norm_num at h
  exact_mod_cast h

/-- OpenAI's archimedean factor at `ℚ` is `s/2 · Γ_ℝ(s)`, with `Γ_ℝ(s) = π^{−s/2} Γ(s/2)` Mathlib's
(`Complex.Gammaℝ`). On the path it is the second factor of the identification of `ξ_ℚ` with Riemann's `ξ`. -/
theorem regular_rat (s : ℂ) : Zeta.regular ℚ s = s / 2 * Gammaℝ s := by
  have hC : Zeta.C ℚ = -(Real.log Real.pi) / 2 := by
    simp only [Zeta.C, Zeta.d_rat, Zeta.k_rat, Zeta.rdLog_rat]
    push_cast
    rw [show 2 * Real.pi / 2 = Real.pi by ring]
    ring
  have hpi : Complex.exp (Zeta.C ℚ * s) = (Real.pi : ℂ) ^ (-s / 2) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le, hC]
    push_cast
    ring_nf
  rw [Zeta.regular, hpi, copies_rat, Zeta.k_rat, Gammaℝ_def]
  push_cast
  ring

/-- For `Re s > 1`, OpenAI's `ξ_ℚ(s) = s (s − 1)/2 · Λ(s)`, `Λ` Mathlib's `completedRiemannZeta`. On the path it is
`Zeta.formula` at `ℚ` with `regular_rat` and `exp_logits_rat`. -/
theorem xi_rat_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    Zeta.xi ℚ s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have hs0 : s ≠ 0 := fun e ↦ by simp [e] at hs; linarith
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [Zeta.formula ℚ hs, Zeta.form, regular_rat, exp_logits_rat hs, riemannZeta_def_of_ne_zero hs0]
  field_simp

/-- OpenAI's `ξ_ℚ` is Riemann's `ξ` on all of `ℂ`: `ξ_ℚ(s) = s (s − 1)/2 · Λ₀(s) + 1/2`, with `Λ₀` Mathlib's entire
`completedRiemannZeta₀`. Both sides are entire and agree on `Re s > 1` (`xi_rat_of_one_lt`). On the path it is the
identity that carries `RH.riemann_hypothesis` to OpenAI's `RH ℚ`. -/
theorem xi_rat (s : ℂ) : Zeta.xi ℚ s = s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2 := by
  have hE : Differentiable ℂ (fun s : ℂ ↦ s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2) := by
    have := differentiable_completedZeta₀
    fun_prop
  have heq : Zeta.xi ℚ =ᶠ[𝓝 (2 : ℂ)] (fun s : ℂ ↦ s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2) := by
    filter_upwards [(DirSeries.half_open 1).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz' : 1 < z.re := hz
    have hz0 : z ≠ 0 := fun e ↦ by simp [e] at hz'; linarith
    have hz1 : 1 - z ≠ 0 := fun e ↦ by
      have : z = 1 := by linear_combination -e
      simp [this] at hz'
    rw [xi_rat_of_one_lt hz', completedRiemannZeta_eq]
    field_simp
    ring
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    ((Zeta.xi_entire ℚ).differentiableOn.analyticOnNhd isOpen_univ)
    (hE.differentiableOn.analyticOnNhd isOpen_univ) heq) s

/-- OpenAI's residue constant at `ℚ`, the Haar mass `pole ℚ = ξ_ℚ(1)`, is `1/2`. On the path it normalises their
`normxi ℚ = ξ_ℚ / pole ℚ`. -/
theorem pole_rat : Zeta.pole ℚ = 1 / 2 := by
  have h := Zeta.xi_one ℚ
  rw [xi_rat] at h
  apply Complex.ofReal_injective
  rw [← h]
  push_cast
  ring

/-- Off `0` and `1`, OpenAI's `ξ_ℚ(s) = s (s − 1)/2 · Λ(s)`, Riemann's `ξ`. On the path it is `xi_rat` with
`completedRiemannZeta_eq`. -/
theorem xi_rat_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Zeta.xi ℚ s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [xi_rat, completedRiemannZeta_eq]
  field_simp
  ring

/-- OpenAI's normalised `normxi ℚ = ξ_ℚ / pole ℚ` is `s (s − 1) Λ₀(s) + 1`, twice Riemann's `ξ`. On the path its zeros,
with multiplicity, are the points of their `Spectrum ℚ`. -/
theorem normxi_rat (s : ℂ) : Zeta.normxi ℚ s = s * (s - 1) * completedRiemannZeta₀ s + 1 := by
  rw [Zeta.normxi, xi_rat, pole_rat]
  push_cast
  ring

/-- For `Re s > 0`, `s ≠ 1`, `normxi ℚ s = s (s − 1) Γ_ℝ(s) ζ(s)`. On the path it makes the zeros of `normxi ℚ` with
`Re s > 0` the zeros of `ζ` there. -/
theorem normxi_rat_zeta {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    Zeta.normxi ℚ s = s * (s - 1) * (Gammaℝ s * riemannZeta s) := by
  have h0 : s ≠ 0 := fun e ↦ by simp [e] at hs
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [normxi_rat, riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG, completedRiemannZeta_eq]
  field_simp
  ring

/-- Every point `w` of OpenAI's `Spectrum ℚ` (a zero of `normxi ℚ`, one point for each unit of multiplicity) is a zero of
`ζ` in the strip `0 < Re s < 1`. On the path it is their `Spectrum.root` and `Spectrum.strip` read through
`normxi_rat_zeta`. -/
theorem spectrum_zeta_zero (w : Zeta.Spectrum ℚ) :
    riemannZeta w.z = 0 ∧ 0 < w.z.re ∧ w.z.re < 1 := by
  have hr := w.root
  obtain ⟨h0, h1⟩ := w.strip
  have hz0 : w.z ≠ 0 := fun e ↦ by rw [e] at h0; simp at h0
  have hz1 : w.z ≠ 1 := fun e ↦ by rw [e] at h1; simp at h1
  refine ⟨?_, h0, h1⟩
  have hn := normxi_rat_zeta h0 hz1
  have h00 : Zeta.normxi ℚ w.z = 0 := by rw [Zeta.normxi, hr, zero_div]
  rw [h00] at hn
  have hs : w.z * (w.z - 1) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1)
  have hG := Gammaℝ_ne_zero_of_re_pos h0
  rcases mul_eq_zero.mp hn.symm with h | h
  · exact absurd h hs
  · exact (mul_eq_zero.mp h).resolve_left hG

/-- OpenAI's `Spectrum ℚ` lies over exactly the nontrivial zeros of `ζ`: `z` is the first coordinate of a point of
`Spectrum ℚ` if and only if `ζ(z) = 0` and `0 < Re z < 1`. On the path it says their `RH ℚ` is a statement about the
zeros of Mathlib's `riemannZeta` and nothing else. -/
theorem spectrum_iff (z : ℂ) :
    (∃ w : Zeta.Spectrum ℚ, w.z = z) ↔ riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact spectrum_zeta_zero w
  · rintro ⟨hz, h0, h1⟩
    have hz1 : z ≠ 1 := fun e ↦ by rw [e] at h1; simp at h1
    have hn : Zeta.normxi ℚ z = 0 := by rw [normxi_rat_zeta h0 hz1, hz, mul_zero, mul_zero]
    have ho : analyticOrderAt (Zeta.normxi ℚ) z ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨(Zeta.normxi_entire ℚ).analyticAt z, hn⟩
    rw [← Zeta.order_cast ℚ z] at ho
    have hpos : 0 < analyticOrderNatAt (Zeta.normxi ℚ) z := Nat.pos_of_ne_zero (by exact_mod_cast ho)
    exact ⟨⟨z, ⟨0, hpos⟩⟩, rfl⟩

/-- For `Re z > 0`, `z ≠ 1`, the analytic order of OpenAI's `normxi ℚ` at `z` is that of Mathlib's `ζ`: the factor
`s (s − 1) Γ_ℝ(s)` is analytic and nonzero there. On the path it makes their zero sums over `Spectrum ℚ` (`waves`,
`mass`) sums over the zeros of `ζ` counted with multiplicity. -/
theorem order_rat {z : ℂ} (h0 : 0 < z.re) (h1 : z ≠ 1) :
    analyticOrderAt (Zeta.normxi ℚ) z = analyticOrderAt riemannZeta z := by
  have hz0 : z ≠ 0 := fun e ↦ by simp [e] at h0
  have hU : {s : ℂ | 0 < s.re} ∩ {1}ᶜ ∈ 𝓝 z :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton).mem_nhds ⟨h0, h1⟩
  have hζ : AnalyticAt ℂ riemannZeta z :=
    DifferentiableOn.analyticAt (s := {1}ᶜ)
      (fun s hs ↦ (differentiableAt_riemannZeta hs).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds h1)
  have hGi : AnalyticAt ℂ (fun s ↦ (Gammaℝ s)⁻¹) z := differentiable_Gammaℝ_inv.analyticAt z
  have hN : AnalyticAt ℂ (Zeta.normxi ℚ) z := (Zeta.normxi_entire ℚ).analyticAt z
  have hP : AnalyticAt ℂ (fun s : ℂ ↦ s * (s - 1)) z := by fun_prop
  have hG0 : analyticOrderAt (fun s ↦ (Gammaℝ s)⁻¹) z = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0)))
  have hP0 : analyticOrderAt (fun s : ℂ ↦ s * (s - 1)) z = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (mul_ne_zero hz0 (sub_ne_zero.mpr h1)))
  have heq : (fun s ↦ (Gammaℝ s)⁻¹) * Zeta.normxi ℚ =ᶠ[𝓝 z] (fun s : ℂ ↦ s * (s - 1)) * riemannZeta := by
    filter_upwards [hU] with s hs
    simp only [Pi.mul_apply]
    rw [normxi_rat_zeta hs.1 hs.2]
    have := Gammaℝ_ne_zero_of_re_pos hs.1
    field_simp
  have h := analyticOrderAt_congr heq
  rw [analyticOrderAt_mul hGi hN, analyticOrderAt_mul hP hζ, hG0, hP0, zero_add, zero_add] at h
  exact h

/-- The fibre of OpenAI's `Spectrum ℚ` over a point `z` of the strip has as many points as the order of `ζ` at `z`:
`Spectrum ℚ` is the multiset of nontrivial zeros of `ζ`. On the path it is `order_rat` through `analyticOrderNatAt`. -/
theorem spectrum_fibre {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderNatAt (Zeta.normxi ℚ) z = analyticOrderNatAt riemannZeta z := by
  have hz1 : z ≠ 1 := fun e ↦ by rw [e] at h1; simp at h1
  simp only [analyticOrderNatAt, order_rat h0 hz1]

/-- Mathlib's `RiemannHypothesis` gives OpenAI's `RH ℚ`: every point of `Spectrum ℚ` has real part `½`. On the path it is
the door from Mathlib's root statement to the hypothesis of their effective prime number theorem
(`Zeta.effective`) and of their `psi_effective ℚ`. -/
theorem rh_rat_of (h : RiemannHypothesis) : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ := fun w ↦ by
  obtain ⟨hz, h0, h1⟩ := spectrum_zeta_zero w
  refine h w.z hz ?_ ?_
  · rintro ⟨n, hn⟩
    rw [hn] at h0
    simp at h0
    linarith
  · intro e
    rw [e] at h1
    simp at h1

/-- OpenAI's `RH ℚ`: every zero of their `normxi ℚ` has real part `½`. On the path it is `rh_rat_of` applied to the
root `RH.riemann_hypothesis`. -/
theorem rh_rat : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ := rh_rat_of RH.riemann_hypothesis

end RH.RankCircuitsRH
