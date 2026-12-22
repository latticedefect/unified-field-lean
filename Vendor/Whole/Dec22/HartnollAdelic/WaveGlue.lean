import Vendor.Whole.Dec21.BilliardBound.HeckeWave
import Vendor.Whole.Dec18.TurokCmHartnollMp.Glue

/-!
# Hartnoll–Yang's glue on their own wave

`RH.Glue` builds Hartnoll–Yang's local factors (arXiv:2502.02661 eqs. 16–17, 117–120) as pure phases on the half line,
taking the Satake angles and the Archimedean parameter as given. `RH.BilliardBound.exists_hecke_wave` constructs a wave on
their table with a weight `s` on the critical line and Hecke eigenvalues `λ_p` at every prime. Here the two are joined.

* `wave_infinity`: the wave's weight has `s(1 − s)` real and above `¼` (Selberg's bound at ∞, `RH.Glue.selberg_infinity`), the
  two chiralities `1 ± iε`, `ε = Im s`, are conjugate, and the Archimedean factor
  `Γ_ℝ(w + 1 + iε)/Γ_ℝ(1 − w + 1 − iε)` is a pure phase at every `w` on the half line (`RH.Glue.hy_infinity`). No hypothesis.
* `wave_adelic`: if the wave's eigenvalue is tempered at each prime of a finite set `S`, `λ_p² < 4p` (the Ramanujan–Petersson
  bound, open for Maaß forms), there are Satake angles `θ_p` with `λ_p = 2√p cos θ_p`. With them the glued factor over ∞ and
  `S` is a pure phase at every `w` on the half line (`RH.Glue.adelic_phase`).

Why it is here: Hartnoll–Yang say the global object that combines their local factors is missing (their eq. 117).
`RH.Glue.gl1_glue` shows no `GL₁` character does it; this puts their own wave in that place, with the Archimedean place
proved and the finite places conditional on temperedness.
-/

set_option autoImplicit false

namespace RH.Glue

open Complex
open scoped ComplexConjugate

/-- **The Archimedean place of Hartnoll–Yang's own wave**: the Hecke wave of `RH.BilliardBound.exists_hecke_wave` has a
weight `s` on the critical line with `s(1 − s)` real and above `¼`, conjugate chiralities `1 ± i Im s`, and a pure-phase
Archimedean factor at every point of the half line. -/
theorem wave_infinity : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    (∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    s.re = 1 / 2 ∧ (RH.SelbergHalf.lap 2 s).im = 0 ∧ 1 / 4 < (RH.SelbergHalf.lap 2 s).re ∧
    conj (1 + (s.im : ℂ) * I) = 1 - (s.im : ℂ) * I ∧ s.im ≠ 0 ∧
    ∀ w : ℂ, w.re = 1 / 2 → ‖gammaR (1 + s.im * I) w / gammaR (1 - s.im * I) (1 - w)‖ = 1 := by
  obtain ⟨ψ, s, lam, -, -, -, -, -, -, hlap, hre, hgap, hp, -, -⟩ := RH.BilliardBound.exists_hecke_wave
  have hpi := Real.pi_gt_three
  have him : s.im ≠ 0 := by
    intro h
    rw [h] at hgap
    nlinarith
  have hs2 : RH.FoldOrbits.spinAxis 2 = 1 / 2 := by unfold RH.FoldOrbits.spinAxis; norm_num
  have hreal : (RH.SelbergHalf.lap 2 s).im = 0 := by
    rw [RH.SelbergHalf.lap_im, hs2, hre]
    ring
  have hsel := (RH.SelbergHalf.selberg_iff hreal).2 (by rw [hs2]; exact ⟨hre, him⟩)
  rw [hs2] at hsel
  have hs : s = 1 / 2 + (s.im : ℂ) * I := by
    apply Complex.ext <;> simp [hre]
  have hreal' : (RH.SelbergHalf.lap 2 (1 / 2 + (s.im : ℂ) * I)).im = 0 := by rw [← hs]; exact hreal
  have hconj := (selberg_infinity (s.im : ℂ) hreal').1 (by rw [← hs]; linarith)
  refine ⟨ψ, s, lam, hlap, hp, hre, hreal, by linarith, hconj.1, him, fun w hw => hy_infinity hw⟩

/-- On the half line, `1 − e^{iθ} p^{−w} ≠ 0` for every real `θ` and `p > 1`: the term has norm `p^{−½} < 1`. -/
theorem local_ne_zero {p : ℝ} (hp : 1 < p) (θ : ℝ) {w : ℂ} (hw : w.re = 1 / 2) :
    1 - exp (θ * I) * ((p : ℂ)) ^ (-w) ≠ 0 := by
  intro h
  have h1 : exp (θ * I) * ((p : ℂ)) ^ (-w) = 1 := by linear_combination -h
  have hn := congrArg norm h1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_one,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, hw] at hn
  have : p ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  linarith

/-- **The glue on the wave, given temperedness**: for the Hecke wave and a finite set `S` of primes at which its eigenvalue
satisfies `λ_p² < 4p`, there are Satake angles with `λ_p = 2√p cos θ_p` at every `p ∈ S`, and the glued factor over ∞ and `S`
is a pure phase at every point of the half line. -/
theorem wave_adelic : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, (lam p).re ^ 2 < 4 * p) →
      ∃ θ : ℕ → ℝ, (∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p)) ∧
        ∀ w : ℂ, w.re = 1 / 2 →
          ‖gammaR (1 + s.im * I) w / gammaR (conj (1 + (s.im : ℂ) * I)) (1 - w) * ∏ p ∈ S, gammaP (θ p) p w‖ = 1 := by
  obtain ⟨ψ, s, lam, -, -, -, -, -, -, hlap, hre, -, hp, -, hreal⟩ := RH.BilliardBound.exists_hecke_wave
  refine ⟨ψ, s, lam, hlap, hre, hp, hreal, fun S hS hRP => ?_⟩
  have hq : ∀ p ∈ S, (0 : ℝ) < p := fun p h => by exact_mod_cast (hS p h).pos
  classical
  let θ : ℕ → ℝ := fun p =>
    if h : p ∈ S then Classical.choose (satake (hq p h) (hRP p h)) else 0
  have hθ : ∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p) := by
    intro p h
    have := (Classical.choose_spec (satake (hq p h) (hRP p h))).2.1
    simp only [θ, dif_pos h]
    exact this
  refine ⟨θ, hθ, fun w hw => ?_⟩
  have hne : gammaR (1 + s.im * I) w ≠ 0 := by
    apply gammaR_ne_zero
    simp [hw]
    norm_num
  refine adelic_phase S θ (fun p h => (hS p h).pos) hw hne fun p h => ?_
  exact local_ne_zero (by exact_mod_cast (hS p h).one_lt) (θ p) hw

end RH.Glue
