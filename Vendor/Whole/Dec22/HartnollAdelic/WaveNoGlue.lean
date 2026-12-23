import Vendor.Whole.Dec22.HartnollAdelic.WaveLambda
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Hartnoll–Yang's wave carries no global character: the answer to their eq. 117

Hartnoll–Yang (arXiv:2502.02661 §7.1) ask how the local characters of their eq. 117 combine into a global adelic character.
`RH.Glue.gl1_glue`: a GL₁ glue at `p` forces `cos θ_p = cos(ε log p)`, so a glue at every prime forces the wave's Hecke
coefficients to be the Eisenstein values `b(p) = 2cos(ε log p)`.

* `eisenstein_euler`: if `b(p) = 2cos(t log p)` at every prime, the Euler product of `HeckeRec.euler` is `ζ(u − it) ζ(u + it)`.
* `HeckeWave.no_eisenstein`: an odd Hecke wave's coefficients `λ_p/√p` are not the Eisenstein values for any real `t`.
  Otherwise its completed `L`-function `Λ` (entire, `HeckeWave.lambda`) would equal `G(w) ζ(w − ½ − it) ζ(w − ½ + it)` on `Re w > 3/2` (identity theorem),
  with `G(3/2 + it) ≠ 0` and `ζ(1 + 2it) ≠ 0`; near `w = 3/2 + it` the pole of `ζ` makes `δ Λ(3/2 + it + δ)` tend to a
  nonzero number, while it tends to `0`.
* `HeckeWave.no_global_character`: so no GL₁ glue of the wave's local characters exists at every prime.
* `wave_no_eisenstein`, `wave_no_global_character`: the same for the wave of `exists_hecke_wave`.

On the proof path: this is Hartnoll–Yang's open question of eq. 117 answered for every odd Hecke wave on their table: the
global object that glues its local factors is the wave itself (its Euler product, `HeckeWave.euler`), not a character.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter MeasureTheory Topology
open scoped MatrixGroups

/-! ## 1. Eisenstein coefficients give `ζ ζ` -/

theorem two_cos_eq (t : ℝ) {p : ℕ} (hp : 0 < p) :
    ((2 * Real.cos (t * Real.log p) : ℝ) : ℂ) = (p : ℂ) ^ (t * I) + (p : ℂ) ^ (-(t * I)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hl : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, hl, Complex.ofReal_mul,
    Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- **Eisenstein coefficients give `ζ(u − it) ζ(u + it)`.** -/
theorem eisenstein_euler {b : ℕ → ℂ} {t : ℝ} (heis : ∀ p : ℕ, p.Prime → b p = ((2 * Real.cos (t * Real.log p) : ℝ) : ℂ))
    {u : ℂ} (hu : 1 < u.re) :
    ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹ =
      riemannZeta (u - t * I) * riemannZeta (u + t * I) := by
  have h1 := riemannZeta_eulerProduct_hasProd (s := u - t * I) (by simpa using hu)
  have h2 := riemannZeta_eulerProduct_hasProd (s := u + t * I) (by simpa using hu)
  have hprod := h1.mul h2
  rw [← hprod.tprod_eq]
  congr 1
  funext p
  have hp := p.2
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [heis p hp, two_cos_eq t hp.pos, ← mul_inv]
  congr 1
  have e1 : (p : ℂ) ^ (-(u - t * I)) = (p : ℂ) ^ (t * I) * (p : ℂ) ^ (-u) := by
    rw [← Complex.cpow_add _ _ hp0]
    ring_nf
  have e2 : (p : ℂ) ^ (-(u + t * I)) = (p : ℂ) ^ (-(t * I)) * (p : ℂ) ^ (-u) := by
    rw [← Complex.cpow_add _ _ hp0]
    ring_nf
  have e3 : (p : ℂ) ^ (t * I) * (p : ℂ) ^ (-(t * I)) = 1 := by
    rw [← Complex.cpow_add _ _ hp0, add_neg_cancel, Complex.cpow_zero]
  rw [e1, e2]
  linear_combination (-(((p : ℂ) ^ (-u)) ^ 2)) * e3

/-! ## 2. No Eisenstein coefficients -/

theorem Gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z :=
  Complex.differentiableAt_Gamma z fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

namespace HeckeWave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

/-- **An odd Hecke wave's coefficients are not the Eisenstein values**: for no real `t` is
`λ_p/√p = 2cos(t log p)` at every prime. -/
theorem no_eisenstein : ∀ t : ℝ, ¬ ∀ p : ℕ, p.Prime → lam p / (√(p : ℝ) : ℂ) = ((2 * Real.cos (t * Real.log p) : ℝ) : ℂ) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, heul, hent, hmel⟩ := h.lambda
  have hre := h.half
  intro t heis'
  have heis : ∀ p : ℕ, p.Prime → b p = ((2 * Real.cos (t * Real.log p) : ℝ) : ℂ) := fun p hp =>
    (hbp p hp).trans (heis' p hp)
  set ν := s - 1 / 2 with hν
  have hνre : ν.re = 0 := by simp [hν, hre]
  set Λ := mellin (gx ψ) with hΛ
  set G : ℂ → ℂ := fun w => 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin ν (w + 1 / 2) with hG
  set H : ℂ → ℂ := fun w => G w * (riemannZeta (w - 1 / 2 - t * I) * riemannZeta (w - 1 / 2 + t * I)) with hH
  set U : Set ℂ := {w | 3 / 2 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  -- `Λ = H` on `Re w > 9/2`
  have hbig : ∀ w : ℂ, 9 / 2 < w.re → Λ w = H w := by
    intro w hw
    rw [hmel w hw]
    simp only [hH, hG]
    have hu : 4 < (w - 1 / 2).re := by simp; linarith
    rw [← heul (w - 1 / 2) hu, eisenstein_euler heis (by linarith : 1 < (w - 1 / 2).re)]
  -- `G` is differentiable and nonzero on `Re w > −1/2`
  have hGd : ∀ w : ℂ, -1 / 2 < w.re → DifferentiableAt ℂ G w := by
    intro w hw
    have hz1 : 0 < ((w + 1 / 2 + ν) / 2).re := by simp [hνre]; linarith
    have hz2 : 0 < ((w + 1 / 2 - ν) / 2).re := by simp [hνre]; linarith
    have hg1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + 1 / 2 + ν) / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hz1).comp w (by fun_prop)
    have hg2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + 1 / 2 - ν) / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hz2).comp w (by fun_prop)
    have hc1 : DifferentiableAt ℂ (fun w : ℂ => ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2))) w :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => -(w + 1 / 2)) w).const_cpow
        (Or.inl (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)))
    have hc2 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (w + 1 / 2 - 1)) w :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1 / 2 - 1) w).const_cpow (Or.inl two_ne_zero)
    simp only [hG, besselMellin]
    exact (((differentiableAt_const _).mul hc1).mul ((hc2.mul hg1).mul hg2))
  have hGne : ∀ w : ℂ, -1 / 2 < w.re → G w ≠ 0 := by
    intro w hw
    have hz1 : 0 < ((w + 1 / 2 + ν) / 2).re := by simp [hνre]; linarith
    have hz2 : 0 < ((w + 1 / 2 - ν) / 2).re := by simp [hνre]; linarith
    simp only [hG, besselMellin]
    have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero (mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos hz1))
      (Gamma_ne_zero_of_re_pos hz2))
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) I_ne_zero) hC1
      exact_mod_cast Real.pi_ne_zero
    · exact (Complex.cpow_ne_zero_iff.2 (Or.inl h2pi))
    · exact (Complex.cpow_ne_zero_iff.2 (Or.inl two_ne_zero))
  -- `H` is differentiable on `U`
  have hHd : DifferentiableOn ℂ H U := by
    intro w hw
    have hw' : 3 / 2 < w.re := hw
    have hz1 : w - 1 / 2 - t * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hz2 : w - 1 / 2 + t * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - 1 / 2 - t * I)) w :=
      (differentiableAt_riemannZeta hz1).comp w (by fun_prop)
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - 1 / 2 + t * I)) w :=
      (differentiableAt_riemannZeta hz2).comp w (by fun_prop)
    exact ((hGd w (by linarith)).mul (hd1.mul hd2)).differentiableWithinAt
  -- the identity theorem on `U`
  have hΛa : AnalyticOnNhd ℂ Λ U := DifferentiableOn.analyticOnNhd (fun w _ => (hent w).differentiableWithinAt) hUo
  have hHa : AnalyticOnNhd ℂ H U := hHd.analyticOnNhd hUo
  have h5 : (5 : ℂ) ∈ U := by show (3 : ℝ) / 2 < (5 : ℂ).re; norm_num
  have hev : Λ =ᶠ[𝓝 (5 : ℂ)] H := by
    have ho : IsOpen {w : ℂ | 9 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (9 : ℝ) / 2 < (5 : ℂ).re by norm_num)] with w hw
    exact hbig w hw
  have hEq : EqOn Λ H U := hΛa.eqOn_of_preconnected_of_eventuallyEq hHa (convex_halfSpace_re_gt _).isPreconnected h5 hev
  -- approach `w₀ = 3/2 + it` from the right
  set w₀ : ℂ := 3 / 2 + t * I with hw₀
  have hw₀re : w₀.re = 3 / 2 := by simp [hw₀]
  set γ : ℝ → ℂ := fun δ => w₀ + δ with hγ
  have hγU : ∀ δ : ℝ, 0 < δ → γ δ ∈ U := fun δ hδ => by
    show 3 / 2 < (γ δ).re
    simp [hγ, hw₀]
    linarith
  have hγt : Tendsto γ (𝓝[>] 0) (𝓝 w₀) := by
    have : Tendsto γ (𝓝 0) (𝓝 w₀) :=
      (by fun_prop : Continuous fun δ : ℝ => w₀ + (δ : ℂ)).tendsto' 0 w₀ (by simp)
    exact this.mono_left nhdsWithin_le_nhds
  have hδ : Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto (0 : ℝ))
    simpa using this.mono_left nhdsWithin_le_nhds
  have hΛc : Tendsto (fun δ => Λ (γ δ)) (𝓝[>] 0) (𝓝 (Λ w₀)) := ((hent w₀).continuousAt.tendsto).comp hγt
  have hGc : Tendsto (fun δ => G (γ δ)) (𝓝[>] 0) (𝓝 (G w₀)) :=
    ((hGd w₀ (by rw [hw₀re]; norm_num)).continuousAt.tendsto).comp hγt
  -- `δ ζ(1 + δ) → 1`
  have hres : Tendsto (fun δ : ℝ => (δ : ℂ) * riemannZeta (1 + δ)) (𝓝[>] 0) (𝓝 1) := by
    have hmap : Tendsto (fun δ : ℝ => (1 : ℂ) + δ) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun δ : ℝ => (1 : ℂ) + (δ : ℂ)).tendsto' 0 1 (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        intro h
        have := congrArg Complex.re h
        simp at this
        exact (ne_of_gt (show (0 : ℝ) < δ from hδ)) this
    have := riemannZeta_residue_one.comp hmap
    refine this.congr fun δ => ?_
    simp [Function.comp]
  have hzeta_arg : ∀ δ : ℝ, γ δ - 1 / 2 - t * I = 1 + δ := fun δ => by simp [hγ, hw₀]; ring
  have hzeta_arg2 : ∀ δ : ℝ, γ δ - 1 / 2 + t * I = 1 + δ + 2 * t * I := fun δ => by simp [hγ, hw₀]; ring
  have hval : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Λ (γ δ) = G (γ δ) * (riemannZeta (1 + δ) * riemannZeta (1 + δ + 2 * t * I)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [hEq (hγU δ hδ), hH]
    simp only
    rw [hzeta_arg, hzeta_arg2]
  have hG0 : G w₀ ≠ 0 := hGne w₀ (by rw [hw₀re]; norm_num)
  by_cases ht : t = 0
  · -- a double pole
    subst ht
    have hlim1 : Tendsto (fun δ : ℝ => (δ : ℂ) ^ 2 * Λ (γ δ)) (𝓝[>] 0) (𝓝 0) := by
      have := (hδ.pow 2).mul hΛc
      simpa using this
    have hlim2 : Tendsto (fun δ : ℝ => (δ : ℂ) ^ 2 * Λ (γ δ)) (𝓝[>] 0) (𝓝 (G w₀ * (1 * 1))) := by
      have := hGc.mul (hres.mul hres)
      refine this.congr' ?_
      filter_upwards [hval] with δ hδ
      rw [hδ]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      ring
    have := tendsto_nhds_unique hlim2 hlim1
    simp at this
    exact hG0 this
  · -- a simple pole, and `ζ(1 + 2it) ≠ 0`
    have hz : (1 : ℂ) + 2 * t * I ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact ht this
    have hzc : Tendsto (fun δ : ℝ => riemannZeta (1 + δ + 2 * t * I)) (𝓝[>] 0) (𝓝 (riemannZeta (1 + 2 * t * I))) := by
      have hm : Tendsto (fun δ : ℝ => (1 : ℂ) + δ + 2 * t * I) (𝓝[>] 0) (𝓝 (1 + 2 * t * I)) := by
        exact ((by fun_prop : Continuous fun δ : ℝ => (1 : ℂ) + (δ : ℂ) + 2 * t * I).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
      exact ((differentiableAt_riemannZeta hz).continuousAt.tendsto).comp hm
    have hlim1 : Tendsto (fun δ : ℝ => (δ : ℂ) * Λ (γ δ)) (𝓝[>] 0) (𝓝 0) := by
      have := hδ.mul hΛc
      simpa using this
    have hlim2 : Tendsto (fun δ : ℝ => (δ : ℂ) * Λ (γ δ)) (𝓝[>] 0)
        (𝓝 (G w₀ * (1 * riemannZeta (1 + 2 * t * I)))) := by
      have := hGc.mul (hres.mul hzc)
      refine this.congr' ?_
      filter_upwards [hval] with δ hδ
      rw [hδ]
      ring
    have := tendsto_nhds_unique hlim2 hlim1
    have hz0 : riemannZeta (1 + 2 * t * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
    simp only [one_mul] at this
    exact (mul_ne_zero hG0 hz0) this

/-- **No GL₁ glue of an odd Hecke wave's local characters** (Hartnoll–Yang's eq. 117): with spectral parameter
`ε = Im s`, there is no `σ` and no choice of angles `θ_p` with `λ_p/√p = 2cos θ_p` at which the local characters glue,
`p^{σ+iε} p^{−σ} e^{iθ_p} = 1`, at every prime. -/
theorem no_global_character : ∀ σ : ℂ, ¬ ∀ p : ℕ, p.Prime → ∃ θ : ℝ,
    lam p / (√(p : ℝ) : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) ∧
      ((p : ℝ) : ℂ) ^ (σ + s.im * I) * (((p : ℝ) : ℂ) ^ (-σ) * cexp (θ * I)) = 1 := by
  intro σ hglue
  refine h.no_eisenstein s.im fun p hp => ?_
  obtain ⟨θ, hb, hg⟩ := hglue p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hgl := RH.Glue.gl1_glue (ε := s.im) (θ := θ) hp0 σ
  have hc : Real.cos θ = Real.cos (s.im * Real.log p) := hgl.2 (hgl.1.1 hg)
  rw [hb, hc]

end HeckeWave

/-- **The wave's coefficients are not the Eisenstein values**, for the wave of `exists_hecke_wave`
(`HeckeWave.no_eisenstein`). -/
theorem wave_no_eisenstein : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (C₁ : ℂ) (b : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ (∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) ∧
    (∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    C₁ ≠ 0 ∧ HeckeRec b ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
    ∀ t : ℝ, ¬ ∀ p : ℕ, p.Prime → b p = ((2 * Real.cos (t * Real.log p) : ℝ) : ℂ) := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  obtain ⟨C₁, b, hC1, hHR, -, hcoef, hbp, -, -⟩ := h.euler
  exact ⟨ψ, s, lam, C₁, b, h.smooth, h.ne, h.inv, h.odd, h.lap, h.half, hC1, hHR, hcoef, hbp,
    fun t heis => h.no_eisenstein t fun p hp => (hbp p hp).symm.trans (heis p hp)⟩

/-! ## 3. No global character -/

/-- **No GL₁ glue of the wave's local characters** (Hartnoll–Yang's eq. 117), for the wave of `exists_hecke_wave`
(`HeckeWave.no_global_character`), with `b(p) = λ_p/√p`. -/
theorem wave_no_global_character : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (b : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ (∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) ∧
    (∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
    ∀ σ : ℂ, ¬ ∀ p : ℕ, p.Prime → ∃ θ : ℝ, b p = ((2 * Real.cos θ : ℝ) : ℂ) ∧
      ((p : ℝ) : ℂ) ^ (σ + s.im * I) * (((p : ℝ) : ℂ) ^ (-σ) * cexp (θ * I)) = 1 := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  obtain ⟨-, b, -, hHR, -, -, hbp, -, -⟩ := h.euler
  refine ⟨ψ, s, lam, b, h.smooth, h.ne, h.inv, h.odd, h.lap, h.half, hHR, hbp,
    fun σ hglue => h.no_global_character σ fun p hp => ?_⟩
  obtain ⟨θ, hb, hg⟩ := hglue p hp
  exact ⟨θ, (hbp p hp).symm.trans hb, hg⟩

end RH.BilliardBound
