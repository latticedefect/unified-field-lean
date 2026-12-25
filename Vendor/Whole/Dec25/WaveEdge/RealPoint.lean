import Vendor.Whole.Dec25.WaveEdge.LocalCoeffs
import Vendor.Whole.Dec25.WaveEdge.Continuation
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Complex.Convex

/-!
# No zero at the real point of the edge of the strip

For every odd Hecke wave, `Λ(3/2) ≠ 0` (`lambda_three_halves_ne_zero`), `Λ(w) = mellin (gx ψ) w`. With
`lambda_ne_zero_edge_of_im_ne` (`OffReal.lean`) this is the whole line `Re w = 3/2`.

The proof is Landau's, in the form Mathlib gives it for real Dirichlet characters
(`DirichletCharacter.LFunction_at_one_ne_zero_of_quadratic`). Write `L(u) = ∑ b(n) n^{−u}`, `L̃(u) = Λ(u + ½)/edgeG(u + ½)`.
If `Λ(3/2) = 0` then `L̃(1) = 0` and

  `D(u) = ζ(u) · L̃(u)² · Z̃(u)`, `Z̃(u) = 2 R(u)/(|C₁|² Γ_ℝ(u)² Γ_ℝ(u + 2ν) Γ_ℝ(u − 2ν))`,

is entire (`exists_landau_entire`). For real `σ > 1`, `L̃(σ) = L(σ)` and `Z̃(σ) = ζ(σ) L(Sym², σ) = ζ(2σ) ∑ b(n)² n^{−σ}`
(`HeckeWave.rsR_eq_symSq`, `HeckeRec.sq_eq_zeta_of_summable`), so `D(σ) = L(a, σ)` with `a ≥ 0`, `a(1) = 1`
(`exists_landau_coeffs`). By the identity theorem `D = L(a, ·)` on `Re u > 1`, and by `LSeries.positive_of_differentiable_of_eqOn`
`D(y) > 0` for every real `y`. But `D(−2) = ζ(−2) L̃(−2)² Z̃(−2) = 0`.

What was in the tree, used here by name: `HeckeWave.euler_one`, `HeckeWave.rankin_pole`, `norm_coeff_unique`,
`HeckeWave.rsR_eq_symSq`, `HeckeRec.sq_eq_zeta_of_summable`, `edgeG_ne_zero`; Mathlib's
`LSeries.positive_of_differentiable_of_eqOn`, `riemannZeta_neg_two_mul_nat_add_one`,
`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`.

What is not here: nothing of `Λ ≠ 0` on `Re w = 3/2` is left; `Edge.lean` states it as `RH.GravityLaw.Root.waveEdge`.

On the proof path: `RH.GravityLaw.Root.WaveEdge` at its real point, through `waveEdge_iff_real`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter Topology
open scoped ComplexOrder

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **No zero at the real point of the edge.** For every odd Hecke wave, `Λ(3/2) ≠ 0`. -/
theorem lambda_three_halves_ne_zero (h : HeckeWave ψ s lam) : mellin (gx ψ) (3 / 2) ≠ 0 := by
  intro h0
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hsum, -, hmel⟩ := h.euler_one
  obtain ⟨C', b', -, hHR', hb0', hcoef', -, hrs, -, -⟩ := h.rankin_pole
  obtain ⟨-, hbb⟩ := norm_coeff_unique hC1 hHR.one hHR'.one hb0 hb0' hcoef hcoef'
  rw [hbb] at hrs
  obtain ⟨C₂, b₂, hC2, -, -, hbp₂, -, hR₂⟩ := h.rsR_eq_symSq
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hre : ∀ p : ℕ, p.Prime → (b p).im = 0 := fun p hp => by
    rw [hbp p hp]
    simp [Complex.div_ofReal_im, h.lam_real hp]
  obtain ⟨a, ha0, ha1, habs, hLa⟩ := exists_landau_coeffs hHR hb0 hre
    (fun σ hσ => by simpa using hsum σ (by simpa using hσ)) hrs
  set c : ℂ := ((‖C₂‖ ^ 2 : ℝ) : ℂ) with hcdef
  obtain ⟨D, hD, hDv⟩ := exists_landau_entire h C₁ c h0
  -- the three identities on the real half-line
  have hsym : symSqL b₂ = symSqL b := by
    funext w
    simp only [symSqL]
    congr 1
    funext p
    rw [hbp₂ p p.2, hbp p p.2]
  have hLr : ∀ σ : ℝ, 1 < σ → edgeL ψ s C₁ σ = ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) := by
    intro σ hσ
    have hre' : 3 / 2 < ((σ : ℂ) + 1 / 2).re := by simp; linarith
    have hm : mellin (gx ψ) ((σ : ℂ) + 1 / 2) =
        edgeG s C₁ ((σ : ℂ) + 1 / 2) * ∑' n : ℕ, b n * (n : ℂ) ^ (-((σ : ℂ) + 1 / 2 - 1 / 2)) := hmel _ hre'
    have hG : edgeG s C₁ ((σ : ℂ) + 1 / 2) ≠ 0 := edgeG_ne_zero hν hC1 (by simp; linarith)
    rw [edgeL, hm, add_sub_cancel_right, mul_comm, ← mul_assoc, inv_mul_cancel₀ hG, one_mul]
  have hZr : ∀ σ : ℝ, 1 < σ → edgeZ h c σ = riemannZeta σ * symSqL b σ := by
    intro σ hσ
    have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
    have hΓ1 : Gammaℝ σ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hΓ2 : Gammaℝ (σ + 2 * (s - 1 / 2)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.mul_re, hν]; simp; linarith)
    have hΓ3 : Gammaℝ (σ - 2 * (s - 1 / 2)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.mul_re, hν]; simp; linarith)
    have hC : (‖C₂‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hC2
    have hΓ2' : Gammaℝ (σ + (2 * s - 1)) ≠ 0 := by convert hΓ2 using 2; ring
    have hΓ3' : Gammaℝ (σ - (2 * s - 1)) ≠ 0 := by convert hΓ3 using 2; ring
    rw [edgeZ, hR₂ σ hσ, gR, gammaSym, riemannZeta_def_of_ne_zero hσ0, hsym, hcdef]
    push_cast
    field_simp
  have hSr : ∀ σ : ℝ, 1 < σ →
      riemannZeta σ * symSqL b σ = riemannZeta (2 * σ) * ∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) := by
    intro σ hσ
    have h1 : 1 < (σ : ℂ).re := by simpa using hσ
    have hz2 : riemannZeta (2 * σ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    rw [hHR.sq_eq_zeta_of_summable hb0 h1 (by simpa using hrs σ hσ)]
    field_simp
  have hreal : ∀ σ : ℝ, 1 < σ → D σ = LSeries a σ := by
    intro σ hσ
    have h0' : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
    have h1' : (σ : ℂ) ≠ 1 := by exact_mod_cast (by linarith : σ ≠ 1)
    rw [hDv _ h0' h1', hLr σ hσ, hZr σ hσ, hSr σ hσ, hLa σ hσ]
  -- the identity theorem on `Re u > 1`
  have hU : IsOpen {u : ℂ | (1 : ℝ) < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[≠] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Complex.continuous_ofReal.tendsto (2 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({(2 : ℝ)}ᶜ : Set ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      show (σ : ℂ) ≠ 2
      intro he
      exact hσ (by exact_mod_cast he)
  have hev : ∀ᶠ σ : ℝ in 𝓝[≠] (2 : ℝ), D σ = LSeries a σ := by
    have : ∀ᶠ σ : ℝ in 𝓝 (2 : ℝ), 1 < σ := lt_mem_nhds (by norm_num)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds this] with σ hσ using hreal σ hσ
  have hEq : Set.EqOn D (LSeries a) {u : ℂ | (1 : ℝ) < u.re} := by
    refine (hD.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
      ((LSeries_analyticOnNhd a).mono fun u hu => ?_) (convex_halfSpace_re_gt 1).isPreconnected
      (show (2 : ℂ) ∈ {u : ℂ | (1 : ℝ) < u.re} by norm_num) (hof.frequently hev.frequently)
    exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.2 hu)
  -- positivity on the real line, and the value at `−2`
  have hpos := LSeries.positive_of_differentiable_of_eqOn ha0 ha1 hD habs hEq (-2)
  have hz : riemannZeta (-2) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
  have hD2 : D ((-2 : ℝ) : ℂ) = 0 := by
    rw [hDv _ (by norm_num) (by norm_num)]
    simp [hz]
  rw [hD2] at hpos
  exact lt_irrefl _ hpos

end RH.GravityLaw.WaveRamanujan
