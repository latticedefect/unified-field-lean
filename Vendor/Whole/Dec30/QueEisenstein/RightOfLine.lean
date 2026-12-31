import Vendor.Whole.Dec30.QueEisenstein.MellinShiftRH
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_vertical_line_shift

/-!
# The symmetric-square input need only be known right of the critical line

`SymSqLineSmooth` asks for `∫ ĥ(½ + it) R_j(½ + it)/Λ(1 + 2it) dt → 0`. Between `Re w = ½` and `Re w = σ' < 1` the integrand
`F = ĥ · 2R/Λ(2w)` (`Fc`) has no pole (`Λ(2w) ≠ 0` for `Re 2w ≥ 1`, and the pole of `R` is at `1`) and decays like `1/(1 + t²)`
(`norm_Fc_le`). So the line moves: `∫ F(½ + it) = ∫ F(σ' + it)` (`line_shift_right`), and `SymSqLineSmooth` is equivalent to
the same decay on any one line `Re w = σ'` with `½ < σ' < 1` (`symSqLineSmooth_iff_right`).

For the route through the Riemann hypothesis for `Sym²` (`RH.GLnGalois.wave_symmetricPower_zeros`, constantterm/gln) this
means Lindelöf **on** the critical line is not needed: a bound for `L(σ' + it, Sym² ψ_j)` at a fixed `σ' > ½`, of the size
`InvZeta.lean` proves for `ζ` from RH (Borel–Carathéodory and three circles on `log L`, right of the line), together with the
edge bound at `1`, is what the decay requires. On `Re w = σ'` the archimedean factor of `R_j/Λ(2w)` is of size `t_j^{σ' − 1}`
(the Gamma quotient of `besselSq`), so `L(σ' + it, Sym² ψ_j) ≪ t_j^{ε}` and `L(1, Sym² ψ_j) ≫ t_j^{−ε}` suffice.

**Hits used by name.** `Zeta23.WeilEF.vertical_line_shift` (`Vendor/P2M/Theorems/Thm_Zeta23_WeilEF_vertical_line_shift.lean`,
ported from PrimeNumberTheoremAnd); `Fc`, `Fc_of_ne`, `differentiableAt_Fc`, `norm_Fc_le` (`ContourPieces.lean`); `Zf`
(`SymSqStrip.lean`); `zetaInvBound`, `mellinShift` (`MellinShiftRH.lean`); `profOf`, `mellin_eq_hhat`; `lineIntegrand`,
`SymSqLineSmooth` (`AfterSymSq.lean`).

**New.** `SymSqRightLine σ'`, `line_shift_right`, `lineIntegral_eq_right`, **`symSqLineSmooth_iff_right`**.

**What is not here.** The bound right of the line for `L(s, Sym² ψ_j)` uniform in `t_j` (Borel–Carathéodory for the family,
with the analytic conductor explicit), the edge bound at `1`, the identification of the tree's `rsR` with constantterm/gln's
completed `Sym²` (local factor by local factor) and the Gamma quotient on `Re w = σ'`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof RH.GravityLaw.WaveBasis RH.WaveSystem
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The symmetric square on the line `Re w = σ'`**: for every wave basis and smooth profile,
`∫ ĥ(σ' + it) R_j(σ' + it)/Λ(2σ' + 2it) dt → 0`. -/
def SymSqRightLine (σ' : ℝ) : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam),
    ∀ h : ℝ → ℝ, ∀ hs : SmoothProfile h,
      Tendsto (fun j => ∫ t : ℝ, hhat (profOf h hs) ((σ' : ℂ) + t * I) * Zf (hb j).wave ((σ' : ℂ) + t * I)) atTop (𝓝 0)

/-- **The line moves from `½` to `σ' < 1`.** -/
theorem line_shift_right (hw : HeckeWave ψ s lam) (P : Profile) {σ' : ℝ} (h1 : 1 / 2 ≤ σ') (h2 : σ' < 1) :
    ∫ t : ℝ, Fc hw P ((σ' : ℂ) + t * I) = ∫ t : ℝ, Fc hw P (((1 / 2 : ℝ) : ℂ) + t * I) := by
  obtain ⟨K, hK, hb⟩ := norm_Fc_le hw P zetaInvBound
  have hd : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ σ' → DifferentiableAt ℂ (Fc hw P) z := fun z hz1 hz2 =>
    differentiableAt_Fc hw P hz1 fun h => by rw [h, Complex.one_re] at hz2; linarith
  have hKc : IsCompact (Icc (1 / 2 : ℝ) σ' ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := Fc hw P) fun z hz => by
    rw [Complex.mem_reProdIm] at hz
    exact (hd z hz.1.1 hz.1.2).continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((1 / 2 : ℝ) : ℂ) (by
    rw [Complex.mem_reProdIm]; simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨le_rfl, h1⟩, by norm_num, by norm_num⟩))
  set φ : ℝ → ℝ := fun t => (K + 2 * M) * (1 + t ^ 2)⁻¹ with hφ
  have hbound : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ σ' → ‖Fc hw P (σ + t * I)‖ ≤ φ t := by
    intro σ t hσ1 hσ2
    have hy2 : 0 < 1 + t ^ 2 := by positivity
    simp only [hφ, ← div_eq_mul_inv]
    by_cases ht : 1 ≤ |t|
    · exact (hb σ ⟨hσ1, by linarith⟩ t ht).trans (div_le_div_of_nonneg_right (by linarith) hy2.le)
    · push Not at ht
      have hmem : (σ : ℂ) + t * I ∈ Icc (1 / 2 : ℝ) σ' ×ℂ Icc (-1 : ℝ) 1 := by
        rw [Complex.mem_reProdIm]; simp
        exact ⟨⟨by linarith, hσ2⟩, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have hb1 := hM _ hmem
      have ht1 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      rw [le_div_iff₀ hy2]
      nlinarith
  have hφi : Integrable φ := integrable_inv_one_add_sq.const_mul _
  have hinf : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  have hinf' : Tendsto (fun t : ℝ => 1 + t ^ 2) atBot atTop := by
    refine tendsto_atTop_add_const_left _ 1 ?_
    have := (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).comp (tendsto_abs_atBot_atTop : Tendsto (fun x : ℝ => |x|) atBot atTop)
    simpa [Function.comp_def, sq_abs] using this
  have h0 : Tendsto φ atTop (𝓝 0) := by simpa using (hinf.inv_tendsto_atTop).const_mul (K + 2 * M)
  have h0' : Tendsto φ atBot (𝓝 0) := by simpa using (hinf'.inv_tendsto_atTop).const_mul (K + 2 * M)
  have e := Zeta23.WeilEF.vertical_line_shift (f := Fc hw P) h1 hd hφi hbound h0 h0'
  simpa using e

/-- The line integral of `SymSqLineSmooth` on the line `Re w = σ'`. -/
theorem lineIntegral_eq_right (hw : HeckeWave ψ s lam) {h : ℝ → ℝ} (hs : SmoothProfile h) {σ' : ℝ}
    (h1 : 1 / 2 < σ') (h2 : σ' < 1) :
    ∫ t : ℝ, lineIntegrand hw h t = ∫ t : ℝ, hhat (profOf h hs) ((σ' : ℂ) + t * I) * Zf hw ((σ' : ℂ) + t * I) := by
  have hL := (mellinShift ψ s lam hw h hs).1
  have hae : (fun t : ℝ => Fc hw (profOf h hs) (((1 / 2 : ℝ) : ℂ) + t * I)) =ᵐ[volume]
      fun t => 2 * lineIntegrand hw h t := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
    have hne : ((1 / 2 : ℝ) : ℂ) + t * I ≠ 1 / 2 := fun e => ht (by
      have := congrArg Complex.im e; simpa using this)
    rw [Fc_of_ne _ _ hne, lineIntegrand, mellin_eq_hhat hs, Zf,
      show (1 : ℂ) + 2 * t * I = 2 * (((1 / 2 : ℝ) : ℂ) + t * I) by push_cast; ring]
    push_cast; ring
  have hR : ∀ t : ℝ, Fc hw (profOf h hs) ((σ' : ℂ) + t * I) =
      2 * (hhat (profOf h hs) ((σ' : ℂ) + t * I) * Zf hw ((σ' : ℂ) + t * I)) := by
    intro t
    have hne : (σ' : ℂ) + t * I ≠ 1 / 2 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    rw [Fc_of_ne _ _ hne]; ring
  have e := line_shift_right hw (profOf h hs) h1.le h2
  rw [integral_congr_ae hae, integral_congr_ae (ae_of_all _ hR), integral_const_mul, integral_const_mul] at e
  exact (mul_left_cancel₀ two_ne_zero e).symm

/-- **The symmetric square on the critical line is the symmetric square on any line `½ < Re w < 1`.** -/
theorem symSqLineSmooth_iff_right {σ' : ℝ} (h1 : 1 / 2 < σ') (h2 : σ' < 1) :
    SymSqLineSmooth ↔ SymSqRightLine σ' := by
  constructor
  · intro hS b ψ s lam hb h hs
    have := hS b ψ s lam hb h hs
    simpa only [lineIntegral_eq_right (hb _).wave hs h1 h2] using this
  · intro hR b ψ s lam hb h hs
    have := hR b ψ s lam hb h hs
    simpa only [lineIntegral_eq_right (hb _).wave hs h1 h2] using this

end RH.QueEisenstein
