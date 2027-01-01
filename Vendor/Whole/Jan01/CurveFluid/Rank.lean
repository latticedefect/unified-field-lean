import Vendor.Whole.Jan01.CurveFluid.Fluid
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof

/-!
# The rank of the curve is read off its fluid: minus the residue of the excess of densities built from the viscosities

**In plain words.** `RH.DensityFunctional.rank_density_curve_unconditional` says: for every elliptic curve over `ℚ` there are tempered
densities `c_ℓ`, `|c_ℓ| ≤ 2`, whose excess `Σ_ℓ log ℓ · (density at the angle of c_ℓ − 1)` continues past `s = 1`, with residue
`−rank E(ℚ)` (OpenAI's `weakBSD`). It did not say what the `c_ℓ` are. Here (`rank_of_counts`): at all but finitely many primes of good
reduction `√ℓ · c_ℓ = ℓ + 1 − #E(𝔽_ℓ)`. For a curve of conductor `p` at a level with one wave, `ℓ + 1 − #E(𝔽_ℓ) = (ℓ + 1)(1 − 1/η_ℓ)`,
`η_ℓ = (ℓ + 1)/#E(𝔽_ℓ)` the relative viscosity of the curve's fluid at `ℓ` (`curve_fluid`), so (`rank_of_fluid`)

  `c_ℓ = (ℓ + 1)(1 − 1/η_ℓ)/√ℓ`  and  `rank E(ℚ) = −Res_{s=1}` of the continued excess of these `c_ℓ`.

**What it teaches.** A prime where the fluid is thick (`η_ℓ > 1`: few points, `a_ℓ > 0`) pushes the density towards the angle `0`, a thin
one towards `π`; the rank is how much, on the average over the primes weighted by `log ℓ`, the fluid is thinner than the Sato–Tate
fluid (`c_ℓ` spread as the semicircle, `η_ℓ` averaging out), measured as a pole. A curve of rank `r` is thinner at the primes in the
sense that its `ℓ`-fluids have a residue `r` of excess thinning.

**What it is not.** Not the growth of `Π_{ℓ ≤ x} η_ℓ` (that is Birch and Swinnerton-Dyer's original form, or Goldfeld's theorem with
the Riemann hypothesis for `L(E, s)`, which the tree has as `RH.DensityFunctional.curveL_zero_re_eq_one` but whose join to the partial
products is not built). `rank_of_fluid` is `rank_of_counts` with `a_ℓ = (ℓ + 1)(1 − 1/η_ℓ)` put in: a restatement. The content is in
`rank_of_counts` (which densities the residue is about) and in `curve_fluid`.

Used by name: `RH.DensityFunctional.exists_presentation`, `Presentation.residue_entire`, `curveL`, `isLFunction_curveL`,
`order_curveL_eq_finrank` (OpenAI's `weakBSD` and modularity); OpenAI's `HW.den`, `HW.lp`, `HW.basePow`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveFluid

open Filter Topology Polynomial RH.DensityFunctional OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

attribute [local instance] OAI.NumberTheory.RankCircuits.HW.pFact

/-- At `s = 0` the local denominator is `1 − a + ℓ`: it fixes the trace. -/
theorem den_zero_good (E : WeierstrassCurve ℚ) (ℓ : Nat.Primes)
    (h : ((E.baseChange (Padic ℓ.val)).minimal (PadicInt ℓ.val)).HasGoodReduction (PadicInt ℓ.val)) :
    den E ℓ 0 = 1 - (((ℓ : ℕ) : ℂ) + 1 - pts E ℓ) + ((ℓ : ℕ) : ℂ) := by
  have hb : basePow ℓ 0 = 1 := by simp [basePow]
  unfold den HW.lp
  rw [lp_good E ℓ h, hb]
  simp

/-- **The densities of the rank are the point counts**: for every elliptic curve over `ℚ` there are tempered `c`, equal at all but finitely
many primes of good reduction to `(ℓ + 1 − #E(𝔽_ℓ))/√ℓ`, whose excess continues, and every continuation has residue `−rank E(ℚ)` at `1`. -/
theorem rank_of_counts (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ ℓ, |c ℓ| ≤ 2) ∧
      (∀ᶠ ℓ : Nat.Primes in cofinite,
        ((E.baseChange (Padic ℓ.val)).minimal (PadicInt ℓ.val)).HasGoodReduction (PadicInt ℓ.val) →
          √((ℓ : ℕ) : ℝ) * c ℓ = ((ℓ : ℕ) : ℝ) + 1 - pts E ℓ) ∧
      (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((Module.finrank ℤ E.toAffine.Point : ℕ) : ℂ))) := by
  obtain ⟨c, G, hP, hev⟩ := exists_presentation E (isLFunction_curveL E)
  obtain ⟨hE', hlim⟩ := hP.residue_entire (isLFunction_curveL E).1
  refine ⟨c, hP.tempered, ?_, ⟨_, hE'⟩, fun E' h => ?_⟩
  · filter_upwards [hev] with ℓ hℓ hgood
    obtain ⟨a, ha, hden⟩ := hℓ
    have h0 := hden 0
    rw [den_zero_good E ℓ hgood] at h0
    have hb : basePow ℓ 0 = 1 := by simp [basePow]
    rw [hb] at h0
    have e : (a : ℂ) = ((ℓ : ℕ) : ℂ) + 1 - pts E ℓ := by linear_combination h0
    rw [ha]
    exact_mod_cast e
  · have := hlim E' h
    rwa [order_curveL_eq_finrank] at this

/-- **The rank of a curve of prime conductor is read off its fluid.** For `E` of conductor `p` at a level with one wave: the densities of
`rank_of_counts` are, at all but finitely many primes, `c_ℓ = (ℓ + 1)(1 − 1/η_ℓ)/√ℓ` with `η_ℓ = (ℓ + 1)/#E(𝔽_ℓ)` the relative
viscosity of `curve_fluid`, and the rank is minus the residue of their continued excess. -/
theorem rank_of_fluid (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hE : PrimeConductor E p) :
    ∃ c : Nat.Primes → ℝ, (∀ ℓ, |c ℓ| ≤ 2) ∧
      (∀ᶠ ℓ : Nat.Primes in cofinite, (ℓ : ℕ) ≠ p →
          c ℓ = (((ℓ : ℕ) : ℝ) + 1) * (1 - 1 / ((((ℓ : ℕ) : ℝ) + 1) / pts E ℓ)) / √((ℓ : ℕ) : ℝ)) ∧
      (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((Module.finrank ℤ E.toAffine.Point : ℕ) : ℂ))) := by
  obtain ⟨c, hc, hev, h3, h4⟩ := rank_of_counts E
  refine ⟨c, hc, ?_, h3, h4⟩
  filter_upwards [hev] with ℓ hℓ hℓp
  have e := hℓ (hE.1 ℓ hℓp)
  have hs : 0 < √((ℓ : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ℓ.2.pos)
  have h1 : ((ℓ : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [one_div_div, mul_sub, mul_one, mul_div_cancel₀ _ h1, eq_div_iff hs.ne', ← e]
  ring

end RH.CurveFluid

#print axioms RH.CurveFluid.rank_of_counts
#print axioms RH.CurveFluid.rank_of_fluid
