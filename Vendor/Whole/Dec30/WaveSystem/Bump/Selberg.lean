import Vendor.Whole.Dec30.WaveSystem.Bump.Exists
import Vendor.Whole.Dec30.WaveSystem.Bump.Approx
import Vendor.Whole.Dec30.WaveSystem.TrackL4.Count

/-!
# Selberg's theorem for the even sector, closed

Even Hecke–Maaß cusp forms on `SL₂(ℤ)` exist: smooth, invariant, even, zero constant term, eigenfunctions of the Laplacian and of
every Hecke operator, with square-integrable coefficients and no escape of mass. No hypothesis.

The chain:
1. `TrackL4.exists_cusp_ne_zero`: Selberg's count makes the even cusp space infinite-dimensional, so it has a nonzero `f`.
2. `approx_identity`: the shrunk bumps `bε ε` are an approximate identity, so for some `ε` and some `g`, `⟪f, K_ε g⟫ ≠ 0`.
3. `KopB_symm`: `⟪K_ε f, g⟫ = ⟪f, K_ε g⟫ ≠ 0`, so `K_ε f ≠ 0`: the shrunk bump does not kill `f` (`selbergEven_bump`).
4. `exists_evenWaveB`: the spectral theorem for `K_ε²` on the cusp forms, the Laplacian and the Hecke operators turn `f` into an
   even Hecke–Maaß wave with no escape of mass (`even_waves`).

The named statement `EvenSector.SelbergEven` fixes one bump, `hb`. One bump can kill every even cusp form, because its Selberg
transform can vanish at every even eigenvalue. The theorem here lets the bump shrink, and the wave it gives is the same object
`even_waves_of_selberg` asks for.

| tree | names | what it is |
|---|---|---|
| `TrackL4/Count.lean` | `exists_cusp_ne_zero` | Selberg's count: a nonzero even cusp form |
| `Bump/Approx.lean` | `approx_identity` | the shrunk bumps are an approximate identity |
| `Bump/EvenExt.lean` | `KopB`, `KopB_ae`, `KopB_symm`, `psiB` | the smoothing operator of any bump |
| `Bump/Exists.lean` | `exists_evenWaveB` | a cusp form the bump does not kill gives an even Hecke–Maaß wave |
| `Bump/Base.lean` | `bε`, `bump_bε`, `PhiB` | the shrunk bumps |
| `Dec21/BilliardBound/Operator.lean` | `inner_eq` | the inner product of `H` as an integral over the tile |
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile op inner_eq)
open RH.WaveSystem.TrackC2 (EE)
open RH.GravityLaw.LimitsAreAreaProof (EvenWave)
open RH.GravityLaw.NoEscapeProof (EvenCoeffL2)
open scoped ENNReal ComplexConjugate

/-- **Selberg's theorem for the even sector, with the bump free**: some shrunk bump does not kill some even cusp form. -/
theorem selbergEven_bump : ∃ ε : ℝ, ∃ h : 0 < ε ∧ ε ≤ 1, ∃ f ∈ RH.WaveSystem.cusp,
    @KopB (bε ε) (bump_bε h.1 h.2) f ≠ 0 := by
  obtain ⟨f, hf, hf0⟩ := RH.WaveSystem.TrackL4.exists_cusp_ne_zero
  obtain ⟨ε, h0, h1, g, hg⟩ := approx_identity hf0
  haveI := bump_bε h0 h1
  refine ⟨ε, ⟨h0, h1⟩, f, hf, fun hK => hg ?_⟩
  have hi : inner ℂ f (KopB (bε ε) g) =
      ∫ z in tile, op (PhiB (bε ε)) (EE g) (z : ℂ) * conj ((f : ℍ → ℂ) z) :=
    inner_eq f (KopB (bε ε) g) (Filter.EventuallyEq.refl _ _) (KopB_ae g)
  rw [← hi, ← KopB_symm, hK, inner_zero_left]

/-- **Even Hecke–Maaß waves exist**, with no hypothesis: smooth, `SL₂(ℤ)`-invariant, even, zero constant term, Laplace and
Hecke eigenfunctions, with square-integrable coefficients, and the mass above height `Y` at most `2³² Y^{−1/4}` of the whole.
The conclusion of `EvenSector.even_waves_of_selberg`, without `SelbergEven`. -/
theorem even_waves :
    ∃ (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ), EvenWave u r mu ∧ EvenCoeffL2 u ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖u z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖u z‖ₑ ^ 2 := by
  obtain ⟨ε, h, f, hf, hK⟩ := selbergEven_bump
  haveI := bump_bε h.1 h.2
  exact exists_evenWaveB hf hK

end RH.WaveSystem.Bump
