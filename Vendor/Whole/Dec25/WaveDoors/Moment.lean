import Vendor.Whole.Dec24.PrimeLayer.SatoTate
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Moment

/-!
# WaveDoors, J3 (map item D6): the second moment, OpenAI's `moment G ≤ 1/4` and the tree's `stMoment_two`

**The two sides.**
* OpenAI (`Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/ST/Shape/Moment.lean`): for a closed subgroup `G` of the unit quaternions
  (`OAI.NumberTheory.BSD.RADCOM.QGroup`), `moment G = ∫_G (re g)² dHaar`, and `full_of_moment : moment G ≤ 1/4 → G.Full`. The
  objects are subgroups of `SU(2)`, used in OpenAI's Sato–Tate route for elliptic curves over `ℚ`, where the traces `a_p` are
  integers (`RankinBound a`, `Shape/Statement.lean`).
* The tree (`Vendor/Whole/Dec24/PrimeLayer/SatoTate.lean`, `SeamAsymp.lean`): for an odd Hecke wave under the cone hypothesis
  `(Re λ_p)² ≤ 4p`, the Satake angle `θ_p` with `c_p = Re λ_p/√p = 2 cos θ_p` (`coneCoeff_eq_two_cos`), the mean of `c_p²` is `1`
  (`mean_coeff_sq`) and the mean of `χ₂(θ_p)` is `0` (`stMoment_two`), as Dirichlet means `σ → 1⁺`.

**Used by name.** `RH.PrimeLayer.angleMean`, `satakeAngle`, `coneCoeff`, `coneCoeff_eq_two_cos`, `mean_coeff_sq`,
`stMoment_two`, `intervalIntegrable_mul_haar`; `RH.BoostRotation.su2Char`, `su2Char_zero`, `su2Char_one`, `su2Char_succ_succ`;
`RH.HeckeAngleLaw.haar`, `integral_su2Char_haar`; `OAI.NumberTheory.BSD.RADCOM.QGroup.moment`, `full_of_moment`.

**New.**
* `cos_sq_eq_char`: `(re g)² = cos²θ = (χ₂(θ) + 1)/4` — the identity of the two second moments.
* `haar_cos_sq`: `∫₀^π cos²θ · (2/π) sin²θ dθ = 1/4`: the Sato–Tate value of `(re g)²` is exactly OpenAI's threshold.
* **`wave_moment_re_sq`**: under the cone hypothesis, the mean of `cos² θ_p` over the primes tends to `1/4`, for every wave.
  Two proofs agree: from `mean_coeff_sq` (`c_p² = 4 cos²θ_p`) and from `stMoment_two` (`χ₂ = 4cos² − 1`): `wave_moment_re_sq'`.
* **`second_moment_join`**: side by side: the wave's limiting second moment equals the Haar value `1/4`, and any closed subgroup
  of `SU(2)` whose second moment is at most that value is full (`full_of_moment`).

**What each side gives the other, plainly.** The identity is exact and the numbers match: the tree's `stMoment_two` is the
statement "the second moment of `re g` over the wave's angles is `1/4`", which is OpenAI's minimal value. But OpenAI's theorem
is about a *group* `G` (the closure of the Frobenius classes), its moment is a Haar integral over `G`, and its input
`RankinBound` is an average over log-windows `log p ∈ (n, n+1)` with integer traces. The tree's mean is a Dirichlet mean
`σ → 1⁺` of real numbers. Neither theorem's hypothesis is supplied by the other's conclusion: the tree has no closed group of
the wave's Satake angles, and no windowed mean; OpenAI's has no Dirichlet mean. Stated as `def`s below:
`WaveAngleGroup` is not constructed here, and it is weaker than the missing object: it asks only that the wave's mean of
`cos²` tend to `moment G`, with no containment of the wave's Satake angles in `G` (found by an independent check, 2026-12-25).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveDoors

open Real Filter Topology RH.PrimeLayer RH.BoostRotation RH.HeckeAngleLaw RH.BilliardBound

/-- **The identity of the two second moments**: `cos²θ = (χ₂(θ) + 1)/4`. -/
theorem cos_sq_eq_char (θ : ℝ) : cos θ ^ 2 = (su2Char 2 θ + 1) / 4 := by
  have h : su2Char 2 θ = 2 * cos θ * su2Char 1 θ - su2Char 0 θ := su2Char_succ_succ 0 θ
  rw [h, su2Char_one, su2Char_zero]
  ring

/-- **The Sato–Tate value of `(re g)²` is `1/4`**: `∫₀^π cos²θ haar θ dθ = 1/4`. -/
theorem haar_cos_sq : ∫ θ in (0 : ℝ)..π, cos θ ^ 2 * haar θ = 1 / 4 := by
  have e : (fun θ => cos θ ^ 2 * haar θ) = fun θ => (1 / 4 : ℝ) * (su2Char 2 θ * haar θ) + (1 / 4 : ℝ) * (su2Char 0 θ * haar θ) := by
    funext θ; rw [cos_sq_eq_char, su2Char_zero]; ring
  have i2 := intervalIntegrable_mul_haar (RH.PrimeLayer.continuous_su2Char 2)
  have i0 := intervalIntegrable_mul_haar (RH.PrimeLayer.continuous_su2Char 0)
  rw [e, intervalIntegral.integral_add (i2.const_mul _) (i0.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_su2Char_haar, integral_su2Char_haar]
  norm_num

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The second moment of `re g` over a wave's angles is `1/4`**, from `mean_coeff_sq`. -/
theorem wave_moment_re_sq (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (angleMean lam fun θ => cos θ ^ 2) (𝓝[>] 1) (𝓝 (1 / 4)) := by
  have h1 := (mean_coeff_sq h hcone).const_mul (1 / 4 : ℝ)
  rw [mul_one] at h1
  refine h1.congr fun σ => ?_
  rw [angleMean, mul_div_assoc', ← tsum_mul_left]
  congr 1
  refine tsum_congr fun p => ?_
  rw [coneCoeff_eq_two_cos hcone p]
  ring

/-- **The same from `stMoment_two`** (`χ₂ = 4 cos² − 1` has mean `0`): the two theorems of the tree give one moment. -/
theorem wave_moment_re_sq' (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (fun σ => (angleMean lam (su2Char 2) σ + 1) / 4) (𝓝[>] 1) (𝓝 (1 / 4)) := by
  have h2 := ((stMoment_two h hcone).add_const 1).div_const 4
  simpa using h2

/-- A stand-in for the missing object of the join: a group whose Haar second moment of `re g` is the limit of the wave's prime
means. It does **not** ask that `G` contain a lift of the wave's Satake angles, so under the cone hypothesis it says exactly
`moment G = 1/4`, whatever the wave. Not a Sato–Tate group of the wave; not constructed in the tree. -/
def WaveAngleGroup (lam : ℕ → ℂ) (G : OAI.NumberTheory.BSD.RADCOM.QGroup) : Prop :=
  Tendsto (angleMean lam fun θ => cos θ ^ 2) (𝓝[>] 1) (𝓝 (OAI.NumberTheory.BSD.RADCOM.QGroup.moment G))

/-- **The second moments side by side.** For every wave under the cone hypothesis: (i) the mean of `(re g)² = cos²θ_p` over
the primes tends to `1/4`; (ii) that is the Sato–Tate Haar value; (iii) OpenAI: every infinite closed subgroup of `SU(2)` whose Haar
second moment is at most `1/4` is full; (iv) so any `WaveAngleGroup` of the wave is full, which is (iii) at equality
through uniqueness of limits and joins nothing more. -/
theorem second_moment_join (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (angleMean lam fun θ => cos θ ^ 2) (𝓝[>] 1) (𝓝 (1 / 4)) ∧
    (∫ θ in (0 : ℝ)..π, cos θ ^ 2 * haar θ) = 1 / 4 ∧
    (∀ (G : OAI.NumberTheory.BSD.RADCOM.QGroup) [Infinite G], OAI.NumberTheory.BSD.RADCOM.QGroup.moment G ≤ 1 / 4 → G.Full) ∧
    (∀ (G : OAI.NumberTheory.BSD.RADCOM.QGroup) [Infinite G], WaveAngleGroup lam G → G.Full) := by
  have hm := wave_moment_re_sq h hcone
  refine ⟨hm, haar_cos_sq, fun G _ hG => OAI.NumberTheory.BSD.RADCOM.QGroup.full_of_moment hG, fun G _ hG => ?_⟩
  have := tendsto_nhds_unique hG hm
  exact OAI.NumberTheory.BSD.RADCOM.QGroup.full_of_moment this.le

end RH.WaveDoors

#print axioms RH.WaveDoors.cos_sq_eq_char
#print axioms RH.WaveDoors.haar_cos_sq
#print axioms RH.WaveDoors.wave_moment_re_sq
#print axioms RH.WaveDoors.wave_moment_re_sq'
#print axioms RH.WaveDoors.second_moment_join
