import Vendor.Whole.Dec24.DensityFunctional.Rank
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOneFull
import Vendor.Whole.Dec20.BsdRank.RankEquality
import Vendor.Whole.Nov20.AlpoFormalism.TailsLandau

/-!
# The rank of a Big Bang wave and of an elliptic curve, on the densities

Tom, 2026-12-24: "now do rank as the integral of the density". `Rank.lean` proves that the order of vanishing at the centre is minus the
residue of the excess of the densities. Here it is joined to the two ranks the tree has: the central zero of an odd Hecke wave
(`RH.BilliardBound.HeckeWave.lambda_one`) and the Mordell–Weil rank of an elliptic curve under the rank statement of Birch and
Swinnerton-Dyer (`RH.BsdRank.order_eq_rank`).

**A presentation by densities.** `Presentation L c G`: on the real points `σ + ½`, `σ > 1`, `L = G · ∏_p (1 − c_p p^{−σ} + p^{−2σ})⁻¹`
with `|c_p| ≤ 2`, `G` meromorphic on the plane, analytic and nonzero at the centre `1`. `G` holds what is not a density: the factor at
infinity, and the primes whose factor is not of this shape.
* **`Presentation.residue`**: if `L` is meromorphic of order `n` at `1`, every continuation `E` of the excess of the densities has
  `(u − 1) E(u) → −n`. It is `rank_residue` at the centre `1`.

**The waves.** `waveRank ψ` is the order at `w = 1` of the completed `L`-function `Λ = mellin (gx ψ)`; `waveCoeff lam p = Re λ_p/√p`.
* `waveRank_spec`: it is at least `1`, since `Λ(1) = 0` and `Λ` is entire and not zero (`exists_lambda_ne`).
* `wave_presentation`: inside the light cone at every prime, `Λ` is presented by the wave's densities, with
  `G(w) = 4πi C₁ (2π)^{−(w+½)} 2^{w−½} Γ((w+½+ν)/2) Γ((w+½−ν)/2)` (`HeckeWave.euler_one`, `besselMellin_mul_recG`).
* **`wave_rank_residue`**: the excess of the wave's densities has a continuation, and every continuation `E` has
  `(w − 1) E(w) → −waveRank ψ`. `excess_waveCoeff`: the excess is `∑_p log p · (ρ_p(0) − 1)` on the densities of `HohenbergKohn.lean`.

**The elliptic curves.** For `y² = x³ + Ax + B` over `ℚ`, with `RH.BsdRank.WeakBSD` as the named hypothesis:
* **`rank_eq_residue`**: for every meromorphic continuation `L` of the `L`-series, `(s − 1) L′(s)/L(s) → rank A B` at `s = 1`.
* **`rank_density`**: if `L` has a presentation by densities, every continuation `E` of their excess has
  `(s − 1) E(s) → −rank A B`: the Mordell–Weil rank is minus the residue at the centre of `∑_p log p · (density at the photon's
  angle − 1)`.

What is a reading and what is not. The light cone at every prime is a hypothesis of the wave theorems, as in `HohenbergKohn.lean`.
`WeakBSD` is a hypothesis of the elliptic curve theorems; it is proved in OpenAI's Lean, not in this tree. Not here: a `Presentation` for an
elliptic curve. It asks for Hasse's bound at the good primes and for the product of Mathlib's `WeierstrassCurve.LSeries` over the primes as an
analytic statement, with the bad primes in `G`; I did not find either in the tree (searched `LSeries` and `eulerProduct` in
`Vendor/Whole/Dec20/BsdRank`, `Vendor/Whole/Dec19/MordellWeil` and `Ports/OpenaiErh/OAI/NumberTheory/BSD`). Not here either: that the order of a
wave at the centre is odd, and Tom's measured law with the first moment alone, whose residue differs by the pole of the squares.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Filter Topology

/-! ## 1. A presentation by densities -/

/-- **`L` is presented by densities**: on the real points `σ + ½`, `σ > 1`, it is `G` times the tempered Euler product of `c`, with `G`
meromorphic, and analytic and nonzero at the centre `1`. -/
structure Presentation (L : ℂ → ℂ) (c : Nat.Primes → ℝ) (G : ℂ → ℂ) : Prop where
  tempered : ∀ p, |c p| ≤ 2
  mero : Meromorphic G
  diffL : ∀ σ : ℝ, 1 < σ → DifferentiableAt ℂ L ((σ + 1 / 2 : ℝ) : ℂ)
  diffG : ∀ σ : ℝ, 1 < σ → DifferentiableAt ℂ G ((σ + 1 / 2 : ℝ) : ℂ)
  ne : ∀ σ : ℝ, 1 < σ → G ((σ + 1 / 2 : ℝ) : ℂ) ≠ 0
  eq : ∀ σ : ℝ, 1 < σ → L ((σ + 1 / 2 : ℝ) : ℂ) = G ((σ + 1 / 2 : ℝ) : ℂ) * Complex.exp ((logL c σ : ℝ) : ℂ)
  centre : AnalyticAt ℂ G 1
  centre_ne : G 1 ≠ 0

/-- **The order at the centre is minus the residue of the excess of the densities.** -/
theorem Presentation.residue {L G : ℂ → ℂ} {c : Nat.Primes → ℝ} (hP : Presentation L c G) (hL : Meromorphic L) {n : ℤ}
    (hn : meromorphicOrderAt L 1 = n) :
    Continues c 1 (1 / 2) (fun u => logDeriv G u - logDeriv L u) ∧
      ∀ E : ℂ → ℂ, Continues c 1 (1 / 2) E → Tendsto (fun u => (u - 1) * E u) (𝓝[≠] 1) (𝓝 (-(n : ℂ))) :=
  rank_residue hP.tempered le_rfl hL hP.mero hP.diffL hP.diffG hP.ne hP.eq hP.centre hP.centre_ne hn

/-! ## 2. The Big Bang waves -/

section Wave

open RH.BilliardBound RH.GravityLaw.WaveRamanujan

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The coefficients of a wave at the primes, `c_p = Re λ_p/√p`. -/
def waveCoeff (lam : ℕ → ℂ) : Nat.Primes → ℝ := fun p => (lam (p : ℕ)).re / √((p : ℕ) : ℝ)

/-- **The rank of a wave**: the order of its completed `L`-function at the centre `w = 1`. -/
def waveRank (ψ : ℂ → ℂ) : ℕ := analyticOrderNatAt (mellin (gx ψ)) 1

/-- The factor at infinity of a wave: `4πi C₁ (2π)^{−(w+½)} 2^{w−½} Γ((w+½+ν)/2) Γ((w+½−ν)/2)`. -/
def waveG (C₁ ν : ℂ) (w : ℂ) : ℂ :=
  4 * Real.pi * Complex.I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) * (2 : ℂ) ^ (w + 1 / 2 - 1) / recG ν w

/-- The excess of a wave's coefficients is the excess of its densities at the photon's angle over the uniform density. -/
theorem excess_waveCoeff (lam : ℕ → ℂ) (σ : ℝ) :
    excess (waveCoeff lam) σ = ∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) * (density lam σ (p : ℕ) 0 - 1) :=
  tsum_congr fun p => by rw [density_zero]; rfl

/-- **The rank of a wave is at least one**, and it is the meromorphic order of `Λ` at `1`. -/
theorem waveRank_spec (h : HeckeWave ψ s lam) :
    meromorphicOrderAt (mellin (gx ψ)) 1 = ((waveRank ψ : ℕ) : ℤ) ∧ 1 ≤ waveRank ψ := by
  have hent : Differentiable ℂ (mellin (gx ψ)) := (wave_L_inputs h).1
  obtain ⟨w₀, hw₀⟩ := exists_lambda_ne h
  have hfin : analyticOrderAt (mellin (gx ψ)) 1 ≠ ⊤ := RH.TailsLandau.analyticOrderAt_ne_top_of_entire hent hw₀ 1
  have han : AnalyticAt ℂ (mellin (gx ψ)) 1 := hent.analyticAt 1
  have hcast : analyticOrderAt (mellin (gx ψ)) 1 = ((waveRank ψ : ℕ) : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  refine ⟨?_, ?_⟩
  · rw [han.meromorphicOrderAt_eq, hcast]
    rfl
  · by_contra hlt
    have h0 : waveRank ψ = 0 := by omega
    rw [h0, Nat.cast_zero] at hcast
    rcases analyticOrderAt_eq_zero.1 hcast with h1 | h1
    · exact h1 han
    · exact h1 h.lambda_one

/-- **A wave inside the light cone is presented by its densities.** -/
theorem wave_presentation (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    ∃ C₁ : ℂ, C₁ ≠ 0 ∧ Presentation (mellin (gx ψ)) (waveCoeff lam) (waveG C₁ (s - 1 / 2)) := by
  obtain ⟨C₁, b, hC1, -, -, -, hbp, -, hprod, hmel⟩ := h.euler_one
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hc : ∀ p : Nat.Primes, |waveCoeff lam p| ≤ 2 := fun p =>
    RH.PrimeLayer.coeff_le_two (by exact_mod_cast p.2.pos) (hcone p p.2)
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hN : Differentiable ℂ fun w : ℂ =>
      4 * Real.pi * Complex.I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) * (2 : ℂ) ^ (w + 1 / 2 - 1) := by
    intro w
    have h1 : DifferentiableAt ℂ (fun w : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2))) w :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (w + 1 / 2 - 1)) w :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    exact ((differentiableAt_const _).mul h1).mul h2
  have hN0 : ∀ w : ℂ,
      4 * Real.pi * Complex.I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) * (2 : ℂ) ^ (w + 1 / 2 - 1) ≠ 0 := by
    intro w
    have h4 : (4 : ℂ) * Real.pi * Complex.I * C₁ ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) hC1
      exact_mod_cast Real.pi_ne_zero
    have hP : ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 => hpi h0.1
    have hT : (2 : ℂ) ^ (w + 1 / 2 - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 => two_ne_zero h0.1
    exact mul_ne_zero (mul_ne_zero h4 hP) hT
  have hR := recG_differentiable (s - 1 / 2)
  have hR0 : ∀ w : ℂ, -1 / 2 < w.re → recG (s - 1 / 2) w ≠ 0 := fun w hw => by
    obtain ⟨g1, g2⟩ := gamma_arg_ne hν hw
    unfold recG
    exact mul_ne_zero (inv_ne_zero g1) (inv_ne_zero g2)
  have hre : ∀ σ : ℝ, 1 < σ → 3 / 2 < (((σ + 1 / 2 : ℝ) : ℂ)).re := fun σ hσ => by
    rw [Complex.ofReal_re]
    linarith
  have hone : -1 / 2 < (1 : ℂ).re := by
    rw [Complex.one_re]
    norm_num
  refine ⟨C₁, hC1, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ((hN.analyticAt x).meromorphicAt).div ((hR.analyticAt x).meromorphicAt)
  · exact fun σ _ => (wave_L_inputs h).1 _
  · exact fun σ hσ => (hN _).div (hR _) (hR0 _ (by linarith [hre σ hσ]))
  · exact fun σ hσ => div_ne_zero (hN0 _) (hR0 _ (by linarith [hre σ hσ]))
  · intro σ hσ
    have hw := hre σ hσ
    have hw' : -1 / 2 < (((σ + 1 / 2 : ℝ) : ℂ)).re := by linarith
    have hr0 := hR0 _ hw'
    have hprodσ : HasProd (fun p : Nat.Primes =>
        (1 - (((lam (p : ℕ)).re / √((p : ℕ) : ℝ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) +
          (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹) (∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ))) := by
      refine (hprod σ (by simpa using hσ)).congr_fun fun p => ?_
      have hl : (((lam (p : ℕ)).re : ℝ) : ℂ) = lam (p : ℕ) := Complex.ext rfl (by simp [h.lam_real p.2])
      rw [hbp p p.2, ← hl]
      push_cast; rfl
    have hL : ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) = Complex.exp ((logL (waveCoeff lam) σ : ℝ) : ℂ) :=
      euler_eq_exp_logL hc hσ hprodσ
    rw [hmel _ hw, ← hL, show ((σ + 1 / 2 : ℝ) : ℂ) - 1 / 2 = (σ : ℂ) by push_cast; ring]
    unfold waveG
    rw [← besselMellin_mul_recG hν hw', mul_div_assoc, mul_div_cancel_right₀ _ hr0]
  · exact (hN.analyticAt 1).div (hR.analyticAt 1) (hR0 1 hone)
  · exact div_ne_zero (hN0 1) (hR0 1 hone)

/-- **The rank of a wave is minus the residue of the excess of its densities.** For an odd Hecke wave inside the light cone at every
prime, the excess `∑_p log p · (ρ_p(0) − 1)` has a continuation to the plane, and every continuation `E` has `(w − 1) E(w) → −waveRank ψ`
at the centre. -/
theorem wave_rank_residue (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    (∃ E : ℂ → ℂ, Continues (waveCoeff lam) 1 (1 / 2) E) ∧
      ∀ E : ℂ → ℂ, Continues (waveCoeff lam) 1 (1 / 2) E →
        Tendsto (fun w => (w - 1) * E w) (𝓝[≠] 1) (𝓝 (-(waveRank ψ : ℂ))) := by
  obtain ⟨C₁, -, hP⟩ := wave_presentation h hcone
  have hent : Differentiable ℂ (mellin (gx ψ)) := (wave_L_inputs h).1
  have hm : Meromorphic (mellin (gx ψ)) := fun x => (hent.analyticAt x).meromorphicAt
  obtain ⟨hE, hlim⟩ := hP.residue hm (waveRank_spec h).1
  refine ⟨⟨_, hE⟩, fun E hEc => ?_⟩
  have h5 := hlim E hEc
  rwa [Int.cast_natCast] at h5

end Wave

/-! ## 3. The elliptic curves -/

section Elliptic

open WeierstrassCurve Alpoge.Corollaries RH.MordellWeil RH.BsdRank

variable {A B : ℤ}

/-- **The Mordell–Weil rank is the residue of the logarithmic derivative at the centre.** Under `WeakBSD`, for every meromorphic
continuation `L` of the `L`-series of `y² = x³ + Ax + B`, `(s − 1) L′(s)/L(s) → rank A B` at `s = 1`. -/
theorem rank_eq_residue (hBSD : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    Tendsto (fun s => (s - 1) * logDeriv L s) (𝓝[≠] 1) (𝓝 ((rank A B : ℕ) : ℂ)) := by
  have h := tendsto_sub_mul_logDeriv_of_order (hL.1 1) (order_eq_rank hBSD hL)
  rwa [Int.cast_natCast] at h

/-- **The Mordell–Weil rank is minus the residue of the excess of the densities.** Under `WeakBSD`, if a continuation `L` of the
`L`-series of `y² = x³ + Ax + B` is presented by densities, every continuation `E` of their excess has `(s − 1) E(s) → −rank A B` at
`s = 1`. -/
theorem rank_density (hBSD : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) {c : Nat.Primes → ℝ} {G : ℂ → ℂ} (hP : Presentation L c G) :
    Continues c 1 (1 / 2) (fun u => logDeriv G u - logDeriv L u) ∧
      ∀ E : ℂ → ℂ, Continues c 1 (1 / 2) E →
        Tendsto (fun s => (s - 1) * E s) (𝓝[≠] 1) (𝓝 (-((rank A B : ℕ) : ℂ))) := by
  obtain ⟨hE, hlim⟩ := hP.residue hL.1 (order_eq_rank hBSD hL)
  refine ⟨hE, fun E hEc => ?_⟩
  have h5 := hlim E hEc
  rwa [Int.cast_natCast] at h5

end Elliptic

end RH.DensityFunctional
