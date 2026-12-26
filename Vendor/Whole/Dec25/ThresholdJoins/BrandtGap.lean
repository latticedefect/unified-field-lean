import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.Whole.Dec25.CircleBox.Shared
import Vendor.Whole.Dec25.Rank16Joins.GenusRatio

/-!
# The gap of the supersingular Hecke step as an energy inequality, and the law that a gap fixed per step leaves no continuum

Two joins.

**B1 (`brandt_energy_gap_every_level`).** At every prime level `p`, every place of `ℚ̄` over `p` and every prime `ℓ ≠ p`, with
no hypothesis, the supersingular Hecke step (the half-step family of `RH.FltInputs.ramanujan_every_level`, its integrality
inputs supplied by `RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional` / `…BetaC…`) satisfies the Poincaré inequality
`(√ℓ − 1)²/(ℓ + 1) · var u ≤ loss u` and the entropy-dissipation inequality
`(√ℓ − 1)²/(ℓ + 1) · var (log f) ≤ dissipation f`. The gap of the walk is an energy inequality: the Dirichlet energy (`loss`)
of any observable pays at least the gap times its spread, and the dissipation of any positive density is at least the gap
times the spread of its logarithm (a lower bound on the dissipation, not a rate of decay of the entropy). Used by name: `YangMills.HalfStepFamily.poincare_vendored`, `dissipation_ge_vendored`
(`Vendor/Nov17/LatticeClasses.lean:375, :381`), `RH.PictureJoins.nonempty_ssPlaces` (`WalkRatio.lean:213`). B1 is about ten
lines from those. Prior result: `RH.FltInputs.EsTower.lap_gap_of_eichler` (`Vendor/Whole/Dec23/FltInputs/EichlerTower.lean:98`)
is already the Poincaré half at `ℓ = 2` and every odd `p`, in the form `(ℓ + 1 − 2√ℓ) Σ xᵢ²/mᵢ ≤ xᵀ lap x` for `Σ x = 0`
(put `x = m·u`, and `HalfStepFamily.loss_mul` turns the right side into `(q + 1) loss u`). What B1 adds: every `ℓ ≠ p`, the
`var`/`loss` form, and the dissipation half (the level `p = 2` is covered too, but it has one supersingular place, where both
inequalities read `0 ≤ 0`). Thinness: `var u = Σ mᵢ uᵢ² − (Σ mᵢ uᵢ)²/Σ mᵢ` is **not**
normalised by the total mass; and at a level with only one supersingular place both sides of both inequalities are `0`.

**B2 (`gap_excludes_continuum`).** For ANY sequence of symmetric operators `T n` on real inner product spaces `H n`, each with
a positive top eigenvalue `λ n`, unit eigenvector `Ω n`, and one ratio `0 ≤ r < 1` on `(Ω n)^⊥` (the data of
`RH.TransferOperator.HasRatio`, normalised as `RH.TransferCluster.hasRatio_cluster` needs), for observables `φ n, ψ n` of norm
`≤ B` and spacings `s n > 0` tending to `0`: if the normalised correlations `⟪φ n, T n^k ψ n⟫/λ n^k` are continuous at time
`0` uniformly in `n`, the time of `k` steps being `k · s n`, then the connected correlation at time `0`,
`⟪φ n, ψ n⟫ − ⟪φ n, Ω n⟫⟪Ω n, ψ n⟫`, tends to `0`. Proof: `hasRatio_cluster` (`VacuumCluster.lean:83`) gives decay `r^k`,
dominated by `ρ^k = e^{−δk}` with `ρ = max r ½`, and `RH.GravityLaw.CircleBox.factorises_steps` (`CircleBox/Shared.lean:146`)
does the analysis. About twenty lines. `gap_excludes_continuum_of_hasRatio` is the same with `HasRatio` itself as input.

Read it as an **exclusion**: a gap fixed per lattice step and a limit in which time becomes continuous while something stays
correlated cannot both hold. The spacing `s n` is a free sequence: it is not derived from the operators, so nothing here says
the Brandt graphs or Yang–Mills lattices have, or lack, a continuum limit with a physical spacing. For `φ = ψ` the hypothesis
is equivalent to the conclusion (formalised in `BrandtGrowth.lean` as `uniformAtZero_of_connected`; the argument: the connected correlation at time `k` is at most
`r^k ‖φ − ⟪Ω, φ⟫ Ω‖²`, so if that tends to `0` the uniform-time bound holds for large `n`, and for the finitely many others
take `τ < s n`, which leaves only `k = 0`), so on the diagonal B2 is a characterisation of its hypothesis, not a construction.
The hypotheses can be met: take `φ n = ψ n = Ω n` (the vacuum), where every correlation is `1` at every time.

**B3, instances.** (a) `halfStep_excludes_continuum`: half-step families with the bound of Ramanujan at one `q > 1`, ratio
`2√q/(q + 1)` (`RH.PictureJoins.halfStepCLM_symm`, `halfStepCLM_vacuum`, `norm_vacuum`, `norm_halfStepCLM_le`, `r_lt_one`).
(b) `brandt_excludes_continuum`: the supersingular graphs along any sequence of primes `p n ≠ ℓ`, with no hypothesis, the
families chosen from `ramanujan_every_level`; the observables are quantified after the families. Nothing forces `p n → ∞`;
when it does, the number of vertices tends to infinity (`tendsto_card_ssPlaces`, `BrandtGrowth.lean`: at least `(p − 1)/12`
places, from the exact count `ModularCurve.card_eq_ssCountFormula_of_ssPlaces`). (c)
`rank16_excludes_continuum`: the rank-16 genus step `RH.Rank16Joins.F16` (`GenusRatio.lean:297`, `rank16_hasRatio`, the same
`HasRatio`), along any sequence of primes whose ratios `r16 (p n)` stay below one `r < 1` (a hypothesis: `r16 p` depends on
`p` and no uniform bound is proved; a constant sequence meets it). The rank-16 space is always `Fin 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThresholdJoins

open Filter Topology ModularCurve
open RH.TransferOperator (HasRatio)
open YangMills (HalfStepFamily)
open RH.PictureJoins

/-! ## B1. The energy gap at every prime level -/

/-- **B1. The supersingular Hecke step's gap as an energy inequality, at every prime level, with no hypothesis.** -/
theorem brandt_energy_gap_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      (∀ u, (Real.sqrt ((ℓ : ℕ) : ℝ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) * F.walk.var u ≤ F.walk.loss u) ∧
      (∀ f : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ, (∀ i, 0 < f i) →
        (Real.sqrt ((ℓ : ℕ) : ℝ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) * F.walk.var (fun i => Real.log (f i)) ≤
          F.walk.dissipation f) := by
  have := nonempty_ssPlaces p hp A hA
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  refine ⟨F, hq, hc, hm, fun u => ?_, fun f hf => ?_⟩
  · have h := F.poincare_vendored hR u
    rwa [hq] at h
  · have h := F.dissipation_ge_vendored hR f hf
    rwa [hq] at h

/-! ## B2. A gap fixed per step excludes a correlated continuum -/

/-- **B2. The general law.** Symmetric operators with one spectral ratio `r < 1`, bounded observables, spacings tending to `0`,
and correlations continuous at time `0` uniformly in `n`: the connected correlation at time `0` tends to `0`. -/
theorem gap_excludes_continuum {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    (T : ∀ n, H n →L[ℝ] H n) (hsym : ∀ n, (T n : H n →ₗ[ℝ] H n).IsSymmetric)
    (lam : ℕ → ℝ) (Ω : ∀ n, H n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hl : ∀ n, 0 < lam n) (hΩ : ∀ n, ‖Ω n‖ = 1) (hT : ∀ n, T n (Ω n) = lam n • Ω n)
    (hf : ∀ n (f : H n), inner ℝ (Ω n) f = 0 → ‖T n f‖ ≤ r * lam n * ‖f‖)
    (φ ψ : ∀ n, H n) {B : ℝ} (hφ : ∀ n, ‖φ n‖ ≤ B) (hψ : ∀ n, ‖ψ n‖ ≤ B)
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (HT : ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
      |inner ℝ (φ n) ((T n ^ k) (ψ n)) / lam n ^ k - inner ℝ (φ n) (ψ n)| ≤ η) :
    Tendsto (fun n => inner ℝ (φ n) (ψ n) - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (ψ n)) atTop (𝓝 0) := by
  set ρ : ℝ := max r (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have hρ1 : ρ < 1 := max_lt hr1 (by norm_num)
  have hδ : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ 0)
  have hdecay : ∀ (n k : ℕ), |inner ℝ (φ n) ((T n ^ k) (ψ n)) / lam n ^ k - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (ψ n)| ≤
      Real.exp (-(-Real.log ρ) * k) * (B * B) := by
    intro n k
    have h1 := RH.TransferCluster.hasRatio_cluster (hsym n) (hl n) hr0 (hΩ n) (hT n) (hf n) (φ n) (ψ n) k
    have h2 : Real.exp (-(-Real.log ρ) * k) = ρ ^ k := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ0]
    rw [h2]
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ hr0 (le_max_left _ _) k)
      (mul_le_mul (hφ n) (hψ n) (norm_nonneg _) hB) (by positivity) (by positivity)
  have key := RH.GravityLaw.CircleBox.factorises_steps
    (C := fun n k => inner ℝ (φ n) ((T n ^ k) (ψ n)) / lam n ^ k)
    (m := fun n => inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (ψ n)) hδ hdecay hs0 hs (fun η hη => by
      obtain ⟨τ, hτ, h⟩ := HT η hη
      refine ⟨τ, hτ, fun n k hk => ?_⟩
      simp only [pow_zero, one_apply_eq_self, div_one]
      exact h n k hk)
  refine key.congr fun n => ?_
  simp only [pow_zero, one_apply_eq_self, div_one]

/-- **B2 with `HasRatio` as the input.** For symmetric operators that all have `HasRatio (T n) r` with one `r < 1`, there are
top eigenpairs `(λ n, Ω n)` such that every bounded pair of observables whose normalised correlations are continuous at time
`0` uniformly in `n`, along spacings `s n → 0`, has connected correlation at time `0` tending to `0`. -/
theorem gap_excludes_continuum_of_hasRatio {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)]
    (T : ∀ n, H n →L[ℝ] H n) (hsym : ∀ n, (T n : H n →ₗ[ℝ] H n).IsSymmetric) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hR : ∀ n, HasRatio (T n) r) :
    ∃ (lam : ℕ → ℝ) (Ω : ∀ n, H n), (∀ n, 0 < lam n ∧ ‖Ω n‖ = 1 ∧ T n (Ω n) = lam n • Ω n) ∧
      ∀ (φ ψ : ∀ n, H n) (B : ℝ) (s : ℕ → ℝ), (∀ n, ‖φ n‖ ≤ B) → (∀ n, ‖ψ n‖ ≤ B) → (∀ n, 0 < s n) →
        Tendsto s atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
          |inner ℝ (φ n) ((T n ^ k) (ψ n)) / lam n ^ k - inner ℝ (φ n) (ψ n)| ≤ η) →
        Tendsto (fun n => inner ℝ (φ n) (ψ n) - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (ψ n)) atTop (𝓝 0) := by
  choose lam Ω hl hΩ hT hf using hR
  exact ⟨lam, Ω, fun n => ⟨hl n, hΩ n, hT n⟩, fun φ ψ B s hφ hψ hs0 hs HT =>
    gap_excludes_continuum T hsym lam Ω hr0 hr1 hl hΩ hT hf φ ψ hφ hψ s hs0 hs HT⟩

/-! ## B3. Instances -/

/-- **B3(a). Half-step families with the bound of Ramanujan at one `q > 1`.** The vacuum is the constant observable, with
eigenvalue `1`, and the ratio is `2√q/(q + 1) < 1`. -/
theorem halfStep_excludes_continuum {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] (F : ∀ n, HalfStepFamily (ι n)) (hR : ∀ n, (F n).Ramanujan) {q : ℕ}
    (hq : ∀ n, (F n).q = q) (hq1 : 1 < q)
    (φ ψ : ∀ n, EuclideanSpace ℝ (ι n)) {B : ℝ} (hφ : ∀ n, ‖φ n‖ ≤ B) (hψ : ∀ n, ‖ψ n‖ ≤ B)
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (HT : ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
      |inner ℝ (φ n) ((halfStepCLM (F n) ^ k) (ψ n)) - inner ℝ (φ n) (ψ n)| ≤ η) :
    Tendsto (fun n => inner ℝ (φ n) (ψ n) - inner ℝ (φ n) (vacuum (F n)) * inner ℝ (vacuum (F n)) (ψ n))
      atTop (𝓝 0) := by
  have hr : ∀ n, (F n).r = 2 * Real.sqrt q / ((q : ℝ) + 1) := fun n => by rw [HalfStepFamily.r, hq n]
  have hr0 : 0 ≤ 2 * Real.sqrt q / ((q : ℝ) + 1) := by positivity
  have hr1 : 2 * Real.sqrt q / ((q : ℝ) + 1) < 1 := hr 0 ▸ r_lt_one (F 0) (by rw [hq 0]; exact hq1)
  refine gap_excludes_continuum (fun n => halfStepCLM (F n)) (fun n => halfStepCLM_symm (F n)) (fun _ => 1)
    (fun n => vacuum (F n)) hr0 hr1 (fun _ => one_pos) (fun n => norm_vacuum (F n))
    (fun n => by rw [halfStepCLM_vacuum, one_smul]) (fun n f hf => ?_) φ ψ hφ hψ s hs0 hs (fun η hη => ?_)
  · rw [mul_one, ← hr n]
    exact norm_halfStepCLM_le (F n) (hR n) f hf
  · obtain ⟨τ, hτ, h⟩ := HT η hη
    exact ⟨τ, hτ, fun n k hk => by simpa only [one_pow, div_one] using h n k hk⟩

/-- **B3(b). The supersingular graphs along any sequence of prime levels, with no hypothesis.** For primes `p n`, places
`A n` of `ℚ̄` over them and one prime `ℓ` different from every `p n`, there are the supersingular Hecke families (norm `ℓ`,
counts the transposed Hecke matrix, masses the inverse widths) such that every bounded pair of observables, uniformly
continuous at time `0` along spacings `s n → 0`, has connected correlation at time `0` tending to `0`. -/
theorem brandt_excludes_continuum (p : ℕ → ℕ) (hp : ∀ n, (p n).Prime)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ n, (A n).LiesOverPrime (p n))
    [∀ n, DecidableEq (IsLocalRing.ResidueField (A n))]
    [∀ n, Fintype ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n)))]
    [∀ n, DecidableEq ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n)))]
    (ℓ : Nat.Primes) (hℓp : ∀ n, (ℓ : ℕ) ≠ p n) [NeZero (ℓ : ℕ)] :
    ∃ F : ∀ n, HalfStepFamily ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n))),
      (∀ n, (F n).q = ℓ ∧ (∀ i j, ((F n).count i j : ℤ) = ssHeckeMatrixC (p n) (IsLocalRing.ResidueField (A n)) 1 ℓ
          (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
          (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
        (∀ i, (F n).mass i = 1 / (placeWidthChar (p n) 1 i.1 : ℝ))) ∧
      ∀ (φ ψ : ∀ n, EuclideanSpace ℝ ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n)))) (B : ℝ) (s : ℕ → ℝ),
        (∀ n, ‖φ n‖ ≤ B) → (∀ n, ‖ψ n‖ ≤ B) → (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
          |inner ℝ (φ n) ((halfStepCLM (F n) ^ k) (ψ n)) - inner ℝ (φ n) (ψ n)| ≤ η) →
        Tendsto (fun n => inner ℝ (φ n) (ψ n) - inner ℝ (φ n) (vacuum (F n)) * inner ℝ (vacuum (F n)) (ψ n))
          atTop (𝓝 0) := by
  have hne : ∀ n, Nonempty ↥(ssPlaces (p n) 1 (IsLocalRing.ResidueField (A n))) :=
    fun n => nonempty_ssPlaces (p n) (hp n) (A n) (hA n)
  choose F hq hc hm hR using fun n => RH.FltInputs.ramanujan_every_level (p n) (hp n) (A n) (hA n) ℓ (hℓp n)
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  exact ⟨F, fun n => ⟨hq n, hc n, hm n⟩, fun φ ψ B s hφ hψ hs0 hs HT =>
    halfStep_excludes_continuum F hR hq ℓ.2.one_lt φ ψ hφ hψ s hs0 hs HT⟩

/-- **B3(c). The rank-16 genus step** (`E8 ⊕ E8`, `D16⁺`, `RH.Rank16Joins.F16`) along any sequence of primes whose ratios
`r16 (p n)` stay below one `r < 1`. The hypothesis on the ratios is what this proof uses (no claim that the statement fails without it): `rank16_hasRatio` gives `r16 p < 1` at each
prime, not uniformly. -/
theorem rank16_excludes_continuum (p : ℕ → ℕ) (hp : ∀ n, (p n).Prime) {r : ℝ} (hr1 : r < 1)
    (hpr : ∀ n, RH.Rank16Joins.r16 (p n) ≤ r) :
    ∃ (lam : ℕ → ℝ) (Ω : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ n, 0 < lam n ∧ ‖Ω n‖ = 1 ∧ halfStepCLM (RH.Rank16Joins.F16 (hp n)) (Ω n) = lam n • Ω n) ∧
      ∀ (φ ψ : ℕ → EuclideanSpace ℝ (Fin 2)) (B : ℝ) (s : ℕ → ℝ), (∀ n, ‖φ n‖ ≤ B) → (∀ n, ‖ψ n‖ ≤ B) →
        (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
          |inner ℝ (φ n) ((halfStepCLM (RH.Rank16Joins.F16 (hp n)) ^ k) (ψ n)) / lam n ^ k -
            inner ℝ (φ n) (ψ n)| ≤ η) →
        Tendsto (fun n => inner ℝ (φ n) (ψ n) - inner ℝ (φ n) (Ω n) * inner ℝ (Ω n) (ψ n)) atTop (𝓝 0) :=
  gap_excludes_continuum_of_hasRatio (H := fun _ => EuclideanSpace ℝ (Fin 2))
    (fun n => halfStepCLM (RH.Rank16Joins.F16 (hp n))) (fun _ => halfStepCLM_symm _)
    (((RH.Rank16Joins.rank16_hasRatio (hp 0)).2.1).trans (hpr 0)) hr1
    (fun n => (RH.Rank16Joins.rank16_hasRatio (hp n)).1.mono (hpr n))

end RH.ThresholdJoins

#print axioms RH.ThresholdJoins.brandt_energy_gap_every_level
#print axioms RH.ThresholdJoins.gap_excludes_continuum
#print axioms RH.ThresholdJoins.gap_excludes_continuum_of_hasRatio
#print axioms RH.ThresholdJoins.halfStep_excludes_continuum
#print axioms RH.ThresholdJoins.brandt_excludes_continuum
#print axioms RH.ThresholdJoins.rank16_excludes_continuum
