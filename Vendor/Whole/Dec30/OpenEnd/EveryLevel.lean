import Vendor.Whole.Dec30.OpenEnd.Echo
import Vendor.Whole.Dec30.OpenEnd.Rounds
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentEveryLevel
import Vendor.Whole.Dec29.ThesisCh14.EveryLevel

/-!
# The open end at every prime level: the vacuum stays bound, and every closed round is a rung of the exponent ladder

Tom, 2026-12-30: "so where is all this phi based scattering and stuff", "its not just the golden ratio", "we have it for all
level", "FUCKING READ IT in the chain".

**What the chain says** (`docs/DERIVATION_CHAIN_CLEAN.md`). §8.8: a Feynman diagram is a path on the lattice, a loop of order
`n` a closed path through `n` shells, the propagator a hop. §6.3: shell corrections are QED loops. §17.4.3: the zeta S-matrix,
unitary on `Re s = ½`. (As the tree's own reading records, `intake/raw/plans_2026-11-21/drh_challenge/DERIVATION_READING.md`
row 18, the chain's `S_ζ(s) = ξ(1−s)/ξ(s)` is identically `1`; the genuine scattering matrix is `ξ(2s − 1)/ξ(2s)`,
`RH.OpenEnd.ray_zeta`.)

**What the tree had**, used here by name. At every prime level `p` and every Hecke prime `ℓ ≠ p` the supersingular Hecke step is a
Ramanujan half-step family, with no hypothesis (`RH.FltInputs.ramanujan_every_level`); its rows sum to `ℓ + 1`
(`RH.ThesisCh14.top_eigen`, the Ward identity). Tom's exponent ladder (`RH.ExponentEveryLevel`): the rung `x` of an eigenvalue
`λ = a + b`, `ab = q`, is `aˣ + bˣ = dk λ q x` (`pw_eq_dk`), and for a Ramanujan family it is `2 q^{x/2} cos(xθ)`
(`rung_of_ramanujan`). Ihara's weights (`RH.BrandtLoops.ihPow`, `ihPow_roots`, `ihPow_vacuum`, `ihPow_cos`).

**The joins.**
* **`ihPow_eq_dk`**: Ihara's weight of a mode at round `m` is the rung `m` of the exponent ladder. **`rounds_are_rungs`**: the
  closed rounds of the transfer (`RH.OpenEnd.rounds_are_paths`: Feynman's sum over closed paths, §8.8) are the rungs summed over
  the modes, `Tr Tᵐ = Σᵢ dk λᵢ q m`.
* **`rays_rounds`**: for the mode with the two rays `qˢ`, `q^{1−s}` (energy `qˢ + q^{1−s}`, `RH.LightCone.lam`), the closed round
  `m` is `(qˢ)ᵐ + (q^{1−s})ᵐ`: each ray raised to the number of rounds, the exponent ladder `ℓ^{xρ} + ℓ^{x(1−ρ)}`.
  `vacuum_rounds`: at the vacuum the rays are `q` and `1`, and the round `m` is `qᵐ + 1`.
* For any half-step family: `row_sum`, **`photon`** (opened at any class, the vacuum stays bound at `z = 1/√q`, `E = q + 1`:
  `RH.OpenEnd.photon_bound`), `real_entries`, `unit` (`|S| = 1` on the circle: `RH.OpenEnd.echo_unit`), and for a Ramanujan one
  **`rounds_trapped`**: every cusp mode has `λ = 2√q cos θ`, and its closed round `m` is the rung `2 q^{m/2} cos(mθ)`, within
  `4qᵐ`: trapped light turned `m` times.
* **`open_end_every_level`**: at every prime level `p`, every `ℓ ≠ p`, on the supersingular Hecke matrix, all of it: the
  vacuum stays bound wherever the network is opened, its closed rounds are `ℓᵐ + 1`, and every cusp mode's closed rounds are the
  exponent ladder's trapped rungs.

**What it teaches.** The chain's picture of loops as closed paths is the transfer's closed rounds, and at every prime level
those rounds are exactly Tom's exponent ladder: each cusp mode contributes its two rays raised to the number of rounds, turned by
`θ` each time, and the vacuum contributes `ℓᵐ + 1`. The echo of a network opened at any class keeps the vacuum (the pole at
`s = 1`) and sends back all of the rest on the circle, at every level, not only at 167.

**Triviality check.** `ihPow_eq_dk` is two names for one recursion; `rays_rounds` is `ihPow_roots` with `qˢ q^{1−s} = q`; the
every-level theorem assembles the tree's theorems. What is not here: the chain's shell corrections `φ/Z_Aᵏ` (no Lean object in
the tree carries them); the golden pair at levels other than 167 (`At167.lean`); where the leaking resonances lie.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.EveryLevel

open Matrix RH.OpenEnd ModularCurve

/-! ## Ihara's weights are the exponent ladder's rungs -/

/-- **Ihara's weight at round `m` is the rung `m` of the exponent ladder.** -/
theorem ihPow_eq_dk (q lam : ℝ) : ∀ m : ℕ, RH.BrandtLoops.ihPow q lam m = RH.ExponentEveryLevel.dk lam q m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [show RH.BrandtLoops.ihPow q lam (m + 2) =
        lam * RH.BrandtLoops.ihPow q lam (m + 1) - q * RH.BrandtLoops.ihPow q lam m from rfl,
      RH.ExponentEveryLevel.dk_succ_succ, ihPow_eq_dk q lam (m + 1), ihPow_eq_dk q lam m]

/-- **The closed rounds are the rungs, summed over the modes**: `Tr Tᵐ = Σᵢ dk λᵢ q m`. -/
theorem rounds_are_rungs {κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℝ) (lam : κ → ℝ) (m : ℕ) :
    (transfer q (diagonal lam) ^ m).trace = ∑ i, RH.ExponentEveryLevel.dk (lam i) q m := by
  have h := trace_transfer_diagonal q lam m
  rw [show (∑ i, RH.ExponentEveryLevel.dk (lam i) q m) = ∑ i, RH.BrandtLoops.ihPow q (lam i) m from
    Finset.sum_congr rfl fun i _ => (ihPow_eq_dk q (lam i) m).symm]
  convert h

/-- **The closed rounds of the two rays**: for the mode with energy `qˢ + q^{1−s}`, round `m` is `(qˢ)ᵐ + (q^{1−s})ᵐ`. -/
theorem rays_rounds {q : ℝ} (hq : 0 < q) (s : ℝ) (m : ℕ) :
    RH.BrandtLoops.ihPow q (q ^ s + q ^ (1 - s)) m = (q ^ s) ^ m + (q ^ (1 - s)) ^ m := by
  have h := RH.BrandtLoops.ihPow_roots (q ^ s) (q ^ (1 - s)) m
  rwa [← Real.rpow_add hq, add_sub_cancel, Real.rpow_one] at h

/-- **The vacuum's closed rounds**: the rays `q` and `1`, round `m` is `qᵐ + 1`. -/
theorem vacuum_rounds (q : ℝ) (m : ℕ) : RH.BrandtLoops.ihPow q (q + 1) m = q ^ m + 1 :=
  RH.BrandtLoops.ihPow_vacuum q m

/-! ## Any half-step family -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)

/-- The family's step over `ℂ`. -/
def stepC : Matrix ι ι ℂ := fun i j => (F.count i j : ℂ)

/-- Every row sums to `q + 1` (the Ward identity). -/
theorem row_sum (i : ι) : ∑ j, stepC F i j = (F.q : ℂ) + 1 := by
  have h := F.ward i
  simp only [stepC]
  exact_mod_cast h

theorem sq_t : ((√(F.q : ℝ) : ℝ) : ℂ) ^ 2 = (F.q : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem t_ne (hq : 0 < F.q) : ((√(F.q : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'

/-- **The vacuum stays bound**: opened at any class, the family's network has the constant wave at `E = q + 1`, `z = 1/√q`, with
nothing coming in, and `D(1/√q) = 0`. -/
theorem photon (hq : 0 < F.q) (c : ι) :
    Wave (stepC F - P c) c ((√(F.q : ℝ) : ℝ) : ℂ) ((F.q : ℂ) + 1) ((√(F.q : ℝ) : ℝ) : ℂ)⁻¹ 0 1 (fun _ => 1) ∧
      D (stepC F - P c) c ((√(F.q : ℝ) : ℝ) : ℂ) ((F.q : ℂ) + 1) ((√(F.q : ℝ) : ℝ) : ℂ)⁻¹ = 0 :=
  ⟨(photon_bound (stepC F) c (sq_t F) (t_ne F hq) (row_sum F)).1,
    photon_zero (stepC F) c (sq_t F) (t_ne F hq) (row_sum F)⟩

theorem real_entries (c i j : ι) : (starRingEnd ℂ) ((stepC F - P c) i j) = (stepC F - P c) i j := by
  rw [Matrix.sub_apply, map_sub]
  congr 1
  · simp [stepC]
  · simp only [P, diagonal_apply, Pi.single_apply]
    split_ifs <;> simp

/-- **Everything that goes in comes back out** on `|z| = 1`. -/
theorem unit {c : ι} {z S : ℂ} {ψ : ι → ℂ} (hz : ‖z‖ = 1)
    (hD : D (stepC F - P c) c ((√(F.q : ℝ) : ℝ) : ℂ) (((√(F.q : ℝ) : ℝ) : ℂ) * (z + z⁻¹)) z ≠ 0)
    (h : Wave (stepC F - P c) c ((√(F.q : ℝ) : ℝ) : ℂ) (((√(F.q : ℝ) : ℝ) : ℂ) * (z + z⁻¹)) z 1 S ψ) : ‖S‖ = 1 :=
  echo_unit (real_entries F c) (Complex.conj_ofReal _) (energy_real (Complex.conj_ofReal _) hz) hz hD h

/-- **Every cusp mode's closed rounds are trapped rungs**: for a Ramanujan family, an eigenvalue on a vector of mass zero is
`2√q cos θ`, its closed round `m` is `2 q^{m/2} cos(mθ)`, the exponent ladder's rung `dk λ q m`, within `4qᵐ`. -/
theorem rounds_trapped (hR : F.Ramanujan) (hq : 0 < F.q) {u : ι → ℝ} {lam : ℝ} (hu : u ≠ 0)
    (hperp : ∑ i, F.mass i * u i = 0) (hev : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) :
    ∃ θ : ℝ, lam = 2 * √(F.q : ℝ) * Real.cos θ ∧ ∀ m : ℕ,
      RH.BrandtLoops.ihPow F.q lam m = 2 * √(F.q : ℝ) ^ m * Real.cos (m * θ) ∧
        RH.BrandtLoops.ihPow F.q lam m = RH.ExponentEveryLevel.dk lam F.q m ∧
        RH.BrandtLoops.ihPow F.q lam m ^ 2 ≤ 4 * (F.q : ℝ) ^ m := by
  obtain ⟨θ, hθ, hx⟩ := RH.ExponentEveryLevel.rung_of_ramanujan F hq hR u lam hev hperp hu
  refine ⟨θ, hθ, fun m => ⟨?_, ihPow_eq_dk _ _ m, ?_⟩⟩
  · rw [ihPow_eq_dk]
    exact (hx m).1
  · rw [ihPow_eq_dk]
    have h := (hx m).2
    have h0 : 0 ≤ 4 * (F.q : ℝ) ^ m * Real.sin (m * θ) ^ 2 := by positivity
    linarith

end Family

/-! ## Every prime level -/

/-- **The open end at every prime level.** For a prime `p`, a valuation ring `A` of `ℚ̄` over `p` and a prime `ℓ ≠ p`, the
supersingular Hecke step at `ℓ` is a family whose network, opened at any class, keeps the vacuum bound (`D(1/√ℓ) = 0` at
`E = ℓ + 1`); the vacuum's closed rounds are `ℓᵐ + 1`; and every cusp mode has `λ = 2√ℓ cos θ` and closed rounds
`2 ℓ^{m/2} cos(mθ) = dk λ ℓ m`, within `4ℓᵐ`. No hypothesis beyond the integrality under which the matrix is defined. -/
theorem open_end_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ c, D (stepC F - P c) c ((√(F.q : ℝ) : ℝ) : ℂ) ((F.q : ℂ) + 1) ((√(F.q : ℝ) : ℝ) : ℂ)⁻¹ = 0) ∧
      (∀ m : ℕ, RH.BrandtLoops.ihPow F.q (F.q + 1) m = (F.q : ℝ) ^ m + 1) ∧
      ∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ), u ≠ 0 → ∑ i, F.mass i * u i = 0 →
        (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) →
        ∃ θ : ℝ, lam = 2 * √(F.q : ℝ) * Real.cos θ ∧ ∀ m : ℕ,
          RH.BrandtLoops.ihPow F.q lam m = 2 * √(F.q : ℝ) ^ m * Real.cos (m * θ) ∧
            RH.BrandtLoops.ihPow F.q lam m = RH.ExponentEveryLevel.dk lam F.q m ∧
            RH.BrandtLoops.ihPow F.q lam m ^ 2 ≤ 4 * (F.q : ℝ) ^ m := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hq0 : 0 < F.q := by rw [hq]; exact ℓ.2.pos
  exact ⟨F, hq, hc, fun c => (photon F hq0 c).2, fun m => vacuum_rounds _ m,
    fun u lam hu hperp hev => rounds_trapped F hR hq0 hu hperp hev⟩

end RH.OpenEnd.EveryLevel
