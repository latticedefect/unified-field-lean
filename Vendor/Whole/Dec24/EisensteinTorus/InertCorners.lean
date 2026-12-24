import Vendor.Whole.Dec23.DeuringBridge.EpochSupersingular
import Vendor.Whole.Dec22.YangMillsTheta.EisensteinCount

/-!
# Deuring's criterion in ideal form at the two CM corners

The flux corner `y² = x³ + 1` (`j = 0`, `RH.BilliardBound.fluxCurve`) and the Schwarzschild epoch `y² = x³ − x`
(`j = 1728`, `RH.FreyStitch.freyAB 1 1`) of BKL's billiard have CM by `ℤ[ζ₃]` and `ℤ[i]`.

* `flux_supersingular_iff_inertiaDegIn`: for `ℓ ≥ 5` prime, the flux corner is supersingular over `𝔽_ℓ` exactly when the
  ideal `(ℓ)` has inertia degree `2` in `ℚ(ζ₃)`, the field of the SU(3) torus.
* `flux_supersingular_iff_chi`: exactly when `χ₋₃(ℓ) = −1`.
* `eisLocal_of_supersingular`: there the SU(3) torus's Euler factor at `ℓ` is `((1 − ℓ^{−s})(1 + ℓ^{−s}))⁻¹`.
* `schwarzschild_supersingular_iff_inertiaDegIn`, `schwarzschild_supersingular_iff_chi`, `gaussLocal_of_supersingular`:
  the same for `ℓ ≠ 2`, `ℚ(i)`, `χ₄` and the Euler factor of `ζ_{ℚ(i)}`.
* `flux_quaternion_of_inert`, `schwarzschild_quaternion_of_inert`: the `(−3, −p)` and `(−1, −p)` structures of
  `RH.OggShtuka` on the two corners, with the congruence on `p` read as inertness of `(p)` in `ℚ(ζ₃)` and `ℚ(i)`.

On the proof path: the supersingular primes of the two corners, the inert primes of `ℚ(ζ₃)` and `ℚ(i)`, and the shape of the
Euler factors of `ζ_{ℚ(ζ₃)} = L(η₀)` (the SU(3) torus transform, `RH.EisensteinCount`) and `ζ_{ℚ(i)}` (`RH.ShtukaRH`) are one
condition, and at those primes the corners carry the quaternion algebras ramified at `p` that `RH.OggShtuka` builds from the
FLT inputs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EisensteinTorus

open NumberField Ideal

private theorem mod3_ne_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) : ℓ % 3 ≠ 0 := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ.out).1 (Nat.dvd_of_mod_eq_zero h)
  omega

/-! ## The flux corner and `ℚ(ζ₃)` -/

/-- **The flux corner is supersingular at `ℓ` exactly when `ℓ` is inert in `ℚ(ζ₃)`**: for `ℓ ≥ 5` prime, the Hasse invariant
of `y² = x³ + 1` over `𝔽_ℓ` vanishes exactly when `(ℓ)` has inertia degree `2` in `𝓞 K`, `K = ℚ(ζ₃)`. -/
theorem flux_supersingular_iff_inertiaDegIn {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    (RH.BilliardBound.fluxCurve (ZMod ℓ)).hasseInvariant ℓ = 0 ↔ (span {((ℓ : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2 := by
  rw [RH.BilliardBound.flux_hasse_eq_zero_iff h5]
  obtain ⟨-, hcase⟩ := RH.EisensteinCount.eis_splitting (K := K) ⟨ℓ, hℓ.out⟩
  rcases hcase with ⟨h, -, hf⟩ | ⟨h, -, hf⟩ | ⟨h, -, hf⟩
  · have h' : ℓ = 3 := h
    omega
  · have h' : ℓ % 3 = 1 := h
    have hf' : (span {((ℓ : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 1 := hf
    rw [hf']
    omega
  · have h' : ℓ % 3 = 2 := h
    have hf' : (span {((ℓ : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2 := hf
    rw [hf']
    omega

/-- **The flux corner is supersingular at `ℓ` exactly when `χ₋₃(ℓ) = −1`**, for `ℓ ≥ 5` prime. -/
theorem flux_supersingular_iff_chi {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) :
    (RH.BilliardBound.fluxCurve (ZMod ℓ)).hasseInvariant ℓ = 0 ↔ RH.PhotonSector.chiNeg3 (ℓ : ZMod 3) = -1 := by
  rw [RH.BilliardBound.flux_hasse_eq_zero_iff h5]
  obtain ⟨-, c1, c2⟩ := RH.EisensteinCount.chiNeg3_natCast_of_mod ℓ
  have h0 := mod3_ne_zero h5
  constructor
  · exact c2
  · intro h
    by_contra h2
    have h1 : ℓ % 3 = 1 := by omega
    rw [c1 h1] at h
    norm_num at h

/-- **The SU(3) torus's Euler factor at a supersingular prime of the flux corner**: for `ℓ ≥ 5` prime with
`y² = x³ + 1` supersingular over `𝔽_ℓ`, the local factor of `L(η₀) = ζ_{ℚ(ζ₃)}` at `ℓ` is `((1 − ℓ^{−s})(1 + ℓ^{−s}))⁻¹`. -/
theorem eisLocal_of_supersingular {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ)
    (h : (RH.BilliardBound.fluxCurve (ZMod ℓ)).hasseInvariant ℓ = 0) (s : ℂ) :
    RH.EisensteinCount.eisLocal ℓ s = ((1 - (ℓ : ℂ) ^ (-s)) * (1 + (ℓ : ℂ) ^ (-s)))⁻¹ := by
  unfold RH.EisensteinCount.eisLocal
  rw [(flux_supersingular_iff_chi h5).1 h, neg_one_mul, sub_neg_eq_add]

/-! ## The Schwarzschild epoch and `ℚ(i)` -/

/-- **The Schwarzschild epoch is supersingular at `ℓ` exactly when `ℓ` is inert in `ℚ(i)`**: for `ℓ` an odd prime, the Hasse
invariant of `y² = x³ − x` over `𝔽_ℓ` vanishes exactly when `(ℓ)` has inertia degree `2` in `𝓞 K`, `K = ℚ(i)`. -/
theorem schwarzschild_supersingular_iff_inertiaDegIn {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    (RH.FreyStitch.freyAB (1 : ZMod ℓ) 1).hasseInvariant ℓ = 0 ↔ (span {((ℓ : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2 := by
  rw [RH.BilliardBound.schwarzschild_hasse_eq_zero_iff h2]
  obtain ⟨-, hcase⟩ := RH.ShtukaRH.gauss_splitting (K := K) ⟨ℓ, hℓ.out⟩
  rcases hcase with ⟨h, -, hf⟩ | ⟨h, -, hf⟩ | ⟨h, -, hf⟩
  · have h' : ℓ = 2 := h
    exact absurd h' h2
  · have h' : ℓ % 4 = 1 := h
    have hf' : (span {((ℓ : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 1 := hf
    rw [hf']
    omega
  · have h' : ℓ % 4 = 3 := h
    have hf' : (span {((ℓ : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2 := hf
    rw [hf']
    omega

/-- **The Schwarzschild epoch is supersingular at `ℓ` exactly when `χ₄(ℓ) = −1`**, for `ℓ` an odd prime, with `χ₄` the
tree's `RH.Plans.DedekindGaussian.chiC`. -/
theorem schwarzschild_supersingular_iff_chi {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) :
    (RH.FreyStitch.freyAB (1 : ZMod ℓ) 1).hasseInvariant ℓ = 0 ↔
      RH.Plans.DedekindGaussian.chiC (ℓ : ZMod 4) = -1 := by
  rw [RH.BilliardBound.schwarzschild_hasse_eq_zero_iff h2, RH.ShtukaRH.chiC_natCast]
  have hodd : ℓ % 2 = 1 := Nat.odd_iff.1 (hℓ.out.odd_of_ne_two h2)
  constructor
  · intro h
    rw [ZMod.χ₄_nat_three_mod_four h]
    norm_num
  · intro h
    by_contra h3
    have h1 : ℓ % 4 = 1 := by omega
    rw [ZMod.χ₄_nat_one_mod_four h1] at h
    norm_num at h

/-- **The Euler factor of `ζ_{ℚ(i)}` at a supersingular prime of the Schwarzschild epoch**: for `ℓ` an odd prime with
`y² = x³ − x` supersingular over `𝔽_ℓ`, the local factor of `ζ(s) L(s, χ₄)` at `ℓ` is `((1 − ℓ^{−s})(1 + ℓ^{−s}))⁻¹`. -/
theorem gaussLocal_of_supersingular {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (h : (RH.FreyStitch.freyAB (1 : ZMod ℓ) 1).hasseInvariant ℓ = 0) (s : ℂ) :
    RH.ShtukaRH.gaussLocal ℓ s = ((1 - (ℓ : ℂ) ^ (-s)) * (1 + (ℓ : ℂ) ^ (-s)))⁻¹ := by
  unfold RH.ShtukaRH.gaussLocal
  rw [(schwarzschild_supersingular_iff_chi h2).1 h, neg_one_mul, sub_neg_eq_add]

/-! ## The quaternion structures at the inert primes -/

/-- **The flux corner at a prime inert in `ℚ(ζ₃)` is the quaternion algebra `(−3, −p)`**: for `p ≥ 5` with `(p)` of inertia
degree `2` in `ℚ(ζ₃)`, over `κ` algebraically closed and algebraic over `𝔽_p`, the endomorphism ring of `y² = x³ + 1`
contains `ρ`, `π` with `ρ³ = 1`, `ρ² + ρ + 1 = 0`, `π² = −p`, `πρ = ρ²π`, `(2ρ + 1)² = −3`, `π(2ρ + 1) = −(2ρ + 1)π`, from
the FLT inputs `hD`, `hCD`, `hfin` of `RH.OggShtuka.flux_quaternion_algClosed`. -/
theorem flux_quaternion_of_inert (hD : RH.OggShtuka.DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hinert : (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ ρ π : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.fluxE κ)),
      ρ * ρ * ρ = 1 ∧ ρ * ρ + ρ + 1 = 0 ∧
        π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.fluxE κ))) ∧
        π * ρ = ρ * ρ * π ∧ (2 * ρ + 1) * (2 * ρ + 1) = -3 ∧ π * (2 * ρ + 1) = -((2 * ρ + 1) * π) := by
  have hp3 : p % 3 = 2 :=
    (RH.BilliardBound.flux_hasse_eq_zero_iff hp5).1 ((flux_supersingular_iff_inertiaDegIn hp5 K).2 hinert)
  exact RH.OggShtuka.flux_quaternion_algClosed hD hCD hfin p hp3 hp5 κ

/-- **The Schwarzschild epoch at a prime inert in `ℚ(i)` is the quaternion algebra `(−1, −p)`**: for `p ≥ 5` with `(p)` of
inertia degree `2` in `ℚ(i)`, over `κ` algebraically closed and algebraic over `𝔽_p`, the endomorphism ring of
`y² = x³ − x` contains `ι`, `π` with `ι² = −1`, `π² = −p`, `πι = −ιπ`, from the FLT inputs of
`RH.OggShtuka.schwarzschild_quaternion_algClosed`. -/
theorem schwarzschild_quaternion_of_inert (hD : RH.OggShtuka.DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hinert : (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] :
    ∃ ι π : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ)),
      ι * ι = -1 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ))) ∧
        π * ι = -(ι * π) := by
  have hp4 : p % 4 = 3 :=
    (RH.BilliardBound.schwarzschild_hasse_eq_zero_iff (by omega)).1
      ((schwarzschild_supersingular_iff_inertiaDegIn (by omega) K).2 hinert)
  exact RH.OggShtuka.schwarzschild_quaternion_algClosed hD hCD hfin p hp4 hp5 κ

end RH.EisensteinTorus
