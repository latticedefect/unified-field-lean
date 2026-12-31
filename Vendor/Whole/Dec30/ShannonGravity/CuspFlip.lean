import Vendor.Whole.Dec30.ShannonGravity.ZeroFlip
import Vendor.Whole.Dec29.GLnGalois.Bound
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Nov22.HeckeTouch

/-!
# Matter of every kind under the law of the flip: cusp forms of every level and weight, the table's waves, the networks, the elliptic curves

Tom, 2026-12-30: "both" (the zeros and all cusp forms).

`RH.MatterFlip.flip_energy`: the flip at the hole of a pair holds `(2 arcosh (max (M/a) (a/M)))²/N`. `MatterFlip.lean` read it for `Δ`. A value `l` at `q` inside Ramanujan's bound is `|l| = 2√q/cosh u`, and the flip holds `(2u)²/N` (`RH.ZeroFlip.band_energy`). Here for each kind of matter in the tree:

* **`curve_energy`**: every elliptic curve over `𝔽_p`, `p` any prime, with `a_p ≠ 0`: `u > 0`, no hypothesis (Hasse, `RH.FreyStitch.hasse_bound`; `4p` is not a square). **`curve_place_iff`**: the curve has a place on the half plane exactly when `a_p ≠ 0`. So unlike `Δ`, where no prime is
  known without a place, a curve loses it at the primes where `a_p = 0`; for `p ≥ 5` these are its supersingular primes (known, not proved here).
* **`network_energy`**: every network whose steps obey Ramanujan's bound, at every value off the photon. With no hypothesis this holds for the supersingular networks at every prime level (`RH.FltInputs.ramanujan_every_level`).
* **`cusp_energy`**: every classical eigenform, holomorphic of any weight or a Maass wave, of any level and character, at every prime that does not divide the level and where its value is not `0`. On constantterm/gln's accepted theorems, named here (`EigenformRepresentation`,
  `RepresentationRamanujan`), their build deferred. **`wave_energy`**: the waves of the billiard's table, on `RamanujanPetersson`, which follows from the same source (`RH.GLnWaves.ramanujan_of_gln`).

**What it teaches.** All matter in the tree is on one wall and obeys one law, and what it holds is how far it is from the closed hole. `Δ` and a curve over `𝔽_p` never rest, because their numbers are whole and `4p¹¹`, `4p` are no squares. For the other kinds rest at the edge is not excluded here.

**Triviality check.** Each is its Ramanujan bound put through `band_energy`. Nothing new is said of the bounds.

What is not here: that no eigenform rests, a question about `|a_p| = 2√(p^{k−1})`; the primes that divide the level.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CuspFlip

open UpperHalfPlane RH.MatterFlip RH.ZeroFlip
open RH.HoleComplexTime (HorizonPt)
open RH.BilliardBound (W HeckeWave)
open RH.RingFlux (flux energies)

/-! ## 1. Elliptic curves -/

section curve
variable {p : ℕ} [hp : Fact p.Prime] (E : WeierstrassCurve (ZMod p)) [E.IsElliptic]

theorem four_mul_ne_sq (t : ℤ) : t ^ 2 ≠ 4 * (p : ℤ) := by
  intro h
  have h2 : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * p, by rw [h]; ring⟩
  obtain ⟨m, rfl⟩ := h2
  have h3 : m ^ 2 = (p : ℤ) := by linarith [show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
  have h4 : m.natAbs ^ 2 = p := by zify; rw [sq_abs, h3]
  have h5 : m.natAbs ∣ p := ⟨m.natAbs, by rw [← h4, sq]⟩
  rcases (Nat.dvd_prime hp.out).1 h5 with h6 | h6 <;> rw [h6] at h4
  · exact hp.out.one_lt.ne (by simpa using h4)
  · have := hp.out.one_lt; nlinarith

/-- **Every elliptic curve over `𝔽_p` with `a_p ≠ 0` turns, and never rests.** -/
theorem curve_energy (h0 : E.traceOfFrobenius ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ |(E.traceOfFrobenius : ℝ)| = 2 * √(p : ℝ) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (|(E.traceOfFrobenius : ℝ)| / 4) (√(p : ℝ) / 2) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hb := RH.FreyStitch.hasse_bound E
  rw [Nat.card_zmod] at hb
  obtain ⟨u, hu, hz, h1, h2⟩ := band_energy hp0 (l := (E.traceOfFrobenius : ℝ)) (by exact_mod_cast hb) (by exact_mod_cast h0)
  refine ⟨u, lt_of_le_of_ne hu fun h => ?_, h1, h2⟩
  exact four_mul_ne_sq (p := p) E.traceOfFrobenius (by exact_mod_cast hz.1 h.symm)

omit [E.IsElliptic] in
/-- **A curve has a place on the half plane exactly when `a_p ≠ 0`.** -/
theorem curve_place_iff : E.traceOfFrobenius ≠ 0 ↔ ∃ z : ℍ, HorizonPt (|(E.traceOfFrobenius : ℝ)| / 4) (√(p : ℝ) / 2) z := by
  rw [← value_place_iff (by exact_mod_cast hp.out.pos : (0 : ℝ) < p), Ne, Ne, Int.cast_eq_zero]

end curve

/-! ## 2. Networks -/

/-- **Every value off the photon of a network that obeys Ramanujan's bound.** -/
theorem network_energy {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hF : F.Ramanujan) (hq : 0 < F.q) (v : ι → ℝ) (l : ℝ) (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = l * v i)
    (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) (h0 : l ≠ 0) :
    ∃ u : ℝ, 0 ≤ u ∧ (u = 0 ↔ l ^ 2 = 4 * F.q) ∧ |l| = 2 * √(F.q : ℝ) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (|l| / 4) (√(F.q : ℝ) / 2) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) :=
  band_energy (by exact_mod_cast hq) (RH.HeckeTouch.cusp_sq_le_vendored F hF v l hv hperp hne) h0

/-! ## 3. Eigenforms and waves -/

/-- **Every classical eigenform**, of any weight, level and character, holomorphic or a Maass wave, in the unitary normalisation `|a_p| ≤ 2`; on constantterm/gln's theorems. -/
theorem cusp_energy (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) {κ : RH.GLnWaves.Kind} {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : RH.GLnWaves.IsEigenform κ χ f a) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) (h0 : a p ≠ 0) :
    ∃ u : ℝ, 0 ≤ u ∧ (u = 0 ↔ ‖a p‖ = 2) ∧ ‖a p‖ = 2 / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (‖a p‖ / 4) (1 / 2) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  have h2 := RH.GLnGalois.eigenvalue_le_two hR hT h hp hpN
  have hn := norm_nonneg (a p)
  obtain ⟨u, hu, hz, h3, h4⟩ := band_energy one_pos (l := ‖a p‖) (by nlinarith) (norm_ne_zero_iff.2 h0)
  rw [abs_norm, Real.sqrt_one] at h3 h4
  refine ⟨u, hu, hz.trans ⟨fun h => by nlinarith, fun h => by rw [h]; norm_num⟩, by rw [h3, mul_one], h4⟩

/-- **Every wave of the billiard's table**, on Ramanujan and Petersson's bound for them. -/
theorem wave_energy (H : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) (h0 : (lam p).re ≠ 0) :
    ∃ u : ℝ, 0 ≤ u ∧ (u = 0 ↔ (lam p).re ^ 2 = 4 * p) ∧ |(lam p).re| = 2 * √(p : ℝ) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (|(lam p).re| / 4) (√(p : ℝ) / 2) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) :=
  band_energy (by exact_mod_cast hp.pos) (H ψ s lam h p hp) h0

end RH.CuspFlip

end
