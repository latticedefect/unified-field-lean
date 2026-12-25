import Vendor.Whole.Dec25.WaveDoors.Band
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit
import Vendor.Whole.Dec24.PenroseProcess.StiffnessAreaLaw

/-!
# WaveDoors, J2 (map item C7): the waves under the gauge weight

**Used by name.** `Band.lean` (this folder): `Band`, `band_iff_abs`, `rp_iff_band`, `prime_pos`, `prime_one_lt`.
`RH.YangMillsTheta.matchedCoupling`, `RH.YangMillsTheta.matched_weight`, `RH.YangMillsTheta.hecke_ratio_le_weight`,
`RH.YangMillsTheta.weight` (`Vendor/Whole/Dec22/YangMillsTheta/HeckeLimit.lean`, `ContinuumLimit.lean`);
`RH.ClassGaugeBridge.decayRatio`, `RH.ClassGaugeBridge.couplingStar`; `RH.PenroseProcess.wilson_factor_eq_spin`
(`Vendor/Whole/Dec24/PenroseProcess/StiffnessAreaLaw.lean`: at the bridge coupling the one-plaquette Wilson factor is the
spin `(√q/2)/((q+1)/4)` of the prime's hole). `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`.

**New.**
* `weight_matched_eq_decayRatio`: the two normalisations agree, `weight 1 (matchedCoupling q) = decayRatio 1 (couplingStar q)`,
  and both are the hole's spin.
* **`band_iff_gauge`** (abstract `(λ, q)`, `q > 1`): `λ² ≤ 4q` iff `|λ|/(q + 1)` is at most the fundamental Wilson weight at
  the matched coupling. The converse of `hecke_ratio_le_weight` holds: the weight is exactly `2√q/(q + 1)`.
* `gauge_edge_iff`: equality `|λ|/(q + 1) = weight` holds exactly at the edge `|λ| = 2√q`.
* **`wave_ratio_le_weight`** (under `RamanujanPetersson`): for every wave and prime `|Re λ_p|/(p + 1) ≤ weight 1 (matchedCoupling p)`.
* **`rp_iff_gauge`**: `RamanujanPetersson` holds exactly when every wave at every prime decays per Hecke step no slower than the
  fundamental representation per plaquette at the matched coupling: the gauge-weight bound for every `p` gives
  `RamanujanPetersson` back. **`rp_iff_spin`**: the same with the spin of the prime's hole in place of the weight.
* `wave_edge_iff`: a wave meets the weight with equality at `p` exactly when `|Re λ_p| = 2√p`.

Conditional: `wave_ratio_le_weight` takes `RamanujanPetersson`; the equivalences are unconditional. Triviality check: the
weight `2√q/(q+1) < 1` for `q > 1`, so the bound is strictly stronger than Hecke's trivial `|λ_p| ≤ p + 1`
(`weight_lt_one`); it is not vacuous.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveDoors

open Real RH.YangMillsTheta RH.ClassGaugeBridge RH.BilliardBound RH.GravityLaw.WaveRamanujan

/-- The two normalisations of the matched coupling agree, and are the spin of the prime's hole. -/
theorem weight_matched_eq_decayRatio {q : ℝ} (hq : 1 < q) :
    weight 1 (matchedCoupling q) = decayRatio 1 (couplingStar q) ∧
      decayRatio 1 (couplingStar q) = √q / 2 / ((q + 1) / 4) := by
  refine ⟨?_, RH.PenroseProcess.wilson_factor_eq_spin hq⟩
  show decayRatio 1 (2 * couplingStar q / 2) = _
  rw [mul_div_cancel_left₀ _ two_ne_zero]

/-- The weight at the matched coupling is below one: the gauge bound is stronger than Hecke's trivial bound. -/
theorem weight_lt_one {q : ℝ} (hq : 1 < q) : weight 1 (matchedCoupling q) < 1 := by
  rw [matched_weight hq, div_lt_one (by linarith)]
  have hs : √q ^ 2 = q := Real.sq_sqrt (by linarith)
  nlinarith [sq_nonneg (√q - 1), Real.sqrt_nonneg q, show √q ≠ 1 from fun h => by nlinarith]

/-- **The band is the gauge bound**: for `q > 1`, `λ² ≤ 4q` iff `|λ|/(q + 1) ≤ weight 1 (matchedCoupling q)`. -/
theorem band_iff_gauge {l q : ℝ} (hq : 1 < q) : Band l q ↔ |l| / (q + 1) ≤ weight 1 (matchedCoupling q) := by
  rw [band_iff_abs (by linarith)]
  refine ⟨hecke_ratio_le_weight hq, fun h => ?_⟩
  rw [matched_weight hq] at h
  exact (div_le_div_iff_of_pos_right (by linarith)).1 h

/-- Equality with the weight is the edge `|λ| = 2√q`. -/
theorem gauge_edge_iff {l q : ℝ} (hq : 1 < q) : |l| / (q + 1) = weight 1 (matchedCoupling q) ↔ |l| = 2 * √q := by
  rw [matched_weight hq]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]

/-- **Under `RamanujanPetersson`, every wave decays per Hecke step no slower than the fundamental Wilson weight.** -/
theorem wave_ratio_le_weight (hRP : RamanujanPetersson) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
    {p : ℕ} (hp : p.Prime) : |(lam p).re| / (p + 1) ≤ weight 1 (matchedCoupling p) :=
  (band_iff_gauge (prime_one_lt hp)).1 (hRP ψ s lam h p hp)

/-- **`RamanujanPetersson` is the gauge-weight bound at every wave and prime**; the converse direction holds. -/
theorem rp_iff_gauge : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      |(lam p).re| / (p + 1) ≤ weight 1 (matchedCoupling p) :=
  rp_iff_shape (fun l q => |l| / (q + 1) ≤ weight 1 (matchedCoupling q)) fun _ _ hp => band_iff_gauge (prime_one_lt hp)

/-- **The same with the spin of the prime's hole**: `|Re λ_p|/(p + 1) ≤ (√p/2)/((p + 1)/4)` at every wave and prime. -/
theorem rp_iff_spin : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      |(lam p).re| / (p + 1) ≤ √(p : ℝ) / 2 / (((p : ℝ) + 1) / 4) := by
  rw [rp_iff_gauge]
  refine forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun hp => ?_
  obtain ⟨e1, e2⟩ := weight_matched_eq_decayRatio (prime_one_lt hp)
  rw [e1, e2]

/-- A wave meets the weight with equality at `p` exactly at the edge `|Re λ_p| = 2√p`. -/
theorem wave_edge_iff {lam : ℕ → ℂ} {p : ℕ} (hp : p.Prime) :
    |(lam p).re| / (p + 1) = weight 1 (matchedCoupling p) ↔ |(lam p).re| = 2 * √(p : ℝ) :=
  gauge_edge_iff (prime_one_lt hp)

end RH.WaveDoors

#print axioms RH.WaveDoors.weight_matched_eq_decayRatio
#print axioms RH.WaveDoors.weight_lt_one
#print axioms RH.WaveDoors.band_iff_gauge
#print axioms RH.WaveDoors.gauge_edge_iff
#print axioms RH.WaveDoors.wave_ratio_le_weight
#print axioms RH.WaveDoors.rp_iff_gauge
#print axioms RH.WaveDoors.rp_iff_spin
#print axioms RH.WaveDoors.wave_edge_iff
