import Vendor.Whole.Dec25.WaveDoors.Band
import Vendor.Whole.Dec24.PrimeLayer.DecayCone

/-!
# WaveDoors, J1c: the light-cone shape of the band (the decay balances the covers), abstract and for the waves

**Used by name.** `Band.lean` (this folder): `Band`, `rp_iff_band`. `RH.PrimeLayer.layerSum`, `RH.PrimeLayer.Rate`,
`RH.PrimeLayer.cone_iff_rate`, `RH.PrimeLayer.cone_iff_balanced`, `RH.PrimeLayer.cone_iff_local_rh`,
`RH.PrimeLayer.rp_iff_balanced` (`Vendor/Whole/Dec24/PrimeLayer/DecayCone.lean`).

**New.**
* `exists_roots`: every real `(λ, q)` has complex roots `α + β = λ`, `αβ = q`.
* `band_iff_rate`, **`band_iff_balanced`**: for real `q > 1` and any such roots, `λ² ≤ 4q` iff the summed covers
  `Σ_{j ≤ k} α^j β^{k−j}` grow at rate at most `½` in `τ = k log q`, iff weighted by the decay `e^{−τ/2}` they grow slower than
  every exponential. `band_iff_balanced_all`: the same with "for all roots" (the statement is independent of which roots).
* `band_iff_local_rh_cone`: the light-cone module's `cone_iff_local_rh`, read as a shape of `Band` at `q = p`.
* `rp_iff_band_balanced`: `RamanujanPetersson` is the balance at `(Re λ_p, p)` for every wave and prime, for the roots of the
  band, beside the tree's `rp_iff_balanced` for the covers of the wave itself.

The walk's instance (`q = p^{n+1}`) of `band_iff_balanced` is `band_iff_balanced` applied to
`RH.WaveDoors.ramanujanAtTwo_iff_band` (`BandWalk.lean`); it is not compiled in one file here because the light-cone module
imports `SpectralShtuka.SpectralLevels`, which beside the Eichler modules has passed the memory cap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveDoors

open Real RH.PrimeLayer RH.BilliardBound RH.GravityLaw.WaveRamanujan RH.GravityLaw.HoleLattice

/-- Every real `(λ, q)` has complex roots `α + β = λ`, `αβ = q`. -/
theorem exists_roots (l q : ℝ) : ∃ α β : ℂ, α + β = l ∧ α * β = q := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self ((l : ℂ) ^ 2 - 4 * (q : ℂ))
  refine ⟨((l : ℂ) + t) / 2, ((l : ℂ) - t) / 2, by ring, ?_⟩
  linear_combination (1 / 4 : ℂ) * ht

/-- **The rate ½**: the band is the covers growing at rate at most `½` (`RH.PrimeLayer.cone_iff_rate`). -/
theorem band_iff_rate {l q : ℝ} (hq : 1 < q) {α β : ℂ} (hs : α + β = l) (hm : α * β = q) :
    Band l q ↔ Rate α β q :=
  cone_iff_rate hq hs hm

/-- **The decay balances the covers** (`RH.PrimeLayer.cone_iff_balanced`). -/
theorem band_iff_balanced {l q : ℝ} (hq : 1 < q) {α β : ℂ} (hs : α + β = l) (hm : α * β = q) :
    Band l q ↔ ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log q) / 2)) * ‖layerSum α β k‖ ≤ exp (ε * (k * log q)) :=
  cone_iff_balanced hq hs hm

/-- The balance for every choice of roots. -/
theorem band_iff_balanced_all {l q : ℝ} (hq : 1 < q) :
    Band l q ↔ ∀ α β : ℂ, α + β = l → α * β = q →
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log q) / 2)) * ‖layerSum α β k‖ ≤ exp (ε * (k * log q)) := by
  constructor
  · intro h α β hs hm
    exact (band_iff_balanced hq hs hm).1 h
  · intro H
    obtain ⟨α, β, hs, hm⟩ := exists_roots l q
    exact (band_iff_balanced hq hs hm).2 (H α β hs hm)

/-- The light cone's local zeros, as a shape of the band at `q = p` (`RH.PrimeLayer.cone_iff_local_rh`). -/
theorem band_iff_local_rh_cone {l : ℝ} {p : ℕ} (hp : 1 < p) :
    Band l p ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly l p s = 0 → s.re = 1 / 2 :=
  cone_iff_local_rh hp

/-- **`RamanujanPetersson` is the balance of the decay and the covers at every wave's pair `(Re λ_p, p)`**, for every choice of
roots; beside it, the tree's `rp_iff_balanced` for the covers of the wave itself. -/
theorem rp_iff_band_balanced :
    (RamanujanPetersson ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ∀ α β : ℂ, α + β = ((lam p).re : ℂ) → α * β = ((p : ℝ) : ℂ) →
        ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log p) / 2)) * ‖layerSum α β k‖ ≤ exp (ε * (k * log p))) ∧
    (RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s₀ : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s₀ lam → ∀ p : ℕ, p.Prime → ∀ z : ℂ, 0 < z.im → ψ z ≠ 0 →
        ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log p) / 2)) * ‖coverSum p k ψ z‖ ≤ exp (ε * (k * log p)) * ‖ψ z‖) := by
  refine ⟨?_, rp_iff_balanced⟩
  rw [rp_iff_band]
  exact forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun hp => band_iff_balanced_all (by exact_mod_cast hp.one_lt)

end RH.WaveDoors

#print axioms RH.WaveDoors.exists_roots
#print axioms RH.WaveDoors.band_iff_rate
#print axioms RH.WaveDoors.band_iff_balanced_all
#print axioms RH.WaveDoors.band_iff_local_rh_cone
#print axioms RH.WaveDoors.rp_iff_band_balanced
