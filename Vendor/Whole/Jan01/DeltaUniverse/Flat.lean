import Vendor.Whole.Jan01.DeltaUniverse.DeltaUniverse
import Vendor.Whole.Dec24.LehmerClasses.ClassesKolberg
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles

/-!
# Lehmer's conjecture is that no universe of `Δ` is flat

Tom, 2027-01-01: "Lehmer as flatness".

`DeltaUniverse.lean` has `Δ` at every prime as the universe of curvature `K_p = τ(p)/p^{11/2}`, `K_p² < 4`. In Boyle and Turok's units
`K = 3κ/√(λr)`, so `K_p = 0` is the spatially flat universe, the one whose gravitational entropy is `RH.TwistedTime.entropy_flat` (with the lemniscate
constant `K(½) = Γ(¼)²/(4√π)`).

* `K_zero_iff`: `K_p = 0 ↔ τ(p) = 0`. **`lehmer_iff_never_flat`**: Lehmer's `τ(p) ≠ 0` at every prime (`RH.PhaseIndependence.LehmerTau`) is exactly
  that no prime's universe is flat.
* `satake_angle`, **`flat_iff_right_angle`**: with Deligne, the Satake angle `θ_p = arccos(K_p/2) ∈ (0, π)`; the universe is flat exactly when `θ_p = π/2`.
* **`flat_torus`**: at `θ = π/2` the cross-ratio of the turning points is `2` and its `j` is `1728`: the time torus of a flat universe is the square
  lattice.
* **`never_flat_below`**: by the tree's `RH.LehmerClasses.lehmer_lt_396156469247999`, no universe of `Δ` at a prime below `396156469247999` is flat,
  and none has a square time torus.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeltaUniverse

open RH.LandenJoin RH.CMCorners RH.Propagator

/-- The universe of `Δ` at `p` is flat exactly when `τ(p) = 0`. -/
theorem K_zero_iff {p : ℕ} (hp : p.Prime) : K p = 0 ↔ RH.Rank16Holonomy.tau p = 0 := by
  have hs : √(p : ℝ) ^ 11 ≠ 0 := (pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) _).ne'
  unfold K
  rw [div_eq_zero_iff, or_iff_left hs]
  exact_mod_cast Iff.rfl

/-- **Lehmer's conjecture is that no universe of `Δ` is flat.** -/
theorem lehmer_iff_never_flat : RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → K p ≠ 0 := by
  constructor
  · intro h p hp hK; exact h p hp ((K_zero_iff hp).1 hK)
  · intro h p hp ht; exact h p hp ((K_zero_iff hp).2 ht)

/-- The Satake angle of `Δ` at `p`. -/
def satake_angle (p : ℕ) : ℝ := Real.arccos (K p / 2)

/-- With Deligne the Satake angle gives the curvature, `K_p = 2 cos θ_p`, and the universe is flat exactly at the right angle. -/
theorem flat_iff_right_angle (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    K p = 2 * Real.cos (satake_angle p) ∧ (K p = 0 ↔ satake_angle p = Real.pi / 2) := by
  have h := K_sq_lt_four hD hp
  have h1 : -1 ≤ K p / 2 := by nlinarith
  have h2 : K p / 2 ≤ 1 := by nlinarith
  refine ⟨by unfold satake_angle; rw [Real.cos_arccos h1 h2]; ring, ?_⟩
  unfold satake_angle
  rw [Real.arccos_eq_pi_div_two]
  constructor <;> intro h <;> linarith

/-- **The time torus of a flat universe is the square lattice**: at `θ = π/2` the cross-ratio of the turning points is `2`, and `j = 1728`. -/
theorem flat_torus :
    crossRatio (tpA (Real.pi / 2)) (tpB (Real.pi / 2)) (-tpB (Real.pi / 2)) (-tpA (Real.pi / 2)) = 2 ∧ jLegendre (2 : ℂ) = 1728 := by
  have hc : Real.cos (Real.pi / 2 / 2) ≠ 0 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
  refine ⟨?_, by unfold jLegendre; norm_num⟩
  rw [(satake_cross_ratio hc).2, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  push_cast; norm_num

/-- **No universe of `Δ` below `396156469247999` is flat**, and none of their time tori is the square lattice. -/
theorem never_flat_below (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) (hlt : p < 396156469247999) :
    K p ≠ 0 ∧ satake_angle p ≠ Real.pi / 2 := by
  have h := RH.LehmerClasses.lehmer_lt_396156469247999 hp hlt
  have hK : K p ≠ 0 := fun hK => h ((K_zero_iff hp).1 hK)
  exact ⟨hK, fun ha => hK ((flat_iff_right_angle hD hp).2.2 ha)⟩


/-- On constantterm/gln's accepted statements: below `396156469247999` no universe of `Δ` is flat. -/
theorem never_flat_below_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) {p : ℕ}
    (hp : p.Prime) (hlt : p < 396156469247999) : K p ≠ 0 ∧ satake_angle p ≠ Real.pi / 2 :=
  never_flat_below (RH.GLnGalois.deligneBound_of_gln hR hT) hp hlt

end RH.DeltaUniverse
