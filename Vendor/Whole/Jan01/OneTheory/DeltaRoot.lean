import Vendor.Whole.Jan01.OneTheory.CurveRoot
import Vendor.Whole.Dec30.ShannonGravity.MatterFlip
import Vendor.Whole.Dec29.GLnGalois.Bound

/-!
# OneTheory.DeltaRoot: Ramanujan's `Δ` is a strict root of the one statement at every prime

The step of `Δ` at `p`: `q = p¹¹`, vacuum `p¹¹ + 1` (the Eisenstein series `E₁₂`, whose eigenvalue is `σ₁₁(p)`), the one state `τ(p)`.

* **`delta_root_iff`**: the step is a root at every prime exactly when Deligne's bound holds (`RH.Rank16Holonomy.DeligneBound`).
* **`delta_strictRoot`**: with Deligne's bound it is a strict root: `τ(p)² = 4p¹¹` would make `√p = |τ(p)|/(2p⁵)` rational. The edge is never
  reached, as for a curve (`RH.OneTheory.sq_trace_lt`), for the same reason.
* **`delta_strictRoot_gln`**: so, on constantterm/gln's accepted statements (`RH.GLnGalois.deligneBound_of_gln`), at every prime.
* **`delta_links`**: `τ(p) = 2p^{11/2} · re g` for a unit quaternion `g`: the Frobenius of `Δ` is an `SU(2)` link.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTheory

open Real RH.PastExtremal RH.WaveDoors
open scoped Quaternion

/-- The step of `Δ` at `p`: `q = p¹¹`, vacuum `p¹¹ + 1`, the state `τ(p)`. -/
def deltaStep (p : ℕ) : Step := ⟨(p : ℝ) ^ 11, (p : ℝ) ^ 11 + 1, {(RH.Rank16Holonomy.tau p : ℝ)}⟩

theorem deltaStep_hole (p : ℕ) (l : ℝ) : (deltaStep p).hole l = l := by
  have h : (p : ℝ) ^ 11 + 1 ≠ 0 := by positivity
  simp only [Step.hole, deltaStep]
  field_simp

/-- **`Δ` is a root at every prime exactly when Deligne's bound holds.** -/
theorem delta_root_iff : RH.Rank16Holonomy.DeligneBound ↔ ∀ p : ℕ, p.Prime → (deltaStep p).Root := by
  constructor
  · intro hD p hp l hl
    rw [Set.mem_singleton_iff.1 hl, deltaStep_hole]
    show ((RH.Rank16Holonomy.tau p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11
    exact_mod_cast RH.MatterFlip.sq_le_of_deligne hD hp
  · intro h p hp
    have hb := h p hp _ rfl
    rw [deltaStep_hole] at hb
    change ((RH.Rank16Holonomy.tau p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 at hb
    have hq : (0 : ℝ) ≤ (p : ℝ) ^ 11 := by positivity
    rw [← RH.PhaseIndependence.Shtuka.sqrt_pow_eleven]
    exact (RH.PictureJoins.LehmerTurn.band_iff_abs_le hq).1 hb

/-- **With Deligne's bound, `Δ` is a strict root at every prime**: `τ(p)² < 4p¹¹`. -/
theorem delta_strictRoot (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) : (deltaStep p).StrictRoot := by
  rintro l rfl
  rw [deltaStep_hole]
  set t : ℤ := RH.Rank16Holonomy.tau p
  have hle : (t : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast RH.MatterFlip.sq_le_of_deligne hD hp
  show (t : ℝ) ^ 2 < 4 * (p : ℝ) ^ 11
  refine lt_of_le_of_ne hle fun heq => hp.irrational_sqrt ⟨(|t| : ℚ) / (2 * (p : ℚ) ^ 5), ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : 4 * (p : ℝ) ^ 11 = (2 * (p : ℝ) ^ 5) ^ 2 * p := by ring
  have habs : |(t : ℝ)| = 2 * (p : ℝ) ^ 5 * √p := by
    rw [← Real.sqrt_sq_eq_abs, heq, e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  rw [habs]
  field_simp

/-- **On constantterm/gln's accepted statements, `Δ` is a strict root at every prime.** -/
theorem delta_strictRoot_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan)
    {p : ℕ} (hp : p.Prime) : (deltaStep p).StrictRoot :=
  delta_strictRoot (RH.GLnGalois.deligneBound_of_gln hR hT) hp

/-- **The Frobenius of `Δ` is an `SU(2)` link**: `τ(p) = 2p^{11/2} · re g` for a unit quaternion `g`. -/
theorem delta_links (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ g : ℍ, ‖g‖ = 1 ∧ 2 * √((p : ℝ) ^ 11) * g.re = RH.Rank16Holonomy.tau p := by
  have h := (delta_root_iff.1 hD p hp) _ rfl
  rw [deltaStep_hole] at h
  exact (band_iff_link (by have := hp.pos; positivity)).1 h

end RH.OneTheory
