import Vendor.Whole.Dec21.MyersPerryHole.Singularity
import Vendor.Whole.Dec21.MyersPerryHole.Rungs

/-!
# The singularity on the ladder

* `kerr_kretschmann`: in Kerr's equatorial plane `R_{abcd} R^{abcd} = 48 M²/r⁶`; `schwarzschild_kretschmann`: for Schwarzschild
  the same at every point; `schwarzschild_singularity`: every infalling light ray ends in the singularity.
* `cell_singularity`: **the thesis's `d = 8` cell**: every infalling light ray of the plane `z = 0` ends in a curvature
  singularity; one that starts outside the horizon ends inside the black-hole region.
* `codeHole_singularity`: the same on every rung of the code ladder (Hamming, `8k`, 16, Golay), at every mass from the extremal
  one up.

On the proof path: the singularities of the black holes of `RH.MPHole.CodeHole`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set

theorem q4_kerr (y : ℝ) : q4 0 y = 12 := by unfold q4 q3; push_cast; ring

/-- **Kerr's equatorial plane**: `R_{abcd} R^{abcd} = 48 M²/r⁶`. -/
theorem kerr_kretschmann {M a : ℝ} {x : Ix (Fin 1 × Fin 2) → ℝ} (hx : x ∈ dom a) (hz : a * x (Sum.inl 1) = 0) :
    kretschmann (mp 0 (2 * M) a (Jstd 1)) x = 48 * M ^ 2 / rr a x ^ 6 := by
  rw [kretschmann_equator (card_planes 0) (isRot_Jstd 1) hx hz, q4_kerr]
  unfold pp; rw [pow_zero, inv_one]; ring

/-- **Schwarzschild**: `R_{abcd} R^{abcd} = 48 M²/r⁶` at every point. -/
theorem schwarzschild_kretschmann {M : ℝ} {x : Ix (Fin 1 × Fin 2) → ℝ} (hx : x ∈ dom 0) :
    kretschmann (mp 0 (2 * M) 0 (Jstd 1)) x = 48 * M ^ 2 / rr 0 x ^ 6 := kerr_kretschmann hx (zero_mul _)

/-- Every infalling light ray of Schwarzschild's spacetime ends in the curvature singularity. -/
theorem schwarzschild_singularity {M : ℝ} (hM : 0 < M) {p : Ix (Fin 1 × Fin 2) → ℝ} (hp : p ∈ dom 0) :
    EndsInSingularity (mp 0 (2 * M) 0 (Jstd 1)) (dom 0) p :=
  ends_in_singularity (card_planes 0) (isRot_Jstd 1) (by positivity) hp (zero_mul _)

/-- A black hole with horizon `r₊`: outside the hole there is a point whose infalling light ray ends in a curvature
singularity, and from `s = r(p) − r₊` on the ray is in the black-hole region. -/
theorem falls_in (m : ℕ) {μ a rp : ℝ} (hμ : 0 < μ) (hrp : 0 < rp) (h0 : XX m μ a rp = 0)
    (hout : ∀ r, rp < r → 0 < XX m μ a r) :
    ∃ p : Ix (Fin (m + 1) × Fin 2) → ℝ, p ∈ dom a \ blackHoleRegion (mp m μ a (Jstd (m + 1))) (dom a) ∧
      EndsInSingularity (mp m μ a (Jstd (m + 1))) (dom a) p ∧
      ∀ s, rr a p - rp ≤ s → s < rr a p →
        infall a (Jstd (m + 1)) p s ∈ blackHoleRegion (mp m μ a (Jstd (m + 1))) (dom a) := by
  obtain ⟨p, hp, hr, hz⟩ := exists_equator (n := Fin (m + 1) × Fin 2) (r := rp + 1) (by linarith) a
  refine ⟨p, ⟨hp, fun h => ?_⟩, ends_in_singularity (card_planes m) (isRot_Jstd _) hμ.ne' hp (by rw [hz, mul_zero]),
    fun s h1 h2 => infall_in_hole (isRot_Jstd _) hμ.le hrp h0 hout hp h1 h2⟩
  rw [region_eq (isRot_Jstd _) hμ.le hrp h0 hout] at h
  have := h.2
  linarith

/-- **The singularity of the thesis's cell**, `d = 8`, `a = √5 r₀`, `μ = 216 r₀⁵`: every infalling light ray of the plane `z = 0`
ends in a curvature singularity, and there is one that starts outside the horizon and is inside `{r ≤ r₀}` from
`s = r(p) − r₀` on. -/
theorem cell_singularity {r₀ : ℝ} (h : 0 < r₀) :
    (∀ p ∈ dom (√5 * r₀), p (Sum.inl 1) = 0 →
      EndsInSingularity (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀)) p) ∧
    ∃ p, p ∈ dom (√5 * r₀) \ blackHoleRegion (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀)) ∧
      EndsInSingularity (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀)) p ∧
      ∀ s, rr (√5 * r₀) p - r₀ ≤ s → s < rr (√5 * r₀) p →
        infall (√5 * r₀) (Jstd 3) p s ∈ blackHoleRegion (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀)) := by
  have hμ : (0 : ℝ) < 216 * r₀ ^ 5 := by positivity
  refine ⟨fun p hp hz => ends_in_singularity (card_planes 2) (isRot_Jstd 3) hμ.ne' hp (by rw [hz, mul_zero]), ?_⟩
  refine falls_in 2 hμ h (by rw [XX_eq_mp8, RH.RungHoles.mp8_extremal]; ring) fun r hr => ?_
  rw [XX_eq_mp8, RH.RungHoles.mp8_extremal]
  exact mul_pos (pow_pos (sub_pos.2 hr) 2) (RH.RungHoles.cellQuartic_pos h (h.le.trans hr.le))

/-- **Every rung of the code ladder**: at each mass from the extremal one up, a light ray starts outside the black hole, enters
it, and ends in a curvature singularity. With `hamming_rung`, `hamPow_rung`, `d16_rung` and `golay_rung`: `d = 8`, `8k`, `16`,
`24`. -/
theorem codeHole_singularity {k n : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {m : ℕ} (_ : CodeHole gen m) {μ a : ℝ}
    (ha : 0 < a) (h : muExt m a ≤ μ) : ∃ rp : ℝ, 0 < rp ∧
    ∃ p : Ix (Fin (m + 1) × Fin 2) → ℝ, p ∈ dom a \ blackHoleRegion (mp m μ a (Jstd (m + 1))) (dom a) ∧
      EndsInSingularity (mp m μ a (Jstd (m + 1))) (dom a) p ∧
      ∀ s, rr a p - rp ≤ s → s < rr a p →
        infall a (Jstd (m + 1)) p s ∈ blackHoleRegion (mp m μ a (Jstd (m + 1))) (dom a) := by
  have h1 : XX m μ a (rExt m a) ≤ 0 := by
    have h2 := XX_extremal (m := m) ha
    have h3 := mul_le_mul_of_nonneg_right h (rExt_pos (m := m) ha).le
    unfold XX at h2 ⊢; linarith
  obtain ⟨rp, hle, h0, hout⟩ := exists_outer h1
  have hrp := (rExt_pos (m := m) ha).trans_le hle
  exact ⟨rp, hrp, falls_in m ((muExt_pos ha).trans_le h) hrp h0 hout⟩

end RH.MPHole
