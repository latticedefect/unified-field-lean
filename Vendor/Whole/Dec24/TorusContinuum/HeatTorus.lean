import Vendor.Whole.Dec22.YangMillsTheta.ContinuumLimit

/-!
# ym_gap's heat-kernel torus is the continuum torus

`YangMills.TorusTwoD.heat c` is ym_gap's 2D torus with the heat-kernel weights `a_n = e^{−(c/4) n(n+2)}`;
`RH.YangMillsTheta.ymTorus t = ∑_k e^{−k(k+2)t}` is the continuum limit of the SU(2) lattice torus.

* `heat_Z`: `(heat c).Z A = ymTorus (c A/4)` for every number of plaquettes `A`.
* `heat_s`: the excited weight of the heat torus at one plaquette is `ymTorus (c/4) − 1`.
* `ymTorus_P_le`: ym_gap's time-defect bound `heat_P_le` on the continuum torus,
  `2 log ymTorus(cL²/4) − log ymTorus(2cL²/4) ≤ 2 e^{−(3c/4)(L²−1)} (ymTorus(c/4) − 1)`.
* `tendsto_wilsonWeights`, `tendsto_wilsonWeights_heat`: the Wilson torus `RH.WilsonTorus.wilsonWeights (β/2)` with `A`
  plaquettes converges to `ymTorus t`, which is `(heat (4t)).Z 1`, when `β → ∞` and `A/(2β) → t`.

Why it is here: ym_gap's 2D doors (`heat_P_le`, chessboard, compression) are stated on `Weights`; this puts the heat-kernel
instance on the same function whose area transform is `Γ(s) ζ(2s)` (`RH.YangMillsTheta.mellin_ymTorus`), and makes it the
limit of ym_gap's Wilson torus.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorusContinuum

open Real Filter Topology YangMills.TorusTwoD RH.YangMillsTheta RH.WilsonTorus

/-- **The heat-kernel torus is the continuum torus**: `(heat c).Z A = ymTorus (c A/4)`. -/
theorem heat_Z (c : ℝ) (hc : 0 < c) (A : ℕ) : (heat c hc).Z A = ymTorus (c * A / 4) := by
  unfold Weights.Z ymTorus
  refine tsum_congr fun j => ?_
  show Real.exp (-(c / 4 * (j * (j + 2)))) ^ A = _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The excited weight of the heat torus at one plaquette: `s(1) = ymTorus (c/4) − 1`. -/
theorem heat_s (c : ℝ) (hc : 0 < c) : (heat c hc).s 1 = ymTorus (c / 4) - 1 := by
  have h := (heat c hc).Z_eq le_rfl
  rw [heat_Z, Nat.cast_one, mul_one] at h
  linarith

/-- **ym_gap's time-defect bound on the continuum torus**: the defect `2 log Z(L × L) − log Z(L × 2L)` of `ymTorus` at
areas `cL²/4` and `2cL²/4` is at most `2 e^{−(3c/4)(L² − 1)} (ymTorus (c/4) − 1)`; the rate is the first Casimir `3`. -/
theorem ymTorus_P_le (c : ℝ) (hc : 0 < c) {L : ℕ} (hL : 1 ≤ L) :
    2 * Real.log (ymTorus (c * ((L * L : ℕ) : ℝ) / 4)) - Real.log (ymTorus (c * ((L * (2 * L) : ℕ) : ℝ) / 4)) ≤
      2 * (Real.exp (-(c / 4 * 3)) ^ (L * L - 1) * (ymTorus (c / 4) - 1)) := by
  have h := heat_P_le c hc hL
  unfold Weights.P Weights.Zt at h
  rw [heat_Z, heat_Z, heat_s] at h
  exact h

/-- The Wilson torus at coupling `x/2` is the sum of the lattice weights `weight k x`. -/
theorem wilsonWeights_Z {x : ℝ} (hx : 0 < x) (A : ℕ) :
    (wilsonWeights (x / 2) (half_pos hx)).Z A = ∑' k, weight k x ^ A := rfl

/-- **ym_gap's Wilson torus converges to the continuum torus**: `(wilsonWeights (β/2)).Z A → ymTorus t` when `β → ∞` and
`A/(2β) → t > 0`. -/
theorem tendsto_wilsonWeights {ι : Type*} {l : Filter ι} {b : ι → ℝ} {A : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb0 : ∀ i, 0 < b i) (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (A i : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => (wilsonWeights (b i / 2) (half_pos (hb0 i))).Z (A i)) l (𝓝 (ymTorus t)) := by
  have h := tendsto_tsum_weight ht hb hA (fun _ => 1) (fun _ => by norm_num)
  simp only [one_mul] at h
  exact h

/-- **The limit of ym_gap's Wilson torus is ym_gap's heat-kernel torus** at `c = 4t`, one plaquette. -/
theorem tendsto_wilsonWeights_heat {ι : Type*} {l : Filter ι} {b : ι → ℝ} {A : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb0 : ∀ i, 0 < b i) (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (A i : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => (wilsonWeights (b i / 2) (half_pos (hb0 i))).Z (A i)) l
      (𝓝 ((heat (4 * t) (by positivity)).Z 1)) := by
  rw [heat_Z, Nat.cast_one, mul_one, show 4 * t / 4 = t by ring]
  exact tendsto_wilsonWeights ht hb0 hb hA

end RH.TorusContinuum
