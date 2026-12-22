import Vendor.Whole.Dec21.MyersPerryHole.BlackHole
import Vendor.Whole.Dec18.TurokCmHartnollMp.RungHoles
import Vendor.Whole.Dec14.CodeLadder.CodeLadder

/-!
# The black holes on the ladder ℤ → E8 → 16 → 24

* `kerr_isVacuumBlackHole`: Kerr, `d = 4`, `0 ≤ a ≤ M`: a vacuum black hole with region `{r ≤ M + √(M² − a²)}`, the `r₊` of
  `RH.KerrComplexTime.rp`; `schwarzschild_isVacuumBlackHole` is `a = 0`, region `{r ≤ 2M}`.
* `cell_isVacuumBlackHole`: **the cell of the thesis's chapter 4**, `d = 8`, three equal spins `a = √5 r₀`, `μ = 216 r₀⁵`:
  a vacuum black hole with region `{r ≤ r₀}`, horizon `{r = r₀}` and `r₀/a = 1/(φ + φ⁻¹)`. Its horizon function is
  `RH.RungHoles.mp8` (`XX_eq_mp8`); `cell_iff`: at spin `√5 r₀` there is a black hole exactly when `μ ≥ 216 r₀⁵`.
* `CodeHole gen m`: a binary code of length `n = 2m + 4` whose Construction A lattice is even and self-dual, and the
  equal-spin black holes in `n` spacetime dimensions, with `rotationPlanes n = m + 1` planes. The two sides share the
  dimension and the plane count; no lattice is placed inside the spacetime.
* `hamming_rung` (`n = 8`, the E8 lattice), `hamPow_rung` (`n = 8k`, every `k ≥ 1`), `d16_rung` (`n = 16`),
  `golay_rung` (`n = 24`); `ladder_start`: at `D = 1, 2` there is no rotation plane.

On the proof path: the spacetimes whose horizon functions the ladder of `RH.RungHoles` and `RH.CodeLadder` uses.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set Matrix RH.OpenAIERH.Tensor RH.CodeLadder

/-- The dimension of the spacetime with `m + 1` rotation planes is `2m + 4`. -/
theorem card_ix (m : ℕ) : Fintype.card (Ix (Fin (m + 1) × Fin 2)) = 2 * m + 4 := by
  simp [Ix]; ring

/-- `m + 1` is the number of rotation planes in dimension `2m + 4`. -/
theorem planes_eq (m : ℕ) : RH.GluedGenus.rotationPlanes (2 * m + 4) = m + 1 := by
  unfold RH.GluedGenus.rotationPlanes; omega

/-! ## 1. `d = 4`: Kerr and Schwarzschild -/

/-- The horizon function at `d = 4`, `μ = 2M`, is Kerr's `Δ = r² − 2Mr + a²`. -/
theorem XX_kerr (M a r : ℝ) : XX 0 (2 * M) a r = r ^ 2 - 2 * M * r + a ^ 2 := by unfold XX; ring

/-- **Kerr is a vacuum black hole** for `0 ≤ a ≤ M`, `M > 0`, and its black-hole region is `{r ≤ M + √(M² − a²)}`. -/
theorem kerr_isVacuumBlackHole {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    IsVacuumBlackHole (mp 0 (2 * M) a (Jstd 1)) (dom a) ∧
      blackHoleRegion (mp 0 (2 * M) a (Jstd 1)) (dom a) = {x | x ∈ dom a ∧ rr a x ≤ RH.KerrComplexTime.rp M a} := by
  have hD : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
  have hrp : 0 < RH.KerrComplexTime.rp M a := by unfold RH.KerrComplexTime.rp; linarith
  have h0 : XX 0 (2 * M) a (RH.KerrComplexTime.rp M a) = 0 := by
    rw [XX_kerr, RH.KerrComplexTime.delta_eq h ha]; ring
  have hout : ∀ r, RH.KerrComplexTime.rp M a < r → 0 < XX 0 (2 * M) a r := by
    intro r hr
    rw [XX_kerr, RH.KerrComplexTime.delta_eq h ha]
    have : RH.KerrComplexTime.rm M a ≤ RH.KerrComplexTime.rp M a := by
      unfold RH.KerrComplexTime.rm RH.KerrComplexTime.rp; linarith
    exact mul_pos (by linarith) (by linarith)
  exact ⟨mp_isVacuumBlackHole (card_planes 0) (isRot_Jstd 1) (by linarith) hrp h0 hout,
    region_eq (isRot_Jstd 1) (by linarith) hrp h0 hout⟩

/-- **Schwarzschild is a vacuum black hole** with region `{r ≤ 2M}`. -/
theorem schwarzschild_isVacuumBlackHole {M : ℝ} (hM : 0 < M) :
    IsVacuumBlackHole (mp 0 (2 * M) 0 (Jstd 1)) (dom 0) ∧
      blackHoleRegion (mp 0 (2 * M) 0 (Jstd 1)) (dom 0) = {x | x ∈ dom 0 ∧ rr 0 x ≤ 2 * M} := by
  have h := kerr_isVacuumBlackHole hM le_rfl hM.le
  have e : RH.KerrComplexTime.rp M 0 = 2 * M := by
    unfold RH.KerrComplexTime.rp RH.KerrComplexTime.D
    rw [show M ^ 2 - 0 ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]; ring
  rwa [e] at h

/-! ## 2. `d = 8`: the cell -/

/-- The horizon function at `d = 8` is the record's `mp8`. -/
theorem XX_eq_mp8 (μ a r : ℝ) : XX 2 μ a r = RH.RungHoles.mp8 μ a r := rfl

theorem rExt_cell (r₀ : ℝ) : rExt 2 (√5 * r₀) = r₀ := by
  unfold rExt
  rw [show (2 * ((2 : ℕ) : ℝ) + 1) = 5 by norm_num]
  field_simp

theorem muExt_cell {r₀ : ℝ} (h : 0 < r₀) : muExt 2 (√5 * r₀) = 216 * r₀ ^ 5 := by
  unfold muExt
  rw [rExt_cell, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp; ring

/-- **The cell is a vacuum black hole.** In `d = 8` with three equal spins `a = √5 r₀` and mass parameter `216 r₀⁵`, the
equal-spin Myers–Perry metric is smooth, Lorentzian, Ricci-flat and asymptotically flat; its black-hole region is `{r ≤ r₀}`,
its event horizon `{r = r₀}`, and `r₀/a = 1/(φ + φ⁻¹)`. -/
theorem cell_isVacuumBlackHole {r₀ : ℝ} (h : 0 < r₀) :
    Fintype.card (Ix (Fin 3 × Fin 2)) = 8 ∧
    IsVacuumBlackHole (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀)) ∧
    blackHoleRegion (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀))
      = {x | x ∈ dom (√5 * r₀) ∧ rr (√5 * r₀) x ≤ r₀} ∧
    frontier (blackHoleRegion (mp 2 (216 * r₀ ^ 5) (√5 * r₀) (Jstd 3)) (dom (√5 * r₀))) ∩ dom (√5 * r₀)
      = {x | x ∈ dom (√5 * r₀) ∧ rr (√5 * r₀) x = r₀} ∧
    r₀ / (√5 * r₀) = 1 / (Real.goldenRatio + Real.goldenRatio⁻¹) := by
  have hμ : (0 : ℝ) ≤ 216 * r₀ ^ 5 := by positivity
  have h0 : XX 2 (216 * r₀ ^ 5) (√5 * r₀) r₀ = 0 := by rw [XX_eq_mp8, RH.RungHoles.mp8_extremal]; ring
  have hout : ∀ r, r₀ < r → 0 < XX 2 (216 * r₀ ^ 5) (√5 * r₀) r := by
    intro r hr
    rw [XX_eq_mp8, RH.RungHoles.mp8_extremal]
    exact mul_pos (pow_pos (sub_pos.2 hr) 2) (RH.RungHoles.cellQuartic_pos h (h.le.trans hr.le))
  refine ⟨card_ix 2, mp_isVacuumBlackHole (card_planes 2) (isRot_Jstd 3) hμ h h0 hout,
    region_eq (isRot_Jstd 3) hμ h h0 hout, horizon_eq (isRot_Jstd 3) hμ h h0 hout, ?_⟩
  have hg := (golden_iff (m := 2) (a := √5 * r₀) (by positivity)).2 (by norm_num)
  rwa [rExt_cell] at hg

/-- At spin `√5 r₀` in `d = 8` there is a black hole exactly when `μ ≥ 216 r₀⁵`. -/
theorem cell_iff {μ r₀ : ℝ} (hμ : 0 < μ) (h : 0 < r₀) :
    IsVacuumBlackHole (mp 2 μ (√5 * r₀) (Jstd 3)) (dom (√5 * r₀)) ↔ 216 * r₀ ^ 5 ≤ μ := by
  rw [blackHole_iff (card_planes 2) (isRot_Jstd 3) hμ (by positivity), muExt_cell h]

/-! ## 3. The rungs of the code ladder -/

/-- Construction A of the code is even (`4 ∣ y · y`, the form being `½ x · y`) and equal to its dual. -/
def EvenSelfDual {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  (∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) ∧
  ∀ v : Fin n → ℚ, (∀ y ∈ constrA gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
    ∃ y ∈ constrA gen, v = fun i => (y i : ℚ)

/-- A rung: a code of length `n = 2m + 4` with an even self-dual lattice, and in `n` spacetime dimensions, with
`rotationPlanes n = m + 1` equal spins `a`, a vacuum black hole exactly when `μ ≥ muExt m a`. -/
def CodeHole {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) : Prop :=
  EvenSelfDual gen ∧ Fintype.card (Ix (Fin (m + 1) × Fin 2)) = n ∧ RH.GluedGenus.rotationPlanes n = m + 1 ∧
  ∀ μ a : ℝ, 0 < μ → 0 < a → (IsVacuumBlackHole (mp m μ a (Jstd (m + 1))) (dom a) ↔ muExt m a ≤ μ)

theorem codeHole_of {k n : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {m : ℕ} (hn : n = 2 * m + 4)
    (h : EvenSelfDual gen) : CodeHole gen m := by
  subst hn
  exact ⟨h, card_ix m, planes_eq m, fun μ a hμ ha => blackHole_iff (card_planes m) (isRot_Jstd (m + 1)) hμ ha⟩

/-- `D = 1` (ℤ) and `D = 2` (ℤ[i]) have no rotation plane; the first is at `D = 4`. -/
theorem ladder_start : RH.GluedGenus.rotationPlanes 1 = 0 ∧ RH.GluedGenus.rotationPlanes 2 = 0 ∧
    RH.GluedGenus.rotationPlanes 4 = 1 :=
  ⟨RH.RungHoles.rung_planes.1, RH.RungHoles.rung_planes.2.1, RH.RungHoles.rung_planes.2.2.1⟩

/-- **The E8 rung**: the Hamming code, `n = 8`, three planes. -/
theorem hamming_rung : CodeHole hamGen 2 :=
  have h := even_unimodular_of_code hamGen hamR ham_orth ham_R rfl ham_rows
  codeHole_of rfl ⟨h.2.1, h.2.2.1⟩

/-- **Every rung `8k`, `k ≥ 1`**: `k = j + 1` Hamming blocks, `4k − 1` planes. -/
theorem hamPow_rung (j : ℕ) : CodeHole (hamPow (j + 1)) (4 * j + 2) :=
  have h := hamPow_even_unimodular (j + 1)
  codeHole_of (by ring) ⟨h.2.1, h.2.2.1⟩

/-- **Rung 16, the other class**: `d₁₆⁺`, seven planes. -/
theorem d16_rung : CodeHole d16Gen 6 :=
  codeHole_of rfl ⟨d16_even_unimodular.2.1, d16_even_unimodular.2.2.1⟩

/-- **Rung 24**: the Golay code, eleven planes. -/
theorem golay_rung : CodeHole golayGen 10 :=
  codeHole_of rfl ⟨golay_even_unimodular.2.1, golay_even_unimodular.2.2.1⟩

/-- The extremal hole of the rung `8(j + 1)` has `r₊/a = 1/√(8j + 5)`; it is golden only at `j = 0`, the E8 rung. -/
theorem rung_ratio (j : ℕ) {a : ℝ} (ha : 0 < a) :
    rExt (4 * j + 2) a / a = 1 / √(8 * j + 5) ∧
      (rExt (4 * j + 2) a / a = 1 / (Real.goldenRatio + Real.goldenRatio⁻¹) ↔ j = 0) := by
  constructor
  · unfold rExt; push_cast
    rw [show (2 * (4 * (j : ℝ) + 2) + 1) = 8 * j + 5 by ring]; field_simp
  · rw [golden_iff ha]; omega

end RH.MPHole
