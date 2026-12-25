import Vendor.Whole.Dec25.YmChainJoins.FixedBox
import Vendor.Whole.Dec25.YmChainJoins.SliceRatio
import Vendor.Whole.Dec24.PenroseProcess.StiffnessAreaLaw
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Whole.Nov17.YmGapNewer.LadderGap

/-!
# The one-box criterion as the spin of a hole, and the gap of a step as a rotation energy

ym_gap's `SpinWilson.spinSqAt` is `(a/M)² = 2 (1 - Z(2n)/Z(n)²)` for the time period `n` equal to the side `n` of the slice
(`.lake/ym_gap/YMGap/SpinWilson.lean:85`). The tree's `RH.OneBox.boxDefect N β L₀` is `1 - Z(2L₀)/Z(L₀)²` on the slice of side
`2L₀`, that is at half the slice's own period. So they are one expression at two periods, up to the factor two, and not one number:

* `spinSqT`: the expression at any period `T`; `spinSqT_own`: at `T = m` it is ym_gap's `spinSqAt`, restated;
  `spinSqT_half`: at `T = L₀`, `m = 2L₀` it is `2 · boxDefect`.
* `double_ratio_spin`: on a hole with `0 ≤ a ≤ M`, `(r₊² + r₋²)/(r₊ + r₋)² = 1 - (a/M)²/2`.
* `boxHole_spin`: the holes whose doubling ratio is that of the box have `(a/M)² = 2 · boxDefect`.
* **`smallBox_iff_slow_hole`**: `SmallBox N β` exactly when for some `L₀ ≥ 2` the box has a hole with `(a/M)² < 1/40`.
* `fixed_box_spins`: for `SU(2)` on a fixed box, at large `β`, no hole of the box has `(a/M)² < 1/4 - ε`.
* `scalar_rotEnergy_eq_step`: ym_gap's `rotEnergy` at `q = p²`, angle `0`, is the gap of the step at `p`.

Test for triviality: `smallBox_iff_slow_hole` is a change of variable, `(a/M)² = 2 · boxDefect`; it carries no information on
the box beyond `boxDefect ≤ 1/2`, which a hole needs. `fixed_box_spins` is `boxDefect_two_ge` in the same variable. The last
statement is `rotEnergy_zero` with `√(p²) = p`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open StatementsV3 RH.OneBox RH.KerrComplexTime Filter

/-- The spin of the slice `m³` at the time period `T`: `2 (1 - Z(2T, m, m, m)/Z(T, m, m, m)²)`. -/
def spinSqT (N : ℕ) (β : ℝ) (T m : ℕ) : ℝ := 2 * (1 - boxZ N β (2 * T) m m m / boxZ N β T m m m ^ 2)

/-- **At the slice's own period it is ym_gap's `spinSqAt`** (the right side is that definition, verbatim). -/
theorem spinSqT_own (n : ℕ) (m : ℕ+) (β : ℝ) :
    2 * (1 - (YangMills.SliceGaussLaw.periodZ (G := YangMills.SpecialUnitary.suGauge n) (n := m) YM.timeAxis β
      (2 * (m : ℕ))).re / (YM.Wilson.partition (YangMills.SpecialUnitary.suGauge n) m β) ^ 2) = spinSqT (n + 1) β m m := by
  rw [periodZ_re _ (by have := m.pos; omega), ← RH.OpenaiLawBridge.boxZ_eq_partition]
  rfl

/-- **At half the slice's own period it is twice the box defect.** -/
theorem spinSqT_half (N : ℕ) (β : ℝ) (L₀ : ℕ) : spinSqT N β L₀ (2 * L₀) = 2 * boxDefect N β L₀ := rfl

/-- **The doubling ratio of the two horizons is `1 - (a/M)²/2`** (for `0 < a < M` this is
`RH.PenroseProcess.double_ratio_share` read through `spin_sq_eq`; here also at `a = 0` and `a = M`, from the sum and the
product of the horizons). -/
theorem double_ratio_spin {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    (rp M a ^ 2 + rm M a ^ 2) / (rp M a + rm M a) ^ 2 = 1 - (a / M) ^ 2 / 2 := by
  have h1 := rp_mul_rm h ha
  have h2 : rp M a + rm M a = 2 * M := rp_add_rm
  have e : rp M a ^ 2 + rm M a ^ 2 = (2 * M) ^ 2 - 2 * a ^ 2 := by rw [← h2, ← h1]; ring
  rw [e, h2]
  field_simp

/-- `(M, a)` is a hole of the box: its doubling ratio is the box's. -/
structure BoxHole (N : ℕ) (β : ℝ) (L₀ : ℕ) (M a : ℝ) : Prop where
  spin_nonneg : 0 ≤ a
  mass_pos : 0 < M
  sub : a ≤ M
  ratio : (rp M a ^ 2 + rm M a ^ 2) / (rp M a + rm M a) ^ 2 =
    boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2

/-- **The spin of a hole of the box is twice the box defect.** -/
theorem boxHole_spin {N : ℕ} {β : ℝ} {L₀ : ℕ} {M a : ℝ} (h : BoxHole N β L₀ M a) : (a / M) ^ 2 = 2 * boxDefect N β L₀ := by
  have h1 := h.ratio
  rw [double_ratio_spin h.spin_nonneg h.sub h.mass_pos] at h1
  unfold boxDefect
  linarith

/-- The defect of a box is nonnegative for `β ≥ 0`. -/
theorem boxDefect_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 0 ≤ boxDefect N β L₀ := by
  have h1 := ((box_boxZ N hβ).spec (2 * L₀) (2 * L₀) (2 * L₀)).sq_le hL₀
  have h2 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold boxDefect
  have := (div_le_one (pow_pos h2 2)).2 h1
  linarith

/-- **A box of defect at most `1/2` has a hole.** -/
theorem exists_boxHole {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ ≤ 1 / 2) :
    BoxHole N β L₀ 1 √(2 * boxDefect N β L₀) := by
  have h0 := boxDefect_nonneg (N := N) hβ hL₀
  have h1 : √(2 * boxDefect N β L₀) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  refine ⟨Real.sqrt_nonneg _, one_pos, h1, ?_⟩
  rw [double_ratio_spin (Real.sqrt_nonneg _) h1 one_pos, div_one, Real.sq_sqrt (by linarith)]
  unfold boxDefect
  ring

/-- **The one-box criterion is a bound on the spin of the hole of one box**: `(a/M)² < 1/40`. -/
theorem smallBox_iff_slow_hole {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    SmallBox N β ↔ ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∃ M a : ℝ, BoxHole N β L₀ M a ∧ (a / M) ^ 2 < 1 / 40 := by
  constructor
  · rintro ⟨L₀, hL₀, h⟩
    have hh := exists_boxHole hβ hL₀ (h.le.trans (by norm_num))
    exact ⟨L₀, hL₀, _, _, hh, by rw [boxHole_spin hh]; linarith⟩
  · rintro ⟨L₀, hL₀, M, a, hh, h⟩
    rw [boxHole_spin hh] at h
    exact ⟨L₀, hL₀, by linarith⟩

/-- **`SU(2)`: the hole of a fixed box keeps a spin of at least `1/2`, up to `ε`, at weak coupling.** -/
theorem fixed_box_spins {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ M a : ℝ, BoxHole 2 β L₀ M a → 1 / 4 - ε ≤ (a / M) ^ 2 := by
  filter_upwards [boxDefect_two_ge hL₀ (half_pos hε)] with β h M a hh
  rw [boxHole_spin hh]
  linarith

/-- **The gap of the step at `p` is the energy of the rotation by the angle `0` on the rung `q = p²`** (ym_gap's `rotEnergy`,
the scalar quaternion `p` of norm `p²`). -/
theorem scalar_rotEnergy_eq_step {p : ℝ} (hp : 0 < p) :
    LadderGap.rotEnergy (p ^ 2) 0 = (p - 1) ^ 2 ∧
      LadderGap.rotEnergy (p ^ 2) 0 = (p ^ 2 + 1) * (1 - Real.cos (WickAngle.wickAngle (p ^ 2))) := by
  have h : LadderGap.rotEnergy (p ^ 2) 0 = (p - 1) ^ 2 := by
    rw [LadderGap.rotEnergy_zero (sq_nonneg p), Real.sqrt_sq hp.le]
  exact ⟨h, h.trans (RH.PlaneJoins.step_gap hp)⟩

end RH.YmChainJoins

#print axioms RH.YmChainJoins.spinSqT_own
#print axioms RH.YmChainJoins.smallBox_iff_slow_hole
#print axioms RH.YmChainJoins.fixed_box_spins
#print axioms RH.YmChainJoins.scalar_rotEnergy_eq_step
