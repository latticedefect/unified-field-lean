import Vendor.Whole.Dec24.PenroseProcess.MyersPerryProcess
import Vendor.Whole.Dec18.SethWilsonNotes.WilsonLoops
import Vendor.Whole.Nov17.YmGapNewer.StiffnessPair
import Vendor.Whole.Nov17.YmGapNewer.TwistRatio
import Theorems.Thm_YangMills_KerrOrbits_double_ratio

/-!
# The stiffness and the Wilson area law

Tom, 2026-12-24: "wire the stiffness to the wilson area law". The record had both ends. The stiffness of a pair of levels
`pairStiff x y = y/(x + y)` (`YangMills.ErgoStiffness`) is what the Penrose process mines from the pair's hole,
`1 − irrShare` (`mined_eq_stiffness`). The area law is `RH.WilsonLoops.wilson_area_law`: the loop of a class law through `A`
plaquettes has ratio `W_k(β)^A`, tension `σ_k = −log W_k`; at the bridge coupling `β*(q)` the fundamental `W₁` is `1/cosh` of the
rapidity (`RH.ClassGaugeBridge.couplingStar_spec`), and the Hecke law's adjoint loops decay by `1/(3q)` a plaquette
(`hecke_adjoint_area_law`). On the lattice of OpenAI's statement, ym_gap had the stiffness of a cell under a twist of its
plaquettes, `2 log Z(1) − log Z(τ) − log Z(τ⁻¹)` (`YangMills.PinnedStiffness.stiffness`), its twist ratio
(`YangMills.TwistRatio`) and its reading as a pair (`YangMills.StiffnessPair.stiffness_eq_pairStiff`); those thirteen modules
were on disk and are brought into the build for this file by `scripts/ymgap_port/bring_in.py`.

**A pair of levels is a hole.** `rp_pair`, `irrShare_pair`: for `0 ≤ y ≤ x` the hole with `2M = x + y`, `a² = xy` has horizons
`x`, `y` and `irrShare = 1 − pairStiff x y`.

**The spin.** `spin_sq_eq`: `(a/M)² = 4 · irrShare · pairStiff r₊ r₋`: the spin is twice the geometric mean of the share and the
stiffness. `double_ratio_share`: ym_gap's doubling ratio `(r₊² + r₋²)/(r₊ + r₋)²` (`YangMills.KerrOrbits.double_ratio`) is
`1 − 2 · irrShare · pairStiff`.

**The Wilson area law at the bridge coupling.** On the hole of the prime `q` (`M = (q + 1)/4`, `a = √q/2`):
* `wilson_factor_eq_spin`: the one-plaquette factor `W₁(β*(q))` is the spin `a/M`.
* `wilson_area_law_share`: the fundamental loop through `n + 1` plaquettes has ratio squared
  `(4 · irrShare · pairStiff)^(n+1)`.
* `tension_share`: the string tension is `−½ log (4 · irrShare · pairStiff)`.

**The Hecke law.** `hecke_adjoint_area_law_areas`: its adjoint loop decays by `A₋/(3 A₊)` a plaquette, the ratio of the horizon
areas over three; `hecke_adjoint_area_law_stiffness`: that is `pairStiff/(3 · irrShare)`.

**The door.** `doorStiff_horizons`: the door's stiffness of the pair of horizons, `−2 log (velocity)`, is `−2 log (T_R/T_L)`.

**On the lattice**, for every probability law `ν` on the configurations and every twist `τ` of the plaquettes equal to its own
inverse (the centre element `−1` of `SU(2)` on any set of plaquettes):
* `vortex_ratio_eq_velocity`: `Z(τ)/Z(1)` is the velocity of the cell's pair.
* `vortex_deficit_eq_stiffness`: `1 − Z(τ)/Z(1) = 2 · pairStiff (cellX) (cellY)`: the vortex deficit is twice the stiffness.
* `vortex_deficit_eq_mined`: when the inner level is nonnegative the pair is a hole, and the deficit is twice what the Penrose
  process mines from it, `2 (1 − irrShare)`.
* `vortex_deficit_le`: for `β ≥ 0` the deficit is at most `1 − e^{−β · fieldEnergy τ}`.

What is not here: the bound of the Wilson loops of the lattice by this deficit. ym_gap proves it
(`KanazawaEndgame.tomboulis_yaffe`: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1)(1 − ⟨F⁰⟩)^{RT/n²}`, and
`SheetStiffness.wilson_le_sheetStiffness`, `SpinWilson.wilson_le_spinSq` from it); the first needs eleven more of its modules and
thirty-four of OpenAI's, the other two OpenAI's whole construction, and none of those is in this build. That the inner level of
a cell is nonnegative is not proved (ym_gap's `StiffnessPair` says the same).

On the proof path: the base of the Tomboulis–Yaffe bound for `SU(2)`, the vortex deficit, is the stiffness of the sheet's pair, so
an area law for the lattice's Wilson loops is a bound on what can be mined from the hole of each sheet.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseProcess

open Real MeasureTheory RH.KerrComplexTime RH.FabricEntropy RH.QueensKerr RH.BoostRotation RH.ClassGaugeBridge
  RH.HeckeAngleLaw RH.WilsonHecke RH.WilsonBessel RH.WilsonEdgeODE RH.WilsonLoops
open YangMills.ErgoStiffness (pairStiff)

variable {M a : ℝ}

/-! ## A pair of levels is a hole -/

/-- **The horizons of the hole of a pair** `0 ≤ y ≤ x`, with `2M = x + y` and `a² = xy`, are `x` and `y`. -/
theorem rp_pair {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    rp ((x + y) / 2) (√(x * y)) = x ∧ rm ((x + y) / 2) (√(x * y)) = y := by
  have hx : 0 ≤ x := hy.trans hxy
  have e : ((x + y) / 2) ^ 2 - √(x * y) ^ 2 = ((x - y) / 2) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hx hy)]; ring
  have hD : D ((x + y) / 2) (√(x * y)) = (x - y) / 2 := by
    rw [D, e, Real.sqrt_sq (by linarith)]
  constructor
  · rw [rp, hD]; ring
  · rw [rm, hD]; ring

theorem sqrt_mul_le_half {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : √(x * y) ≤ (x + y) / 2 := by
  have h1 : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  calc √(x * y) ≤ √(((x + y) / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = (x + y) / 2 := Real.sqrt_sq (by linarith)

/-- **The share of the hole of a pair is one less the pair's stiffness.** -/
theorem irrShare_pair {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : 0 < x) :
    irrShare ((x + y) / 2) (√(x * y)) = 1 - pairStiff x y := by
  have hM : 0 < (x + y) / 2 := by linarith
  have h := mined_eq_stiffness (Real.sqrt_nonneg (x * y)) (sqrt_mul_le_half hy hxy) hM
  rw [(rp_pair hy hxy).1, (rp_pair hy hxy).2] at h
  linarith

/-! ## The spin -/

/-- **The spin squared is four times the share times the stiffness**: `(a/M)² = 4 · irrShare · pairStiff r₊ r₋`. -/
theorem spin_sq_eq (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    (a / M) ^ 2 = 4 * irrShare M a * pairStiff (rp M a) (rm M a) := by
  have h1 := rp_mul_rm h ha
  have h2 : rp M a + rm M a = 2 * M := rp_add_rm
  have hrm : rm M a = 2 * M - rp M a := by linarith
  rw [hrm] at h1
  have e : 4 * (rp M a / (2 * M)) * (1 - rp M a / (2 * M)) * M ^ 2 = rp M a * (2 * M - rp M a) := by
    field_simp
    ring
  rw [← mined_eq_stiffness ha h hM, irrShare_eq ha h hM, h2, div_pow, div_eq_iff (by positivity), e, h1]

/-- **The doubling ratio of `YangMills.KerrOrbits.double_ratio` on the pair of horizons** is `1 − 2 · irrShare · pairStiff`. -/
theorem double_ratio_share (ha : 0 < a) (h : a < M) :
    (rp M a ^ 2 + rm M a ^ 2) / (rp M a + rm M a) ^ 2 = 1 - 2 * irrShare M a * pairStiff (rp M a) (rm M a) := by
  have hM := ha.trans h
  have hs := spin_sq_eq ha.le h.le hM
  rw [div_pow] at hs
  have e : a ^ 2 / (2 * (2 * M / 2) ^ 2) = a ^ 2 / M ^ 2 / 2 := by
    field_simp
  rw [YangMills.KerrOrbits.double_ratio (rp_pos hM a) (rm_pos h ha), YangMills.KerrOrbits.spinSq,
    YangMills.KerrOrbits.mass, rp_mul_rm h.le ha.le, rp_add_rm, e, hs]
  ring

/-! ## The Wilson area law at the bridge coupling -/

/-- On the hole of the prime `q` the spin is `1/cosh` of the rapidity. -/
theorem photon_spin {q : ℝ} (hq : 1 < q) : √q / 2 / ((q + 1) / 4) = 1 / cosh (rapidity q) := by
  have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
  rw [cosh_rapidity (by linarith), div_div_eq_mul_div, one_div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The one-plaquette Wilson factor at the bridge coupling is the spin of the prime's hole.** -/
theorem wilson_factor_eq_spin {q : ℝ} (hq : 1 < q) : decayRatio 1 (couplingStar q) = √q / 2 / ((q + 1) / 4) := by
  rw [photon_spin hq, show decayRatio 1 (couplingStar q) = r1 (couplingStar q) from rfl]
  exact (couplingStar_spec hq).2

/-- **The Wilson area law in the share and the stiffness**: at the bridge coupling of `q` the fundamental loop through `n + 1`
plaquettes has ratio squared `(4 · irrShare · pairStiff)^(n+1)`, on the hole of `q`. -/
theorem wilson_area_law_share {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (((wilsonLaw (couplingStar q)).pow n).ratio 1) ^ 2 =
      (4 * irrShare ((q + 1) / 4) (√q / 2) *
        pairStiff (rp ((q + 1) / 4) (√q / 2)) (rm ((q + 1) / 4) (√q / 2))) ^ (n + 1) := by
  have hq0 : 0 < q := by linarith
  rw [wilson_area_law, wilson_factor_eq_spin hq, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
    spin_sq_eq (by positivity) (hole_le hq0 (by linarith) (four_q_le_photon q)) (by positivity)]

/-- **The string tension is minus half the logarithm of four times the share times the stiffness.** -/
theorem tension_share {q : ℝ} (hq : 1 < q) :
    tension 1 (couplingStar q) = -(1 / 2) * Real.log (4 * irrShare ((q + 1) / 4) (√q / 2) *
      pairStiff (rp ((q + 1) / 4) (√q / 2)) (rm ((q + 1) / 4) (√q / 2))) := by
  have hq0 : 0 < q := by linarith
  rw [← spin_sq_eq (by positivity) (hole_le hq0 (by linarith) (four_q_le_photon q)) (by positivity), Real.log_pow, tension,
    wilson_factor_eq_spin hq]
  push_cast
  ring

/-! ## The Hecke law -/

/-- **The Hecke law's adjoint loop decays by the ratio of the horizon areas over three, a plaquette.** -/
theorem hecke_adjoint_area_law_areas {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ((heckeLaw q).pow n).ratio 2 =
      (innerArea ((q + 1) / 4) (√q / 2) / (3 * area ((q + 1) / 4) (√q / 2))) ^ (n + 1) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hin : 0 < innerArea ((q + 1) / 4) (√q / 2) := by unfold innerArea; positivity
  have h := photon_horizon_ratio hq.le
  rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0), div_eq_iff hin.ne'] at h
  rw [hecke_adjoint_area_law hq n, h]
  congr 1
  field_simp

/-- **That is the stiffness over three times the share.** -/
theorem hecke_adjoint_area_law_stiffness {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ((heckeLaw q).pow n).ratio 2 =
      (pairStiff (rp ((q + 1) / 4) (√q / 2)) (rm ((q + 1) / 4) (√q / 2)) /
        (3 * irrShare ((q + 1) / 4) (√q / 2))) ^ (n + 1) := by
  have hq0 : 0 < q := by linarith
  rw [hecke_adjoint_area_law hq n,
    ← mined_eq_stiffness (by positivity) (hole_le hq0 (by linarith) (four_q_le_photon q)) (by positivity),
    irrShare_photon hq.le]
  congr 1
  field_simp
  ring

/-! ## The door -/

/-- **The door's stiffness of the pair of horizons is `−2 log (T_R/T_L)`.** -/
theorem doorStiff_horizons (ha : 0 < a) :
    YangMills.StiffnessPair.doorStiff (rp M a) (rm M a) = -(2 * Real.log (RH.KerrCFT.tR M a / RH.KerrCFT.tL M a)) := by
  have hπ := pi_pos
  have e : RH.KerrCFT.tR M a / RH.KerrCFT.tL M a = (rp M a - rm M a) / (rp M a + rm M a) := by
    rw [RH.KerrCFT.tR, RH.KerrCFT.tL, div_div_div_cancel_right₀ (by positivity)]
  rw [e, YangMills.StiffnessPair.doorStiff, YangMills.SurfaceGravity.velocity]

/-! ## On the lattice -/

section Lattice

open YangMills YangMills.PinnedStiffness YangMills.StiffnessPair YangMills.TwistRatio YangMills.SurfaceGravity

variable {g : GaugeGroup} {l : ℕ+} (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
  (τ : Site l × Directions → g.image)

/-- **The twisted partition function of an involutive twist, over the untwisted one, is the velocity of the cell's pair.** -/
theorem vortex_ratio_eq_velocity (hτ : ∀ p, τ p * τ p = 1) :
    cellZ β ν τ / cellZ β ν (fun _ => (1 : g.image)) = velocity (cellX β ν τ) (cellY β ν τ) := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  have hv := cell_velocity_pos β ν τ
  rw [cellZ_of_involutive β ν τ hτ, mul_div_cancel_left₀ _ hZ1.ne', stiffness_eq_velocity, neg_neg,
    mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hv]

/-- **The vortex deficit of an involutive twist is twice the stiffness of the cell's pair.** -/
theorem vortex_deficit_eq_stiffness (hτ : ∀ p, τ p * τ p = 1) :
    1 - cellZ β ν τ / cellZ β ν (fun _ => (1 : g.image)) = 2 * pairStiff (cellX β ν τ) (cellY β ν τ) := by
  have hne : cellX β ν τ + cellY β ν τ ≠ 0 := by
    rw [cellX_add_cellY]
    exact (cellZ_pos β ν _).ne'
  rw [vortex_ratio_eq_velocity β ν τ hτ, ← one_sub_two_pairStiff hne]
  ring

/-- **When the inner level is nonnegative the cell's pair is a hole, and the vortex deficit is twice what can be mined from it.** -/
theorem vortex_deficit_eq_mined (hτ : ∀ p, τ p * τ p = 1) (hY : 0 ≤ cellY β ν τ) :
    1 - cellZ β ν τ / cellZ β ν (fun _ => (1 : g.image)) =
      2 * (1 - irrShare ((cellX β ν τ + cellY β ν τ) / 2) (√(cellX β ν τ * cellY β ν τ))) := by
  have hle : cellY β ν τ ≤ cellX β ν τ := by unfold cellX cellY; exact pairY_le_pairX _ _ _
  have hsum : 0 < cellX β ν τ + cellY β ν τ := by
    rw [cellX_add_cellY]
    exact cellZ_pos β ν _
  have hX : 0 < cellX β ν τ := by linarith
  rw [vortex_deficit_eq_stiffness β ν τ hτ, irrShare_pair hY hle hX]
  ring

/-- **The deficit is at most `1 − e^{−β · fieldEnergy τ}`**, at every `β ≥ 0`. -/
theorem vortex_deficit_le {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) (hτ : ∀ p, τ p * τ p = 1) :
    1 - cellZ β ν τ / cellZ β ν (fun _ => (1 : g.image)) ≤ 1 - Real.exp (-(β * fieldEnergy τ)) := by
  rw [vortex_deficit_eq_stiffness β ν τ hτ]
  have := pairStiff_cell_le hβ ν τ
  linarith

end Lattice

end RH.PenroseProcess
