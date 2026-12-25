import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess
import Vendor.Whole.Dec23.QueensKerr.RungDimension
import Vendor.Whole.Nov17.YmGapNewer.HoloCoupling

/-!
# The Penrose process in every even dimension, and the stiffness

Tom, 2026-12-24: "Wire Myers–Perry first", "we don't have area law?". The thesis says (`13_engagements_open_conclusions/chapter.md`,
"The Myers-Perry thermodynamic origin") that for the extremal hole with all spins equal the irreducible mass over the mass is `0.707`
at `d = 4`, about `0.41` at `d = 8`, and tends to `0`; and (`Framework/Riemann/ExtremalityHalf.lean`) that each plane has
`r₊²/(r₊² + a²) = 1/(d − 2)`, which over the planes adds to `½`. The tree had the holes (`RH.QueensKerr.myersPerry`, `mpMass`,
`mpKappa`, `mpOmega`, the partner of a rung in `RungDimension`), the ratio `r₊²/(r₊² + a²)` on the rungs
(`RH.HawkingRungs.mp_ratio`), and, on the Yang–Mills side, the stiffness of a pair of levels `y/(x + y)` as the inner horizon's share
of the area (`YangMills.ErgoStiffness.pairStiff`, `YangMills.HoloCoupling.pairStiff_eq_share`, on disk in ym_gap and brought into
the build for this file by `scripts/ymgap_port/bring_in.py`). It had no area, first law or irreducible mass for the holes with
`k ≥ 1`. This file states them and joins the three.

The hole has `k + 1` equal spins `a` in `2k + 4` dimensions, outer horizon `R`, mass parameter `mpMass k R a = (R² + a²)^(k+1)/R`.

**The area.** `mpAreaUnit k R a = (R² + a²)^(k+1)` is the horizon's area over the area of the unit sphere. For `k = 0` it is the
tree's Kerr area over `4π` (`mpAreaUnit_kerr`), which `RH.GravityLaw.Horizon.area_eq_integral` takes from the metric. For `k ≥ 1`
it is Myers and Perry's formula, a definition here; `mp_first_law` shows it is the quantity the surface gravity is paired with.

**The first law** (`mp_first_law`): along any differentiable change of `(R, a)`,
`(k + 1) dμ = κ d(area) + (k + 1) Ω d(μ a)`, with the record's `mpKappa`, `mpOmega`. So `mp_area_grows_iff`: below the extremal
spin the area does not decrease exactly when `dμ ≥ Ω d(μ a)`.

**The irreducible mass.** The hole without spin of the same area has horizon radius `√(R² + a²)` (`mpAreaUnit_static`,
`mpAreaUnit_static_iff`); `mpIrr` is its mass parameter.
* `mpIrr_ratio`: `μ_irr/μ = R/√(R² + a²)`, and `mpIrr_share`: its square is `R²/(R² + a²)`, in every even dimension. For one plane
  it is `RH.PenroseProcess.irrShare` (`mpIrr_share_kerr`), and on a rung the ratio of `RH.HawkingRungs.mp_ratio`
  (`irrShare_eq_mp_ratio`).
* `planes_share`: with `k + 1` planes, `(k + 1)·(μ_irr/μ)² ≥ ½` exactly when the horizon is the outer one, and `= ½` exactly at the
  extremal spin; `extremal_planes_half` with `RH.GluedGenus.rotationPlanes`.
* `mpIrr_extremal`: at the extremal spin `μ_irr/μ = 1/√(2k + 2) = 1/√(d − 2)`. It falls with the dimension and tends to `0`
  (`extremal_ratio_strictAnti`, `extremal_ratio_tendsto`). `cell_irr`, `cell_numbers`: in the eight-dimensional cell it is
  `1/√6`, between `0.408` and `0.4084`, and `59.2%` of the mass can be mined.
* `partner_share`: the partner of the rung `D = 2k + 2` has the share `1/D = normInner D`, where the rung has `1 − 1/D`.

**The stiffness.** `mined_eq_stiffness`: for Kerr, `1 − irrShare = pairStiff r₊ r₋`, the stiffness of the pair of horizons, and
`area_eq_areaOut`, `innerArea_eq_areaIn`: the areas of `YangMills.HoloCoupling` are the tree's. `mined_eq_twist`: so the part of
`M²` that can be mined is minus the second derivative, at zero twist, of `log (r₊ + r₋ cos θ)`. `mp_stiffness`: in every even
dimension `1 − (μ_irr/μ)² = pairStiff R² a²`.

What is not here: the area for `k ≥ 1` as an integral of the metric; odd dimensions and unequal spins; the split of a body in the
higher-dimensional ergoregion.

On the proof path: the `½` of the extremal hole is one number in every even dimension, the sum over the rotation planes of the
irreducible share, and what is left of the share is the stiffness that the Yang–Mills side bounds.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseProcess

open Real Filter Topology RH.KerrComplexTime RH.FabricEntropy RH.QueensKerr

variable {k : ℕ} {R a : ℝ}

/-! ## The area and the first law -/

/-- The horizon's area over the area of the unit sphere of its dimension, `(R² + a²)^(k+1)`. -/
def mpAreaUnit (k : ℕ) (R a : ℝ) : ℝ := (R ^ 2 + a ^ 2) ^ (k + 1)

/-- It is the mass parameter times the horizon radius. -/
theorem mpAreaUnit_eq (k : ℕ) (hR : 0 < R) (a : ℝ) : mpAreaUnit k R a = mpMass k R a * R := (mpMass_mul k hR a).symm

/-- **For one plane it is the tree's Kerr area over `4π`.** -/
theorem mpAreaUnit_kerr (M a : ℝ) : area M a = 4 * π * mpAreaUnit 0 (rp M a) a := by simp [mpAreaUnit, area]

theorem mpKappa_pos (hR : 0 < R) (h : a ^ 2 < (2 * k + 1) * R ^ 2) : 0 < mpKappa k R a := by
  unfold mpKappa
  exact div_pos (by linarith) (by positivity)

/-- **The first law in every even dimension**: along a differentiable change `(ρ, α)` of the horizon radius and the spin,
`(k + 1) dμ = κ d(area) + (k + 1) Ω d(μ a)`. -/
theorem mp_first_law (k : ℕ) {ρ α : ℝ → ℝ} {ρ' α' t : ℝ} (hρ : HasDerivAt ρ ρ' t) (hα : HasDerivAt α α' t) (h0 : 0 < ρ t) :
    (k + 1) * deriv (fun s => mpMass k (ρ s) (α s)) t =
      mpKappa k (ρ t) (α t) * deriv (fun s => mpAreaUnit k (ρ s) (α s)) t +
        (k + 1) * mpOmega (ρ t) (α t) * deriv (fun s => mpMass k (ρ s) (α s) * α s) t := by
  have hS : HasDerivAt (fun s => ρ s ^ 2 + α s ^ 2) (2 * ρ t * ρ' + 2 * α t * α') t :=
    ((hρ.pow 2).add (hα.pow 2)).congr_deriv (by push_cast; ring)
  have hA : HasDerivAt (fun s => (ρ s ^ 2 + α s ^ 2) ^ (k + 1))
      ((k + 1 : ℕ) * (ρ t ^ 2 + α t ^ 2) ^ k * (2 * ρ t * ρ' + 2 * α t * α')) t :=
    (hS.pow (k + 1)).congr_deriv (by rw [Nat.add_sub_cancel])
  have hμ := hA.fun_div hρ h0.ne'
  have hJ := hμ.mul hα
  have eA : deriv (fun s => mpAreaUnit k (ρ s) (α s)) t = _ := hA.deriv
  have eμ : deriv (fun s => mpMass k (ρ s) (α s)) t = _ := hμ.deriv
  have eJ : deriv (fun s => mpMass k (ρ s) (α s) * α s) t = _ := hJ.deriv
  have hR0 : ρ t ≠ 0 := h0.ne'
  have hS0 : ρ t ^ 2 + α t ^ 2 ≠ 0 := by positivity
  rw [eA, eμ, eJ, mpKappa, mpOmega]
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- **The area does not decrease exactly when `dμ ≥ Ω d(μ a)`**, below the extremal spin. -/
theorem mp_area_grows_iff (k : ℕ) {ρ α : ℝ → ℝ} {ρ' α' t : ℝ} (hρ : HasDerivAt ρ ρ' t) (hα : HasDerivAt α α' t)
    (h0 : 0 < ρ t) (hsub : α t ^ 2 < (2 * k + 1) * ρ t ^ 2) :
    0 ≤ deriv (fun s => mpAreaUnit k (ρ s) (α s)) t ↔
      mpOmega (ρ t) (α t) * deriv (fun s => mpMass k (ρ s) (α s) * α s) t ≤ deriv (fun s => mpMass k (ρ s) (α s)) t := by
  have hk := mpKappa_pos (k := k) h0 hsub
  have h := mp_first_law k hρ hα h0
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  generalize deriv (fun s => mpAreaUnit k (ρ s) (α s)) t = dA at *
  generalize deriv (fun s => mpMass k (ρ s) (α s) * α s) t = dJ at *
  generalize deriv (fun s => mpMass k (ρ s) (α s)) t = dμ at *
  generalize mpKappa k (ρ t) (α t) = κ at *
  generalize mpOmega (ρ t) (α t) = Ω at *
  have h2 : ((k : ℝ) + 1) * (dμ - Ω * dJ) = κ * dA := by linear_combination h
  constructor
  · intro hA
    have h3 : 0 ≤ ((k : ℝ) + 1) * (dμ - Ω * dJ) := by rw [h2]; exact mul_nonneg hk.le hA
    have h4 := (mul_nonneg_iff_of_pos_left hk1).1 h3
    linarith
  · intro h1
    have h3 : 0 ≤ κ * dA := by rw [← h2]; exact mul_nonneg hk1.le (sub_nonneg.2 h1)
    exact (mul_nonneg_iff_of_pos_left hk).1 h3

/-! ## The irreducible mass -/

/-- **The hole without spin of the same area has horizon radius `√(R² + a²)`**, in every even dimension. -/
theorem mpAreaUnit_static (k : ℕ) (R a : ℝ) : mpAreaUnit k (√(R ^ 2 + a ^ 2)) 0 = mpAreaUnit k R a := by
  rw [mpAreaUnit, mpAreaUnit, Real.sq_sqrt (by positivity)]
  norm_num

/-- **No other radius has that area.** -/
theorem mpAreaUnit_static_iff (k : ℕ) {r₀ : ℝ} (hr : 0 < r₀) (R a : ℝ) :
    mpAreaUnit k r₀ 0 = mpAreaUnit k R a ↔ r₀ = √(R ^ 2 + a ^ 2) := by
  refine ⟨fun h => ?_, fun h => by rw [h, mpAreaUnit_static]⟩
  unfold mpAreaUnit at h
  have h1 := (pow_left_inj₀ (by positivity) (by positivity) (Nat.succ_ne_zero k)).1 h
  have h2 : r₀ ^ 2 = R ^ 2 + a ^ 2 := by linarith
  rw [← h2, Real.sqrt_sq hr.le]

/-- The irreducible mass parameter: that of the hole without spin of the same area. -/
def mpIrr (k : ℕ) (R a : ℝ) : ℝ := mpMass k (√(R ^ 2 + a ^ 2)) 0

/-- `μ_irr = (R² + a²)^k √(R² + a²)`. -/
theorem mpIrr_eq (k : ℕ) (hR : 0 < R) (a : ℝ) : mpIrr k R a = (R ^ 2 + a ^ 2) ^ k * √(R ^ 2 + a ^ 2) := by
  have hS : 0 < R ^ 2 + a ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hS
  rw [mpIrr, mpMass, Real.sq_sqrt hS.le, div_eq_iff hs.ne', mul_assoc, Real.mul_self_sqrt hS.le, pow_succ]
  ring

/-- **The irreducible mass over the mass is `R/√(R² + a²)`, in every even dimension.** -/
theorem mpIrr_ratio (k : ℕ) (hR : 0 < R) (a : ℝ) : mpIrr k R a / mpMass k R a = R / √(R ^ 2 + a ^ 2) := by
  have hS : 0 < R ^ 2 + a ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hS
  have hm := mpMass_pos k hR a
  rw [mpIrr_eq k hR, div_eq_div_iff hm.ne' hs.ne', mul_assoc, Real.mul_self_sqrt hS.le, ← pow_succ, ← mpMass_mul k hR a]
  ring

/-- **The irreducible share is `R²/(R² + a²)`**, the squared axis ratio of the horizon, the same in every even dimension. -/
theorem mpIrr_share (k : ℕ) (hR : 0 < R) (a : ℝ) : (mpIrr k R a / mpMass k R a) ^ 2 = R ^ 2 / (R ^ 2 + a ^ 2) := by
  rw [mpIrr_ratio k hR, div_pow, Real.sq_sqrt (by positivity)]

/-- For one plane the mass parameter is `2M`. -/
theorem mpMass_kerr {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : mpMass 0 (rp M a) a = 2 * M := by
  have hr := rp_pos hM a
  rw [mpMass, zero_add, pow_one, rp_sq_add h ha, div_eq_iff hr.ne']

/-- **For one plane the share is that of the Kerr hole.** -/
theorem mpIrr_share_kerr {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    (mpIrr 0 (rp M a) a / mpMass 0 (rp M a) a) ^ 2 = irrShare M a := by
  have hr := rp_pos hM a
  rw [mpIrr_share 0 hr, rp_sq_add h ha, irrShare_eq ha h hM, rp_add_rm, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **On a rung the share is the Myers–Perry ratio of `RH.HawkingRungs.mp_ratio`.** -/
theorem irrShare_eq_mp_ratio {D : ℝ} (hD : 2 ≤ D) :
    irrShare (RH.OpenAIERH.Tensor.rungMass D) (RH.OpenAIERH.Tensor.rungSpin D) =
      RH.OpenAIERH.Tensor.kerrRp (RH.OpenAIERH.Tensor.rungMass D) (RH.OpenAIERH.Tensor.rungSpin D) ^ 2 /
        (RH.OpenAIERH.Tensor.kerrRp (RH.OpenAIERH.Tensor.rungMass D) (RH.OpenAIERH.Tensor.rungSpin D) ^ 2 +
          RH.OpenAIERH.Tensor.rungSpin D ^ 2) := by
  have h0 : D ≠ 0 := by linarith
  rw [RH.HawkingRungs.mp_ratio hD]
  show irrShare (D / 4) (√(D - 1) / 2) = (D - 1) / D
  rw [irrShare_fold hD, YangMills.HorizonFlip.normOuter]
  field_simp

/-! ## The half, in every even dimension -/

/-- **The planes' shares add to at least `½` exactly when the horizon is the outer one, and to `½` exactly at the extremal spin.** -/
theorem planes_share (k : ℕ) (hR : 0 < R) (a : ℝ) :
    (1 / 2 ≤ (k + 1) * (mpIrr k R a / mpMass k R a) ^ 2 ↔ a ^ 2 ≤ (2 * k + 1) * R ^ 2) ∧
      ((k + 1) * (mpIrr k R a / mpMass k R a) ^ 2 = 1 / 2 ↔ a ^ 2 = (2 * k + 1) * R ^ 2) := by
  have hS : 0 < R ^ 2 + a ^ 2 := by positivity
  rw [mpIrr_share k hR, ← mul_div_assoc, le_div_iff₀ hS, div_eq_iff hS.ne']
  constructor <;> constructor <;> intro h <;> linarith

/-- **At the extremal spin the rotation planes' shares add to `½`**, with the record's count of planes. -/
theorem extremal_planes_half (k : ℕ) (hR : 0 < R) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    (RH.GluedGenus.rotationPlanes (2 * k + 4) : ℝ) * (mpIrr k R a / mpMass k R a) ^ 2 = 1 / 2 := by
  rw [(partner_planes k).1]
  push_cast
  exact (planes_share k hR a).2.2 hext

/-- **At the extremal spin `μ_irr/μ = 1/√(2k + 2)`**, that is `1/√(d − 2)` in `d = 2k + 4` dimensions. -/
theorem mpIrr_extremal (k : ℕ) (hR : 0 < R) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    mpIrr k R a / mpMass k R a = 1 / √(2 * k + 2) := by
  have e : R ^ 2 + (2 * k + 1) * R ^ 2 = (2 * k + 2) * R ^ 2 := by ring
  have hs : 0 < √(2 * (k : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
  rw [mpIrr_ratio k hR, hext, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le, div_eq_div_iff (by positivity) hs.ne']
  ring

/-- **It falls with the dimension.** -/
theorem extremal_ratio_strictAnti : StrictAnti (fun k : ℕ => 1 / √(2 * (k : ℝ) + 2)) := by
  intro k l hkl
  have h1 : (k : ℝ) < l := by exact_mod_cast hkl
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_lt_sqrt (by positivity) (by linarith))

/-- **It tends to `0`.** -/
theorem extremal_ratio_tendsto : Tendsto (fun k : ℕ => 1 / √(2 * (k : ℝ) + 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun k => by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)

theorem sqrt_six_bounds : (2.449 : ℝ) < √6 ∧ √6 < 2.45 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The eight-dimensional cell**, three equal spins `√5 r₀` and horizon `r₀`: `μ_irr/μ = 1/√6`. -/
theorem cell_irr {r₀ : ℝ} (h : 0 < r₀) : mpIrr 2 r₀ (√5 * r₀) / mpMass 2 r₀ (√5 * r₀) = 1 / √6 := by
  rw [mpIrr_extremal 2 h (cell_extremal r₀)]
  norm_num

/-- **The thesis's number for dimension eight**: `1/√6` is between `0.408` and `0.4084`, and `1 − 1/√6`, the part of the cell's mass
that can be mined, between `0.5916` and `0.592`. -/
theorem cell_numbers : (0.408 : ℝ) < 1 / √6 ∧ 1 / √6 < 0.4084 ∧ (0.5916 : ℝ) < 1 - 1 / √6 ∧ 1 - 1 / √6 < 0.592 := by
  obtain ⟨h1, h2⟩ := sqrt_six_bounds
  have hs : (0 : ℝ) < √6 := by linarith
  have a1 : (0.408 : ℝ) < 1 / √6 := by rw [lt_div_iff₀ hs]; linarith
  have a2 : 1 / √6 < (0.4084 : ℝ) := by rw [div_lt_iff₀ hs]; linarith
  exact ⟨a1, a2, by linarith, by linarith⟩

/-- **The partner of the rung `D = 2k + 2`** (`RungDimension`), the extremal hole in `D + 2` dimensions with its horizon at `½` and
the rung's spin, has the share `1/D = normInner D`; the rung itself has `normOuter D = 1 − 1/D`. -/
theorem partner_share (k : ℕ) :
    (mpIrr k (1 / 2) (spinOf k) / mpMass k (1 / 2) (spinOf k)) ^ 2 = YangMills.HorizonFlip.normInner (rungOf k) ∧
      irrShare (rungOf k / 4) (spinOf k) = YangMills.HorizonFlip.normOuter (rungOf k) := by
  refine ⟨?_, irrShare_fold (rungOf_ge k)⟩
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [mpIrr_share k (by norm_num), spinOf_sq, YangMills.HorizonFlip.normInner, rungOf,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## The stiffness -/

/-- **The outer area of `YangMills.HoloCoupling` on the pair of horizons is the tree's area.** -/
theorem area_eq_areaOut {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) : YangMills.HoloCoupling.areaOut (rp M a) (rm M a) = area M a := by
  rw [YangMills.HoloCoupling.areaOut, YangMills.HoloCoupling.kerrArea, rp_mul_rm h ha, area]

/-- **So is the inner one.** -/
theorem innerArea_eq_areaIn {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) :
    YangMills.HoloCoupling.areaIn (rp M a) (rm M a) = innerArea M a := by
  rw [YangMills.HoloCoupling.areaIn, YangMills.HoloCoupling.kerrArea, rp_mul_rm h ha, innerArea]

/-- **What can be mined is the stiffness**: `1 − M_irr²/M²` is the stiffness of the pair of horizons, the inner horizon's share of
the area. -/
theorem mined_eq_stiffness {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    1 - irrShare M a = YangMills.ErgoStiffness.pairStiff (rp M a) (rm M a) := by
  have h2 : rp M a + rm M a ≠ 0 := by rw [rp_add_rm]; positivity
  rw [irrShare_eq ha h hM, YangMills.ErgoStiffness.pairStiff]
  field_simp
  ring

/-- **It is minus the second derivative, at zero twist, of `log (r₊ + r₋ cos θ)`.** -/
theorem mined_eq_twist {M a : ℝ} (ha : 0 < a) (h : a < M) :
    -(deriv (deriv fun t => Real.log (YangMills.ErgoStiffness.twistTrace (rp M a) (rm M a) t)) 0) = 1 - irrShare M a := by
  rw [YangMills.ErgoStiffness.neg_deriv2_log_twistTrace (rm_pos h ha) (rp_gt_rm h ha),
    mined_eq_stiffness ha.le h.le (ha.trans h)]

/-- **In every even dimension** what is left of the share is the stiffness of the pair `(R², a²)`. -/
theorem mp_stiffness (k : ℕ) (hR : 0 < R) (a : ℝ) :
    1 - (mpIrr k R a / mpMass k R a) ^ 2 = YangMills.ErgoStiffness.pairStiff (R ^ 2) (a ^ 2) := by
  have hS : R ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [mpIrr_share k hR, YangMills.ErgoStiffness.pairStiff]
  field_simp
  ring

end RH.PenroseProcess
