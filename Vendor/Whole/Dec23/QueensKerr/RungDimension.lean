import Vendor.Whole.Dec23.QueensKerr.MyersPerryErgo
import Vendor.Whole.Dec22.HartnollAdelic.ThermoHalf

/-!
# The rung `D` and the spacetime dimension `D + 2`

`D` has two meanings in the record. As a spacetime dimension (`RH.GluedGenus.rotationPlanes`, `RH.RungHoles`) a hole has `D − 1` space
directions and `⌊(D − 1)/2⌋` rotation planes. As a rung (`RH.KerrComplexTime`) `D` is the four-dimensional Kerr hole of mass `D/4` and
spin `√(D − 1)/2`, with horizons `½` and `(D − 1)/2`. This file joins them for even `D = 2k + 2`: the partner of the rung `D` is the
hole in `D + 2 = 2k + 4` spacetime dimensions with all `D/2 = k + 1` spins equal and extremal.

* **One horizon surface** (`partner_horizon`): with its horizon at `½` and the rung's spin, the partner is extremal
  (`partner_extremal`), and the meridian surface of its horizon is the surface of the rung's inner horizon, metric for metric. The
  angular velocities agree (`partner_omega`) and its mass parameter is `2 (D/4)^(D/2)` (`partner_mass`), `2M` for Kerr.
* **`D` is the only rung for `k + 1` planes** (`partner_iff`). In the count `(D − 1)/2` with half-integers, those planes are the
  partner's `spinAxis (D + 2)` less `½` and the rung's `spinAxis D` plus `½` (`partner_axis`).
* **The curvature at the pole of the partner's ergosurface** is `−((D − 1)/D)/R²` (`partner_pole`), the ratio
  `r₊²/(r₊² + a²)` of the rung (`partner_pole_ratio`).
* **The eight-dimensional cell is the partner of the rung `6`**, `D − 1 = 5`; the partner of the rung `8`, `D − 1 = 7`, has ten
  dimensions and four planes (`cell_rung`).

The surface gravities differ: the partner is cold, and the rung's inner horizon has `κ₋ = (D − 2)/D` (`partner_cold`).

On the proof path: ties the rungs of `RH.KerrComplexTime.rh_iff_corner` to the higher-dimensional holes of `MyersPerryErgo.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology RH.KerrComplexTime

/-! ## The inner horizon of Kerr -/

/-- The metric that Kerr induces on the inner horizon `r = r₋` at a constant time: the `dθ²` coefficient. -/
def innerE (M a θ : ℝ) : ℝ := kerr M a (rm M a) θ 0 0 1 0

/-- Its `dφ²` coefficient. -/
def innerG (M a θ : ℝ) : ℝ := kerr M a (rm M a) θ 0 0 0 1

/-- **The inner horizon is the surface `oblE`, `oblG` at `R = r₋`**, as the outer one is at `r₊`. -/
theorem inner_eq {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hr : 0 < rm M a) :
    innerE M a = oblE (rm M a) a ∧ innerG M a = oblG (rm M a) a := by
  constructor <;> funext θ
  · unfold innerE kerr oblE; ring
  · have e0 := rm_sq_add h ha
    have hS := oblE_pos hr a θ
    have hE : oblE (rm M a) a θ = rm M a ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
    rw [oblG, oblF, mul_pow, div_pow, Real.sq_sqrt hS.le, innerG, kerr, ← hE]
    have := hS.ne'
    field_simp
    rw [hE]
    linear_combination sin θ ^ 2 * (-(a ^ 2 * sin θ ^ 2) * e0 + a ^ 2 * (rm M a ^ 2 + a ^ 2) * sin_sq_add_cos_sq θ)

/-! ## The rung and its partner -/

/-- The rung with `k + 1` planes in its partner: `D = 2k + 2`. -/
def rungOf (k : ℕ) : ℝ := 2 * k + 2

/-- The spin of that rung, `√(D − 1)/2`. -/
def spinOf (k : ℕ) : ℝ := √(rungOf k - 1) / 2

theorem rungOf_ge (k : ℕ) : 2 ≤ rungOf k := by unfold rungOf; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

theorem spinOf_sq (k : ℕ) : spinOf k ^ 2 = (2 * k + 1) / 4 := by
  rw [spinOf, div_pow, Real.sq_sqrt (by linarith [rungOf_ge k]), rungOf]; ring

theorem spinOf_pos (k : ℕ) : 0 < spinOf k := by
  have := rungOf_ge k
  exact div_pos (Real.sqrt_pos.2 (by linarith)) two_pos

theorem spinOf_le (k : ℕ) : spinOf k ≤ rungOf k / 4 := by
  have := rungOf_ge k
  rw [← sq_le_sq₀ (spinOf_pos k).le (by positivity), spinOf_sq, rungOf]
  nlinarith [sq_nonneg (k : ℝ)]

/-- The rung's inner horizon is at `½`, at the cold rung `D = 2` too. -/
theorem rm_rungOf (k : ℕ) : rm (rungOf k / 4) (spinOf k) = 1 / 2 := by
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (rungOf k / 4) ^ 2 - spinOf k ^ 2 = (k / 2) ^ 2 := by rw [spinOf_sq, rungOf]; ring
  rw [rm, D, e, Real.sqrt_sq (by positivity), rungOf]; ring

/-- **The partner's dimension and planes**: in `D + 2 = 2k + 4` spacetime dimensions there are `k + 1` rotation planes, `D/2`. -/
theorem partner_planes (k : ℕ) : RH.GluedGenus.rotationPlanes (2 * k + 4) = k + 1 ∧ ((k + 1 : ℕ) : ℝ) = rungOf k / 2 := by
  constructor
  · unfold RH.GluedGenus.rotationPlanes; omega
  · rw [rungOf]; push_cast; ring

/-- **The half planes on both sides**: in Tom's count `spinAxis D = (D − 1)/2`, half-integers allowed, the partner's dimension `D + 2` has
its `k + 1` whole planes plus `½`, and the rung `D` has them less `½`, which is its outer horizon. At `k = 2` the three planes lie
between `7/2` for the dimension `8` and `5/2` for the rung `6`. -/
theorem partner_axis (k : ℕ) :
    RH.FoldOrbits.spinAxis (rungOf k + 2) = (k + 1 : ℕ) + 1 / 2 ∧ RH.FoldOrbits.spinAxis (rungOf k) = (k + 1 : ℕ) - 1 / 2 ∧
      rp (rungOf k / 4) (spinOf k) = RH.FoldOrbits.spinAxis (rungOf k) := by
  refine ⟨by rw [RH.FoldOrbits.spinAxis, rungOf]; push_cast; ring, by rw [RH.FoldOrbits.spinAxis, rungOf]; push_cast; ring, ?_⟩
  have := rp_add_rm (M := rungOf k / 4) (a := spinOf k)
  rw [rm_rungOf] at this
  rw [RH.FoldOrbits.spinAxis]; linarith

/-- **The partner is extremal**: with the rung's spin and its horizon at `½`, `a² = (2k + 1) R²`. -/
theorem partner_extremal (k : ℕ) : spinOf k ^ 2 = (2 * k + 1) * (1 / 2 : ℝ) ^ 2 := by rw [spinOf_sq]; ring

/-- **Only this rung**: the spin `√(D − 1)/2` is extremal for `k + 1` planes and a horizon at `½` exactly when `D = 2k + 2`. -/
theorem partner_iff (k : ℕ) {D : ℝ} (hD : 1 ≤ D) : (√(D - 1) / 2) ^ 2 = (2 * k + 1) * (1 / 2 : ℝ) ^ 2 ↔ D = rungOf k := by
  rw [div_pow, Real.sq_sqrt (by linarith), rungOf]
  constructor <;> intro h <;> linarith

/-- **One horizon surface**: at a constant time the meridian surface of the partner's horizon, in `D + 2` dimensions, carries the
metric that the four-dimensional Kerr hole of the rung `D` has on its inner horizon. -/
theorem partner_horizon (k : ℕ) :
    mpHorE k (1 / 2) (spinOf k) = innerE (rungOf k / 4) (spinOf k) ∧
      mpHorG k (1 / 2) (spinOf k) = innerG (rungOf k / 4) (spinOf k) := by
  have h := inner_eq (spinOf_pos k).le (spinOf_le k) (by rw [rm_rungOf]; norm_num)
  rw [rm_rungOf] at h
  rw [h.1, h.2]
  exact mpHor_eq k (by norm_num) _

/-- The partner's horizon turns at the angular velocity of the rung's inner horizon. -/
theorem partner_omega (k : ℕ) : mpOmega (1 / 2) (spinOf k) = omm (rungOf k / 4) (spinOf k) := by rw [mpOmega, omm, rm_rungOf]

/-- **The temperatures differ**: the partner is cold, and the rung's inner horizon has surface gravity `(D − 2)/D`. -/
theorem partner_cold (k : ℕ) : mpKappa k (1 / 2) (spinOf k) = 0 ∧ km (rungOf k / 4) (spinOf k) = (rungOf k - 2) / rungOf k := by
  constructor
  · rw [mpKappa, partner_extremal]; simp
  · have h2 := rungOf_ge k
    have e : rp (rungOf k / 4) (spinOf k) = rungOf k / 2 - 1 / 2 := by
      have := rp_add_rm (M := rungOf k / 4) (a := spinOf k); rw [rm_rungOf] at this; linarith
    rw [km, rm_rungOf, e, spinOf_sq, rungOf]
    have : (0 : ℝ) < 2 * k + 2 := by positivity
    field_simp
    ring

/-- The partner's mass parameter is `2 M^(k+1)` with `M = D/4` the rung's mass. -/
theorem partner_mass (k : ℕ) : mpMass k (1 / 2) (spinOf k) = 2 * (rungOf k / 4) ^ (k + 1) := by
  rw [mpMass, spinOf_sq, show (1 / 2 : ℝ) ^ 2 + (2 * k + 1) / 4 = rungOf k / 4 by rw [rungOf]; ring]; ring

/-- **The curvature at the pole of the extremal ergosurface** in `D + 2` dimensions is `−((D − 1)/D)/R²`. -/
theorem partner_pole {k : ℕ} {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    Tendsto (gaussK (mpErgoE k R a) (mpErgoG k R a)) (𝓝[>] 0) (𝓝 (-((rungOf k - 1) / rungOf k / R ^ 2))) := by
  have h := tendsto_gaussK_mpErgo_extremal hR ha hext
  have e : (2 * (k : ℝ) + 1) ^ 2 / ((2 * k + 2) * a ^ 2) = (rungOf k - 1) / rungOf k / R ^ 2 := by
    have : (0 : ℝ) < 2 * k + 1 := by positivity
    rw [hext, rungOf]; field_simp; ring
  rwa [e] at h

/-- `(D − 1)/D` is `r₊²/(r₊² + a²)` at the rung's outer horizon, `RH.HawkingRungs.mp_ratio`. -/
theorem partner_pole_ratio (k : ℕ) :
    rp (rungOf k / 4) (spinOf k) ^ 2 / (rp (rungOf k / 4) (spinOf k) ^ 2 + spinOf k ^ 2) = (rungOf k - 1) / rungOf k :=
  RH.HawkingRungs.mp_ratio (rungOf_ge k)

/-- **The cell's rung is `6`, not `8`**: the eight-dimensional cell (three planes) is the partner of the rung `6`, whose inner horizon has
`a² = 5 r₋²`; the partner of the rung `8`, with `a² = 7 r₋²`, lives in ten dimensions and has four planes. -/
theorem cell_rung :
    (RH.GluedGenus.rotationPlanes 8 = 3 ∧ rungOf 2 = 6 ∧ spinOf 2 ^ 2 = 5 * rm (rungOf 2 / 4) (spinOf 2) ^ 2 ∧
      spinOf 2 = √5 * (1 / 2)) ∧
    (RH.GluedGenus.rotationPlanes 10 = 4 ∧ rungOf 3 = 8 ∧ spinOf 3 ^ 2 = 7 * rm (rungOf 3 / 4) (spinOf 3) ^ 2) := by
  refine ⟨⟨rfl, by norm_num [rungOf], by rw [rm_rungOf, spinOf_sq]; norm_num, ?_⟩, rfl, by norm_num [rungOf],
    by rw [rm_rungOf, spinOf_sq]; norm_num⟩
  rw [spinOf, show rungOf 2 - 1 = 5 by norm_num [rungOf]]; ring

end RH.QueensKerr
