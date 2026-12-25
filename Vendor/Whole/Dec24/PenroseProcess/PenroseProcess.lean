import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Carter
import Vendor.Whole.Nov08.Superradiance
import Vendor.Whole.Nov17.YmGapNewer.HorizonFlip

/-!
# The Penrose process on the tree's Kerr hole

Tom, 2026-12-24, sent Physics Espresso, "Can We Mine a Black Hole? The Penrose Process" (after Penrose 1969, Penrose–Floyd 1971,
Christodoulou 1970; the single event is Chandrasekhar, *The Mathematical Theory of Black Holes*, §65). The article's numbers are
`20.7%` for one event, `29.3%` in all, and `70.7%` for the irreducible mass. The tree had the geometry: the metric `RH.QueensKerr.kerr`,
the ergosurface `ergoR` where `∂_t` is null, the horizons `rp`, `rm`, the area `RH.FabricEntropy.area` as a function of `(M, J)`, the
first law `RH.GravityLaw.Horizon.first_law`, the conserved `energy`, `angMomZ` and Carter's `radial_equation`, and the superradiant
band `RH.KerrSuperradiance.Superradiant`. Nothing named the process or the irreducible mass. This file states them on those objects.

**The irreducible mass.** `irrSq M a = A₊/16π`.
* `irrSq_eq`: `M_irr² = M r₊/2`. `mass_sq_two_horizons`: `M² = A₊/16π + A₋/16π`. `irrSqInner_eq_rot`: the inner horizon's part is the
  rotational energy `J²/(4 M_irr²)`, so `christodoulou`: `M² = M_irr² + J²/(4 M_irr²)`.
* `irrShare M a = M_irr²/M²` is `r₊/(r₊ + r₋)` (`irrShare_eq`), `A₊/(A₊ + A₋)` (`irrShare_area`), and `2·irrShare − 1 = T_R/T_L`
  (`irrShare_temps`). It lies in `[½, 1]` and is `½` exactly at the extremal spin (`half_le_irrShare`, `irrShare_le_one`,
  `irrShare_eq_half_iff`).
* `extractable_le`, `extractable_extremal`: `M − M_irr ≤ (1 − 1/√2) M`, with equality at `a = M`. `numbers`: `1 − 1/√2` is `29.3%`,
  `1/√2` is `70.7%`, `(√2 − 1)/2` is `20.7%`, and the third is the product of the first two.

**What the hole can absorb.** `area_grows_iff`: along a change `(δM, δJ)` the area does not decrease exactly when `δM ≥ Ω₊ δJ`, and
it is unchanged exactly when `δM = Ω₊ δJ` (`area_fixed_iff`); both are `first_law_mass`. `penrose_step`: if the hole loses mass and
its area does not decrease, it loses angular momentum, and the energy that comes out is at most `Ω₊ |δJ|`. `superradiant_iff_area`:
the superradiant band of `RH.KerrSuperradiance` is where absorbing the mode `(ω, m)` would shrink the horizon.

**The ergoregion.** `kerr_dt_pos_iff`, `kerr_dt_ergoregion`: `∂_t` is spacelike exactly where `r² + a² cos²θ < 2Mr`, so between the
outer horizon and the ergosurface.

**The split.** `Turning` is `radial_equation` with `ṙ = 0` in the equatorial plane (`turning_of_geodesic`). A body of unit mass and
unit energy at a turning point at radius `r` breaks into two photons at turning points, energy and angular momentum conserved. Then
`E₁ E₂ = (1 − 2M/r)/4 = −g_tt/4` (`split_energies`, `split_energies_metric`): one photon has negative energy exactly where `∂_t` is
spacelike (`split_neg_iff`), and the energies are `(1 ± √(2M/r))/2` (`split_roots`). The one that escapes has at most `(1 + √2)/2`
(`escape_le`), and at the horizon it has `(1 + M/M_irr)/2` (`escape_horizon`), which is `(1 + √2)/2` at the extremal spin
(`escape_extremal`).

**On the hole of a Hecke eigenvalue** (`M = λ/4`, `a = √q/2`, `RH.FabricEntropy`). `irrShare_hole`: the share is `α/λ = α/(α + β)`,
the larger Frobenius root over the eigenvalue; `irrShare_roots` for any real roots `α ≥ β > 0`. At the photon `λ = q + 1` it is
`q/(q + 1)` (`irrShare_photon`), with `2·irrShare − 1 = tanh` of the rapidity (`irrShare_photon_tanh`); on the fold rung `D` it is
`YangMills.HorizonFlip.normOuter D = 1 − 1/D` (`irrShare_fold`), the outer horizon's share of `2M` that the record already had as the
squared axis ratio and the flattening. At the Ramanujan edge `λ = 2√q` it is `½` (`irrShare_edge`).

**Off the real axis.** `shareC_re_half_iff`: for complex `α`, `β` the number `α/(α + β)` has real part `½` exactly when `|α| = |β|`.
`share_line_iff`: read at a point `s` at the prime `q`, `α = q^s`, `β = q^(1−s)`, the real part is `½` exactly when `Re s = ½`.
`share_attractor`: for the complex horizon `z/2` of the over-extremal hole (`RH.FabricEntropy.complex_horizon`) `z/A` has real part
`½`.

What is not here: that a causal momentum crossing the horizon has `E ≥ Ω₊ L` is not derived from the metric, it is the condition in
`area_grows_iff`; the split is stated for turning points that are given, and no orbit is constructed; Wald's bound for a body that
does not start from rest is not stated. The holes with more rotation planes, in every even dimension, and the join of the share to
the Yang–Mills stiffness are in `MyersPerryProcess.lean`.

On the proof path: the `½` of the extremal hole, `M_irr²/M² = ½`, is the real part of the share on the critical line, and off the
line the two shares `α/(α + β)`, `β/(α + β)` are those of the two horizons that `r ↦ 2M − r` exchanges.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseProcess

open Real RH.KerrComplexTime RH.FabricEntropy RH.QueensKerr RH.BoostRotation RH.GravityLaw RH.GravityLaw.Horizon
  RH.GravityLaw.KerrGeodesic

variable {M a : ℝ}

/-! ## The irreducible mass -/

/-- The square of the irreducible mass, `M_irr² = A₊/16π`, with the tree's area of the outer horizon. -/
def irrSq (M a : ℝ) : ℝ := area M a / (16 * π)

/-- The same for the inner horizon, `A₋/16π`. -/
def irrSqInner (M a : ℝ) : ℝ := innerArea M a / (16 * π)

/-- `M_irr² = M r₊/2`. -/
theorem irrSq_eq (ha : 0 ≤ a) (h : a ≤ M) : irrSq M a = M * rp M a / 2 := by
  have hπ := pi_pos
  rw [irrSq, area, rp_sq_add h ha, div_eq_div_iff (by positivity) (by norm_num)]
  ring

/-- `A₋/16π = M r₋/2`. -/
theorem irrSqInner_eq (ha : 0 ≤ a) (h : a ≤ M) : irrSqInner M a = M * rm M a / 2 := by
  have hπ := pi_pos
  rw [irrSqInner, innerArea, rm_sq_add h ha, div_eq_div_iff (by positivity) (by norm_num)]
  ring

/-- **The mass squared is shared between the two horizons**: `M² = A₊/16π + A₋/16π`. -/
theorem mass_sq_two_horizons (ha : 0 ≤ a) (h : a ≤ M) : M ^ 2 = irrSq M a + irrSqInner M a := by
  rw [irrSq_eq ha h, irrSqInner_eq ha h]
  linear_combination (-M / 2) * rp_add_rm (M := M) (a := a)

/-- **The inner horizon's part is the rotational energy**: `A₋/16π = J²/(4 M_irr²)`. -/
theorem irrSqInner_eq_rot (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    irrSqInner M a = angMom M a ^ 2 / (4 * irrSq M a) := by
  have hr : 0 < rp M a := rp_pos hM a
  rw [irrSqInner_eq ha h, irrSq_eq ha h, angMom, div_eq_div_iff (by norm_num) (by positivity)]
  linear_combination (2 * M ^ 2) * rp_mul_rm h ha

/-- **Christodoulou's mass formula** `M² = M_irr² + J²/(4 M_irr²)`. -/
theorem christodoulou (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    M ^ 2 = irrSq M a + angMom M a ^ 2 / (4 * irrSq M a) := by
  rw [← irrSqInner_eq_rot ha h hM]
  exact mass_sq_two_horizons ha h

/-- The irreducible share of the mass squared, `M_irr²/M²`. -/
def irrShare (M a : ℝ) : ℝ := irrSq M a / M ^ 2

/-- **The share is the outer horizon's part of `r₊ + r₋`.** -/
theorem irrShare_eq (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : irrShare M a = rp M a / (rp M a + rm M a) := by
  rw [irrShare, irrSq_eq ha h, rp_add_rm, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **It is the outer area over the sum of the two areas.** -/
theorem irrShare_area (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    irrShare M a = area M a / (area M a + innerArea M a) := by
  have hπ := pi_pos
  have h2 : rp M a + rm M a = 2 * M := rp_add_rm
  have hd : 4 * π * (2 * M * rp M a) + 4 * π * (2 * M * rm M a) = 16 * π * M ^ 2 := by
    linear_combination (8 * π * M) * h2
  rw [irrShare_eq ha h hM, area, innerArea, rp_sq_add h ha, rm_sq_add h ha, hd, h2,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **Twice the share less one is the ratio of the temperatures of the CFT**, `T_R/T_L`. -/
theorem irrShare_temps (ha : 0 < a) (h : a ≤ M) : 2 * irrShare M a - 1 = RH.KerrCFT.tR M a / RH.KerrCFT.tL M a := by
  have hM : 0 < M := ha.trans_le h
  have hπ := pi_pos
  have h2 : rp M a + rm M a = 2 * M := rp_add_rm
  have hrm : rm M a = 2 * M - rp M a := by linarith
  rw [irrShare_eq ha.le h hM, RH.KerrCFT.tR, RH.KerrCFT.tL, h2, hrm]
  field_simp
  ring

/-- The share through the root: `(1 + √(M² − a²)/M)/2`. -/
theorem irrShare_eq_D (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : irrShare M a = (1 + D M a / M) / 2 := by
  rw [irrShare_eq ha h hM, rp_add_rm, rp]
  field_simp

/-- **At least half of `M²` is irreducible.** -/
theorem half_le_irrShare (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : 1 / 2 ≤ irrShare M a := by
  rw [irrShare_eq_D ha h hM]
  have hD : 0 ≤ D M a := by unfold D; positivity
  have : 0 ≤ D M a / M := div_nonneg hD hM.le
  linarith

theorem irrShare_le_one (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : irrShare M a ≤ 1 := by
  rw [irrShare_eq_D ha h hM]
  have hD : D M a ≤ M := by
    unfold D
    calc √(M ^ 2 - a ^ 2) ≤ √(M ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
      _ = M := Real.sqrt_sq hM.le
  have : D M a / M ≤ 1 := (div_le_one hM).2 hD
  linarith

/-- **Exactly half is irreducible at the extremal spin, and only there.** -/
theorem irrShare_eq_half_iff (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : irrShare M a = 1 / 2 ↔ a = M := by
  rw [irrShare_eq_D ha h hM]
  constructor
  · intro h1
    have h2 : D M a / M = 0 := by linarith
    have h3 : D M a = 0 := by
      rcases div_eq_zero_iff.1 h2 with h3 | h3
      · exact h3
      · exact absurd h3 hM.ne'
    unfold D at h3
    have h4 := Real.sqrt_eq_zero'.1 h3
    refine le_antisymm h ?_
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < M + a)]
  · intro h1
    subst h1
    simp [D]

/-- **The most that can be mined**: `M − M_irr ≤ (1 − 1/√2) M`. -/
theorem extractable_le (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : M - √(irrSq M a) ≤ (1 - 1 / √2) * M := by
  have h1 : M ^ 2 / 2 ≤ irrSq M a := by
    have := half_le_irrShare ha h hM
    rw [irrShare, le_div_iff₀ (by positivity)] at this
    linarith
  have h2 : √(M ^ 2 / 2) = M / √2 := by rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le]
  have h3 := Real.sqrt_le_sqrt h1
  rw [h2] at h3
  have h4 : (1 - 1 / √2) * M = M - M / √2 := by ring
  linarith

/-- **At the extremal spin it is all mined**: `M − M_irr = (1 − 1/√2) M`. -/
theorem extractable_extremal (hM : 0 < M) : M - √(irrSq M M) = (1 - 1 / √2) * M := by
  have h1 : irrSq M M = M ^ 2 / 2 := by
    have := (irrShare_eq_half_iff hM.le le_rfl hM).2 rfl
    rw [irrShare, div_eq_iff (by positivity)] at this
    linarith
  rw [h1, Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le]
  ring

/-- **At a fixed angular momentum the mass is least at the extremal spin**: `J ≤ M²`, with equality exactly at `a = M`. This is the
reading of `docs/DERIVATION_CHAIN_CLEAN.md` line 5446 (the extremal hole as the state of least energy) that holds: at a fixed `J`
nothing more comes out of the extremal hole, while at a fixed `M` it is the hole with the most to give (`extractable_extremal`). -/
theorem angMom_le_mass_sq (h : a ≤ M) (hM : 0 < M) : angMom M a ≤ M ^ 2 ∧ (angMom M a = M ^ 2 ↔ a = M) := by
  unfold angMom
  refine ⟨by nlinarith, fun h1 => ?_, fun h1 => by rw [h1]; ring⟩
  have h2 : M * (a - M) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hM.ne'
  · linarith

theorem sqrt_two_bounds : (1.414 : ℝ) < √2 ∧ √2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The article's three numbers**: `1 − 1/√2` is `29.3%`, `1/√2` is `70.7%`, `(√2 − 1)/2` is `20.7%`, and the gain of one event is
the product of the other two. -/
theorem numbers : (0.2925 : ℝ) < 1 - 1 / √2 ∧ 1 - 1 / √2 < 0.2935 ∧ (0.7065 : ℝ) < 1 / √2 ∧ 1 / √2 < 0.7075 ∧
    (0.2065 : ℝ) < (√2 - 1) / 2 ∧ (√2 - 1) / 2 < 0.2075 ∧ (√2 - 1) / 2 = (1 - 1 / √2) * (1 / √2) := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith
  rw [e]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  linear_combination (1 / 4) * hs

/-! ## What the hole can absorb -/

theorem kp_spin_pos {x : ℝ × ℝ} (hx : x ∈ subExtremal) : 0 < kp x.1 (spin x) := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [kp_spin hx]; positivity

theorem omp_spin_pos {x : ℝ × ℝ} (hx : x ∈ subExtremal) (hJ : 0 < x.2) : 0 < omp x.1 (spin x) := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [omp_spin hx]; positivity

/-- **The area does not decrease exactly when `δM ≥ Ω₊ δJ`**, along any change `v = (δM, δJ)` of the hole: the first law. -/
theorem area_grows_iff {x : ℝ × ℝ} (hx : x ∈ subExtremal) (v : ℝ × ℝ) :
    0 ≤ fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x v ↔ omp x.1 (spin x) * v.2 ≤ v.1 := by
  have hk := kp_spin_pos hx
  have h := first_law_mass hx v
  have hc : 0 < kp x.1 (spin x) / (8 * π) := by positivity
  generalize fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x v = d at *
  generalize kp x.1 (spin x) / (8 * π) = c at *
  constructor
  · intro h0
    have := mul_nonneg hc.le h0
    linarith
  · intro h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hc (not_le.1 hneg)
    linarith

/-- **The area is unchanged exactly when `δM = Ω₊ δJ`**: the reversible changes. -/
theorem area_fixed_iff {x : ℝ × ℝ} (hx : x ∈ subExtremal) (v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x v = 0 ↔ v.1 = omp x.1 (spin x) * v.2 := by
  have hk := kp_spin_pos hx
  have h := first_law_mass hx v
  have hc : 0 < kp x.1 (spin x) / (8 * π) := by positivity
  generalize fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x v = d at *
  generalize kp x.1 (spin x) / (8 * π) = c at *
  constructor
  · intro h0
    rw [h0, mul_zero, zero_add] at h
    exact h
  · intro h1
    have h2 : c * d = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hc.ne'
    · exact h3

/-- **A Penrose step.** If the hole turns the positive way, loses mass, and its area does not decrease, then it loses angular momentum
and the energy that comes out is at most `Ω₊` times the angular momentum that comes out. -/
theorem penrose_step {x : ℝ × ℝ} (hx : x ∈ subExtremal) (hJ : 0 < x.2) {v : ℝ × ℝ}
    (hA : 0 ≤ fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x v) (hv : v.1 < 0) :
    v.2 < 0 ∧ -v.1 ≤ omp x.1 (spin x) * -v.2 := by
  have hΩ := omp_spin_pos hx hJ
  have h1 := (area_grows_iff hx v).1 hA
  refine ⟨?_, by linarith⟩
  by_contra hc
  have := mul_nonneg hΩ.le (not_lt.1 hc)
  linarith

/-- **The superradiant band is where absorbing the mode would shrink the horizon**: `0 < ω < m Ω₊` exactly when `ω > 0` and the area
decreases along `(δM, δJ) = (ω, m)`. -/
theorem superradiant_iff_area {x : ℝ × ℝ} (hx : x ∈ subExtremal) (ω : ℝ) (m : ℤ) :
    RH.KerrSuperradiance.Superradiant (omp x.1 (spin x)) ω m ↔
      0 < ω ∧ fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x (ω, (m : ℝ)) < 0 := by
  have h2 : fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x (ω, (m : ℝ)) < 0 ↔ ω < (m : ℝ) * omp x.1 (spin x) := by
    rw [← not_le, area_grows_iff hx, not_le]
    show ω < omp x.1 (spin x) * (m : ℝ) ↔ ω < (m : ℝ) * omp x.1 (spin x)
    rw [mul_comm]
  rw [h2]
  rfl

/-! ## The ergoregion -/

/-- `g_tt = 2Mr/Σ − 1`. -/
theorem kerr_dt (M a r θ : ℝ) : kerr M a r θ 1 0 0 0 = 2 * M * r / (r ^ 2 + a ^ 2 * cos θ ^ 2) - 1 := by
  unfold kerr; ring

/-- **`∂_t` is spacelike exactly where `r² + a² cos²θ < 2Mr`.** -/
theorem kerr_dt_pos_iff {r θ : ℝ} (hr : 0 < r) :
    0 < kerr M a r θ 1 0 0 0 ↔ r ^ 2 + a ^ 2 * cos θ ^ 2 < 2 * M * r := by
  have hS : 0 < r ^ 2 + a ^ 2 * cos θ ^ 2 := by positivity
  rw [kerr_dt, sub_pos, lt_div_iff₀ hS, one_mul]

/-- **Between the outer horizon and the ergosurface `∂_t` is spacelike.** -/
theorem kerr_dt_ergoregion (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {r θ : ℝ} (h1 : rp M a ≤ r) (h2 : r < ergoR M a θ) :
    0 < kerr M a r θ 1 0 0 0 := by
  have hw := Real.sq_sqrt (disc_nonneg ha h θ)
  have hD : 0 ≤ D M a := by unfold D; positivity
  have hr : 0 < r := (rp_pos hM a).trans_le h1
  rw [kerr_dt_pos_iff hr]
  unfold ergoR at h2
  unfold rp at h1
  have hlt : r - M < √(M ^ 2 - a ^ 2 * cos θ ^ 2) := by linarith
  have := mul_pos (sub_pos.2 hlt) (by linarith : 0 < √(M ^ 2 - a ^ 2 * cos θ ^ 2) + (r - M))
  nlinarith [this, hw]

/-! ## The split -/

/-- A turning point of the radial motion in the equatorial plane, for a body of squared mass `μsq`, energy `E` and angular momentum
`L`: Carter's `radial_equation` with `ṙ = 0` and `K = (L − aE)²`. -/
def Turning (M a r μsq E L : ℝ) : Prop :=
  (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 = Del M a r * ((L - a * E) ^ 2 + μsq * r ^ 2)

/-- **A curve in the equatorial plane with `ṙ = θ̇ = 0` at a parameter is at a turning point there**, with the conserved quantities
of `RH.GravityLaw.KerrGeodesic`. -/
theorem turning_of_geodesic {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain M a) (hθ : γ t 2 = π / 2)
    (hvθ : vel γ t 2 = 0) (hvr : vel γ t 1 = 0) :
    Turning M a (γ t 1) (massSq M a γ t) (energy M a γ t) (angMomZ M a γ t) := by
  have h := radial_equation hp
  have hc : carter M a γ t = (a * energy M a γ t - angMomZ M a γ t) ^ 2 := by
    rw [carter, mom_two hp.1, hvθ, hθ]; simp
  rw [hvr, hc] at h
  unfold Turning
  linear_combination -h

/-- **The split.** A body of unit mass and unit energy at a turning point at radius `r` breaks into two photons at turning points,
with energy and angular momentum conserved. Then the product of the photons' energies is `(1 − 2M/r)/4`. -/
theorem split_energies {r L₀ E₁ L₁ E₂ L₂ : ℝ} (hr : 0 < r) (hΔ : Del M a r ≠ 0)
    (h0 : Turning M a r 1 1 L₀) (h1 : Turning M a r 0 E₁ L₁) (h2 : Turning M a r 0 E₂ L₂)
    (hE : E₁ + E₂ = 1) (hL : L₁ + L₂ = L₀) :
    E₁ * E₂ = (1 - 2 * M / r) / 4 := by
  unfold Turning at h0 h1 h2
  have hΔf : Del M a r = r ^ 2 - 2 * M * r + a ^ 2 := rfl
  generalize Del M a r = Δ at *
  subst hL
  obtain rfl : E₂ = 1 - E₁ := by linarith
  obtain ⟨X₁, hX₁⟩ : ∃ X, X = E₁ * (r ^ 2 + a ^ 2) - a * L₁ := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ Y, Y = L₁ - a * E₁ := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X, X = (1 - E₁) * (r ^ 2 + a ^ 2) - a * L₂ := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y, Y = L₂ - a * (1 - E₁) := ⟨_, rfl⟩
  have k1 : X₁ ^ 2 = Δ * Y₁ ^ 2 := by rw [hX₁, hY₁]; linear_combination h1
  have k2 : X₂ ^ 2 = Δ * Y₂ ^ 2 := by rw [hX₂, hY₂]; linear_combination h2
  have k0 : (X₁ + X₂) ^ 2 = Δ * ((Y₁ + Y₂) ^ 2 + r ^ 2) := by rw [hX₁, hY₁, hX₂, hY₂]; linear_combination h0
  have hP : 2 * (X₁ * X₂) = Δ * (2 * (Y₁ * Y₂) + r ^ 2) := by linear_combination k0 - k1 - k2
  have hQ : Y₁ * Y₂ = -(r ^ 2) / 4 := by
    have hsq : Δ ^ 2 * ((2 * (Y₁ * Y₂) + r ^ 2) ^ 2 - 4 * (Y₁ * Y₂) ^ 2) = 0 := by
      linear_combination (-(2 * (X₁ * X₂) + Δ * (2 * (Y₁ * Y₂) + r ^ 2))) * hP + 4 * X₂ ^ 2 * k1 + 4 * Δ * Y₁ ^ 2 * k2
    have h3 := (mul_eq_zero.1 hsq).resolve_left (pow_ne_zero 2 hΔ)
    have h4 : r ^ 2 * (4 * (Y₁ * Y₂) + r ^ 2) = 0 := by linear_combination h3
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith
  have hPv : X₁ * X₂ = Δ * r ^ 2 / 4 := by linear_combination (1 / 2) * hP + Δ * hQ
  have hC : X₁ * Y₂ + X₂ * Y₁ = 0 := by
    have hC2 : (X₁ * Y₂ + X₂ * Y₁) ^ 2 = 0 := by
      linear_combination Y₂ ^ 2 * k1 + Y₁ ^ 2 * k2 + 2 * (Y₁ * Y₂) * hPv + 2 * Δ * (Y₁ * Y₂) * hQ
    exact pow_eq_zero_iff (two_ne_zero) |>.1 hC2
  have e1 : E₁ * r ^ 2 = X₁ + a * Y₁ := by rw [hX₁, hY₁]; ring
  have e2 : (1 - E₁) * r ^ 2 = X₂ + a * Y₂ := by rw [hX₂, hY₂]; ring
  have hmain : E₁ * (1 - E₁) * r ^ 4 = r ^ 3 * (r - 2 * M) / 4 := by
    have e3 : E₁ * (1 - E₁) * r ^ 4 = (X₁ + a * Y₁) * (X₂ + a * Y₂) := by rw [← e1, ← e2]; ring
    rw [e3]
    linear_combination hPv + a * hC + a ^ 2 * hQ + (r ^ 2 / 4) * hΔf
  have hr4 : r ^ 4 ≠ 0 := by positivity
  have hfin : E₁ * (1 - E₁) = r ^ 3 * (r - 2 * M) / 4 / r ^ 4 := by
    rw [eq_div_iff hr4]; exact hmain
  rw [hfin]
  field_simp

/-- **The product of the two energies is `−g_tt/4`**, with `g_tt` the metric on `∂_t` at the split. -/
theorem split_energies_metric {r L₀ E₁ L₁ E₂ L₂ : ℝ} (hr : 0 < r) (hΔ : Del M a r ≠ 0)
    (h0 : Turning M a r 1 1 L₀) (h1 : Turning M a r 0 E₁ L₁) (h2 : Turning M a r 0 E₂ L₂)
    (hE : E₁ + E₂ = 1) (hL : L₁ + L₂ = L₀) :
    E₁ * E₂ = -kerr M a r (π / 2) 1 0 0 0 / 4 := by
  have e : r ^ 2 + a ^ 2 * cos (π / 2) ^ 2 = r ^ 2 := by simp
  rw [split_energies hr hΔ h0 h1 h2 hE hL, kerr_dt, e]
  field_simp
  ring

/-- **One photon has negative energy exactly when the split is where `∂_t` is spacelike.** -/
theorem split_neg_iff {r L₀ E₁ L₁ E₂ L₂ : ℝ} (hr : 0 < r) (hΔ : Del M a r ≠ 0)
    (h0 : Turning M a r 1 1 L₀) (h1 : Turning M a r 0 E₁ L₁) (h2 : Turning M a r 0 E₂ L₂)
    (hE : E₁ + E₂ = 1) (hL : L₁ + L₂ = L₀) :
    E₁ * E₂ < 0 ↔ 0 < kerr M a r (π / 2) 1 0 0 0 := by
  rw [split_energies_metric hr hΔ h0 h1 h2 hE hL]
  constructor <;> intro h <;> linarith

/-- **The two energies are `(1 ± √(2M/r))/2`.** -/
theorem split_roots (hM : 0 ≤ M) {r L₀ E₁ L₁ E₂ L₂ : ℝ} (hr : 0 < r) (hΔ : Del M a r ≠ 0)
    (h0 : Turning M a r 1 1 L₀) (h1 : Turning M a r 0 E₁ L₁) (h2 : Turning M a r 0 E₂ L₂)
    (hE : E₁ + E₂ = 1) (hL : L₁ + L₂ = L₀) :
    (E₁ = (1 + √(2 * M / r)) / 2 ∧ E₂ = (1 - √(2 * M / r)) / 2) ∨
      (E₁ = (1 - √(2 * M / r)) / 2 ∧ E₂ = (1 + √(2 * M / r)) / 2) := by
  have hp := split_energies hr hΔ h0 h1 h2 hE hL
  have hs : (2 * E₁ - 1) ^ 2 = √(2 * M / r) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linear_combination (-4) * hp + 4 * E₁ * hE
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h3 | h3
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- **What escapes is at most `(1 + √2)/2` of what went in**, for a split at `r ≥ M`; every horizon has `r₊ ≥ M`. -/
theorem escape_le (hM : 0 < M) {r : ℝ} (hr : M ≤ r) : (1 + √(2 * M / r)) / 2 ≤ (1 + √2) / 2 := by
  have h1 : 2 * M / r ≤ 2 := by rw [div_le_iff₀ (hM.trans_le hr)]; linarith
  have h2 := Real.sqrt_le_sqrt h1
  linarith

/-- **At the horizon the root is the mass over the irreducible mass**: `√(2M/r₊) = M/M_irr`, so what escapes is `(1 + M/M_irr)/2`. -/
theorem escape_horizon (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) : √(2 * M / rp M a) = M / √(irrSq M a) := by
  have hr := rp_pos hM a
  have e : 2 * M / rp M a = M ^ 2 / (M * rp M a / 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [irrSq_eq ha h, e, Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le]

/-- **At the horizon of the extremal hole it is `(1 + √2)/2`**: the gain `20.7%`. -/
theorem escape_extremal (hM : 0 < M) : (1 + √(2 * M / rp M M)) / 2 = (1 + √2) / 2 := by
  have e : rp M M = M := by simp [rp, D]
  rw [e, mul_div_assoc, div_self hM.ne', mul_one]

/-! ## On the hole of a Hecke eigenvalue -/

theorem hole_le {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) : √q / 2 ≤ lam / 4 := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, Real.sq_sqrt hq.le]
  linarith

/-- **On the hole of `λ` the share is the larger Frobenius root over the eigenvalue**: `M_irr²/M² = α/λ = α/(α + β)`. -/
theorem irrShare_hole {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) :
    irrShare (lam / 4) (√q / 2) = frobA q lam / lam := by
  rw [irrShare_eq (by positivity) (hole_le hq hl h) (by positivity), rp_add_rm, rp_hole hq,
    div_eq_div_iff (by positivity) hl.ne']
  ring

/-- **For real roots `α ≥ β > 0`**, the hole of `λ = α + β` at `q = αβ` has the share `α/(α + β)`. -/
theorem irrShare_roots {α β : ℝ} (hβ : 0 < β) (hαβ : β ≤ α) :
    irrShare ((α + β) / 4) (√(α * β) / 2) = α / (α + β) := by
  have hα : 0 < α := hβ.trans_le hαβ
  have hd : (α + β) ^ 2 - 4 * (α * β) = (α - β) ^ 2 := by ring
  have hf : frobA (α * β) (α + β) = α := by
    unfold frobA; rw [hd, Real.sqrt_sq (by linarith)]; ring
  rw [irrShare_hole (by positivity) (by positivity) (by nlinarith [sq_nonneg (α - β)]), hf]

/-- **At the photon `λ = q + 1` the share is `q/(q + 1)`.** -/
theorem irrShare_photon {q : ℝ} (hq : 1 ≤ q) : irrShare ((q + 1) / 4) (√q / 2) = q / (q + 1) := by
  rw [irrShare_hole (by linarith) (by linarith) (four_q_le_photon q), (frob_photon hq).1]

/-- **There `2·share − 1` is `tanh` of the rapidity**, the photon's `S_R/S_L` of `RH.FabricEntropy.photon_right_left`. -/
theorem irrShare_photon_tanh {q : ℝ} (hq : 1 ≤ q) : 2 * irrShare ((q + 1) / 4) (√q / 2) - 1 = tanh (rapidity q) := by
  have h0 : q + 1 ≠ 0 := by linarith
  rw [irrShare_photon hq, ← (photon_right_left hq).2]
  field_simp
  ring

/-- **On the fold rung `D` the share is the record's `normOuter D = 1 − 1/D`**, the outer horizon in units of `2M`. -/
theorem irrShare_fold {D : ℝ} (hD : 2 ≤ D) :
    irrShare (D / 4) (√(D - 1) / 2) = YangMills.HorizonFlip.normOuter D := by
  have h0 : D ≠ 0 := by linarith
  have e : D / 4 = ((D - 1) + 1) / 4 := by ring
  have e2 : D - 1 + 1 = D := by ring
  rw [e, irrShare_photon (by linarith), e2, YangMills.HorizonFlip.normOuter]
  field_simp

/-- **At the Ramanujan edge `λ = 2√q` the share is `½`.** -/
theorem irrShare_edge {q : ℝ} (hq : 0 < q) : irrShare (2 * √q / 4) (√q / 2) = 1 / 2 := by
  have hs := Real.sqrt_pos.2 hq
  have e : √q / 2 = 2 * √q / 4 := by ring
  rw [e]
  exact (irrShare_eq_half_iff (by positivity) le_rfl (by positivity)).2 rfl

/-! ## Off the real axis -/

/-- **`α/(α + β)` has real part `½` exactly when `|α| = |β|`.** -/
theorem shareC_re_half_iff {α β : ℂ} (h : α + β ≠ 0) : (α / (α + β)).re = 1 / 2 ↔ ‖α‖ = ‖β‖ := by
  have hn : 0 < Complex.normSq (α + β) := Complex.normSq_pos.2 h
  have hN : Complex.normSq (α + β) = (α.re + β.re) * (α.re + β.re) + (α.im + β.im) * (α.im + β.im) := by
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  have key : (α / (α + β)).re - 1 / 2 =
      (Complex.normSq α - Complex.normSq β) / (2 * Complex.normSq (α + β)) := by
    have hne : Complex.normSq (α + β) ≠ 0 := hn.ne'
    have e : ∀ x N : ℝ, N ≠ 0 → (α.re * (α.re + β.re) / N + α.im * (α.im + β.im) / N - 1 / 2 = x / (2 * N) ↔
        2 * (α.re * (α.re + β.re) + α.im * (α.im + β.im)) - N = x) := by
      intro x N hN'
      rw [← add_div, div_sub_div _ _ hN' two_ne_zero,
        div_eq_div_iff (mul_ne_zero hN' two_ne_zero) (mul_ne_zero two_ne_zero hN')]
      constructor
      · intro h1
        have h2 : ((α.re * (α.re + β.re) + α.im * (α.im + β.im)) * 2 - N * 1 - x) * (2 * N) = 0 := by
          linear_combination h1
        rcases mul_eq_zero.1 h2 with h3 | h3
        · linarith
        · exact absurd h3 (mul_ne_zero two_ne_zero hN')
      · intro h1
        rw [← h1]; ring
    rw [Complex.div_re, Complex.add_re, Complex.add_im, Complex.normSq_apply α, Complex.normSq_apply β, e _ _ hne, hN]
    ring
  have hnn : ‖α‖ = ‖β‖ ↔ Complex.normSq α = Complex.normSq β := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [hnn]
  constructor
  · intro h1
    have h2 : (Complex.normSq α - Complex.normSq β) / (2 * Complex.normSq (α + β)) = 0 := by
      rw [← key, h1]; norm_num
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (by positivity)
  · intro h1
    have h2 := key
    rw [h1, sub_self, zero_div] at h2
    linarith

/-- **Read at a point `s` at the prime `q`**, `α = q^s` and `β = q^(1−s)`: the share has real part `½` exactly on the critical
line. -/
theorem share_line_iff {q : ℝ} (hq : 1 < q) {s : ℂ} (h : (q : ℂ) ^ s + (q : ℂ) ^ (1 - s) ≠ 0) :
    ((q : ℂ) ^ s / ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s))).re = 1 / 2 ↔ s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  rw [shareC_re_half_iff h, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.norm_cpow_eq_rpow_re_of_pos hq0,
    Complex.sub_re, Complex.one_re]
  constructor
  · intro h1
    have h2 := (Real.rpow_le_rpow_left_iff hq).1 h1.le
    have h3 := (Real.rpow_le_rpow_left_iff hq).1 h1.ge
    linarith
  · intro h1
    rw [h1]; norm_num

/-- **On the over-extremal side** the complex horizon is `z/2` with `z = attractor A q` and `2M = A/2`
(`RH.FabricEntropy.complex_horizon`), so its share is `z/A`, and that has real part `½`. -/
theorem share_attractor {A q : ℝ} (hA : A ≠ 0) : (attractor A q / (A : ℂ)).re = 1 / 2 := by
  rw [Complex.div_ofReal_re]
  show A / 2 / A = 1 / 2
  field_simp

end RH.PenroseProcess
