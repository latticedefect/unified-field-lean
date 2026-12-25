import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Nov17.YmGapNewer.ErgoHecke
import Vendor.Whole.Nov17.YmGapNewer.ZeroPair
import Vendor.Whole.Nov17.YmGapNewer.BlockAndCurve
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Dec14.KerrCFT.KerrCFT
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy
import Vendor.Whole.Dec23.QueensKerr.QueensKerr
import Vendor.Whole.Dec23.QueensKerr.CellRotations
import Vendor.Whole.Dec24.GravityLaw.Kasner
import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Taub
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec24.PlaneJoins.HalfSpacePlane
import Vendor.Whole.Dec14.HeckeGauge.HeckeGauge

/-!
# "Rapidity Gravity" against the record: the cell that boosts, the frozen Friedmann equation, the bound `32/27`

Tom, 2026-12-24, on S. Sharma's research note "Rapidity Gravity. Special relativity for the momenta of space, and the origin
of The Singularity Theory" (22 December 2026, 9 pages): "this may be bullshit or useful to us". This file is the answer in Lean.

The note's postulate (G): in a space of cells of size `√Δ` the extrinsic curvature `k` is a rapidity per unit length, and the
constraint of general relativity contains the velocity `β = tanh(√Δ k)` in place of `√Δ k`. Loop quantum cosmology puts the
rotation `sin` there. The record has had this pair since 2026-12-13 as `RH.BoostRotation`: the vacuum of a step of degree `q + 1`
is a boost at the rapidity `η = ½ log q`, matter is a rotation by `θ`. What is proved here:

**1. The cell (Lemma 1 of the note).** `frame_deriv`, `frame_unit`, `frame_velocity`: along a curve of normal curvature `k` in a
flat plane the unit normal is `(cosh ks, sinh ks)`; it solves `n' = k e`, `e' = k n`, and after the length `ℓ` it moves at the
velocity `tanh(kℓ)` against the normal at the start.

**2. Quanta (Theorem 1).** `redshift_law`: a continuous speed with `v(0) = 1` and `v(E₁ + E₂) = v(E₁) v(E₂)` is `e^(−λE)`.
`momentum_deriv`, `speed_of_momentum`, `speed_deriv`: with `v = dE/dP` this is `P = (e^(λE) − 1)/λ`, `v = 1/(1 + λP)`,
`dv/dP = −λ v²`. `exponent_two`: `d log v/dE = −a v^(n−2)` holds along it only for `n = 2`.

**3. The universe (Section 4).** `tanh_hasDerivAt`: the response of the velocity is `1 − β²`. `constraint_deriv`: for a cell
function `f` the derivative of the constraint `−ρ* f(√Δ k)²` in `k`; with `{k, V} = 4πG` and `H = V̇/3V`, which are taken from the
note and not derived here, it is `−(3/4πG) H` for `H = hubble Δ (f) (f')`. **`frozen_friedmann`**: on the constraint,
`H² = (8πG/3) ρ (1 − ρ/ρ*)²`, `ρ* = 3/(8πGΔ)`. `row_boost`, `row_rotation`, `row_momentum`: the rows `tanh`, `sin`, `sinh` of
the note's table. `boost_rate_pos`, `rotation_rate_neg`: the boost's rate keeps its sign at every rapidity, the rotation's turns
negative past a quarter turn. `boost_rate_le_exp`: the rate is at most `4 e^(−2x)`. `boost_rate_sq_le`: `H²Δ ≤ 4/27`, reached at
`ρ = ρ*/3`.

**4. The same in the record's variable `q = e^(2η)`, and on the photon hole.** `response_eq_kappa`: the response `1 − β²` at the
rapidity of the rung `q` is ym_gap's contraction `κ = 4q/(q + 1)²` (`RH.BoostRotation.kappa_eq_sech_sq`). `rate_rung`: the rate is
`(q − 1)/(q + 1) · 4q/(q + 1)²`. **`frozen_friedmann_rung`**: the factor `(1 − ρ/ρ*)²` of the frozen Friedmann equation is `κ²`.
**`velocity_hole`**: the velocity of the cell at the rung `q` is, on the hole `M = (q + 1)/4`, `a = √q/2` of the record, the ratio
`T_R/T_L` (`RH.KerrCFT.photon_velocity`), the ratio `S_R/S_L` (`RH.FabricEntropy.photon_right_left`) and the ergosurface's total
curvature over `4π` (`RH.QueensKerr.ergoCurvature_photon`). `response_hole`: the response is `(1/(2πT_L))²`
(`RH.KerrCFT.photon_left_inverse`). **`frozen_friedmann_hole`**: `ρ/ρ* = (T_R/T_L)²` and `H² = (8πG/3) ρ (1/(2πT_L))⁴`.
`rate_inner_horizon`: on the rung `D` of `RH.HawkingPage`, at the rapidity `β_D/2`, the rate of the boost is `Ω₋ κ₋²`
(`tanh_betaRung`, `sech_betaRung`). In ym_gap's own files, in the build since 2026-12-24 (Tom: "bring SurfaceGravity ErgoHecke
BlockAndCurve ZeroPair into the build"): **`velocity_ergoHecke`**: on the hole of `ErgoHecke` the velocity is `2 r₊ κ₊`, the
freezing factor `2 r₊ Ω₊` and the response `(2 r₊ Ω₊)²` (`kappa_eq_tanh`, `outer_omega`, `classKappa_eq`).
`velocity_surfaceGravity`: it is the velocity of the pair of horizons `(q/2, ½)` and of the pair `(q, 1)`, and `4π r₊ T`
(`YangMills.SurfaceGravity.fold_velocity_q`, `YangMills.ZeroPair.velocity_pole`, `velocity_eq_hawking`). `response_spin`: the
response is the squared spin `a²/M²` (`velocity_sq_add_spin_sq`). `velocity_quaternion`: for a half-step quaternion of trace `2`
and norm `q + 1` the velocity is `−cos 2θ` and the ladder value of its square is `4β²`
(`YangMills.BlockAndCurve.cos_two_angle_of_diag`, `ladderOf_sq_of_diag`).

**5. The angle and the rapidity (Theorem 2) are the record's Wick angle.** ym_gap's `WickAngle` (2026-11-23, in the build since
today as `Vendor/Whole/Nov17/YmGapNewer/WickAngle.lean`) has the Gudermannian `gd u = arctan(sinh u)` with `sin_gd`, `cos_gd`.
`holonomy_angle`: the note's holonomy angle of the rapidity `x` is `gd x`; `holonomy_angle_unique`. `gd_hasDerivAt`: its slope is
`cos(gd x)`, the note's freezing factor `χ = dθ/dx = cos θ`. `velocity_eq_sin_wickAngle`, `response_eq_cos_sq`: at the rung `q`
the velocity is `sin(wickAngle q)` and the response `cos²(wickAngle q)`. `wick_decay`: at that angle the decay per step
`2√q cos θ/(q + 1)` of `RH.BoostRotation.decay_ratio` is `κ`.

**6. The 3+1 theory is the record's DeWitt form on the velocities.** `kinetic_eq_dewitt`, `kinetic_eq_wallLattice`: the kinetic
Hamiltonian (8) of the note is `RH.GravityLaw.DeWittWave.dewitt` of `β = tanh(√Δ k)` over `16πGΔ`, that is `−RH.WallLattice.dewitt β`
over `8πGΔ`. `kinetic_deriv`: its derivative in `k₀` is `−(1 − β₀²)(β₁ + β₂)/(8πG√Δ)`, the right-hand side of (9).

**7. The universal bound (Result 1), proved.** The note found `32/27` "numerically from 400 random starts". `rates_abs_le`: for
velocities in `[−1, 1]` each rate is at most `32/27` in absolute value. `trace_abs_le`: so is their sum. `rates_attained`: both
are reached at `(1, 1/3, 1/3)`. `attained_at_rung_two`: `1/3` is the velocity of the rung `q = 2` of the record
(`RH.BoostRotation.tanh_rapidity_two`, level 23). `rung_rate`, `rung_rate_le`, `rung_rate_eq_iff`: on `(1, v, v)` with `v` the
velocity of the rung `q` the rate is `8q²/(q + 1)³`, at most `32/27`, with equality exactly at `q = 2`. `volume_bound`: a volume
with `V' = K V`, `K ≥ −c`, is at least `V(0) e^(−ct)`.

**8. The ends of the vacuum collapse are the two ends of the record's epochs.** `end_forced`: with two velocities at `−1` the
DeWitt form vanishes exactly when the third is `½`. `kasnerEnd_null`, `kasnerEnd_rates`: `(−1, −1, ½)` is null with rates
`(−¾, −¾, ¾)`. **`kasnerEnd_eq_epoch_one`**: it is `−3/2` times the exponents `kasner 1`, the Schwarzschild epoch of the record
(`RH.BilliardBound.kasner_one`), where the ordered range `[1, ∞)` of `RH.GravityLaw.Kasner.kasner_ordered_iff` starts.
`kasnerEnd_velocity`, `kasnerEnd_wick`: `½` is the velocity of the rung `q = 3`, the sine of its Wick angle `π/6`
(`WickAngle.wickAngle_three`). `kasnerEnd_rate_cell`: the rate `¾` is the decay `cos(π/6)/cosh η₃` of the order-6 cell rotation
(`RH.QueensKerr.h_gap`). `flatEnd_null`, `flatEnd_rates`, `flat_end_forced`, **`flatEnd_limit`**: the other end `(0, 0, −1)` is minus
the limit of `kasner u` as `u → ∞`, the triple that is no epoch (`RH.GravityLaw.Kasner.end_not_epoch`).

**8b. The frozen Friedmann equation is the cubic of the Kasner exponents.** The exponents of the epoch `u` are the roots of
`X³ − X² + 256/j(−u)` (`RH.BilliardBound.kasner_cubic`, `j` Legendre's invariant). **`friedmann_kasner`**: for each exponent `p`,
the density `y = 1 − p` has `y (1 − y)² = 256/j(−u)`. **`frozen_friedmann_epoch`**: at the density `ρ/ρ* = 1 − p` the boost's rate
has `Δ H² = 256/j(−u)`. `kasner_mem_unit`: for `u ≥ 0` the second and third exponents are such densities. **`max_rate_schwarzschild`**:
the largest rate `4/27` of `boost_rate_sq_le` is `256/1728`, the corner `j = 1728` of the Schwarzschild epoch
(`RH.BilliardBound.schwarzschild_j`), the epoch at which the collapse also ends.

**9. The core (Theorem 4 (c), (d)).** `core_gt_cell`: from the constraint (13) inside the horizon, `r² > Δ`. `core_radius`: at the
end, `r² = Δ/(1 − (1 − b)²)`.

**10. Einstein's equations at one wall already have this form.** `taub_boost`: in the Taub solution of the record
(`RH.GravityLaw.BianchiTwo.taub`, the vacuum equations of Bianchi II) the velocity of the wall direction is `−k tanh(2k(t − s))`
(`deriv_hit`), the velocity of a rapidity that grows linearly with the time, and the wall term `e^(4 b₀)` is `4k²(1 − β²)`, the
response (`exp_four_hit`). `taub_below_light`: that velocity stays below the Kasner velocity `k` at every time.

**11. The glue step of the lattices is Lemma 1 at the rapidity `log p`** (the author, 2026-12-25: "when you glue two of them
together, can you derive the rule in my note, that the rapidity between neighbouring slices is k√Δ?"). `RH.D16Rung.map_nbrIso`
proves that the step from an even lattice to its Kneser neighbour at `p` is, on the lattice plus one hyperbolic plane, a shear,
the Lorentz boost `boostU p`, and a shear, and `boost_rapidity` gives that boost the rapidity `log p`; `boostU_iterate`
(`PlaneJoins/IsogenyBoost.lean`) adds the rapidities of repeated steps. **`glue_step_iff`**: the frame of Lemma 1 across a cell of
length `ℓ` at normal curvature `k` is that boost exactly when `k ℓ = log p`. `rapidity_sq`, `glue_velocity`: the velocity is then
`(p² − 1)/(p² + 1)`, the sine of the Wick angle of the rung `p²`. **`glue_friedmann`**: with cells of size `√Δ` glued at `p`,
that is `√Δ k = log p`, the frozen Friedmann constraint gives `ρ/ρ* = ((p² − 1)/(p² + 1))²` and the factor
`(4p²/(p² + 1)²)²`; `glue_density_two_three`: `9/25` at `p = 2` and `16/25` at `p = 3`. In these the relation `k ℓ = log p` is a hypothesis; 12 derives it.

**12. The rule derived on the plane of the step.** The plane `U` of the step, over `ℝ` (`RH.PlaneJoins.RealPlane`), is a flat
Lorentzian plane, and its slices of constant curvature are the hyperbolas `⟨X, X⟩ = −1/k²`. `slicePt k s` is the point at the
proper length `s` on the slice of normal curvature `k`, `sliceTan`, `sliceNor` its unit tangent and normal (`slice_norm`,
`sliceTan_norm`, `sliceNor_norm`, `sliceNor_tan`, `slicePt_deriv`). `sliceNor_deriv`, `sliceTan_deriv`: `n′ = k e`, `e′ = k n`,
the two equations of the note's Lemma 1, so the slice has normal curvature `k`. **`glue_slides`**: the boost of the step at `p`
slides every point of that slice along it by the proper length `log p / k`. `glue_normals`: the unit normals at the two ends
differ by the boost of rapidity `log p`. **`glue_rule`**: so on every slice the step moves a proper length `ℓ` with
`k ℓ = log p`, and the rapidity between the normals at its two ends is `k ℓ`, the curvature times the length, with no
hypothesis. **`glue_rule_cell`**: the step moves a point by exactly one cell of size `√Δ` if and only if `k √Δ = log p`.
`glue_surface_gravity`: the velocity `tanh (log p)` across the glue is the surface gravity of the step's hole times its
diameter (`ErgoHecke.kappa_eq_tanh` at the rung `p²`, the photon's hole of `RH.PlaneJoins.boost_photon`). This is the setting
of the note's Lemma 1 and of its Milne example: flat, one plane. The two shears of the step are translations of the half
space (`RH.PlaneJoins.RealPlane.shE_hs`) and carry no rapidity.

**13. The step's hole has two sides, and the density is the right side's share** (Tom, 2026-12-25: "why woudln't you fucking look
and think", "stop heding"). The hole of the step is the photon's hole of the rung `q`, with `2π(T_L, T_R) = (cosh η, sinh η)`
(`RH.KerrCFT.photon_temps`) and entropies `(π²/3) c T` on each side (`RH.FabricEntropy.entropyL`, `entropyR`). `sideEnergy`,
`sideEnergy_first_law`: the energy of a side is the function with `dE = T dS`, `E(0) = 0`, that is `(π²/6) c T²`.
**`energy_gap`**: `E_L − E_R = c/24` at every rung. **`energy_ratio`**: `E_R/E_L = tanh² η`. `velocity_sq_saturates`:
`tanh² η = E_R/(E_R + c/24)`, the note's original saturation `u/(1 + u)` in `u = 24 E_R/c`. **`frozen_constraint_energy`**: on
the note's constraint, `ρ/ρ* = E_R/E_L` and `1 − ρ/ρ* = (c/24)/E_L`. **`density_zero_iff`**, `extremal_cell`: `ρ = 0` exactly at
`q = 1`, the cell whose horizons meet and whose surface gravity is zero.

**14. The constraint and equation (3) from the glue.** `friedmann_hubble_speed`: Friedmann's equation of general relativity for a
flat universe, `ρ = (3/8πG) H²`, is `ρ/ρ* = (H√Δ)²`, the squared speed across one cell. `glueGamma`, `relVelSq`,
**`glue_velocity_sq`**: between two cells glued by the step at `p` the Lorentz factor of the two normals is `cosh (log p)`, so the
squared relative velocity is `tanh² (√Δ k)`: glued cells have no other speed. **`lattice_friedmann`**: if the cells of size `√Δ`
are glued by the step, and the density over `ρ*` is the squared relative velocity of neighbouring cells, then the note's
constraint (2) and its equation (3) hold. **`lattice_density_gap`**: then `ρ/ρ* = 1 − κ(p²)`, one minus ym_gap's contraction
`RH.HeckeGauge.kappa`, the squared ratio of the Ramanujan bound to the degree. The one hypothesis that is not a theorem is the
second: that on the lattice Friedmann's law keeps the form of `friedmann_hubble_speed` with the cells' relative velocity for the
speed.

What is not here. (G) is a postulate, and nothing here derives it. Taken from the note and not derived: `{k, V} = 4πG`, that the
rates are minus `8πG` times the derivatives of (8), the reduced field equations (12), (13) of the hole, that the collapse reaches
the ends of 8, the quadratic actions of Section 6.3, the first-order exterior (15), Theorem 3, and every number of the note's
tables. The Kretschmann scalars `243/32Δ²` and `4/Δ²` are not computed from a metric. The record's rapidity is `½ log q` at a prime
power and the note's is `√Δ k` for any real `k`: the statements of 4, 7 and 8 at `q = 2` and `q = 3` are identities of `tanh`,
true for every real `q > 0`, and no statement here says that the extrinsic curvature of a cell is the logarithm of a prime.

Searched (2026-12-24, second pass, after Tom: "did you serach everywhere vendored and stuff"; the first version of this file was
written on hit lists cut at 60 files and proved the Gudermann relation a second time). `rg --no-ignore --hidden -l -i` over the
whole folder, `.git` and `.lake/build` left out, lists kept whole: `rapidit` 255 files, `tanh` 468, `gudermann` 12, `kasner` 101,
`dewitt` 180, `friedmann|flrw` 104, `hubble` 41, `bounce` 189, `extrinsic` 25, `redshift|doppler` 36, time dilation 54, Planck cell
or area gap 84, loop gravity names 14, mimetic and limiting curvature 35 (two thesis chapters; the rest are Chamseddine of the
spectral action), the author 5 (none is this author); each key number alone (`32/27`, `64/27`, `243/32`, `4/27`, `(q − 1)/(q + 1)`,
`4q/(q + 1)²`); and the lemmas proved here (`tanh`'s derivative, AM-GM for three, the exponential law, the volume bound). Read: the
matching lines of each of the 47 Lean files of `Vendor` that matched `rapidit`, the theorem lines of the 70 built Lean files that
name `tanh`, the two copies of `WickAngle.lean`, the statement lines on rapidity, velocity, `tanh` and boosts of all 69 Lean files
under `.lake/ym_gap` and `intake` that matched `rapidit`, and in full the statements used below. Not opened: the notes, Sage and
Python that matched, and the `friedmann`, `bounce`, `kasner` and `dewitt` lists outside the modules of
`Vendor/Whole/Dec24/GravityLaw`, whose notes `Friedmann.md` and `Kasner.md` record their own searches.
Found and now used by name: `WickAngle`, `RH.KerrCFT.photon_velocity`,
`photon_left_inverse`, `RH.FabricEntropy.photon_right_left`, `RH.QueensKerr.ergoCurvature_photon`, `h_gap`,
`RH.HawkingPage.sech_betaRung`, `tanh_betaRung`, `RH.BilliardBound.kasner_one`, `kasner_cubic`, `schwarzschild_j`,
`RH.GravityLaw.BianchiTwo.deriv_hit`, `exp_four_hit`, and ym_gap's `ErgoHecke`, `YangMills.SurfaceGravity`,
`YangMills.ZeroPair`, `YangMills.BlockAndCurve`. Found and not
used: `CodesLight.tanh_touch_eq_surface_gravity`; `RH.Jitterbug.cos_mirror_eq_tanh`; `HawkingPotential.kap_tanh`; `HeckeGauge.tanh_half_log`;
`GoldenHorizonMirrorBoost.horizonShares_sub_eq_tanh` of the thesis's Lean. Not found anywhere: `32/27` or `243/32` in a
statement about gravity, a derivative of `tanh` in Mathlib at this pin, the bound of 7.

On the proof path: the note's Planck cell is a second reading of `RH.BoostRotation` and `WickAngle`, its velocity is the photon
hole's `T_R/T_L`, its 3+1 theory is `RH.GravityLaw.DeWittWave.dewitt` with the velocities in place of the rapidities, and its
Friedmann equation is the cubic of the Kasner exponents; it joins the Friedmann and Kasner modules of
`Vendor/Whole/Dec24/GravityLaw` to the boost and rotation of the rungs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RapidityFreeze

open Real Filter
open RH.BoostRotation (rapidity tanh_rapidity kappa_eq_sech_sq tanh_rapidity_two decay_ratio)
open RH.BilliardBound (kasner)
open RH.GravityLaw.Kasner (kasner_apply_zero kasner_apply_one kasner_apply_two tendsto_kasner_atTop)
open scoped BigOperators Topology Matrix
open RH.PlaneJoins.RealPlane (formR bo)

/-! ## 1. The cell -/

/-- **Lemma 1 of the note.** The frame `n = (cosh ks, sinh ks)`, `e = (sinh ks, cosh ks)` solves `n' = k e`, `e' = k n`. -/
theorem frame_deriv (k s : ℝ) :
    HasDerivAt (fun s => cosh (k * s)) (k * sinh (k * s)) s ∧ HasDerivAt (fun s => sinh (k * s)) (k * cosh (k * s)) s := by
  have hl : HasDerivAt (fun s : ℝ => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
  exact ⟨hl.cosh.congr_deriv (mul_comm _ _), hl.sinh.congr_deriv (mul_comm _ _)⟩

/-- The normal is a unit time-like vector and the tangent a unit space-like one, and they are orthogonal. -/
theorem frame_unit (k s : ℝ) :
    -cosh (k * s) ^ 2 + sinh (k * s) ^ 2 = -1 ∧ -sinh (k * s) ^ 2 + cosh (k * s) ^ 2 = 1 ∧
      -(cosh (k * s) * sinh (k * s)) + sinh (k * s) * cosh (k * s) = 0 := by
  have h := cosh_sq (k * s)
  refine ⟨by linarith, by linarith, by ring⟩

/-- After the length `ℓ` the normal moves at the velocity `tanh(kℓ)` against the normal at the start: the rapidity is `kℓ`. -/
theorem frame_velocity (k l : ℝ) : sinh (k * l) / cosh (k * l) = tanh (k * l) := (tanh_eq_sinh_div_cosh _).symm

/-! ## 2. Quanta -/

/-- **Theorem 1 of the note.** A continuous speed that multiplies when energies add is `e^(−λE)`. -/
theorem redshift_law {v : ℝ → ℝ} (hc : Continuous v) (h0 : v 0 = 1) (hmul : ∀ a b, v (a + b) = v a * v b) :
    ∃ lam : ℝ, ∀ E, v E = exp (-(lam * E)) := by
  have hne : ∀ x, v x ≠ 0 := fun x hx => by
    have h := hmul x (-x)
    rw [add_neg_cancel, h0, hx, zero_mul] at h
    exact one_ne_zero h
  have hpos : ∀ x, 0 < v x := fun x => by
    have h := hmul (x / 2) (x / 2)
    rw [add_halves] at h
    rw [h]
    exact mul_self_pos.2 (hne _)
  let f : ℝ →+ ℝ :=
    { toFun := fun x => log (v x)
      map_zero' := by simp [h0]
      map_add' := fun a b => by
        show log (v (a + b)) = log (v a) + log (v b)
        rw [hmul, log_mul (hne a) (hne b)] }
  have hf : Continuous f := hc.log hne
  refine ⟨-(f 1), fun E => ?_⟩
  have hlin : f E = E * f 1 := by
    have h := map_real_smul f hf E 1
    simpa [smul_eq_mul] using h
  have hE : v E = exp (f E) := (exp_log (hpos E)).symm
  rw [hE, hlin]
  congr 1
  ring

/-- With `v = dE/dP`: the momentum `P = (e^(λE) − 1)/λ` has `dP/dE = e^(λE) = 1/v`. -/
theorem momentum_deriv {lam : ℝ} (hl : lam ≠ 0) (E : ℝ) :
    HasDerivAt (fun E => (exp (lam * E) - 1) / lam) (exp (lam * E)) E := by
  have h1 : HasDerivAt (fun E : ℝ => lam * E) lam E := by simpa using (hasDerivAt_id E).const_mul lam
  exact ((h1.exp.sub_const 1).div_const lam).congr_deriv (by field_simp)

/-- The speed as a function of the momentum is `1/(1 + λP)`. -/
theorem speed_of_momentum {lam : ℝ} (hl : lam ≠ 0) (E : ℝ) :
    exp (-(lam * E)) = 1 / (1 + lam * ((exp (lam * E) - 1) / lam)) := by
  have h : lam * ((exp (lam * E) - 1) / lam) = exp (lam * E) - 1 := by field_simp
  rw [h, exp_neg, show (1 : ℝ) + (exp (lam * E) - 1) = exp (lam * E) by ring, one_div]

/-- **The founding postulate**: `dv/dP = −λ v²` for `v = 1/(1 + λP)`. -/
theorem speed_deriv {lam P : ℝ} (hP : 1 + lam * P ≠ 0) :
    HasDerivAt (fun P => 1 / (1 + lam * P)) (-lam * (1 / (1 + lam * P)) ^ 2) P := by
  have h1 : HasDerivAt (fun P : ℝ => 1 + lam * P) lam P := by
    simpa using ((hasDerivAt_id P).const_mul lam).const_add 1
  have h2 := h1.inv hP
  simp only [one_div]
  exact h2.congr_deriv (by rw [inv_pow, div_eq_mul_inv])

/-- The converse of Theorem 1: along `v = e^(−λE)`, `λ ≠ 0`, the law `d log v/dE = −a v^(n−2)`, which is `dv/dP = −a vⁿ` for
`v = dE/dP`, holds only for `n = 2`. -/
theorem exponent_two {lam a n : ℝ} (hl : lam ≠ 0) (h : ∀ E : ℝ, -lam = -a * exp (-(lam * E)) ^ (n - 2)) : n = 2 := by
  have h0 := h 0
  have h1 := h 1
  simp only [mul_zero, neg_zero, exp_zero, one_rpow, mul_one] at h0
  have ha : a = lam := by linarith
  rw [mul_one, ← exp_mul, ha] at h1
  have he : exp (-lam * (n - 2)) = 1 := by
    have h2 : -lam * exp (-lam * (n - 2)) = -lam * 1 := by rw [mul_one]; exact h1.symm
    exact mul_left_cancel₀ (neg_ne_zero.2 hl) h2
  have hz : lam * (n - 2) = 0 := by
    have h3 : exp (-lam * (n - 2)) = exp 0 := by rw [he, exp_zero]
    have h4 := exp_injective h3
    linarith
  rcases mul_eq_zero.1 hz with h3 | h3
  · exact absurd h3 hl
  · linarith

/-! ## 3. The universe -/

theorem one_sub_tanh_sq (x : ℝ) : 1 - tanh x ^ 2 = 1 / cosh x ^ 2 := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := cosh_sq x
  rw [tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (pow_ne_zero 2 hc), sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
  linarith

/-- **The response of the velocity to a push is `1 − β²`**, the inverse square of the Lorentz factor. -/
theorem tanh_hasDerivAt (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc
  have e : (sinh / cosh : ℝ → ℝ) = tanh := by
    funext y
    rw [Pi.div_apply]
    exact (tanh_eq_sinh_div_cosh y).symm
  rw [e] at h
  refine h.congr_deriv ?_
  rw [one_sub_tanh_sq]
  congr 1
  nlinarith [cosh_sq x]

/-- The critical density `ρ* = 3/(8πGΔ)`. It contains no Barbero–Immirzi parameter. -/
def rhoStar (G Δ : ℝ) : ℝ := 3 / (8 * π * G * Δ)

/-- The Hubble rate of a cell function with value `β` and slope `β'` at the rapidity of the cell: `H = β β'/√Δ`. -/
def hubble (Δ β β' : ℝ) : ℝ := β * β' / √Δ

/-- The derivative in `k` of the gravitational part `−ρ* f(√Δ k)²` of the constraint of a flat universe, per unit volume. With
`{k, V} = 4πG` and `H = V̇/3V` Hamilton's equation is `H = −(4πG/3) ∂C/∂k`, which is `hubble Δ (f(√Δ k)) f'`. -/
theorem constraint_deriv {f : ℝ → ℝ} {f' G Δ k : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hf : HasDerivAt f f' (√Δ * k)) :
    HasDerivAt (fun k => -(rhoStar G Δ) * f (√Δ * k) ^ 2) (-(3 / (4 * π * G)) * hubble Δ (f (√Δ * k)) f') k := by
  have hl : HasDerivAt (fun k : ℝ => √Δ * k) √Δ k := by simpa using (hasDerivAt_id k).const_mul √Δ
  have h1 : HasDerivAt (fun k : ℝ => f (√Δ * k)) (f' * √Δ) k := hf.comp k hl
  have h2 := (h1.pow 2).const_mul (-(rhoStar G Δ))
  refine h2.congr_deriv ?_
  have hπ := pi_pos
  obtain ⟨s, hs, hsΔ⟩ : ∃ s : ℝ, 0 < s ∧ √Δ = s := ⟨_, sqrt_pos.2 hΔ, rfl⟩
  have hΔ' : Δ = s ^ 2 := by rw [← hsΔ, sq_sqrt hΔ.le]
  unfold rhoStar hubble
  rw [hsΔ, hΔ']
  field_simp
  norm_num
  ring

/-- **The frozen Friedmann equation of the note, (3).** On the constraint `ρ = ρ* tanh²(√Δ k)` the Hubble rate of the boost,
`β(1 − β²)/√Δ`, has `H² = (8πG/3) ρ (1 − ρ/ρ*)²`. -/
theorem frozen_friedmann {G Δ ρ x : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hC : -(rhoStar G Δ) * tanh x ^ 2 + ρ = 0) :
    hubble Δ (tanh x) (1 - tanh x ^ 2) ^ 2 = 8 * π * G / 3 * ρ * (1 - ρ / rhoStar G Δ) ^ 2 := by
  have hπ := pi_pos
  have hρs : 0 < rhoStar G Δ := by unfold rhoStar; positivity
  have hρ : ρ = rhoStar G Δ * tanh x ^ 2 := by linarith
  have hr : ρ / rhoStar G Δ = tanh x ^ 2 := by rw [hρ]; field_simp
  have hs : √Δ ^ 2 = Δ := sq_sqrt hΔ.le
  have hk : 8 * π * G / 3 * rhoStar G Δ = 1 / Δ := by unfold rhoStar; field_simp
  rw [hr, hρ, hubble, div_pow, hs, ← mul_assoc, hk]
  ring

/-- The row `tanh` of the note's table: `H²Δ = y (1 − y)²` for `y = ρ/ρ*`. -/
theorem row_boost (x : ℝ) : (tanh x * (1 - tanh x ^ 2)) ^ 2 = tanh x ^ 2 * (1 - tanh x ^ 2) ^ 2 := by ring

/-- The row `sin`, loop quantum cosmology: `H²Δ = y (1 − y)`. -/
theorem row_rotation (x : ℝ) : (sin x * cos x) ^ 2 = sin x ^ 2 * (1 - sin x ^ 2) := by
  rw [mul_pow, cos_sq']

/-- The row `sinh`, the momentum of the boost: `H²Δ = y (1 + y)`. -/
theorem row_momentum (x : ℝ) : (sinh x * cosh x) ^ 2 = sinh x ^ 2 * (1 + sinh x ^ 2) := by
  rw [mul_pow, cosh_sq]
  ring

theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.2 hx) (cosh_pos x)

/-- **The boost freezes**: its rate is positive at every positive rapidity. -/
theorem boost_rate_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x * (1 - tanh x ^ 2) := by
  have h := tanh_sq_lt_one x
  exact mul_pos (tanh_pos_of_pos hx) (by linarith)

/-- **The rotation bounces**: its rate is negative between a quarter turn and a half turn. -/
theorem rotation_rate_neg {x : ℝ} (h1 : π / 2 < x) (h2 : x < π) : sin x * cos x < 0 :=
  mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2) (cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith))

/-- The rate of the boost falls off at least as `4 e^(−2x)`: the frozen state is approached exponentially. -/
theorem boost_rate_le_exp (x : ℝ) : tanh x * (1 - tanh x ^ 2) ≤ 4 * exp (-(2 * x)) := by
  have hc : 0 < cosh x := cosh_pos x
  have he : 0 < exp x := exp_pos x
  have hce : exp x / 2 ≤ cosh x := by
    rw [cosh_eq]
    have := (exp_pos (-x)).le
    linarith
  have h1 : 1 - tanh x ^ 2 = 1 / cosh x ^ 2 := one_sub_tanh_sq x
  have h2 : 0 ≤ 1 - tanh x ^ 2 := by rw [h1]; positivity
  have h3 : tanh x * (1 - tanh x ^ 2) ≤ 1 - tanh x ^ 2 := mul_le_of_le_one_left h2 (tanh_lt_one x).le
  have h4 : 1 / cosh x ^ 2 ≤ 4 * exp (-(2 * x)) := by
    have e2 : exp (-(2 * x)) = 1 / exp x ^ 2 := by
      rw [← exp_nat_mul, exp_neg, one_div]
      norm_num
    rw [e2, div_le_iff₀ (by positivity)]
    have h5 : exp x ^ 2 ≤ 4 * cosh x ^ 2 := by nlinarith
    have h6 : (0 : ℝ) < exp x ^ 2 := by positivity
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ h6]
    linarith
  linarith

/-- The largest expansion rate: `H²Δ = y (1 − y)² ≤ 4/27`, with equality at `y = 1/3`. -/
theorem boost_rate_sq_le {y : ℝ} (h1 : y ≤ 1) : y * (1 - y) ^ 2 ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (1 - 3 * y)) (by linarith : (0 : ℝ) ≤ 4 - 3 * y)]

theorem boost_rate_sq_third : (1 / 3 : ℝ) * (1 - 1 / 3) ^ 2 = 4 / 27 := by norm_num

/-! ## 4. The same in the record's variable -/

/-- **The response of the cell at the rapidity of the rung `q` is ym_gap's contraction `κ = 4q/(q + 1)²`.** -/
theorem response_eq_kappa {q : ℝ} (hq : 0 < q) : 1 - tanh (rapidity q) ^ 2 = 4 * q / (q + 1) ^ 2 := by
  rw [one_sub_tanh_sq, kappa_eq_sech_sq hq]

/-- The rate of the boost at the rung `q`: velocity times contraction. -/
theorem rate_rung {q : ℝ} (hq : 0 < q) :
    tanh (rapidity q) * (1 - tanh (rapidity q) ^ 2) = (q - 1) / (q + 1) * (4 * q / (q + 1) ^ 2) := by
  rw [response_eq_kappa hq, tanh_rapidity hq]

/-- **The frozen Friedmann equation at the rung `q`**: `ρ/ρ* = ((q − 1)/(q + 1))²` and the factor `(1 − ρ/ρ*)²` is `κ²`. -/
theorem frozen_friedmann_rung {G Δ ρ q : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hq : 0 < q)
    (hC : -(rhoStar G Δ) * tanh (rapidity q) ^ 2 + ρ = 0) :
    ρ / rhoStar G Δ = ((q - 1) / (q + 1)) ^ 2 ∧
      hubble Δ (tanh (rapidity q)) (1 - tanh (rapidity q) ^ 2) ^ 2 = 8 * π * G / 3 * ρ * (4 * q / (q + 1) ^ 2) ^ 2 := by
  have hπ := pi_pos
  have hρs : 0 < rhoStar G Δ := by unfold rhoStar; positivity
  have hr : ρ / rhoStar G Δ = tanh (rapidity q) ^ 2 := by
    have hρ : ρ = rhoStar G Δ * tanh (rapidity q) ^ 2 := by linarith
    rw [hρ]
    field_simp
  refine ⟨by rw [hr, tanh_rapidity hq], ?_⟩
  rw [frozen_friedmann hG hΔ hC, hr, response_eq_kappa hq]

/-- **The velocity of the cell at the rung `q` is read three ways on the photon hole** `M = (q + 1)/4`, `a = √q/2` of the record:
the ratio of its right and left temperatures, of its right and left entropies, and its ergosurface's total curvature over `4π`. -/
theorem velocity_hole {q : ℝ} (hq : 1 < q) :
    tanh (rapidity q) = RH.KerrCFT.tR ((q + 1) / 4) (√q / 2) / RH.KerrCFT.tL ((q + 1) / 4) (√q / 2) ∧
      tanh (rapidity q) =
        RH.FabricEntropy.entropyR ((q + 1) / 4) (√q / 2) / RH.FabricEntropy.entropyL ((q + 1) / 4) (√q / 2) ∧
      4 * π * tanh (rapidity q) = RH.QueensKerr.ergoCurvature ((q + 1) / 4) (√q / 2) := by
  have h1 := RH.KerrCFT.photon_velocity hq
  have h2 := RH.FabricEntropy.photon_right_left hq.le
  have h3 := RH.QueensKerr.ergoCurvature_photon hq
  refine ⟨h1.symm, h2.2.symm.trans h2.1.symm, ?_⟩
  rw [h3.1, tanh_rapidity (by linarith)]

/-- **The response is the squared left-moving inverse temperature of that hole**: `1 − β² = (1/(2πT_L))²`. -/
theorem response_hole {q : ℝ} (hq : 1 < q) :
    1 - tanh (rapidity q) ^ 2 = (1 / (2 * π * RH.KerrCFT.tL ((q + 1) / 4) (√q / 2))) ^ 2 := by
  have hq0 : 0 < q := by linarith
  rw [RH.KerrCFT.photon_left_inverse hq, response_eq_kappa hq0, div_pow, mul_pow, sq_sqrt hq0.le]
  norm_num

/-- **The frozen Friedmann equation on the photon hole of `q`**: `ρ/ρ* = (T_R/T_L)²` and `H² = (8πG/3) ρ (1/(2πT_L))⁴`. -/
theorem frozen_friedmann_hole {G Δ ρ q : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hq : 1 < q)
    (hC : -(rhoStar G Δ) * tanh (rapidity q) ^ 2 + ρ = 0) :
    ρ / rhoStar G Δ = (RH.KerrCFT.tR ((q + 1) / 4) (√q / 2) / RH.KerrCFT.tL ((q + 1) / 4) (√q / 2)) ^ 2 ∧
      hubble Δ (tanh (rapidity q)) (1 - tanh (rapidity q) ^ 2) ^ 2 =
        8 * π * G / 3 * ρ * (1 / (2 * π * RH.KerrCFT.tL ((q + 1) / 4) (√q / 2))) ^ 4 := by
  have hq0 : 0 < q := by linarith
  obtain ⟨h1, h2⟩ := frozen_friedmann_rung hG hΔ hq0 hC
  refine ⟨?_, ?_⟩
  · rw [h1, ← tanh_rapidity hq0, (velocity_hole hq).1]
  · rw [h2, ← response_eq_kappa hq0, response_hole hq]
    ring

/-- **On the rung `D` of `RH.HawkingPage`**, at the rapidity `β_D/2`, half the inverse temperature, the velocity of the cell is the
inner horizon's angular velocity `Ω₋` and the freezing factor its surface gravity `κ₋`: the rate of the boost is `Ω₋ κ₋²`. -/
theorem rate_inner_horizon {D : ℝ} (hD : 2 < D) :
    tanh (RH.HawkingPage.betaRung D / 2) * (1 - tanh (RH.HawkingPage.betaRung D / 2) ^ 2) =
      RH.KerrComplexTime.omm (D / 4) (√(D - 1) / 2) * RH.KerrComplexTime.km (D / 4) (√(D - 1) / 2) ^ 2 := by
  rw [one_sub_tanh_sq, RH.HawkingPage.tanh_betaRung hD, ← RH.HawkingPage.sech_betaRung hD, inv_pow, one_div]

/-- **On ym_gap's hole of the rung** (`ErgoHecke`: `M = (q + 1)/4`, `a = √q/2`, horizons `q/2` and `½`) the velocity of the cell is
the outer horizon's surface gravity times its diameter, the freezing factor its angular velocity times its diameter, and the
response the square of that: `β = 2 r₊ κ₊`, `χ = 2 r₊ Ω₊`, `1 − β² = (2 r₊ Ω₊)²`. -/
theorem velocity_ergoHecke {q : ℝ} (hq : 0 < q) :
    tanh (rapidity q) = 2 * ErgoHecke.rPlus q * ErgoHecke.kappa q (ErgoHecke.rPlus q) ∧
      cos (WickAngle.wickAngle q) = 2 * ErgoHecke.rPlus q * ErgoHecke.omega q (ErgoHecke.rPlus q) ∧
      1 - tanh (rapidity q) ^ 2 = (2 * ErgoHecke.rPlus q * ErgoHecke.omega q (ErgoHecke.rPlus q)) ^ 2 := by
  refine ⟨(ErgoHecke.kappa_eq_tanh hq).symm, (ErgoHecke.outer_omega hq).symm, ?_⟩
  rw [ErgoHecke.classKappa_eq hq, response_eq_kappa hq]

/-- **In ym_gap's surface gravity** the velocity of the cell at the rung `q` is the velocity `(x − y)/(x + y)` of the pair of
horizons `(q/2, ½)` of the fold rung and of the pair `(q, 1)` of the pole and the vacuum, and it is `4π r₊ T` for the Hawking
temperature `T` of the outer horizon. -/
theorem velocity_surfaceGravity {q : ℝ} (hq : 0 < q) :
    tanh (rapidity q) = YangMills.SurfaceGravity.velocity (q / 2) (1 / 2) ∧
      tanh (rapidity q) = YangMills.SurfaceGravity.velocity q 1 ∧
      tanh (rapidity q) = 4 * π * (q / 2) * YangMills.ZeroPair.hawking (q / 2) (1 / 2) := by
  have hq1 : q + 1 ≠ 0 := by linarith
  have h1 : tanh (rapidity q) = YangMills.SurfaceGravity.velocity (q / 2) (1 / 2) := by
    rw [YangMills.SurfaceGravity.fold_velocity_q hq1, tanh_rapidity hq]
  refine ⟨h1, (YangMills.ZeroPair.velocity_pole hq).symm, ?_⟩
  rw [h1, YangMills.ZeroPair.velocity_eq_hawking (by positivity) (by norm_num)]

/-- The response is the squared spin `a²/M²` of the hole of that pair. -/
theorem response_spin {q : ℝ} (hq : 0 < q) :
    1 - tanh (rapidity q) ^ 2 =
      YangMills.KerrOrbits.spinSq (q / 2) (1 / 2) / YangMills.KerrOrbits.mass (q / 2) (1 / 2) ^ 2 := by
  have h := YangMills.SurfaceGravity.velocity_sq_add_spin_sq (x := q / 2) (y := 1 / 2) (by positivity) (by norm_num)
  rw [(velocity_surfaceGravity hq).1]
  linarith

/-- **On the quaternions**: for a half-step `x` of trace `2` and norm `q + 1` the velocity of the cell is `−cos 2θ`, `θ` the angle of
`x`, and the ladder value of the square of `x` is `4β²`, four times `ρ/ρ*`. -/
theorem velocity_quaternion (x : YangMills.HalfBlock.Q4) (ht : YangMills.QuaternionLadder.tr x = 2) {q : ℝ} (hq : 0 < q)
    (hN : (YangMills.HalfBlock.normSq x : ℝ) = q + 1) :
    tanh (rapidity q) = -Real.cos (2 * YangMills.QuaternionLadder.angle x) ∧
      YangMills.QuaternionLadder.ladderOf (YangMills.HalfBlock.mul x x) = 4 * tanh (rapidity q) ^ 2 := by
  have hq1 : 0 < q + 1 := by linarith
  rw [tanh_rapidity hq, YangMills.BlockAndCurve.cos_two_angle_of_diag x ht hq1 hN,
    YangMills.BlockAndCurve.ladderOf_sq_of_diag x ht hq1 hN]
  exact ⟨by ring, rfl⟩

/-! ## 5. The angle and the rapidity: the record's Wick angle -/

/-- **Theorem 2's relation is the record's Gudermannian** (`WickAngle.gd`): the holonomy angle of the rapidity `x` is `θ = gd x`,
with `sin θ = tanh x` the velocity and `cos θ = 1/cosh x` the freezing factor. -/
theorem holonomy_angle (x : ℝ) : sin (WickAngle.gd x) = tanh x ∧ cos (WickAngle.gd x) = 1 / cosh x :=
  ⟨WickAngle.sin_gd x, WickAngle.cos_gd x⟩

/-- It is the only angle in `(−π/2, π/2)` whose sine is the velocity. -/
theorem holonomy_angle_unique {θ x : ℝ} (hθ : θ ∈ Set.Ioo (-(π / 2)) (π / 2)) (h : sin θ = tanh x) :
    θ = WickAngle.gd x := by
  have hg := WickAngle.gd_mem x
  exact injOn_sin ⟨hθ.1.le, hθ.2.le⟩ ⟨hg.1.le, hg.2.le⟩ (h.trans (WickAngle.sin_gd x).symm)

/-- **The freezing factor**: the holonomy angle has slope `χ = dθ/dx = cos θ`. -/
theorem gd_hasDerivAt (x : ℝ) : HasDerivAt WickAngle.gd (cos (WickAngle.gd x)) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h : HasDerivAt (fun u => arctan (sinh u)) (1 / (1 + sinh x ^ 2) * cosh x) x :=
    (hasDerivAt_arctan (sinh x)).comp x (hasDerivAt_sinh x)
  rw [WickAngle.cos_gd]
  refine HasDerivAt.congr_deriv (f := WickAngle.gd) h ?_
  have e : 1 + sinh x ^ 2 = cosh x ^ 2 := by rw [cosh_sq]; ring
  rw [e]
  field_simp

/-- At the rung `q` the holonomy angle is the Wick angle of the step. -/
theorem wickAngle_eq_gd_rapidity (q : ℝ) : WickAngle.wickAngle q = WickAngle.gd (rapidity q) := rfl

/-- **The velocity of the cell at the rung `q` is the sine of the Wick angle.** -/
theorem velocity_eq_sin_wickAngle {q : ℝ} (hq : 0 < q) : tanh (rapidity q) = sin (WickAngle.wickAngle q) := by
  rw [WickAngle.sin_wickAngle hq, tanh_rapidity hq]

/-- **The response is the squared cosine of the Wick angle**, the squared contraction off the vacuum. -/
theorem response_eq_cos_sq {q : ℝ} (hq : 0 < q) : 1 - tanh (rapidity q) ^ 2 = cos (WickAngle.wickAngle q) ^ 2 := by
  rw [velocity_eq_sin_wickAngle hq, cos_sq']

/-- At the Wick angle the decay per step `2√q cos θ/(q + 1)` of `RH.BoostRotation.decay_ratio` is `κ = 4q/(q + 1)²`. -/
theorem wick_decay {q : ℝ} (hq : 0 < q) :
    2 * √q * cos (WickAngle.wickAngle q) / (q + 1) = 4 * q / (q + 1) ^ 2 := by
  have hs : √q ^ 2 = q := sq_sqrt hq.le
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [WickAngle.cos_wickAngle hq]
  field_simp
  linear_combination 4 * hs

/-! ## 6. The 3+1 theory is the DeWitt form on the velocities -/

/-- (8) of the note: the kinetic Hamiltonian that (G) allows, `(tr β² − (tr β)²)/(16πGΔ)` with `β = tanh(√Δ k)` on the
principal directions. -/
def kinetic (G Δ : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (∑ i, tanh (√Δ * k i) ^ 2 - (∑ i, tanh (√Δ * k i)) ^ 2) / (16 * π * G * Δ)

/-- **It is the DeWitt form of the Einstein–Hilbert density, on the velocities.** -/
theorem kinetic_eq_dewitt (G Δ : ℝ) (k : Fin 3 → ℝ) :
    kinetic G Δ k = RH.GravityLaw.DeWittWave.dewitt (fun i => tanh (√Δ * k i)) / (16 * π * G * Δ) := rfl

/-- In the form of the record's walls: `−(β₀β₁ + β₁β₂ + β₂β₀)/(8πGΔ)`. -/
theorem kinetic_eq_wallLattice (G Δ : ℝ) (k : Fin 3 → ℝ) :
    kinetic G Δ k = -RH.WallLattice.dewitt (fun i => tanh (√Δ * k i)) / (8 * π * G * Δ) := by
  rw [kinetic_eq_dewitt, RH.GravityLaw.Kasner.dewitt_eq_wallLattice]
  ring

/-- (9) of the note: `(1 − β_i²)(β_j + β_l)`, the sum of the rates along the two directions other than `i`, in units of `1/√Δ`. -/
def pairRate (β : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 - β 0 ^ 2) * (β 1 + β 2), (1 - β 1 ^ 2) * (β 0 + β 2), (1 - β 2 ^ 2) * (β 0 + β 1)]

/-- The rates along the three principal directions, in units of `1/√Δ`. -/
def rates (β : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(pairRate β 1 + pairRate β 2 - pairRate β 0) / 2, (pairRate β 0 + pairRate β 2 - pairRate β 1) / 2,
    (pairRate β 0 + pairRate β 1 - pairRate β 2) / 2]

/-- The rates are the solution of (9). -/
theorem rates_pair (β : Fin 3 → ℝ) :
    rates β 1 + rates β 2 = pairRate β 0 ∧ rates β 0 + rates β 2 = pairRate β 1 ∧ rates β 0 + rates β 1 = pairRate β 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rates] <;> ring

theorem rates_sum (β : Fin 3 → ℝ) : ∑ i, rates β i = (pairRate β 0 + pairRate β 1 + pairRate β 2) / 2 := by
  rw [Fin.sum_univ_three]
  simp [rates]
  ring

/-- **(9) from (8).** The derivative of the kinetic Hamiltonian in `k₀` is `−(1 − β₀²)(β₁ + β₂)/(8πG√Δ)`. -/
theorem kinetic_deriv {G Δ : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (k₀ k₁ k₂ : ℝ) :
    HasDerivAt (fun x => kinetic G Δ ![x, k₁, k₂])
      (-(pairRate ![tanh (√Δ * k₀), tanh (√Δ * k₁), tanh (√Δ * k₂)] 0) / (8 * π * G * √Δ)) k₀ := by
  have hπ := pi_pos
  have hl : HasDerivAt (fun x : ℝ => √Δ * x) √Δ k₀ := by simpa using (hasDerivAt_id k₀).const_mul √Δ
  have ht : HasDerivAt (fun x : ℝ => tanh (√Δ * x)) ((1 - tanh (√Δ * k₀) ^ 2) * √Δ) k₀ := (tanh_hasDerivAt _).comp k₀ hl
  have e : (fun x => kinetic G Δ ![x, k₁, k₂]) = fun x =>
      (tanh (√Δ * x) ^ 2 + (tanh (√Δ * k₁) ^ 2 + tanh (√Δ * k₂) ^ 2) -
        (tanh (√Δ * x) + (tanh (√Δ * k₁) + tanh (√Δ * k₂))) ^ 2) / (16 * π * G * Δ) := by
    funext x
    simp [kinetic, Fin.sum_univ_three, add_assoc]
  rw [e]
  have h := (((ht.pow 2).add_const (tanh (√Δ * k₁) ^ 2 + tanh (√Δ * k₂) ^ 2)).sub
    ((ht.add_const (tanh (√Δ * k₁) + tanh (√Δ * k₂))).pow 2)).div_const (16 * π * G * Δ)
  refine h.congr_deriv ?_
  simp only [pairRate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨s, hs, hsΔ⟩ : ∃ s : ℝ, 0 < s ∧ √Δ = s := ⟨_, sqrt_pos.2 hΔ, rfl⟩
  have hΔ' : Δ = s ^ 2 := by rw [← hsΔ, sq_sqrt hΔ.le]
  rw [hsΔ, hΔ']
  field_simp
  ring

/-! ## 7. The universal bound -/

theorem amgm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have hs : 0 ≤ x + y + z := by linarith
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)), mul_nonneg hz (sq_nonneg (x - y)),
    mul_nonneg hs (sq_nonneg (x - y)), mul_nonneg hs (sq_nonneg (y - z)), mul_nonneg hs (sq_nonneg (z - x))]

/-- The first rate as a polynomial in the three velocities. -/
def rate (a b c : ℝ) : ℝ := ((1 - c ^ 2) * (a + b) + (1 - b ^ 2) * (a + c) - (1 - a ^ 2) * (b + c)) / 2

/-- The sum of the three rates. -/
def traceRate (a b c : ℝ) : ℝ := ((1 - c ^ 2) * (a + b) + (1 - b ^ 2) * (a + c) + (1 - a ^ 2) * (b + c)) / 2

/-- On the face where the first velocity is that of light: `(1 + b)(1 + c)(2 − b − c) ≤ (4/3)³`, three numbers of sum `4`. -/
theorem face_le {b c : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) : (1 - c ^ 2) * (1 + b) + (1 - b ^ 2) * (1 + c) ≤ 64 / 27 := by
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  obtain ⟨hc0, hc1⟩ := abs_le.1 hc
  have h := amgm_three (x := 1 + b) (y := 1 + c) (z := 2 - b - c) (by linarith) (by linarith) (by linarith)
  have e : (1 - c ^ 2) * (1 + b) + (1 - b ^ 2) * (1 + c) = (1 + b) * (1 + c) * (2 - b - c) := by ring
  have e4 : (1 + b + (1 + c) + (2 - b - c)) ^ 3 = 64 := by ring_nf
  rw [e]
  rw [e4] at h
  linarith

theorem face_neg {b c : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) : (1 - c ^ 2) * (-1 + b) + (1 - b ^ 2) * (-1 + c) ≤ 0 := by
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  obtain ⟨hc0, hc1⟩ := abs_le.1 hc
  have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 - b), mul_nonneg h2 (by linarith : (0 : ℝ) ≤ 1 - c)]

/-- **A rate is at most `32/27`.** For `b + c ≥ 0` the rate is convex in `a` and the two faces `a = ±1` bound it; for
`b + c ≤ 0` it is at most `1`. -/
theorem rate_le {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) : rate a b c ≤ 32 / 27 := by
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  obtain ⟨hc0, hc1⟩ := abs_le.1 hc
  rcases le_total 0 (b + c) with hs | hs
  · have hF1 := face_le hb hc
    have hFm := face_neg hb hc
    have key : 2 * rate a b c = (1 + a) / 2 * ((1 - c ^ 2) * (1 + b) + (1 - b ^ 2) * (1 + c)) +
        (1 - a) / 2 * ((1 - c ^ 2) * (-1 + b) + (1 - b ^ 2) * (-1 + c)) + (a ^ 2 - 1) * (b + c) := by
      unfold rate
      ring
    have t1 := mul_le_mul_of_nonneg_left hF1 (by linarith : (0 : ℝ) ≤ (1 + a) / 2)
    have t2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ (1 - a) / 2) hFm
    have t3 : (a ^ 2 - 1) * (b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hs
    linarith
  · have hL : 0 ≤ 2 - b ^ 2 - c ^ 2 := by nlinarith
    have t1 : a * (2 - b ^ 2 - c ^ 2) ≤ 2 - b ^ 2 - c ^ 2 := mul_le_of_le_one_left hL ha1
    have t2 : a ^ 2 * (b + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hs
    have t3 : -(b * c) * (b + c) ≤ b ^ 2 + c ^ 2 := by
      rcases le_total 0 (b * c) with hbc | hbc
      · nlinarith [mul_nonneg hbc (by linarith : (0 : ℝ) ≤ 2 + (b + c)), sq_nonneg (b - c)]
      · nlinarith [mul_nonneg (neg_nonneg.2 hbc) (neg_nonneg.2 hs), sq_nonneg b, sq_nonneg c]
    have key : 2 * rate a b c = a * (2 - b ^ 2 - c ^ 2) + a ^ 2 * (b + c) + -(b * c) * (b + c) := by
      unfold rate
      ring
    linarith

theorem rate_neg (a b c : ℝ) : rate (-a) (-b) (-c) = -rate a b c := by
  unfold rate
  ring

theorem rate_abs_le {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) : |rate a b c| ≤ 32 / 27 := by
  refine abs_le.2 ⟨?_, rate_le ha hb hc⟩
  have h := rate_le (a := -a) (b := -b) (c := -c) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [rate_neg] at h
  linarith

/-- **The sum of the rates is at most `32/27`.** With `τ = (a + b + c − 1)/2` it is
`(1 − τ)(1 + τ)² + ½ ∑ (β − τ)²(β − 1)`: the second term is not positive and the first is at most `32/27` for `τ ≥ −5/3`. -/
theorem traceRate_le {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) : traceRate a b c ≤ 32 / 27 := by
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  obtain ⟨hc0, hc1⟩ := abs_le.1 hc
  rcases le_total (-7 / 3) (a + b + c) with h | h
  · obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (a + b + c - 1) / 2 := ⟨_, rfl⟩
    have key : 2 * traceRate a b c = 2 * (1 - τ) * (1 + τ) ^ 2 +
        ((a - τ) ^ 2 * (a - 1) + (b - τ) ^ 2 * (b - 1) + (c - τ) ^ 2 * (c - 1)) := by
      rw [hτ]
      unfold traceRate
      ring
    have h1 : (a - τ) ^ 2 * (a - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have h2 : (b - τ) ^ 2 * (b - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have h3 : (c - τ) ^ 2 * (c - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hτ5 : 0 ≤ τ + 5 / 3 := by rw [hτ]; linarith
    have h4 : 2 * (1 - τ) * (1 + τ) ^ 2 ≤ 64 / 27 := by nlinarith [mul_nonneg (sq_nonneg (τ - 1 / 3)) hτ5]
    linarith
  · have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have t1 : (1 - a ^ 2) * (b + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have t2 : (1 - b ^ 2) * (a + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
    have t3 : (1 - c ^ 2) * (a + b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3 (by linarith)
    unfold traceRate
    linarith

theorem traceRate_neg (a b c : ℝ) : traceRate (-a) (-b) (-c) = -traceRate a b c := by
  unfold traceRate
  ring

theorem traceRate_abs_le {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) : |traceRate a b c| ≤ 32 / 27 := by
  refine abs_le.2 ⟨?_, traceRate_le ha hb hc⟩
  have h := traceRate_le (a := -a) (b := -b) (c := -c) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [traceRate_neg] at h
  linarith

theorem rates_zero (β : Fin 3 → ℝ) : rates β 0 = rate (β 0) (β 1) (β 2) := by
  simp [rates, pairRate, rate]
  ring

theorem rates_one (β : Fin 3 → ℝ) : rates β 1 = rate (β 1) (β 0) (β 2) := by
  simp [rates, pairRate, rate]
  ring

theorem rates_two (β : Fin 3 → ℝ) : rates β 2 = rate (β 2) (β 0) (β 1) := by
  simp [rates, pairRate, rate]
  ring

/-- **Result 1 of the note, proved: every rate is at most `32/27` in absolute value**, for any velocities in `[−1, 1]`. -/
theorem rates_abs_le {β : Fin 3 → ℝ} (h : ∀ i, |β i| ≤ 1) (i : Fin 3) : |rates β i| ≤ 32 / 27 := by
  fin_cases i
  · exact (rates_zero β) ▸ rate_abs_le (h 0) (h 1) (h 2)
  · exact (rates_one β) ▸ rate_abs_le (h 1) (h 0) (h 2)
  · exact (rates_two β) ▸ rate_abs_le (h 2) (h 0) (h 1)

/-- **So is their sum**, the rate of the volume. -/
theorem trace_abs_le {β : Fin 3 → ℝ} (h : ∀ i, |β i| ≤ 1) : |∑ i, rates β i| ≤ 32 / 27 := by
  have e : ∑ i, rates β i = traceRate (β 0) (β 1) (β 2) := by
    rw [rates_sum]
    simp [pairRate, traceRate]
    ring
  rw [e]
  exact traceRate_abs_le (h 0) (h 1) (h 2)

/-- Both bounds are reached at `(1, 1/3, 1/3)`. -/
theorem rates_attained : rates ![1, 1 / 3, 1 / 3] 0 = 32 / 27 ∧ ∑ i, rates ![1, 1 / 3, 1 / 3] i = 32 / 27 := by
  refine ⟨?_, ?_⟩
  · rw [rates_zero]
    simp [rate]
    norm_num
  · rw [rates_sum]
    simp [pairRate]
    norm_num

/-- **The bound is reached at the rung `q = 2`**: `1/3` is the velocity of the vacuum of level 23 of the record. -/
theorem attained_at_rung_two : (![1, 1 / 3, 1 / 3] : Fin 3 → ℝ) = ![1, tanh (rapidity 2), tanh (rapidity 2)] := by
  rw [tanh_rapidity_two]

/-- The same point by the angle: `1/3` is the sine of the Wick angle of the step at `q = 2`, twice the magic angle less a right
angle (`WickAngle.sin_wickAngle_two`, `wickAngle_two`). -/
theorem attained_at_wickAngle_two :
    (![1, 1 / 3, 1 / 3] : Fin 3 → ℝ) = ![1, sin (WickAngle.wickAngle 2), sin (WickAngle.wickAngle 2)] := by
  rw [WickAngle.sin_wickAngle_two]

/-- With one direction at the speed of light and two at the velocity of the rung `q`, the rate is `8q²/(q + 1)³`. -/
theorem rung_rate {q : ℝ} (hq : 0 < q) : rates ![1, tanh (rapidity q), tanh (rapidity q)] 0 = 8 * q ^ 2 / (q + 1) ^ 3 := by
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [rates_zero, tanh_rapidity hq]
  simp [rate]
  field_simp
  ring

theorem rung_rate_le {q : ℝ} (hq : 0 < q) : 8 * q ^ 2 / (q + 1) ^ 3 ≤ 32 / 27 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg (q - 2)) (by linarith : (0 : ℝ) ≤ 4 * q + 1)]

/-- **Equality exactly at `q = 2`.** -/
theorem rung_rate_eq_iff {q : ℝ} (hq : 0 < q) : 8 * q ^ 2 / (q + 1) ^ 3 = 32 / 27 ↔ q = 2 := by
  constructor
  · intro h
    rw [div_eq_div_iff (by positivity) (by norm_num)] at h
    have h0 : (q - 2) ^ 2 * (4 * q + 1) = 0 := by linear_combination (-1 / 8 : ℝ) * h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      linarith
    · linarith
  · rintro rfl
    norm_num

/-- A volume whose rate is bounded below shrinks at most exponentially: no crushing in a finite time of the clock. With
`trace_abs_le` the constant is `c = 32/(27√Δ)`. -/
theorem volume_bound {V K : ℝ → ℝ} {c : ℝ} (hV : ∀ t, HasDerivAt V (K t * V t) t) (hpos : ∀ t, 0 < V t)
    (hK : ∀ t, -c ≤ K t) {t : ℝ} (ht : 0 ≤ t) : V 0 * exp (-(c * t)) ≤ V t := by
  have hg : ∀ s, HasDerivAt (fun s => V s * exp (c * s)) ((K s + c) * (V s * exp (c * s))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
    exact ((hV s).mul h1.exp).congr_deriv (by ring)
  have hmono : Monotone (fun s => V s * exp (c * s)) :=
    monotone_of_deriv_nonneg (fun s => (hg s).differentiableAt) (fun s => by
      rw [(hg s).deriv]
      exact mul_nonneg (by linarith [hK s]) (mul_pos (hpos s) (exp_pos _)).le)
  have h := hmono ht
  simp only [mul_zero, exp_zero, mul_one] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact h

/-! ## 8. The ends of the vacuum collapse -/

/-- **With two velocities at `−1` the constraint forces the third to `½`.** -/
theorem end_forced {β : Fin 3 → ℝ} (h0 : β 0 = -1) (h1 : β 1 = -1) : RH.WallLattice.dewitt β = 0 ↔ β 2 = 1 / 2 := by
  unfold RH.WallLattice.dewitt
  rw [h0, h1]
  constructor <;> intro h <;> linarith

/-- The end of every Kasner collapse with a single largest `k`: the velocities `(−1, −1, ½)`. -/
def kasnerEnd : Fin 3 → ℝ := ![-1, -1, 1 / 2]

theorem kasnerEnd_null : RH.WallLattice.dewitt kasnerEnd = 0 ∧ RH.GravityLaw.DeWittWave.dewitt kasnerEnd = 0 := by
  have h : RH.WallLattice.dewitt kasnerEnd = 0 := (end_forced rfl rfl).2 (by simp [kasnerEnd])
  exact ⟨h, by rw [RH.GravityLaw.Kasner.dewitt_eq_wallLattice, h, mul_zero]⟩

/-- Its rates are `(−¾, −¾, ¾)/√Δ`. -/
theorem kasnerEnd_rates : rates kasnerEnd 0 = -3 / 4 ∧ rates kasnerEnd 1 = -3 / 4 ∧ rates kasnerEnd 2 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rates, pairRate, kasnerEnd] <;> norm_num

/-- **The end is the Schwarzschild epoch `u = 1` of the record** (`RH.BilliardBound.kasner_one`): `−3/2` times the exponents
`kasner 1 = (−⅓, ⅔, ⅔)`, the two contracting directions on the two equal exponents. -/
theorem kasnerEnd_eq_epoch_one :
    kasnerEnd 0 = -(3 / 2) * kasner 1 1 ∧ kasnerEnd 1 = -(3 / 2) * kasner 1 2 ∧ kasnerEnd 2 = -(3 / 2) * kasner 1 0 := by
  obtain ⟨h0, h1, h2⟩ := RH.BilliardBound.kasner_one
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [kasnerEnd] <;> norm_num

/-- The third velocity `½` is that of the rung `q = 3`. -/
theorem kasnerEnd_velocity : kasnerEnd 2 = tanh (rapidity 3) := by
  rw [tanh_rapidity (by norm_num)]
  simp [kasnerEnd]
  norm_num

/-- By the angle: `½` is the sine of the Wick angle of the step at `q = 3`, and that angle is `π/6`. -/
theorem kasnerEnd_wick : kasnerEnd 2 = sin (WickAngle.wickAngle 3) ∧ WickAngle.wickAngle 3 = π / 6 := by
  refine ⟨?_, WickAngle.wickAngle_three⟩
  rw [← velocity_eq_sin_wickAngle (by norm_num), kasnerEnd_velocity]

/-- **The rate `¾` of the end is the decay of the order-6 cell rotation**, matter at `q = 3` (`RH.QueensKerr.h_gap`):
`cos(π/6)/cosh η₃`. -/
theorem kasnerEnd_rate_cell : rates kasnerEnd 2 = cos (π / 6) / cosh (rapidity 3) := by
  rw [kasnerEnd_rates.2.2, RH.QueensKerr.h_gap.2.2.2.2]

/-- The end of the collapse with two equal largest `k`: the velocities `(0, 0, −1)`. -/
def flatEnd : Fin 3 → ℝ := ![0, 0, -1]

theorem flatEnd_null : RH.WallLattice.dewitt flatEnd = 0 := by
  simp [RH.WallLattice.dewitt, flatEnd]

theorem flatEnd_rates : rates flatEnd 0 = 0 ∧ rates flatEnd 1 = 0 ∧ rates flatEnd 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rates, pairRate, flatEnd]

/-- With the third velocity at `−1` and the other two equal and not above light, the constraint forces them to `0`. -/
theorem flat_end_forced {β : Fin 3 → ℝ} (h01 : β 0 = β 1) (h2 : β 2 = -1) (hb : |β 0| ≤ 1) :
    RH.WallLattice.dewitt β = 0 ↔ β 0 = 0 := by
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  unfold RH.WallLattice.dewitt
  rw [← h01, h2]
  constructor
  · intro h
    have h' : β 0 * (β 0 - 2) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h3 | h3
    · exact h3
    · linarith
  · intro h
    rw [h]
    ring

/-- **The other end is minus the limit of the record's epochs as `u → ∞`**, the triple `(0, 0, 1)` that is no epoch
(`RH.GravityLaw.Kasner.end_not_epoch`). -/
theorem flatEnd_limit : Tendsto (fun u : ℝ => -kasner u) atTop (𝓝 flatEnd) := by
  have e : flatEnd = -![0, 0, 1] := by
    funext i
    fin_cases i <;> simp [flatEnd]
  rw [e]
  exact tendsto_kasner_atTop.neg

/-! ## 8b. The frozen Friedmann equation is the cubic of the Kasner exponents -/

/-- **`y (1 − y)² = 256/j`.** For each exponent `p` of the epoch `u` of the record the density `y = 1 − p` satisfies the frozen
Friedmann relation with the constant `256/j(−u)`, `j` Legendre's invariant: `RH.BilliardBound.kasner_cubic` at `X = p`. -/
theorem friedmann_kasner {u : ℝ} (h1 : u ≠ -1) (i : Fin 3) :
    (1 - kasner u i) * (1 - (1 - kasner u i)) ^ 2 = 256 / RH.CMCorners.jLegendre (-u) := by
  have h := RH.BilliardBound.kasner_cubic h1 (kasner u i)
  have h0 : (kasner u i - kasner u 0) * (kasner u i - kasner u 1) * (kasner u i - kasner u 2) = 0 := by
    fin_cases i <;> simp
  rw [h0] at h
  linear_combination h

/-- **At the density `ρ/ρ* = 1 − p` the boost's rate has `Δ H² = 256/j(−u)`.** -/
theorem frozen_friedmann_epoch {Δ x u : ℝ} (hΔ : 0 < Δ) (h1 : u ≠ -1) (i : Fin 3) (hy : tanh x ^ 2 = 1 - kasner u i) :
    Δ * hubble Δ (tanh x) (1 - tanh x ^ 2) ^ 2 = 256 / RH.CMCorners.jLegendre (-u) := by
  have hs : √Δ ^ 2 = Δ := sq_sqrt hΔ.le
  have hΔ' : Δ ≠ 0 := hΔ.ne'
  rw [← friedmann_kasner h1 i, ← hy, hubble, div_pow, hs]
  field_simp

/-- For `u ≥ 0` the second and third exponents lie in `[0, 1]`: they are densities up to the frozen one. -/
theorem kasner_mem_unit {u : ℝ} (hu : 0 ≤ u) :
    (0 ≤ kasner u 1 ∧ kasner u 1 ≤ 1) ∧ (0 ≤ kasner u 2 ∧ kasner u 2 ≤ 1) := by
  have hD := RH.BilliardBound.kasner_den_pos u
  rw [kasner_apply_one, kasner_apply_two]
  refine ⟨⟨by positivity, (div_le_one hD).2 (by nlinarith)⟩, ⟨by positivity, (div_le_one hD).2 (by nlinarith)⟩⟩

/-- **The largest rate `4/27` is the corner `j = 1728` of the Schwarzschild epoch** (`RH.BilliardBound.schwarzschild_j`), the
epoch `u = 1` at which the collapse also ends (`kasnerEnd_eq_epoch_one`). -/
theorem max_rate_schwarzschild : (4 / 27 : ℝ) = 256 / RH.CMCorners.jLegendre (-1) := by
  rw [RH.BilliardBound.schwarzschild_j.1]
  norm_num

/-! ## 9. The core -/

/-- **Theorem 4 (c) of the note.** From the constraint (13) with the radial velocity `a` in `[0, 1)`, the angular velocity `−b`,
`b ≤ 1`, and `X ≥ 1` (inside the horizon), the areal radius is larger than the cell: `r² > Δ`. The proof is
`1 − (2ab − (2 − a²)(ab)²) = (1 − ab)² + (1 − a²)(ab)²`. -/
theorem core_gt_cell {Δ r X a b : ℝ} (hr : 0 < r) (hX : 1 ≤ X) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : b ≤ 1)
    (h13 : 2 * a * (-b) + (-b) ^ 2 + Δ / r ^ 2 = (1 - a ^ 2) ^ 2 * (-b) ^ 2 / X ^ 2) : Δ < r ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hnum : 0 ≤ (1 - a ^ 2) ^ 2 * (-b) ^ 2 := by positivity
  have hle : (1 - a ^ 2) ^ 2 * (-b) ^ 2 / X ^ 2 ≤ (1 - a ^ 2) ^ 2 * (-b) ^ 2 := div_le_self hnum hX2
  have hab : a * b < 1 := by nlinarith
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hU : Δ / r ^ 2 < 1 := by
    nlinarith [sq_nonneg (1 - a * b), mul_nonneg ha2 (sq_nonneg (a * b)), mul_pos (sub_pos.2 hab) (sub_pos.2 hab)]
  exact (div_lt_one hr2).1 hU

/-- **Theorem 4 (d), (14).** At the end, where `Δ/r² = 2b − b²`: `r² = Δ/(1 − (1 − b)²)`. -/
theorem core_radius {Δ r b : ℝ} (hr : 0 < r) (hb0 : 0 < b) (hb1 : b ≤ 1) (h : Δ / r ^ 2 = 2 * b - b ^ 2) :
    r ^ 2 = Δ / (1 - (1 - b) ^ 2) := by
  have hd : 0 < 1 - (1 - b) ^ 2 := by nlinarith
  have hΔ : Δ = (2 * b - b ^ 2) * r ^ 2 := (div_eq_iff (by positivity)).1 h
  rw [eq_div_iff hd.ne', hΔ]
  ring

/-! ## 10. Einstein's equations at one wall already have this form -/

/-- **At one curvature wall of Einstein's vacuum equations the rapidity adds and the velocity acts.** For the Taub solution of the
record the velocity of the wall direction is `−k` times the velocity `tanh` of the rapidity `2k(t − s)`, which grows linearly with
the time, and the wall term `e^(4 b₀)` is `4k²` times the response `1 − β²`. -/
theorem taub_boost {k : ℝ} (hk : 0 < k) (s t : ℝ) :
    deriv (RH.GravityLaw.BianchiTwo.hit k s) t = -k * tanh (2 * k * (t - s)) ∧
      exp (4 * RH.GravityLaw.BianchiTwo.hit k s t) = 4 * k ^ 2 * (1 - tanh (2 * k * (t - s)) ^ 2) := by
  refine ⟨by rw [RH.GravityLaw.BianchiTwo.deriv_hit hk], ?_⟩
  rw [RH.GravityLaw.BianchiTwo.exp_four_hit hk, one_sub_tanh_sq, div_pow]
  ring

/-- The velocity of the wall direction stays below the Kasner velocity `k` at every time. -/
theorem taub_below_light {k : ℝ} (hk : 0 < k) (s t : ℝ) : |deriv (RH.GravityLaw.BianchiTwo.hit k s) t| < k := by
  rw [(taub_boost hk s t).1, abs_mul, abs_neg, abs_of_pos hk]
  exact mul_lt_of_lt_one_right hk (abs_tanh_lt_one _)

/-! ## 11. The glue step of the lattices is Lemma 1 at the rapidity `log p` -/

/-- **The frame of Lemma 1 across a cell is the boost of a neighbour step exactly when `k ℓ = log p`.** The step from a lattice
to its Kneser neighbour at `p` is a shear, the boost `RH.D16Rung.boostU p` of the added plane, and a shear
(`RH.D16Rung.map_nbrIso`), and that boost has `cosh = (p + 1/p)/2`, `sinh = (p − 1/p)/2` (`boostU_lorentz`, `boost_rapidity`).
The frame of the note's Lemma 1 after the length `ℓ` at normal curvature `k` has `cosh (k ℓ)`, `sinh (k ℓ)` (`frame_deriv`). -/
theorem glue_step_iff {p k l : ℝ} (hp : 0 < p) :
    (cosh (k * l) = (p + p⁻¹) / 2 ∧ sinh (k * l) = (p - p⁻¹) / 2) ↔ k * l = log p := by
  constructor
  · rintro ⟨hc, hs⟩
    have h : exp (k * l) = p := by
      rw [← cosh_add_sinh, hc, hs]
      ring
    rw [← h, log_exp]
  · intro h
    rw [h]
    exact RH.D16Rung.boost_rapidity hp

/-- The rapidity `log p` of a neighbour step at `p` is the record's rapidity of the rung `q = p²`. -/
theorem rapidity_sq (p : ℝ) : rapidity (p ^ 2) = log p := by
  unfold rapidity
  rw [log_pow]
  push_cast
  ring

/-- The velocity across a glue at `p`: `(p² − 1)/(p² + 1)`, the sine of the Wick angle of the rung `p²`. -/
theorem glue_velocity {p k l : ℝ} (hp : 0 < p) (h : k * l = log p) :
    tanh (k * l) = (p ^ 2 - 1) / (p ^ 2 + 1) ∧ tanh (k * l) = sin (WickAngle.wickAngle (p ^ 2)) := by
  have hq : (0 : ℝ) < p ^ 2 := by positivity
  rw [h, ← rapidity_sq p]
  exact ⟨tanh_rapidity hq, velocity_eq_sin_wickAngle hq⟩

/-- **The frozen Friedmann equation on cells of size `√Δ` glued at `p`**, `√Δ k = log p`: the density is
`ρ/ρ* = ((p² − 1)/(p² + 1))²` and the factor is `(4p²/(p² + 1)²)²`. -/
theorem glue_friedmann {G Δ ρ p k : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hp : 0 < p) (hglue : √Δ * k = log p)
    (hC : -(rhoStar G Δ) * tanh (√Δ * k) ^ 2 + ρ = 0) :
    ρ / rhoStar G Δ = ((p ^ 2 - 1) / (p ^ 2 + 1)) ^ 2 ∧
      hubble Δ (tanh (√Δ * k)) (1 - tanh (√Δ * k) ^ 2) ^ 2 =
        8 * π * G / 3 * ρ * (4 * p ^ 2 / (p ^ 2 + 1) ^ 2) ^ 2 := by
  have hq : (0 : ℝ) < p ^ 2 := by positivity
  rw [hglue, ← rapidity_sq p] at hC ⊢
  exact frozen_friedmann_rung hG hΔ hq hC

/-- The densities of the first two glues: `9/25` of `ρ*` at `p = 2` and `16/25` at `p = 3`. -/
theorem glue_density_two_three :
    (((2 : ℝ) ^ 2 - 1) / (2 ^ 2 + 1)) ^ 2 = 9 / 25 ∧ (((3 : ℝ) ^ 2 - 1) / (3 ^ 2 + 1)) ^ 2 = 16 / 25 := by
  constructor <;> norm_num

/-! ## 12. The rule derived on the plane of the step -/

section Slice
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- The point at the proper length `s` on the slice of normal curvature `k` in the plane of the step: the hyperbola `⟨X, X⟩ = −1/k²` of
`RH.PlaneJoins.RealPlane.formR`, in the null coordinates `(a, b)` of the plane. -/
def slicePt (k s : ℝ) : V × ℝ × ℝ := (0, -(exp (-(k * s)) / (√2 * k)), exp (k * s) / (√2 * k))
/-- Its unit tangent. -/
def sliceTan (k s : ℝ) : V × ℝ × ℝ := (0, exp (-(k * s)) / √2, exp (k * s) / √2)
/-- Its unit normal, `k` times the point. -/
def sliceNor (k s : ℝ) : V × ℝ × ℝ := (0, -(exp (-(k * s)) / √2), exp (k * s) / √2)

private theorem sqrt_two_mul_self : (√2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
private theorem exp_neg_mul_exp (x : ℝ) : exp (-x) * exp x = 1 := by rw [← exp_add]; simp

/-- The slice: every point has `⟨X, X⟩ = −(1/k)²`. -/
theorem slice_norm {k : ℝ} (hk : 0 < k) (s : ℝ) : formR B (slicePt k s) (slicePt k s) = -(1 / k) ^ 2 := by
  have h2 := sqrt_two_mul_self
  have he := exp_neg_mul_exp (k * s)
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  simp only [formR, slicePt, map_zero]
  field_simp
  nlinarith [h2, he]

/-- The tangent is a unit space-like vector: `s` is the proper length. -/
theorem sliceTan_norm (k s : ℝ) : formR B (sliceTan k s) (sliceTan k s) = 1 := by
  have h2 := sqrt_two_mul_self
  have he := exp_neg_mul_exp (k * s)
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  simp only [formR, sliceTan, map_zero]
  field_simp
  nlinarith [h2, he]

/-- The normal is a unit time-like vector. -/
theorem sliceNor_norm (k s : ℝ) : formR B (sliceNor k s) (sliceNor k s) = -1 := by
  have h2 := sqrt_two_mul_self
  have he := exp_neg_mul_exp (k * s)
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  simp only [formR, sliceNor, map_zero]
  field_simp
  nlinarith [h2, he]

/-- The normal is orthogonal to the tangent. -/
theorem sliceNor_tan (k s : ℝ) : formR B (sliceNor k s) (sliceTan k s) = 0 := by
  simp only [formR, sliceNor, sliceTan, map_zero]
  ring

/-- The normal is the position vector over the radius `1/k`. -/
theorem sliceNor_eq {k : ℝ} (hk : 0 < k) (s : ℝ) : (sliceNor k s : V × ℝ × ℝ) = k • slicePt k s := by
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [sliceNor, slicePt]
  · simp only [sliceNor, slicePt, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; field_simp
  · simp only [sliceNor, slicePt, Prod.smul_snd, smul_eq_mul]; field_simp

omit [Module ℝ V] in
/-- The tangent is the derivative of the point in `s`. -/
theorem slicePt_deriv {k : ℝ} (hk : 0 < k) (s : ℝ) :
    HasDerivAt (fun s => (slicePt k s : V × ℝ × ℝ).2.1) (sliceTan k s : V × ℝ × ℝ).2.1 s ∧
      HasDerivAt (fun s => (slicePt k s : V × ℝ × ℝ).2.2) (sliceTan k s : V × ℝ × ℝ).2.2 s := by
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  have hl : HasDerivAt (fun s : ℝ => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
  have hn : HasDerivAt (fun s : ℝ => -(k * s)) (-k) s := hl.neg
  refine ⟨?_, ?_⟩
  · have h := ((hn.exp).div_const (√2 * k)).neg
    simp only [slicePt, sliceTan]
    exact h.congr_deriv (by field_simp)
  · have h := (hl.exp).div_const (√2 * k)
    simp only [slicePt, sliceTan]
    exact h.congr_deriv (by field_simp)

omit [Module ℝ V] in
/-- **The slice has normal curvature `k`**: `n′ = k e`, the first equation of the note's Lemma 1. -/
theorem sliceNor_deriv (k s : ℝ) :
    HasDerivAt (fun s => (sliceNor k s : V × ℝ × ℝ).2.1) (k * (sliceTan k s : V × ℝ × ℝ).2.1) s ∧
      HasDerivAt (fun s => (sliceNor k s : V × ℝ × ℝ).2.2) (k * (sliceTan k s : V × ℝ × ℝ).2.2) s := by
  have hl : HasDerivAt (fun s : ℝ => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
  have hn : HasDerivAt (fun s : ℝ => -(k * s)) (-k) s := hl.neg
  refine ⟨?_, ?_⟩
  · have h := ((hn.exp).div_const √2).neg
    simp only [sliceNor, sliceTan]
    exact h.congr_deriv (by ring)
  · have h := (hl.exp).div_const √2
    simp only [sliceNor, sliceTan]
    exact h.congr_deriv (by ring)

omit [Module ℝ V] in
/-- `e′ = k n`, the second equation of Lemma 1. -/
theorem sliceTan_deriv (k s : ℝ) :
    HasDerivAt (fun s => (sliceTan k s : V × ℝ × ℝ).2.1) (k * (sliceNor k s : V × ℝ × ℝ).2.1) s ∧
      HasDerivAt (fun s => (sliceTan k s : V × ℝ × ℝ).2.2) (k * (sliceNor k s : V × ℝ × ℝ).2.2) s := by
  have hl : HasDerivAt (fun s : ℝ => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
  have hn : HasDerivAt (fun s : ℝ => -(k * s)) (-k) s := hl.neg
  refine ⟨?_, ?_⟩
  · have h := (hn.exp).div_const √2
    simp only [sliceNor, sliceTan]
    exact h.congr_deriv (by ring)
  · have h := (hl.exp).div_const √2
    simp only [sliceNor, sliceTan]
    exact h.congr_deriv (by ring)

omit [Module ℝ V] in
/-- **The boost of a neighbour step at `p` slides every point of the slice of curvature `k` along the slice by the proper length
`log p / k`.** `bo p` is the boost `RH.D16Rung.boostU p` of the step over `ℝ` (`RH.PlaneJoins.nbrIso_real`). -/
theorem glue_slides {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (s : ℝ) :
    bo p (slicePt k s : V × ℝ × ℝ) = slicePt k (s + log p / k) := by
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  have e1 : k * (s + log p / k) = k * s + log p := by field_simp
  have e2 : exp (k * s + log p) = exp (k * s) * p := by rw [exp_add, exp_log hp]
  have e3 : exp (-(k * s + log p)) = exp (-(k * s)) / p := by
    rw [neg_add, exp_add, exp_neg (log p), exp_log hp, div_eq_mul_inv]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show -(exp (-(k * s)) / (√2 * k)) / p = -(exp (-(k * (s + log p / k))) / (√2 * k))
    rw [e1, e3]; field_simp
  · show p * (exp (k * s) / (√2 * k)) = exp (k * (s + log p / k)) / (√2 * k)
    rw [e1, e2]; field_simp

/-- The unit normals at the two ends of the step pair to `−cosh (log p)`: they differ by a boost of rapidity `log p`
(`RH.PlaneJoins.RealPlane.boost_dist` at the base point). -/
theorem glue_normals {p : ℝ} (hp : 0 < p) (k s : ℝ) :
    formR B (sliceNor k s) (bo p (sliceNor k s)) = -cosh (log p) := by
  have h2 := sqrt_two_mul_self
  have he := exp_neg_mul_exp (k * s)
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  rw [cosh_log hp]
  simp only [formR, sliceNor, bo, map_zero]
  field_simp
  nlinarith [h2, he]

omit [Module ℝ V] in
/-- Different proper lengths are different points. -/
theorem slicePt_injective {k : ℝ} (hk : 0 < k) {s t : ℝ} (h : (slicePt k s : V × ℝ × ℝ) = slicePt k t) : s = t := by
  have hr : (√2 : ℝ) ≠ 0 := by positivity
  have h3 : exp (k * s) / (√2 * k) = exp (k * t) / (√2 * k) := congrArg (fun X : V × ℝ × ℝ => X.2.2) h
  have h4 : exp (k * s) = exp (k * t) := by
    have hd : (√2 * k) ≠ 0 := by positivity
    field_simp at h3
    linarith
  have h5 := exp_injective h4
  exact mul_left_cancel₀ hk.ne' h5

/-- **The author's rule, derived on the plane of the step.** On the slice of normal curvature `k` the step at `p` moves each point a
proper length `ℓ` along the slice with `k ℓ = log p`, and the unit normals at the two ends differ by the boost of rapidity `k ℓ`:
the rapidity between the two ends is the curvature times the length. No hypothesis beyond `k > 0`, `p > 0`. -/
theorem glue_rule {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (s : ℝ) :
    ∃ l : ℝ, bo p (slicePt k s : V × ℝ × ℝ) = slicePt k (s + l) ∧ k * l = log p ∧
      formR B (sliceNor k s) (bo p (sliceNor k s)) = -cosh (k * l) := by
  refine ⟨log p / k, glue_slides hk hp s, by field_simp, ?_⟩
  rw [glue_normals B hp, show k * (log p / k) = log p by field_simp]

omit [Module ℝ V] in
/-- **With cells of size `√Δ`**: the step at `p` moves a point of the slice of curvature `k` by exactly one cell if and only if
`k √Δ = log p`. -/
theorem glue_rule_cell {Δ k p : ℝ} (hk : 0 < k) (hp : 0 < p) (s : ℝ) :
    bo p (slicePt k s : V × ℝ × ℝ) = slicePt k (s + √Δ) ↔ k * √Δ = log p := by
  rw [glue_slides hk hp s]
  constructor
  · intro h
    have h1 := slicePt_injective hk h
    have h2 : log p / k = √Δ := by linarith
    rw [← h2]; field_simp
  · intro h
    have h2 : log p / k = √Δ := by rw [← h]; field_simp
    rw [h2]

end Slice

/-- The velocity across the glue at `p` is the surface gravity of the step's hole, the photon's hole of the rung `p²`, times its
diameter. -/
theorem glue_surface_gravity {p : ℝ} (hp : 0 < p) :
    tanh (log p) = 2 * ErgoHecke.rPlus (p ^ 2) * ErgoHecke.kappa (p ^ 2) (ErgoHecke.rPlus (p ^ 2)) := by
  have hq : (0 : ℝ) < p ^ 2 := by positivity
  rw [← rapidity_sq p]
  exact (velocity_ergoHecke hq).1

/-! ## 13. The step's hole has two sides, and the density is the right side's share -/

/-- The energy of one side of the hole's conformal theory, whose entropy is `S = (π²/3) c T` (`RH.FabricEntropy.entropyL`,
`entropyR`): the function of the temperature with `E(0) = 0` and `dE = T dS` (`sideEnergy_first_law`). -/
def sideEnergy (c T : ℝ) : ℝ := π ^ 2 / 6 * c * T ^ 2

/-- **The first law on one side**: `dE/dT = T · dS/dT` for `S = (π²/3) c T`, and `E(0) = 0`. -/
theorem sideEnergy_first_law (c T : ℝ) :
    HasDerivAt (fun T => π ^ 2 / 3 * (c * T)) (π ^ 2 / 3 * c) T ∧
      HasDerivAt (fun T => sideEnergy c T) (T * (π ^ 2 / 3 * c)) T ∧ sideEnergy c 0 = 0 := by
  refine ⟨?_, ?_, by simp [sideEnergy]⟩
  · exact (((hasDerivAt_id T).const_mul c).const_mul (π ^ 2 / 3)).congr_deriv (by ring)
  · exact ((hasDerivAt_pow 2 T).const_mul (π ^ 2 / 6 * c)).congr_deriv (by push_cast; ring)

/-- The central charge `c = 12J` of the photon's hole of the rung `q`, `M = (q + 1)/4`, `a = √q/2`. -/
abbrev cq (q : ℝ) : ℝ := RH.FabricEntropy.charge ((q + 1) / 4) (√q / 2)
/-- Its left temperature. -/
abbrev tLq (q : ℝ) : ℝ := RH.KerrCFT.tL ((q + 1) / 4) (√q / 2)
/-- Its right temperature. -/
abbrev tRq (q : ℝ) : ℝ := RH.KerrCFT.tR ((q + 1) / 4) (√q / 2)

/-- The central charge is positive. -/
theorem cq_pos {q : ℝ} (hq : 0 < q) : 0 < cq q := by
  have hs : 0 < √q := sqrt_pos.2 hq
  simp only [cq, RH.FabricEntropy.charge, RH.FabricEntropy.angMom]
  positivity

/-- The left temperature is positive. -/
theorem tLq_pos {q : ℝ} (hq : 1 < q) : 0 < tLq q := by
  have h := (RH.KerrCFT.photon_temps hq).1
  have hc := cosh_pos (rapidity q)
  have hπ := pi_pos
  by_contra hn
  have : 2 * π * tLq q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hn)
  simp only [tLq] at this
  linarith

/-- **The left side carries `c/24` more than the right, at every rung**: `E_L − E_R = c/24`. -/
theorem energy_gap {q : ℝ} (hq : 1 < q) : sideEnergy (cq q) (tLq q) - sideEnergy (cq q) (tRq q) = cq q / 24 := by
  obtain ⟨hL, hR⟩ := RH.KerrCFT.photon_temps hq
  have hπ : π ≠ 0 := pi_ne_zero
  have h1 : (2 * π * tLq q) ^ 2 - (2 * π * tRq q) ^ 2 = 1 := by
    simp only [tLq, tRq]
    rw [hL, hR, cosh_sq]
    ring
  unfold sideEnergy
  linear_combination (cq q / 24) * h1

/-- **The ratio of the two energies is the squared velocity of the cell.** -/
theorem energy_ratio {q : ℝ} (hq : 1 < q) :
    sideEnergy (cq q) (tRq q) / sideEnergy (cq q) (tLq q) = tanh (rapidity q) ^ 2 := by
  have hc := (cq_pos (by linarith : (0 : ℝ) < q)).ne'
  have hT := (tLq_pos hq).ne'
  have hπ : π ≠ 0 := pi_ne_zero
  have hv : tRq q / tLq q = tanh (rapidity q) := RH.KerrCFT.photon_velocity hq
  rw [← hv]
  unfold sideEnergy
  field_simp

/-- **The saturating form**: `β² = E_R/(E_R + c/24)`. -/
theorem velocity_sq_saturates {q : ℝ} (hq : 1 < q) :
    tanh (rapidity q) ^ 2 = sideEnergy (cq q) (tRq q) / (sideEnergy (cq q) (tRq q) + cq q / 24) := by
  rw [← energy_ratio hq, ← energy_gap hq]
  congr 1
  ring

/-- **The frozen constraint on the hole's two sides**: `ρ/ρ* = E_R/E_L` and `1 − ρ/ρ* = (c/24)/E_L`. -/
theorem frozen_constraint_energy {G Δ ρ q : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hq : 1 < q)
    (hC : -(rhoStar G Δ) * tanh (rapidity q) ^ 2 + ρ = 0) :
    ρ / rhoStar G Δ = sideEnergy (cq q) (tRq q) / sideEnergy (cq q) (tLq q) ∧
      1 - ρ / rhoStar G Δ = cq q / 24 / sideEnergy (cq q) (tLq q) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hE : sideEnergy (cq q) (tLq q) ≠ 0 := by
    have := cq_pos hq0
    have := tLq_pos hq
    have := pi_pos
    unfold sideEnergy
    positivity
  have h1 := (frozen_friedmann_rung hG hΔ hq0 hC).1
  have h2 : ρ / rhoStar G Δ = sideEnergy (cq q) (tRq q) / sideEnergy (cq q) (tLq q) := by
    rw [h1, energy_ratio hq, tanh_rapidity hq0]
  refine ⟨h2, ?_⟩
  rw [h2, ← energy_gap hq]
  field_simp

/-- **No density exactly at the extremal cell**: on the constraint, `ρ = 0` if and only if `q = 1`, the rung whose hole has
meeting horizons and zero surface gravity (`ErgoHecke.extremal`). -/
theorem density_zero_iff {G Δ ρ q : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hq : 0 < q)
    (hC : -(rhoStar G Δ) * tanh (rapidity q) ^ 2 + ρ = 0) :
    ρ = 0 ↔ q = 1 := by
  have hπ := pi_pos
  have hρs : 0 < rhoStar G Δ := by unfold rhoStar; positivity
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [tanh_rapidity hq] at hC
  constructor
  · intro h
    rw [h, add_zero] at hC
    have h2 : ((q - 1) / (q + 1)) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hC with h3 | h3
      · exact absurd (neg_eq_zero.1 h3) hρs.ne'
      · exact h3
    have h3 : (q - 1) / (q + 1) = 0 := by simpa using h2
    rcases div_eq_zero_iff.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 hq1
  · intro h
    rw [h] at hC
    simpa using hC

/-- The cell at `q = 1`: its two horizons meet and its surface gravity is zero. -/
theorem extremal_cell :
    ErgoHecke.rPlus 1 = ErgoHecke.rMinus ∧ ErgoHecke.kappa 1 (ErgoHecke.rPlus 1) = 0 :=
  ⟨ErgoHecke.extremal.1, ErgoHecke.extremal.2.1⟩

/-! ## 14. The constraint and equation (3) from the glue -/

section Lattice
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- The Lorentz factor between the unit normals at the two ends of the step at `p`. -/
def glueGamma (k s p : ℝ) : ℝ := -formR B (sliceNor k s) (bo p (sliceNor k s))

theorem glueGamma_eq {p : ℝ} (hp : 0 < p) (k s : ℝ) : glueGamma B k s p = cosh (log p) := by
  unfold glueGamma
  rw [glue_normals B hp]
  ring

/-- The squared relative velocity of two unit time-like vectors with Lorentz factor `γ`: `1 − 1/γ²`. -/
def relVelSq (γ : ℝ) : ℝ := 1 - 1 / γ ^ 2

theorem relVelSq_cosh (x : ℝ) : relVelSq (cosh x) = tanh x ^ 2 := by
  unfold relVelSq
  rw [← one_sub_tanh_sq]
  ring

/-- **Friedmann's equation of general relativity is a statement about the speed across one cell**: for a flat universe,
`ρ = (3/8πG) H²` says `ρ/ρ*` is the square of the Hubble speed `H√Δ` of two points one cell apart. -/
theorem friedmann_hubble_speed {G Δ ρ H : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) :
    ρ = 3 / (8 * π * G) * H ^ 2 ↔ ρ = rhoStar G Δ * (H * √Δ) ^ 2 := by
  have hs : √Δ ^ 2 = Δ := sq_sqrt hΔ.le
  have hπ := pi_pos
  have e : rhoStar G Δ * (H * √Δ) ^ 2 = 3 / (8 * π * G) * H ^ 2 := by
    unfold rhoStar
    rw [mul_pow, hs]
    field_simp
  rw [e]

/-- **Between two glued cells the only speed is `tanh`.** If the step at `p` moves a point of the slice of curvature `k` by one cell
of size `√Δ`, the squared relative velocity of the two cells' normals is `tanh² (√Δ k)`. -/
theorem glue_velocity_sq {Δ k p : ℝ} (hk : 0 < k) (hp : 0 < p) (s : ℝ)
    (hcell : bo p (slicePt k s : V × ℝ × ℝ) = slicePt k (s + √Δ)) :
    relVelSq (glueGamma B k s p) = tanh (√Δ * k) ^ 2 := by
  have h : k * √Δ = log p := (glue_rule_cell hk hp s).1 hcell
  rw [glueGamma_eq B hp, relVelSq_cosh, ← h, mul_comm]

/-- **The note's constraint (2) and its equation (3), from the glue.** Hypotheses: the cells of size `√Δ` on the slice of curvature
`k` are glued by the neighbour step at `p`; and Friedmann's law in the form of `friedmann_hubble_speed`, density over `ρ*` equal
to the squared speed across one cell, with that speed read as the relative velocity of the two cells. -/
theorem lattice_friedmann {G Δ ρ k p : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hk : 0 < k) (hp : 0 < p) (s : ℝ)
    (hcell : bo p (slicePt k s : V × ℝ × ℝ) = slicePt k (s + √Δ))
    (hF : ρ = rhoStar G Δ * relVelSq (glueGamma B k s p)) :
    -(rhoStar G Δ) * tanh (√Δ * k) ^ 2 + ρ = 0 ∧
      hubble Δ (tanh (√Δ * k)) (1 - tanh (√Δ * k) ^ 2) ^ 2 =
        8 * π * G / 3 * ρ * (1 - ρ / rhoStar G Δ) ^ 2 := by
  have hv := glue_velocity_sq B hk hp s hcell
  have hC : -(rhoStar G Δ) * tanh (√Δ * k) ^ 2 + ρ = 0 := by
    rw [hF, hv]
    ring
  exact ⟨hC, frozen_friedmann hG hΔ hC⟩

/-- **The density is the gap of the step.** Under the same hypotheses `ρ/ρ* = 1 − κ(p²)`, with `κ` ym_gap's contraction
`RH.HeckeGauge.kappa`, the squared ratio of the Ramanujan bound `2√q` to the degree `q + 1` at `q = p²`. -/
theorem lattice_density_gap {G Δ ρ k p : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (hk : 0 < k) (hp : 0 < p) (s : ℝ)
    (hcell : bo p (slicePt k s : V × ℝ × ℝ) = slicePt k (s + √Δ))
    (hF : ρ = rhoStar G Δ * relVelSq (glueGamma B k s p)) :
    ρ / rhoStar G Δ = 1 - RH.HeckeGauge.kappa (p ^ 2) := by
  have hπ := pi_pos
  have hρs : rhoStar G Δ ≠ 0 := by unfold rhoStar; positivity
  have hq : (0 : ℝ) < p ^ 2 := by positivity
  have h : k * √Δ = log p := (glue_rule_cell hk hp s).1 hcell
  have hv := glue_velocity_sq B hk hp s hcell
  rw [hF, hv, mul_comm (√Δ) k, h, ← rapidity_sq p]
  unfold RH.HeckeGauge.kappa
  rw [← response_eq_kappa hq]
  field_simp
  ring

end Lattice

end RH.RapidityFreeze
