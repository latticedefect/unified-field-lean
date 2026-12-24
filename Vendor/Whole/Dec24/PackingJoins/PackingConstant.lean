import Vendor.Whole.Dec24.MetricCodes.Part03
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.SpherePacking
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Basis

/-!
# OpenAI's sphere packings and Math Inc's are the same structure

What the Lean states. `toSPPort` sends a sphere packing of OpenAI's `SpherePacking.lean` (root namespace,
`Vendor.P2M.Definitions.Def_SpherePacking`) to a sphere packing of Math Inc's port (`SPPort`,
`Vendor.Whole.Dec14.LeechLattice.SP.Basic.SpherePacking`) with the same centers and separation; `ofSPPort` goes back.
The two maps are inverse to each other (`spherePackingEquiv`). `toSPPortPeriodic` and `ofSPPortPeriodic` do the same
for periodic packings, with the lattice, the lattice action and the discreteness and full-rank fields carried over
(`periodicSpherePackingEquiv`). The maps keep the density: Math Inc's `balls` of `toSPPort S` is OpenAI's
`occupiedBallRegion` of `S`, Math Inc's `finiteDensity` is OpenAI's `densityInsideRadius`, and Math Inc's `density` is
OpenAI's `upperPackingDensity` (`toSPPort_density`). So Math Inc's constants are OpenAI's root constants:
`SPPort.SpherePackingConstant d = SpherePackingConstant d` and
`SPPort.PeriodicSpherePackingConstant d = PeriodicSpherePackingConstant d` for every `d`.

`MetricCodes`'s `SpherePacking.packingConstant n`, the supremum of the upper densities of packings of unit balls,
is OpenAI's root `SpherePackingConstant n` (`SpherePacking.packingConstant_eq_SpherePackingConstant`), and MetricCodes
bounds it by the Cohn–Elkies linear program, `ENNReal.ofReal (CohnElkies.linearProgram n)` for `0 < n`, and
eventually by `2 ^ (-(criticalBinaryExponent + e n) * n)` for an `e` tending to `0`. This file states both bounds
for Math Inc's `SPPort.SpherePackingConstant n`, the linear-programming bound also for
`SPPort.PeriodicSpherePackingConstant n` and for the density of every packing of Math Inc's copy, and OpenAI's other
form of the sharp bound, `(sqrt (exp 1 / (2 π)) + e n) ^ n` with `e = o(1)`.

The last section writes down the Leech lattice packing in Math Inc's copy (`leechPacking`, after Math Inc's
`SpherePacking/Dim24/Packing.lean`), computes its density, `π ^ 12 / 12!`, and puts it under OpenAI's bounds:
`π ^ 12 / 12! ≤ CohnElkies.linearProgram 24`, and `π ^ 12 / 12!` is at most OpenAI's root `SpherePackingConstant 24`
and `PeriodicSpherePackingConstant 24`.

Why this is on the path. The tree's Leech lattice (`Vendor.Whole.Dec14.LeechLattice.LeechLattice`) is built on
Math Inc's copy, and OpenAI's Cohn–Elkies linear-programming bounds are proved on OpenAI's copy. With the two copies
joined, the Leech lattice's packings have OpenAI's Cohn–Elkies bounds.

Importing both copies gives no name clash: every name of Math Inc's copy is under `SPPort`. The short names
`SpherePacking`, `PeriodicSpherePacking`, `SpherePackingConstant` and `PeriodicSpherePackingConstant` are in both
copies, so this file writes OpenAI's with `_root_.` and Math Inc's with `SPPort.`, and does not open `SPPort`.
-/

namespace RH.PackingJoins

open Filter MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-! ## The maps between the two structures -/

/-- An OpenAI sphere packing as a Math Inc sphere packing: the same centers and the same separation. -/
def toSPPort (S : _root_.SpherePacking d) : SPPort.SpherePacking d where
  centers := S.centers
  separation := S.separation
  separation_pos := S.separation_pos
  centers_dist := S.centers_dist

/-- A Math Inc sphere packing as an OpenAI sphere packing: the same centers and the same separation. -/
def ofSPPort (S : SPPort.SpherePacking d) : _root_.SpherePacking d where
  centers := S.centers
  separation := S.separation
  separation_pos := S.separation_pos
  centers_dist := S.centers_dist

/-- `toSPPort` keeps the centers. -/
@[simp] theorem toSPPort_centers (S : _root_.SpherePacking d) : (toSPPort S).centers = S.centers := rfl

/-- `toSPPort` keeps the separation. -/
@[simp] theorem toSPPort_separation (S : _root_.SpherePacking d) :
    (toSPPort S).separation = S.separation := rfl

/-- `ofSPPort` keeps the centers. -/
@[simp] theorem ofSPPort_centers (S : SPPort.SpherePacking d) : (ofSPPort S).centers = S.centers := rfl

/-- `ofSPPort` keeps the separation. -/
@[simp] theorem ofSPPort_separation (S : SPPort.SpherePacking d) :
    (ofSPPort S).separation = S.separation := rfl

/-- `ofSPPort` undoes `toSPPort`. -/
@[simp] theorem ofSPPort_toSPPort (S : _root_.SpherePacking d) : ofSPPort (toSPPort S) = S := rfl

/-- `toSPPort` undoes `ofSPPort`. -/
@[simp] theorem toSPPort_ofSPPort (S : SPPort.SpherePacking d) : toSPPort (ofSPPort S) = S := rfl

/-- The sphere packings of OpenAI's copy and of Math Inc's copy in dimension `d` correspond one to one,
through `toSPPort` and `ofSPPort`. -/
def spherePackingEquiv (d : ℕ) : _root_.SpherePacking d ≃ SPPort.SpherePacking d where
  toFun := toSPPort
  invFun := ofSPPort
  left_inv := ofSPPort_toSPPort
  right_inv := toSPPort_ofSPPort

/-- An OpenAI periodic sphere packing as a Math Inc periodic sphere packing: the same centers, separation,
lattice, lattice action, discreteness and full rank. -/
def toSPPortPeriodic (S : _root_.PeriodicSpherePacking d) : SPPort.PeriodicSpherePacking d where
  toSpherePacking := toSPPort S.toSpherePacking
  lattice := S.lattice
  lattice_action := S.lattice_action
  lattice_discrete := S.lattice_discrete
  lattice_isZLattice := S.lattice_isZLattice

/-- A Math Inc periodic sphere packing as an OpenAI periodic sphere packing: the same centers, separation,
lattice, lattice action, discreteness and full rank. -/
def ofSPPortPeriodic (S : SPPort.PeriodicSpherePacking d) : _root_.PeriodicSpherePacking d where
  toSpherePacking := ofSPPort S.toSpherePacking
  lattice := S.lattice
  lattice_action := S.lattice_action
  lattice_discrete := S.lattice_discrete
  lattice_isZLattice := S.lattice_isZLattice

/-- `toSPPortPeriodic` keeps the lattice. -/
@[simp] theorem toSPPortPeriodic_lattice (S : _root_.PeriodicSpherePacking d) :
    (toSPPortPeriodic S).lattice = S.lattice := rfl

/-- `ofSPPortPeriodic` keeps the lattice. -/
@[simp] theorem ofSPPortPeriodic_lattice (S : SPPort.PeriodicSpherePacking d) :
    (ofSPPortPeriodic S).lattice = S.lattice := rfl

/-- The underlying packing of `toSPPortPeriodic S` is `toSPPort` of the underlying packing of `S`. -/
@[simp] theorem toSPPortPeriodic_toSpherePacking (S : _root_.PeriodicSpherePacking d) :
    (toSPPortPeriodic S).toSpherePacking = toSPPort S.toSpherePacking := rfl

/-- The underlying packing of `ofSPPortPeriodic S` is `ofSPPort` of the underlying packing of `S`. -/
@[simp] theorem ofSPPortPeriodic_toSpherePacking (S : SPPort.PeriodicSpherePacking d) :
    (ofSPPortPeriodic S).toSpherePacking = ofSPPort S.toSpherePacking := rfl

/-- `ofSPPortPeriodic` undoes `toSPPortPeriodic`. -/
@[simp] theorem ofSPPortPeriodic_toSPPortPeriodic (S : _root_.PeriodicSpherePacking d) :
    ofSPPortPeriodic (toSPPortPeriodic S) = S := rfl

/-- `toSPPortPeriodic` undoes `ofSPPortPeriodic`. -/
@[simp] theorem toSPPortPeriodic_ofSPPortPeriodic (S : SPPort.PeriodicSpherePacking d) :
    toSPPortPeriodic (ofSPPortPeriodic S) = S := rfl

/-- The periodic sphere packings of OpenAI's copy and of Math Inc's copy in dimension `d` correspond one to
one, through `toSPPortPeriodic` and `ofSPPortPeriodic`. -/
def periodicSpherePackingEquiv (d : ℕ) :
    _root_.PeriodicSpherePacking d ≃ SPPort.PeriodicSpherePacking d where
  toFun := toSPPortPeriodic
  invFun := ofSPPortPeriodic
  left_inv := ofSPPortPeriodic_toSPPortPeriodic
  right_inv := toSPPortPeriodic_ofSPPortPeriodic

/-! ## The maps keep the density -/

/-- Math Inc's balls of `toSPPort S` are OpenAI's occupied region of `S`. -/
theorem toSPPort_balls (S : _root_.SpherePacking d) : (toSPPort S).balls = S.occupiedBallRegion := rfl

/-- Math Inc's finite density of `toSPPort S` at radius `R` is OpenAI's density of `S` inside radius `R`. -/
theorem toSPPort_finiteDensity (S : _root_.SpherePacking d) (R : ℝ) :
    (toSPPort S).finiteDensity R = S.densityInsideRadius R := rfl

/-- Math Inc's density of `toSPPort S` is OpenAI's upper packing density of `S`. -/
@[simp] theorem toSPPort_density (S : _root_.SpherePacking d) :
    (toSPPort S).density = S.upperPackingDensity := rfl

/-- OpenAI's upper packing density of `ofSPPort S` is Math Inc's density of `S`. -/
@[simp] theorem ofSPPort_upperPackingDensity (S : SPPort.SpherePacking d) :
    (ofSPPort S).upperPackingDensity = S.density := rfl

/-- Math Inc's density of `toSPPortPeriodic S` is OpenAI's upper packing density of `S`. -/
@[simp] theorem toSPPortPeriodic_density (S : _root_.PeriodicSpherePacking d) :
    (toSPPortPeriodic S).density = S.upperPackingDensity := rfl

/-- OpenAI's upper packing density of `ofSPPortPeriodic S` is Math Inc's density of `S`. -/
@[simp] theorem ofSPPortPeriodic_upperPackingDensity (S : SPPort.PeriodicSpherePacking d) :
    (ofSPPortPeriodic S).upperPackingDensity = S.density := rfl

/-! ## The constants are the same -/

/-- Math Inc's sphere packing constant in dimension `d` is OpenAI's root `SpherePackingConstant d`. -/
theorem spPort_spherePackingConstant_eq (d : ℕ) :
    SPPort.SpherePackingConstant d = _root_.SpherePackingConstant d := by
  unfold SPPort.SpherePackingConstant _root_.SpherePackingConstant
  exact ((spherePackingEquiv d).iSup_comp (g := fun S : SPPort.SpherePacking d => S.density)).symm

/-- Math Inc's periodic sphere packing constant in dimension `d` is OpenAI's root
`PeriodicSpherePackingConstant d`. -/
theorem spPort_periodicSpherePackingConstant_eq (d : ℕ) :
    SPPort.PeriodicSpherePackingConstant d = _root_.PeriodicSpherePackingConstant d := by
  unfold SPPort.PeriodicSpherePackingConstant _root_.PeriodicSpherePackingConstant
  exact ((periodicSpherePackingEquiv d).iSup_comp
    (g := fun S : SPPort.PeriodicSpherePacking d => S.density)).symm

/-- Math Inc's sphere packing constant in dimension `n` is `MetricCodes`'s `SpherePacking.packingConstant n`,
the supremum of the upper densities of packings of unit balls. -/
theorem spPort_spherePackingConstant_eq_packingConstant (n : ℕ) :
    SPPort.SpherePackingConstant n = SpherePacking.packingConstant n := by
  rw [spPort_spherePackingConstant_eq, SpherePacking.packingConstant_eq_SpherePackingConstant]

/-! ## OpenAI's Cohn–Elkies bounds for Math Inc's constant -/

/-- The Cohn–Elkies linear-programming bound for Math Inc's constant: for `0 < n`,
`SPPort.SpherePackingConstant n ≤ ENNReal.ofReal (CohnElkies.linearProgram n)`. -/
theorem spPort_spherePackingConstant_le_linearProgram {n : ℕ} (hn : 0 < n) :
    SPPort.SpherePackingConstant n ≤ ENNReal.ofReal (CohnElkies.linearProgram n) := by
  rw [spPort_spherePackingConstant_eq_packingConstant]
  exact SpherePacking.packingConstant_le_radial_linear_program hn

/-- The sharp binary asymptotic upper bound for Math Inc's constant: there is `e` tending to `0` with
`SPPort.SpherePackingConstant n ≤ 2 ^ (-(criticalBinaryExponent + e n) * n)` for all large `n`. -/
theorem spPort_spherePackingConstant_sharp_binary_asymptotic_upper :
    ∃ e : ℕ → ℝ,
      Tendsto e atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        SPPort.SpherePackingConstant n ≤
          ENNReal.ofReal
            ((2 : ℝ) ^
              (-(CohnElkies.criticalBinaryExponent + e n) * (n : ℝ))) := by
  simpa only [spPort_spherePackingConstant_eq_packingConstant] using
    SpherePacking.packingConstant_sharp_binary_asymptotic_upper

/-- The sharp asymptotic upper bound for Math Inc's constant in OpenAI's root form: there is `e = o(1)` with
`SPPort.SpherePackingConstant d ≤ (sqrt (exp 1 / (2 π)) + e d) ^ d` for every `0 < d`. -/
theorem spPort_spherePackingConstant_sharp_asymptotic_upper :
    ∃ e : ℕ → ℝ,
      Asymptotics.IsLittleO atTop e (fun _ : ℕ => (1 : ℝ)) ∧
      ∀ d : ℕ, 0 < d →
        SPPort.SpherePackingConstant d ≤
          ENNReal.ofReal
            ((Real.sqrt (Real.exp 1 / (2 * Real.pi)) + e d) ^ d) := by
  simpa only [spPort_spherePackingConstant_eq] using
    PackingBounds.PackingBridge.sphere_packing_sharp_asymptotic_upper

/-- Math Inc's periodic sphere packing constant is at most its sphere packing constant. -/
theorem spPort_periodicSpherePackingConstant_le (d : ℕ) :
    SPPort.PeriodicSpherePackingConstant d ≤ SPPort.SpherePackingConstant d :=
  iSup_le fun S => le_iSup (fun T : SPPort.SpherePacking d => T.density) S.toSpherePacking

/-- The Cohn–Elkies linear-programming bound for Math Inc's periodic constant: for `0 < n`,
`SPPort.PeriodicSpherePackingConstant n ≤ ENNReal.ofReal (CohnElkies.linearProgram n)`. -/
theorem spPort_periodicSpherePackingConstant_le_linearProgram {n : ℕ} (hn : 0 < n) :
    SPPort.PeriodicSpherePackingConstant n ≤ ENNReal.ofReal (CohnElkies.linearProgram n) :=
  (spPort_periodicSpherePackingConstant_le n).trans (spPort_spherePackingConstant_le_linearProgram hn)

/-- The Cohn–Elkies linear-programming bound for every packing of Math Inc's copy: for `0 < n` and
`S : SPPort.SpherePacking n`, `S.density ≤ ENNReal.ofReal (CohnElkies.linearProgram n)`. -/
theorem spPort_density_le_linearProgram {n : ℕ} (hn : 0 < n) (S : SPPort.SpherePacking n) :
    S.density ≤ ENNReal.ofReal (CohnElkies.linearProgram n) :=
  (le_iSup (fun T : SPPort.SpherePacking n => T.density) S).trans
    (spPort_spherePackingConstant_le_linearProgram hn)

/-- The Cohn–Elkies linear-programming bound for every periodic packing of Math Inc's copy: for `0 < n` and
`S : SPPort.PeriodicSpherePacking n`, `S.density ≤ ENNReal.ofReal (CohnElkies.linearProgram n)`. -/
theorem spPort_periodic_density_le_linearProgram {n : ℕ} (hn : 0 < n)
    (S : SPPort.PeriodicSpherePacking n) :
    S.density ≤ ENNReal.ofReal (CohnElkies.linearProgram n) :=
  spPort_density_le_linearProgram hn S.toSpherePacking

/-! ## The Leech lattice packing

`leechPacking` and the computation of its density are Math Inc's `SpherePacking/Dim24/Packing.lean`
(`LeechPacking`, `LeechPacking_density`), which the Dec14 port of their corpus left out; here they are written on
the port's `SPPort` names. -/

section Leech

open SPPort.SpherePacking.Dim24
open scoped Real

/-- The Leech lattice packing as a periodic packing of Math Inc's copy: centers and lattice
`SPPort.SpherePacking.Dim24.LeechLattice`, separation `2`. -/
noncomputable def leechPacking : SPPort.PeriodicSpherePacking 24 where
  separation := 2
  lattice := LeechLattice
  centers := LeechLattice
  centers_dist := by
    intro x y hxy
    simpa [Subtype.dist_eq, dist_eq_norm] using
      (leech_norm_lower_bound ((x : EuclideanSpace ℝ (Fin 24)) - (y : EuclideanSpace ℝ (Fin 24)))
        (sub_mem x.property y.property) (by
          intro h
          exact hxy (Subtype.ext <| sub_eq_zero.mp h)))
  lattice_action _ _ := add_mem

/-- The separation of `leechPacking` is `2`. -/
theorem leechPacking_separation : leechPacking.separation = 2 := rfl

/-- The lattice of `leechPacking` is the Leech lattice. -/
theorem leechPacking_lattice : leechPacking.lattice = LeechLattice := rfl

/-- The centers of `leechPacking` form one orbit under the lattice. -/
theorem leechPacking_numReps : leechPacking.numReps = 1 :=
  SPPort.PeriodicSpherePacking.numReps_eq_one (S := leechPacking) rfl

/-- The density of `leechPacking` is `π ^ 12 / 12!`, the volume of the unit ball of `ℝ²⁴`
(the Leech lattice has covolume `1`). -/
theorem leechPacking_density :
    leechPacking.density = ENNReal.ofReal π ^ 12 / (Nat.factorial 12) := by
  have hd : (0 : ℕ) < 24 := by omega
  set L : ℝ := ∑ i : Fin 24, ‖(Leech_ℤBasis i : EuclideanSpace ℝ (Fin 24))‖
  let bL := Leech_ℤBasis.ofZLatticeBasis ℝ LeechLattice
  have hL : ∀ x ∈ ZSpan.fundamentalDomain bL, ‖x‖ ≤ L := by
    intro x hx
    have hfract : ZSpan.fract bL x = x :=
      (ZSpan.fract_eq_self (b := bL) (x := x)).2 hx
    simpa [L, bL, hfract] using (ZSpan.norm_fract_le (K := ℝ) (b := bL) x)
  rw [SPPort.PeriodicSpherePacking.density_eq (S := leechPacking) (b := Leech_ℤBasis) (L := L) hL hd]
  simp only [leechPacking_numReps, Nat.cast_one, leechPacking_separation, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, div_self, one_mul, leechPacking_lattice,
    leech_fundamentalDomain_volume, div_one]
  have hvol :
      volume (ball (0 : EuclideanSpace ℝ (Fin 24)) (1 : ℝ)) =
        ENNReal.ofReal (π ^ (12 : ℕ) / (Nat.factorial 12 : ℝ)) := by
    simpa [finrank_euclideanSpace] using
      (InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 24)) (k := 12)
        (hk := by simp) (x := (0 : EuclideanSpace ℝ (Fin 24))) (r := (1 : ℝ)))
  rw [hvol]
  have hfac_pos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  rw [ENNReal.ofReal_div_of_pos hfac_pos]
  simp [ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_natCast]

/-- The Leech packing read in OpenAI's copy, `ofSPPortPeriodic leechPacking`, has upper packing density
`π ^ 12 / 12!`. -/
theorem ofSPPortPeriodic_leechPacking_upperPackingDensity :
    (ofSPPortPeriodic leechPacking).upperPackingDensity = ENNReal.ofReal π ^ 12 / (Nat.factorial 12) :=
  leechPacking_density

/-- OpenAI's Cohn–Elkies linear-programming bound for the Leech packing:
`leechPacking.density ≤ ENNReal.ofReal (CohnElkies.linearProgram 24)`. -/
theorem leechPacking_density_le_linearProgram :
    leechPacking.density ≤ ENNReal.ofReal (CohnElkies.linearProgram 24) :=
  spPort_periodic_density_le_linearProgram (by norm_num) leechPacking

/-- The Leech density is at most OpenAI's linear-programming value in dimension 24, in `ℝ≥0∞`:
`π ^ 12 / 12! ≤ ENNReal.ofReal (CohnElkies.linearProgram 24)`. -/
theorem leech_density_le_linearProgram_ennreal :
    ENNReal.ofReal π ^ 12 / (Nat.factorial 12) ≤ ENNReal.ofReal (CohnElkies.linearProgram 24) := by
  rw [← leechPacking_density]
  exact leechPacking_density_le_linearProgram

/-- The Leech density is at most OpenAI's linear-programming value in dimension 24, in `ℝ`:
`π ^ 12 / 12! ≤ CohnElkies.linearProgram 24`. -/
theorem leech_density_le_linearProgram :
    π ^ 12 / (Nat.factorial 12 : ℝ) ≤ CohnElkies.linearProgram 24 := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  have h := leech_density_le_linearProgram_ennreal
  rw [← ENNReal.ofReal_pow Real.pi_pos.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hfac_pos] at h
  exact (ENNReal.ofReal_le_ofReal_iff (CohnElkies.linearProgram_nonneg 24)).1 h

/-- The Leech density is at most OpenAI's root sphere packing constant in dimension 24:
`π ^ 12 / 12! ≤ SpherePackingConstant 24`. -/
theorem leech_density_le_spherePackingConstant :
    ENNReal.ofReal π ^ 12 / (Nat.factorial 12) ≤ _root_.SpherePackingConstant 24 := by
  rw [← leechPacking_density, ← spPort_spherePackingConstant_eq]
  exact le_iSup (fun S : SPPort.SpherePacking 24 => S.density) leechPacking.toSpherePacking

/-- The Leech density is at most OpenAI's root periodic sphere packing constant in dimension 24:
`π ^ 12 / 12! ≤ PeriodicSpherePackingConstant 24`. -/
theorem leech_density_le_periodicSpherePackingConstant :
    ENNReal.ofReal π ^ 12 / (Nat.factorial 12) ≤ _root_.PeriodicSpherePackingConstant 24 := by
  rw [← leechPacking_density, ← spPort_periodicSpherePackingConstant_eq]
  exact le_iSup (fun S : SPPort.PeriodicSpherePacking 24 => S.density) leechPacking

end Leech

end RH.PackingJoins
