import Vendor.Whole.Dec30.HermiteJoin.Hermite
import Vendor.Whole.Dec24.PackingJoins.Viazovska
import Vendor.Whole.Dec24.PackingJoins.LeechOptimal
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.LatticeInvariants
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.ThetaUpperHalfPlane

/-!
# The twin bootstrap at `c = 4` and `c = 12`: the gap of a free-boson theory is Hermite's constant

Tom 2026-12-30: "Build the Hermite join", "yeah it add a lot of meat and proof that its a lattice".

The tree's modular-bootstrap paper (`intake/raw/plans_2026-11-16/modular_bootstrap/paper/p001-025.md`, page 10, "The twin
problem") writes the spinless bootstrap of a theory with `U(1)^c` current algebra as `Ẑ(β) = 1 + Σ_n d_n e^{−2πβΔ_n}` with
`d_n > 0` and the crossing equation `Ẑ(β) = β^{−c} Ẑ(1/β)`, and identifies its functionals with the Cohn–Elkies programme in
dimension `2c`. This module takes the lattice reading, the one that holds for Narain theories (which the paper names as having
this current algebra): the primaries are the points `x` of the charge lattice `Γ ⊂ ℝ^{2c}` with the Euclidean form
`p_L² + p_R²` (covolume 1, since the Narain form has determinant `±1`), `Δ(x) = ‖x‖²/2` (`dimOf`), and `Ẑ` is the Gaussian summed
over `Γ` (`twinZ`). The general linear programme over arbitrary positive `d_n` is not proved here. (The exact anchors the paper cites at `c = 4` and `c = 12`, `Δ₁ ≤ 1` and `Δ₁ ≤ 2`, from
Hartman, Mazáč and Rastelli, are stated for its Virasoro problem; they are not what is proved here.) Here the twin problem's bounds at
those central charges are proved, from `Hermite.lean`, for every charge lattice of covolume 1:

* **`twin_gap_four`**: at `c = 4` (`Γ ⊂ ℝ⁸`) some primary has `Δ ≤ 1`.
* **`twin_gap_twelve`**: at `c = 12` (`Γ ⊂ ℝ²⁴`) some primary has `Δ ≤ 2`; **`twin_extremal_twelve`**: every primary has `Δ ≥ 2`
  exactly when `Γ` is isometric to the Leech lattice.
* **`e8_twin`**, **`leech_twin`**: the extremal charge lattices. `E8` has covolume 1, gap `Δ₁ = 1`, and `240` primaries there;
  Leech has covolume 1, gap `Δ₁ = 2`, and `196560` primaries there (`RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard`,
  `RH.LeechLattice.leech_shell_two`).
* **`twinZ_leech_crossing`**: Leech's partition function satisfies the crossing equation of the twin problem at `c = 12`,
  `Ẑ(1/β) = β¹² Ẑ(β)` (the port's `thetaSeries_transform_S_of_even_unimodular`, Poisson summation on the lattice). The proof uses
  only that Leech is even and unimodular, so it holds for every Niemeier lattice; what singles Leech out is the gap.

**What it teaches.** The densest packings are the maximally gapped free-boson theories: the two packing theorems (Viazovska in
dimension 8; Cohn, Kumar, Miller, Radchenko and Viazovska in dimension 24) say that a `U(1)^4` or `U(1)^12` theory whose spectrum is
a lattice has a primary at `Δ ≤ 1` or `Δ ≤ 2`, a ceiling on the gap reached by `E8` and, at `c = 12`, only by a charge lattice
isometric to Leech. The bound is an upper bound on a gap, met with equality by a free abelian theory; it is the opposite of what a mass
gap needs.

**What it does not say.** The Narain lattice itself (signature `(c, c)`, even and self-dual) is not defined; the theorems take the
Euclidean form with covolume 1, which is all the gap bound uses. An isometry class for the Euclidean form (`O(2c)`) is coarser than
a point of the Narain moduli space (`O(c, c)/O(c) × O(c)`), so "isometric to Leech" does not fix one theory. The tree's
`RH.Bootstrap.Paper` (`Vendor/Whole/Nov16/ModularBootstrap/Paper.lean`, the Virasoro problem) is not wired to this module. The equality case at `c = 4` needs `E8`'s uniqueness among
lattices of covolume 1 with minimum `√2`, which the port does not prove. The crossing equation is proved for Leech, not for `E8`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open Real MeasureTheory Filter Topology
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify (thetaSeries thetaTerm thetaSeries_transform_S_of_even_unimodular)

variable {n : ℕ}

/-- **The scaling dimension** of the `U(1)^c` primary with charge vector `x`: `Δ(x) = ‖x‖²/2`. -/
def dimOf (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x‖ ^ 2 / 2

/-- **The reduced spinless partition function** of the `U(1)^c` theory with charge lattice `Γ`:
`Ẑ(β) = Σ_{x ∈ Γ} e^{−2πβΔ(x)}`. -/
def twinZ (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (β : ℝ) : ℝ :=
  ∑' x : Γ, Real.exp (-(2 * π * β) * dimOf (x : EuclideanSpace ℝ (Fin n)))

/-- `Ẑ(β) = Σ_{x ∈ Γ} e^{−πβ‖x‖²}`, the Gaussian summed over the lattice. -/
theorem twinZ_eq (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (β : ℝ) :
    twinZ Γ β = ∑' x : Γ, Real.exp (-(π * β) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  unfold twinZ dimOf
  refine tsum_congr fun x => ?_
  congr 1
  ring

/-! ## 1. The gap bounds -/

/-- **At `c = 4`**: every charge lattice of covolume 1 in `ℝ⁸` has a primary with `Δ ≤ 1`. -/
theorem twin_gap_four (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hU : ZLattice.covolume Γ = 1) : ∃ x ∈ Γ, x ≠ 0 ∧ dimOf x ≤ 1 := by
  obtain ⟨v, hv, hv0, h⟩ := hermite_eight_unimodular Γ hU
  exact ⟨v, hv, hv0, by unfold dimOf; linarith⟩

/-- **At `c = 12`**: every charge lattice of covolume 1 in `ℝ²⁴` has a primary with `Δ ≤ 2`. -/
theorem twin_gap_twelve (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hU : ZLattice.covolume Γ = 1) : ∃ x ∈ Γ, x ≠ 0 ∧ dimOf x ≤ 2 := by
  obtain ⟨v, hv, hv0, h⟩ := hermite_twentyFour_unimodular Γ hU
  refine ⟨v, hv, hv0, ?_⟩
  unfold dimOf
  have : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
  linarith

/-- `2 ≤ Δ(x)` exactly when `2 ≤ ‖x‖`. -/
theorem two_le_dimOf_iff (x : EuclideanSpace ℝ (Fin n)) : 2 ≤ dimOf x ↔ 2 ≤ ‖x‖ := by
  unfold dimOf
  rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg x) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- **The extremal theory at `c = 12` is the Leech lattice**: every primary has `Δ ≥ 2` exactly when `Γ` is isometric to it. -/
theorem twin_extremal_twelve (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hU : ZLattice.covolume Γ = 1) :
    (∀ x ∈ Γ, x ≠ 0 → 2 ≤ dimOf x) ↔
      ∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (Γ : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _) := by
  rw [← min_two_iff_leech Γ hU]
  simp only [two_le_dimOf_iff]

/-! ## 2. The extremal theories -/

/-- **`E8` at `c = 4`**: covolume 1, every primary at `Δ ≥ 1`, and `240` primaries at `Δ = 1`. -/
theorem e8_twin : ZLattice.covolume SPPort.E8Lattice = 1 ∧
    (∀ x ∈ SPPort.E8Lattice, x ≠ 0 → 1 ≤ dimOf x) ∧
    {x : EuclideanSpace ℝ (Fin 8) | x ∈ SPPort.E8Lattice ∧ dimOf x = 1}.ncard = 240 := by
  refine ⟨e8_covolume, fun x hx hx0 => ?_, ?_⟩
  · have h := e8_norm_ge x hx hx0
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : 2 ≤ ‖x‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    unfold dimOf
    linarith
  · rw [← RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, dimOf]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      rw [← Real.sqrt_sq (norm_nonneg x)]
      congr 1
      linarith
    · intro h
      rw [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- **Leech at `c = 12`**: covolume 1, every primary at `Δ ≥ 2`, and `196560` primaries at `Δ = 2`. -/
theorem leech_twin : ZLattice.covolume SPPort.SpherePacking.Dim24.LeechLattice = 1 ∧
    (∀ x ∈ SPPort.SpherePacking.Dim24.LeechLattice, x ≠ 0 → 2 ≤ dimOf x) ∧
    {x : EuclideanSpace ℝ (Fin 24) | x ∈ SPPort.SpherePacking.Dim24.LeechLattice ∧ dimOf x = 2}.ncard = 196560 := by
  refine ⟨leech_extremal.1, fun x hx hx0 => (two_le_dimOf_iff x).2 (leech_extremal.2 x hx hx0), ?_⟩
  rw [← RH.LeechLattice.leech_shell_two]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, dimOf]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-! ## 3. The crossing equation for Leech -/

/-- On the imaginary axis the port's theta series is the twin partition function: `Θ_L(iβ) = Ẑ_L(β)`. -/
theorem thetaSeries_I_mul (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) (t : ℝ) :
    thetaSeries L (Complex.I * (t : ℂ)) = (twinZ L t : ℂ) := by
  rw [twinZ_eq, Complex.ofReal_tsum]
  unfold thetaSeries
  refine tsum_congr fun z => ?_
  rw [thetaTerm, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * (t : ℂ) * ((‖(z : EuclideanSpace ℝ (Fin 24))‖ : ℂ) ^ 2)) * Complex.I_sq

/-- **Leech's partition function solves the crossing equation at `c = 12`**: `Ẑ(1/β) = β¹² Ẑ(β)`. -/
theorem twinZ_leech_crossing {β : ℝ} (hβ : 0 < β) :
    twinZ SPPort.SpherePacking.Dim24.LeechLattice (1 / β) =
      β ^ 12 * twinZ SPPort.SpherePacking.Dim24.LeechLattice β := by
  have hτ : 0 < (Complex.I * (β : ℂ)).im := by simpa using hβ
  have h := thetaSeries_transform_S_of_even_unimodular SPPort.SpherePacking.Dim24.LeechLattice
    SPPort.SpherePacking.Dim24.leech_evenNormSq SPPort.SpherePacking.Dim24.leech_unimodular hτ
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have e1 : -1 / (Complex.I * (β : ℂ)) = Complex.I * ((1 / β : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  have e2 : -(Complex.I * (β : ℂ) * Complex.I) = ((β : ℝ) : ℂ) := by
    linear_combination (-(β : ℂ)) * Complex.I_sq
  rw [e1, e2, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, thetaSeries_I_mul,
    thetaSeries_I_mul] at h
  exact_mod_cast h

end RH.HermiteJoin
