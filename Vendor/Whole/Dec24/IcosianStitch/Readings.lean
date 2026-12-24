import Vendor.Whole.Dec24.IcosianStitch.ComputedLevels
import Vendor.Whole.Dec23.QueensKerr.QueensKerr
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas
import Vendor.Whole.Dec22.HartnollAdelic.HYLevel
import Vendor.Whole.Nov17.YmGapNewer.PolyakovClasses
import Vendor.Whole.Nov17.YmGapNewer.TwoPlaces
import Vendor.Whole.Nov17.YmGapNewer.ClassField
import Vendor.Whole.Nov21.Hconv.HconvIwasawa

/-!
# The icosian levels read by the other folders

A matter eigenvalue `λ` of the icosian operator at `3` (`RH.QueensKerr.IcoLevel.family`, `q = 9`) has `|λ| ≤ 6` under the
level's bound of Ramanujan. Each theorem here applies one folder's statement about a Ramanujan eigenvalue to it:

* the gauge reading (`RH.YangMillsTheta.hecke_ratio_le_weight`): `|λ|/10` is at most the fundamental Wilson weight at the
  matched coupling of `q = 9` (`icosian_weight`);
* the chemical potential (`RH.ChemicalPotential.ramanujan_iff_imaginary`): `λ = 6 cosh(iθ)`, an imaginary potential
  (`icosian_imaginary`);
* Hartnoll–Yang (`RH.BilliardBound.hy_cusp_lt_photon`): the local factor of `λ` at `x = 9^{−s}` is positive and below the
  photon's (`icosian_hy`);
* Kerr (`RH.QueensKerr.matter_ergosurfaces_meet_iff`): the two ergosurfaces of the hole of `λ = 6 cos θ` meet at
  `c² = cos² θ` (`icosian_ergo`).

The Yang–Mills gap statements stated for any half-step family with the bound of Ramanujan apply to the icosian families:
the stiffness of the Polyakov phases at rate `(√9 − 1)²/10 = 2/5` (`YangMills.HalfStepFamily.phase_stiffness`), the Hecke
form off the constants at most `6/10` (`YangMills.HalfStepFamily.hecke_form_le`), the class profile of every field
observable contracting by `4·9/10² = 9/25` per half-step (`YangMills.FieldFamily.classProfile_contracts`), and the localized
moment forms of every order (`RH.IwasawaHconv.localized_moment_nonneg`). Each of the four is also stated with no input on
the computed families `RH.QueensKerr.fam31`, `fam41`, `fam61` (with `ramanujan31`, `ramanujan41`, `ramanujan61`) and on the
icosian families of the levels `31`, `41`, `61` (with `ramanujan_level31`, `ramanujan_level41`, `ramanujan_level61`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.IcosianStitch

open RH.QueensKerr YangMills

/-- Every icosian level's classes are a nonempty set: the class of `(1, 0)`. -/
instance {R : Type} [CommRing R] (L : IcoLevel R) : Nonempty L.steps.Cls :=
  ⟨L.steps.cls ⟨![1, 0], ⟨![1, 0], by simp [dotProduct, Fin.sum_univ_two]⟩⟩⟩

/-! ## A matter eigenvalue read four ways -/

section Readings

variable {R : Type} [CommRing R] [Finite R] (L : IcoLevel R) (hR : L.family.Ramanujan)
  {v : L.steps.Cls → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (L.family.count i j : ℝ) * v j = lam * v i)
  (hperp : ∑ i, L.family.mass i * v i = 0) (hne : v ≠ 0)
include hR hv hperp hne

/-- **A matter eigenvalue of the icosian operator at `3` is at most `6`**: `2√9`, under the level's bound of Ramanujan. -/
theorem abs_le_six : |lam| ≤ 6 := by
  have h := RH.HeckeTouch.cusp_abs_le_vendored L.family hR v lam hv hperp hne
  rw [IcoLevel.sqrt_family_q] at h
  linarith

/-- **The icosian matter decays at least as fast as the fundamental Wilson weight at the matched coupling**: `|λ|/(9 + 1)` is
at most `weight 1 (matchedCoupling 9)`. It joins `RH.QueensKerr.IcoLevel.family` to `RH.YangMillsTheta.hecke_ratio_le_weight`. -/
theorem icosian_weight :
    |lam| / (9 + 1) ≤ RH.YangMillsTheta.weight 1 (RH.YangMillsTheta.matchedCoupling 9) :=
  RH.YangMillsTheta.hecke_ratio_le_weight (by norm_num) (by rw [sqrt_nine]; linarith [abs_le_six L hR hv hperp hne])

/-- **The icosian matter has an imaginary chemical potential**: `λ = 2√9 cosh(iθ)` for a real `θ`. It joins
`RH.QueensKerr.IcoLevel.family` to `RH.ChemicalPotential.ramanujan_iff_imaginary`. -/
theorem icosian_imaginary : ∃ θ : ℝ, (lam : ℂ) = 2 * √(9 : ℝ) * Complex.cosh (θ * Complex.I) :=
  (RH.ChemicalPotential.ramanujan_iff_imaginary (by norm_num) lam).1
    (by rw [sqrt_nine]; linarith [abs_le_six L hR hv hperp hne])

/-- **Hartnoll–Yang's factor of the icosian matter is below the photon's**: at `0 < x` with `9x < 1`, the local factor
`1/(1 − λx + 9x²)` is positive and below `1/((1 − x)(1 − 9x))`. It joins `RH.QueensKerr.IcoLevel.family` to
`RH.BilliardBound.hy_cusp_lt_photon` at `q = 9`. -/
theorem icosian_hy {x : ℝ} (hx0 : 0 < x) (hx1 : ((9 : ℕ) : ℝ) * x < 1) :
    0 < RH.BilliardBound.hyFactor 9 lam x ∧
      RH.BilliardBound.hyFactor 9 lam x < RH.BilliardBound.hyFactor 9 (((9 : ℕ) : ℝ) + 1) x :=
  RH.BilliardBound.hy_cusp_lt_photon (q := 9) (by norm_num)
    (by rw [Nat.cast_ofNat, sqrt_nine]; linarith [abs_le_six L hR hv hperp hne]) hx0 hx1

/-- **The two ergosurfaces of the icosian matter's hole meet at the Satake angle**: `λ = 2√9 cos θ` for a real `θ`, and the
radii `M ± √(M² − a²c²)` of the hole of `λ` coincide exactly at `c² = cos² θ`. It joins `RH.QueensKerr.IcoLevel.gap` to
`RH.QueensKerr.matter_ergosurfaces_meet_iff`. -/
theorem icosian_ergo : ∃ θ : ℝ, lam = 2 * √(9 : ℝ) * Real.cos θ ∧
    ∀ c : ℝ, ((lam / 4) ^ 2 - (√(9 : ℝ) / 2) ^ 2 * c ^ 2 = 0 ↔ c ^ 2 = Real.cos θ ^ 2) := by
  obtain ⟨⟨θ, hθ⟩, -⟩ := L.gap hR hv hperp hne
  have e : lam = 2 * √(9 : ℝ) * Real.cos θ := by rw [sqrt_nine, hθ]; ring
  refine ⟨θ, e, fun c => ?_⟩
  rw [e]
  exact matter_ergosurfaces_meet_iff (by norm_num) θ c

end Readings

/-! ## The Yang–Mills gap statements on the icosian families -/

/-- The contraction `4q/(q + 1)²` of one averaged half-step at `q = 9`. -/
theorem icosian_kappa {R : Type} [CommRing R] [Finite R] (L : IcoLevel R) : L.family.kappa = 9 / 25 := by
  unfold HalfStepFamily.kappa
  rw [IcoLevel.family_q]
  norm_num

section Gap

variable {R : Type} [CommRing R] [Finite R] (L : IcoLevel R) (hR : L.family.Ramanujan)
include hR

/-- **The Polyakov phases on the icosian classes are stiff at rate `2/5`**: `(√9 − 1)²/(9 + 1)` times the variance, less the
quartic remainder, is at most the phase energy plus the total, for phase differences of at most one radian.
`YangMills.HalfStepFamily.phase_stiffness` on `RH.QueensKerr.IcoLevel.family`. -/
theorem icosian_phase_stiffness (χ : L.steps.Cls → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    2 / 5 * L.family.walk.var χ - 5 / 96 * ∑ i, ∑ j, L.family.walk.c i j * (χ i - χ j) ^ 4
      ≤ L.family.walk.phaseEnergy χ + L.family.walk.total := by
  have h := L.family.phase_stiffness hR χ hsmall
  rw [IcoLevel.sqrt_family_q, IcoLevel.family_q] at h
  norm_num at h ⊢
  linarith

/-- **The icosian Hecke form off the constants**: `10 ⟪u, P u⟫ ≤ 6 ⟪u, u⟫` for `u` of weighted sum zero.
`YangMills.HalfStepFamily.hecke_form_le` on `RH.QueensKerr.IcoLevel.family`. -/
theorem icosian_hecke_form_le (u : L.steps.Cls → ℝ) (hu : L.family.walk.wsum u = 0) :
    10 * L.family.walk.ip u (L.family.walk.step u) ≤ 6 * L.family.walk.ip u u := by
  have h := L.family.hecke_form_le hR u hu
  rw [IcoLevel.sqrt_family_q, IcoLevel.family_q] at h
  norm_num at h
  linarith

/-- **The icosian localized moment forms are nonnegative at every order**: for `u` of mass zero and any coefficients,
`w = Σ_{k ≤ K} cₖ Tᵏ u` has `4·9‖w‖² − ‖Tw‖² ≥ 0`. `RH.IwasawaHconv.localized_moment_nonneg` on
`RH.QueensKerr.IcoLevel.family`. -/
theorem icosian_localized_moment_nonneg (u : L.steps.Cls → ℝ) (hu : ∑ i, L.family.mass i * u i = 0) (K : ℕ)
    (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil L.family
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow L.family k u i) :=
  RH.IwasawaHconv.localized_moment_nonneg L.family hR u hu K c

/-- **The class profile of every field observable on the icosian classes contracts by `9/25` per half-step**: for every field
over the family, the variance over the classes of the profile after `k` half-steps is at most `(9/25)^k` times before.
`YangMills.FieldFamily.classProfile_contracts` on `RH.QueensKerr.IcoLevel.family`. -/
theorem icosian_classProfile_contracts {X : L.steps.Cls → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily L.family X) (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    L.family.walk.var (A.classMean n (A.step^[k] Φ)) ≤ (9 / 25) ^ k * L.family.walk.var (A.classMean (n + k) Φ) := by
  have h := A.classProfile_contracts hR k n hm hC
  rwa [icosian_kappa L] at h

end Gap

/-! ### The computed families and the computed levels, with no input -/

theorem phase_stiffness31 (χ : Fin 2 → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    (Real.sqrt fam31.q - 1) ^ 2 / ((fam31.q : ℝ) + 1) * fam31.walk.var χ
        - 5 / 96 * ∑ i, ∑ j, fam31.walk.c i j * (χ i - χ j) ^ 4
      ≤ fam31.walk.phaseEnergy χ + fam31.walk.total :=
  fam31.phase_stiffness ramanujan31 χ hsmall

theorem phase_stiffness41 (χ : Fin 2 → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    (Real.sqrt fam41.q - 1) ^ 2 / ((fam41.q : ℝ) + 1) * fam41.walk.var χ
        - 5 / 96 * ∑ i, ∑ j, fam41.walk.c i j * (χ i - χ j) ^ 4
      ≤ fam41.walk.phaseEnergy χ + fam41.walk.total :=
  fam41.phase_stiffness ramanujan41 χ hsmall

theorem phase_stiffness61 (χ : Fin 3 → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    (Real.sqrt fam61.q - 1) ^ 2 / ((fam61.q : ℝ) + 1) * fam61.walk.var χ
        - 5 / 96 * ∑ i, ∑ j, fam61.walk.c i j * (χ i - χ j) ^ 4
      ≤ fam61.walk.phaseEnergy χ + fam61.walk.total :=
  fam61.phase_stiffness ramanujan61 χ hsmall

theorem hecke_form_le31 (u : Fin 2 → ℝ) (hu : fam31.walk.wsum u = 0) :
    ((fam31.q : ℝ) + 1) * fam31.walk.ip u (fam31.walk.step u) ≤ 2 * Real.sqrt fam31.q * fam31.walk.ip u u :=
  fam31.hecke_form_le ramanujan31 u hu

theorem hecke_form_le41 (u : Fin 2 → ℝ) (hu : fam41.walk.wsum u = 0) :
    ((fam41.q : ℝ) + 1) * fam41.walk.ip u (fam41.walk.step u) ≤ 2 * Real.sqrt fam41.q * fam41.walk.ip u u :=
  fam41.hecke_form_le ramanujan41 u hu

theorem hecke_form_le61 (u : Fin 3 → ℝ) (hu : fam61.walk.wsum u = 0) :
    ((fam61.q : ℝ) + 1) * fam61.walk.ip u (fam61.walk.step u) ≤ 2 * Real.sqrt fam61.q * fam61.walk.ip u u :=
  fam61.hecke_form_le ramanujan61 u hu

theorem localized_moment_nonneg31 (u : Fin 2 → ℝ) (hu : ∑ i, fam31.mass i * u i = 0) (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil fam31
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow fam31 k u i) :=
  RH.IwasawaHconv.localized_moment_nonneg fam31 ramanujan31 u hu K c

theorem localized_moment_nonneg41 (u : Fin 2 → ℝ) (hu : ∑ i, fam41.mass i * u i = 0) (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil fam41
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow fam41 k u i) :=
  RH.IwasawaHconv.localized_moment_nonneg fam41 ramanujan41 u hu K c

theorem localized_moment_nonneg61 (u : Fin 3 → ℝ) (hu : ∑ i, fam61.mass i * u i = 0) (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil fam61
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow fam61 k u i) :=
  RH.IwasawaHconv.localized_moment_nonneg fam61 ramanujan61 u hu K c

/-- The contraction `4q/(q + 1)²` of the computed family `fam31`, at `q = 9`. -/
theorem fam31_kappa : fam31.kappa = 9 / 25 := by
  unfold HalfStepFamily.kappa
  simp [fam31]
  norm_num

/-- The contraction `4q/(q + 1)²` of the computed family `fam41`, at `q = 9`. -/
theorem fam41_kappa : fam41.kappa = 9 / 25 := by
  unfold HalfStepFamily.kappa
  simp [fam41]
  norm_num

/-- The contraction `4q/(q + 1)²` of the computed family `fam61`, at `q = 9`. -/
theorem fam61_kappa : fam61.kappa = 9 / 25 := by
  unfold HalfStepFamily.kappa
  simp [fam61]
  norm_num

/-- **The class profiles over the computed family `fam31` contract by `9/25` per half-step**: for every field over `fam31`,
the variance over the classes of the profile after `k` half-steps is at most `(9/25)^k` times before.
`YangMills.FieldFamily.classProfile_contracts` with `RH.QueensKerr.ramanujan31`. -/
theorem classProfile_contracts31 {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)] (A : FieldFamily fam31 X) (k n : ℕ)
    {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    fam31.walk.var (A.classMean n (A.step^[k] Φ)) ≤ (9 / 25) ^ k * fam31.walk.var (A.classMean (n + k) Φ) := by
  have h := A.classProfile_contracts ramanujan31 k n hm hC
  rwa [fam31_kappa] at h

/-- **The class profiles over the computed family `fam41` contract by `9/25` per half-step**:
`YangMills.FieldFamily.classProfile_contracts` with `RH.QueensKerr.ramanujan41`. -/
theorem classProfile_contracts41 {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)] (A : FieldFamily fam41 X) (k n : ℕ)
    {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    fam41.walk.var (A.classMean n (A.step^[k] Φ)) ≤ (9 / 25) ^ k * fam41.walk.var (A.classMean (n + k) Φ) := by
  have h := A.classProfile_contracts ramanujan41 k n hm hC
  rwa [fam41_kappa] at h

/-- **The class profiles over the computed family `fam61` contract by `9/25` per half-step**:
`YangMills.FieldFamily.classProfile_contracts` with `RH.QueensKerr.ramanujan61`. -/
theorem classProfile_contracts61 {X : Fin 3 → Type*} [∀ i, MeasurableSpace (X i)] (A : FieldFamily fam61 X) (k n : ℕ)
    {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    fam61.walk.var (A.classMean n (A.step^[k] Φ)) ≤ (9 / 25) ^ k * fam61.walk.var (A.classMean (n + k) Φ) := by
  have h := A.classProfile_contracts ramanujan61 k n hm hC
  rwa [fam61_kappa] at h

/-- **The localized moment forms of the level `31` are nonnegative at every order**, with no input. -/
theorem localized_moment_nonneg_level31 (u : level31.steps.Cls → ℝ) (hu : ∑ i, level31.family.mass i * u i = 0)
    (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil level31.family
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow level31.family k u i) :=
  icosian_localized_moment_nonneg level31 ramanujan_level31 u hu K c

/-- **The localized moment forms of the level `41` are nonnegative at every order**, with no input. -/
theorem localized_moment_nonneg_level41 (u : level41.steps.Cls → ℝ) (hu : ∑ i, level41.family.mass i * u i = 0)
    (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil level41.family
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow level41.family k u i) :=
  icosian_localized_moment_nonneg level41 ramanujan_level41 u hu K c

/-- **The localized moment forms of the level `61` are nonnegative at every order**, with no input. -/
theorem localized_moment_nonneg_level61 (u : level61.steps.Cls → ℝ) (hu : ∑ i, level61.family.mass i * u i = 0)
    (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ RH.TowerDoors.familyPencil level61.family
      (fun i => ∑ k ∈ Finset.range (K + 1), c k * RH.IwasawaHconv.heckePow level61.family k u i) :=
  icosian_localized_moment_nonneg level61 ramanujan_level61 u hu K c

/-- **The Polyakov phases of the level `31` are stiff at rate `2/5`**, with no input. -/
theorem phase_stiffness_level31 (χ : level31.steps.Cls → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    2 / 5 * level31.family.walk.var χ - 5 / 96 * ∑ i, ∑ j, level31.family.walk.c i j * (χ i - χ j) ^ 4
      ≤ level31.family.walk.phaseEnergy χ + level31.family.walk.total :=
  icosian_phase_stiffness level31 ramanujan_level31 χ hsmall

/-- **The Polyakov phases of the level `41` are stiff at rate `2/5`**, with no input. -/
theorem phase_stiffness_level41 (χ : level41.steps.Cls → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    2 / 5 * level41.family.walk.var χ - 5 / 96 * ∑ i, ∑ j, level41.family.walk.c i j * (χ i - χ j) ^ 4
      ≤ level41.family.walk.phaseEnergy χ + level41.family.walk.total :=
  icosian_phase_stiffness level41 ramanujan_level41 χ hsmall

/-- **The Polyakov phases of the level `61` are stiff at rate `2/5`**, with no input. -/
theorem phase_stiffness_level61 (χ : level61.steps.Cls → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    2 / 5 * level61.family.walk.var χ - 5 / 96 * ∑ i, ∑ j, level61.family.walk.c i j * (χ i - χ j) ^ 4
      ≤ level61.family.walk.phaseEnergy χ + level61.family.walk.total :=
  icosian_phase_stiffness level61 ramanujan_level61 χ hsmall

/-- **The Hecke form of the level `31` off the constants**, with no input. -/
theorem hecke_form_le_level31 (u : level31.steps.Cls → ℝ) (hu : level31.family.walk.wsum u = 0) :
    10 * level31.family.walk.ip u (level31.family.walk.step u) ≤ 6 * level31.family.walk.ip u u :=
  icosian_hecke_form_le level31 ramanujan_level31 u hu

/-- **The Hecke form of the level `41` off the constants**, with no input. -/
theorem hecke_form_le_level41 (u : level41.steps.Cls → ℝ) (hu : level41.family.walk.wsum u = 0) :
    10 * level41.family.walk.ip u (level41.family.walk.step u) ≤ 6 * level41.family.walk.ip u u :=
  icosian_hecke_form_le level41 ramanujan_level41 u hu

/-- **The Hecke form of the level `61` off the constants**, with no input. -/
theorem hecke_form_le_level61 (u : level61.steps.Cls → ℝ) (hu : level61.family.walk.wsum u = 0) :
    10 * level61.family.walk.ip u (level61.family.walk.step u) ≤ 6 * level61.family.walk.ip u u :=
  icosian_hecke_form_le level61 ramanujan_level61 u hu

/-- **The class profiles over the level `31` contract by `9/25` per half-step**, with no input. -/
theorem classProfile_contracts_level31 {X : level31.steps.Cls → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level31.family X) (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    level31.family.walk.var (A.classMean n (A.step^[k] Φ)) ≤
      (9 / 25) ^ k * level31.family.walk.var (A.classMean (n + k) Φ) :=
  icosian_classProfile_contracts level31 ramanujan_level31 A k n hm hC

/-- **The class profiles over the level `41` contract by `9/25` per half-step**, with no input. -/
theorem classProfile_contracts_level41 {X : level41.steps.Cls → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level41.family X) (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    level41.family.walk.var (A.classMean n (A.step^[k] Φ)) ≤
      (9 / 25) ^ k * level41.family.walk.var (A.classMean (n + k) Φ) :=
  icosian_classProfile_contracts level41 ramanujan_level41 A k n hm hC

/-- **The class profiles over the level `61` contract by `9/25` per half-step**, with no input. -/
theorem classProfile_contracts_level61 {X : level61.steps.Cls → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level61.family X) (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    level61.family.walk.var (A.classMean n (A.step^[k] Φ)) ≤
      (9 / 25) ^ k * level61.family.walk.var (A.classMean (n + k) Φ) :=
  icosian_classProfile_contracts level61 ramanujan_level61 A k n hm hC

/-- **The matter of the level `31` at the matched coupling, as a chemical potential, below the photon, and on Kerr**:
the four readings with no input. -/
theorem readings_level31 {v : level31.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level31.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level31.family.mass i * v i = 0)
    (hne : v ≠ 0) :
    |lam| / (9 + 1) ≤ RH.YangMillsTheta.weight 1 (RH.YangMillsTheta.matchedCoupling 9) ∧
      (∃ θ : ℝ, (lam : ℂ) = 2 * √(9 : ℝ) * Complex.cosh (θ * Complex.I)) ∧
      (∀ x : ℝ, 0 < x → ((9 : ℕ) : ℝ) * x < 1 → 0 < RH.BilliardBound.hyFactor 9 lam x ∧
        RH.BilliardBound.hyFactor 9 lam x < RH.BilliardBound.hyFactor 9 (((9 : ℕ) : ℝ) + 1) x) ∧
      ∃ θ : ℝ, lam = 2 * √(9 : ℝ) * Real.cos θ ∧
        ∀ c : ℝ, ((lam / 4) ^ 2 - (√(9 : ℝ) / 2) ^ 2 * c ^ 2 = 0 ↔ c ^ 2 = Real.cos θ ^ 2) :=
  ⟨icosian_weight level31 ramanujan_level31 hv hperp hne, icosian_imaginary level31 ramanujan_level31 hv hperp hne,
    fun _ hx0 hx1 => icosian_hy level31 ramanujan_level31 hv hperp hne hx0 hx1,
    icosian_ergo level31 ramanujan_level31 hv hperp hne⟩

/-- **The four readings at the level `41`**, with no input. -/
theorem readings_level41 {v : level41.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level41.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level41.family.mass i * v i = 0)
    (hne : v ≠ 0) :
    |lam| / (9 + 1) ≤ RH.YangMillsTheta.weight 1 (RH.YangMillsTheta.matchedCoupling 9) ∧
      (∃ θ : ℝ, (lam : ℂ) = 2 * √(9 : ℝ) * Complex.cosh (θ * Complex.I)) ∧
      (∀ x : ℝ, 0 < x → ((9 : ℕ) : ℝ) * x < 1 → 0 < RH.BilliardBound.hyFactor 9 lam x ∧
        RH.BilliardBound.hyFactor 9 lam x < RH.BilliardBound.hyFactor 9 (((9 : ℕ) : ℝ) + 1) x) ∧
      ∃ θ : ℝ, lam = 2 * √(9 : ℝ) * Real.cos θ ∧
        ∀ c : ℝ, ((lam / 4) ^ 2 - (√(9 : ℝ) / 2) ^ 2 * c ^ 2 = 0 ↔ c ^ 2 = Real.cos θ ^ 2) :=
  ⟨icosian_weight level41 ramanujan_level41 hv hperp hne, icosian_imaginary level41 ramanujan_level41 hv hperp hne,
    fun _ hx0 hx1 => icosian_hy level41 ramanujan_level41 hv hperp hne hx0 hx1,
    icosian_ergo level41 ramanujan_level41 hv hperp hne⟩

/-- **The four readings at the level `61`**, with no input. -/
theorem readings_level61 {v : level61.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level61.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level61.family.mass i * v i = 0)
    (hne : v ≠ 0) :
    |lam| / (9 + 1) ≤ RH.YangMillsTheta.weight 1 (RH.YangMillsTheta.matchedCoupling 9) ∧
      (∃ θ : ℝ, (lam : ℂ) = 2 * √(9 : ℝ) * Complex.cosh (θ * Complex.I)) ∧
      (∀ x : ℝ, 0 < x → ((9 : ℕ) : ℝ) * x < 1 → 0 < RH.BilliardBound.hyFactor 9 lam x ∧
        RH.BilliardBound.hyFactor 9 lam x < RH.BilliardBound.hyFactor 9 (((9 : ℕ) : ℝ) + 1) x) ∧
      ∃ θ : ℝ, lam = 2 * √(9 : ℝ) * Real.cos θ ∧
        ∀ c : ℝ, ((lam / 4) ^ 2 - (√(9 : ℝ) / 2) ^ 2 * c ^ 2 = 0 ↔ c ^ 2 = Real.cos θ ^ 2) :=
  ⟨icosian_weight level61 ramanujan_level61 hv hperp hne, icosian_imaginary level61 ramanujan_level61 hv hperp hne,
    fun _ hx0 hx1 => icosian_hy level61 ramanujan_level61 hv hperp hne hx0 hx1,
    icosian_ergo level61 ramanujan_level61 hv hperp hne⟩

end RH.IcosianStitch
