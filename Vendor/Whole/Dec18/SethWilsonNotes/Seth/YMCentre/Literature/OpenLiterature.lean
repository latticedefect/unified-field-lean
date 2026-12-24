import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.OSGapSchedule
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Counterexamples.T1Counterexample
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.V3Content

/-!
# Published Classical QFT Supply & Exact Open Surface (`YMCentre/Literature/OpenLiterature.lean`)

Packages classical published continuum QFT theorems at their **exact published hypothesis scope** as
explicit `Prop` fields of `OpenLiteratureStatements` on `StatementsV3` / `YMSpec` objects
(**Alpöge-style `Prop` fields, ZERO `axiom` declarations, ZERO `sorry`, ZERO `native_decide`**),
and proves the exact reduction of `StatementsV3.ClayYangMillsSU2` to:
1. `D : ContinuumSchwingerData 2` (**OPEN** 4D `SU(2)` continuum Schwinger limit, `O-CONT`),
2. Continuum reflection/regularity compatibility premises on `D.toEuclideanOSPackage isNonAbelianSU2`
   (**OPEN** part of `O-CONT` continuum package verification, non-gap):
   - `hRefl : OSReflectionInvariant (D.toEuclideanOSPackage isNonAbelianSU2)` (Euclidean time-reflection
     invariance `S_n(Θ ∘ ops, θ ∘ xs) = S_n(ops, xs)`, proved in `os_gram_symmetric_of_reflectionInvariant`
     to supply the real OS Gram symmetry `M_ab = M_ba` that real-coefficient `OS2` + `SO(4)` omit),
   - `hCompat : OSReflectRotateCompatible (D.toEuclideanOSPackage isNonAbelianSU2)` (`O(4)` semidirect
     intertwining `Θ ∘ U(R) = U(θ R θ) ∘ Θ` on observable labels, verified unconditionally for
     `actionObs` in `actionObs_reflectRotateCompatible`),
   - `hReg : OSRegular (D.toEuclideanOSPackage isNonAbelianSU2)` (continuity of `schwingerN` on
     non-coincident configurations, supplementing pointwise `OS0'` to give tempered regularity and
     strong continuity of translations),
3. `lit : OpenLiteratureStatements` (published Osterwalder–Schrader 1973/1975 Hilbert reconstruction +
   `OS1` `SO(4)` Lorentz mass-shell transfer under `OSReflectionInvariant`,
   `OSReflectRotateCompatible`, and `OSRegular`), and
4. `hSched : ScheduleOneSidedRPDecay (D.toEuclideanOSPackage isNonAbelianSU2) D.Δ` (**OPEN**
   decisive lattice mass-gap inequality along the schedule, `O-GAP`),

reusing `PATH-T2`'s `semigroup_mass_gap_of_schedule` and `gapTransferLeaf_of_schedule`.

## Exact Division Between `PATH-T2` and Osterwalder–Schrader Supply

1. **What `PATH-T2` (`OSGapSchedule`) already proves (`0` literature supply needed):**
   `semigroup_mass_gap_of_schedule` proves rest-frame contraction `‖R.T t ψ‖ ≤ exp(-D.Δ * t) * ‖ψ‖`
   on all of `R.vacuum^⊥` from `ScheduleOneSidedRPDecay`. (`OS4` single-observable 2-point
   clustering alone cannot prove this across multi-operator states `osState r ops xs`, as refuted by
   `T1.oneObservableDecayImpliesGap_false`.)
2. **Why `PATH-T2` alone cannot prove `poincare_mass_shell_gap`
   (`semigroupGap_without_iso4_not_massShell`):**
   We construct a concrete real Hilbert-space semigroup/generator system `(ℝ³, e₀, flatT, flatH, flatD)`
   satisfying the semigroup law (`flatT Δ 0 = id`, `flatT Δ (s + t) = flatT Δ s ∘ flatT Δ t`),
   vacuum invariance `flatT Δ t e₀ = e₀`, commutation `flatT Δ t ∘ flatD Δ j = flatD Δ j ∘ flatT Δ t`,
   the right-derivative generator link `HasDerivWithinAt (flatT Δ · x) (-flatH Δ x) (Ici 0) 0`,
   skew-symmetry of `flatD Δ j`, and exact `semigroup_mass_gap` at rate `Δ > 0`, yet violating
   `Δ^2 ‖ψ‖^2 + ∑_j ‖D_space j ψ‖^2 ≤ ‖H ψ‖^2` because `SO(4)` / Lorentz boost covariance is absent.
3. **What Osterwalder–Schrader (`OS 1973/1975`) supplies at its exact hypothesis scope:**
   - `os_hilbert_reconstruction`: constructs `OSHilbertReconstruction N os` from `OS0'–OS3` plus
     `OSReflectionInvariant os` and `OSRegular os`, with zero mass-gap assumption.
   - `os_lorentz_mass_shell_of_semigroup_gap`: analytic continuation of `os.os1_iso4_covariance`
     (`SO(4) ⋉ ℝ^4`) under `OSReflectionInvariant os`, `OSReflectRotateCompatible os`, and
     `OSRegular os` to Minkowski Poincaré boosts upgrades any rest-energy bound
     `‖T(t) ψ‖ ≤ e^{-m t} ‖ψ‖` (`m ≥ 0`) on `Ω^⊥` to `m^2 ‖ψ‖^2 + ∑_j ‖D_space j ψ‖^2 ≤ ‖H ψ‖^2`
     (giving `∑_j ‖D_space j ψ‖^2 ≤ ‖H ψ‖^2` unconditionally at `m = 0`, and `poincare_mass_shell_gap`
     at `m = D.Δ` once combined with `T2`'s `semigroup_mass_gap_of_schedule`).
4. **Type guard for `Gate K1` (`sun_one_subsingleton`):**
   Proves `Subsingleton (StatementsV3.SUN 1)` (`det = 1` on `1 × 1` matrices forces `{1}`), so any
   4D `U(1)` calibration statement (e.g. Fröhlich–Spencer 1982) must use `Matrix.unitaryGroup (Fin 1) ℂ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Literature

open StatementsV3 YMSpec YMCentre.OSGapSchedule YMCentre.Counterexamples.T1

/-! ## Euclidean `O(4)` Time-Reflection Conjugation & Published OS Scope Premises -/

/-- Diagonal `O(4)` matrix `diag(-1, 1, 1, 1)` implementing `StatementsV3.timeReflect`. -/
def timeReflectMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]

lemma timeReflectMat_star : star timeReflectMat = timeReflectMat := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.diagonal_transpose _

lemma timeReflectMat_mul_self : timeReflectMat * timeReflectMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timeReflectMat, Matrix.mul_apply, Fin.sum_univ_four]

lemma det_timeReflectMat : Matrix.det timeReflectMat = -1 := by
  simp [timeReflectMat, Matrix.det_diagonal, Fin.prod_univ_four]

/-- `timeReflectMat` represents `StatementsV3.timeReflect` on `Spacetime4D`. -/
theorem timeReflectMat_mulVec (x : Spacetime4D) :
    Matrix.mulVec timeReflectMat x = timeReflect x := by
  ext i
  fin_cases i <;> simp [timeReflectMat, timeReflect, Matrix.mulVec_diagonal]

/-- `O(4)` conjugation `R ↦ θ R θ` on `SO(4)` (inverts `(0, j)` boost-rotations `θ R θ = R⁻¹` and
fixes purely spatial rotations). -/
def timeReflectSO4 (R : SO4) : SO4 :=
  ⟨timeReflectMat * R.1 * timeReflectMat,
    ⟨⟨by
        rw [star_mul, star_mul, timeReflectMat_star]
        calc timeReflectMat * (star R.1 * timeReflectMat) * (timeReflectMat * R.1 * timeReflectMat)
            = timeReflectMat * (star R.1 * (timeReflectMat * timeReflectMat) * R.1) * timeReflectMat := by
                simp only [Matrix.mul_assoc]
          _ = timeReflectMat * (star R.1 * R.1) * timeReflectMat := by
                rw [timeReflectMat_mul_self, Matrix.mul_one]
          _ = 1 := by
                rw [R.2.1.1, Matrix.mul_one, timeReflectMat_mul_self],
      by
        rw [star_mul, star_mul, timeReflectMat_star]
        calc (timeReflectMat * R.1 * timeReflectMat) * (timeReflectMat * (star R.1 * timeReflectMat))
            = timeReflectMat * (R.1 * (timeReflectMat * timeReflectMat) * star R.1) * timeReflectMat := by
                simp only [Matrix.mul_assoc]
          _ = timeReflectMat * (R.1 * star R.1) * timeReflectMat := by
                rw [timeReflectMat_mul_self, Matrix.mul_one]
          _ = 1 := by
                rw [R.2.1.2, Matrix.mul_one, timeReflectMat_mul_self]⟩,
      by
        have hRdet : Matrix.det R.1 = 1 := R.2.2
        show Matrix.det (timeReflectMat * R.1 * timeReflectMat) = 1
        rw [Matrix.det_mul, Matrix.det_mul, det_timeReflectMat, hRdet]
        ring⟩⟩

/-- `timeReflectSO4` is an involution on `SO(4)`. -/
theorem timeReflectSO4_involutive (R : SO4) :
    timeReflectSO4 (timeReflectSO4 R) = R := by
  apply Subtype.ext
  change timeReflectMat * (timeReflectMat * R.1 * timeReflectMat) * timeReflectMat = R.1
  calc timeReflectMat * (timeReflectMat * R.1 * timeReflectMat) * timeReflectMat
      = (timeReflectMat * timeReflectMat) * R.1 * (timeReflectMat * timeReflectMat) := by
          simp only [Matrix.mul_assoc]
    _ = R.1 := by
          rw [timeReflectMat_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- **Euclidean time-reflection invariance (`OSReflectionInvariant`):**
For real Euclidean observables (`Θ O = O*`), time reflection preserves `schwingerN` on non-coincident
configurations. Together with `OS3`, this supplies the real OS Gram symmetry `M_ab = M_ba`
(`os_gram_symmetric_of_reflectionInvariant`) that real-coefficient `OS2` does not force on its own. -/
def OSReflectionInvariant {N : ℕ} (os : EuclideanOSPackage N) : Prop :=
  ∀ (n : ℕ) (ops : Fin n → os.Obs) (xs : Fin n → Spacetime4D),
    Function.Injective xs →
    os.schwingerN n (os.obsReflect ∘ ops) (timeReflect ∘ xs) = os.schwingerN n ops xs

/-- **`O(4)` reflection/rotation label compatibility (`OSReflectRotateCompatible`):**
Observable labels intertwine `obsReflect` and `obsRotate` via `Θ ∘ U(R) = U(θ R θ) ∘ Θ`
(so for `(0, j)`-plane rotations where `θ R θ = R⁻¹`, `obsReflect (obsRotate R O) =
obsRotate R⁻¹ (obsReflect O)`, making local Euclidean boost-rotation semigroups symmetric on the OS
pre-Hilbert space). -/
def OSReflectRotateCompatible {N : ℕ} (os : EuclideanOSPackage N) : Prop :=
  ∀ (R : SO4) (O : os.Obs),
    os.obsReflect (os.obsRotate R O) = os.obsRotate (timeReflectSO4 R) (os.obsReflect O)

/-- **Non-coincident Schwinger continuity (`OSRegular`):**
Continuity of every `n`-point Schwinger function away from coincident diagonals, supplementing
pointwise `OS0'` growth to yield tempered Schwinger distributions and strong continuity of
translations in Osterwalder–Schrader reconstruction and analytic continuation. -/
def OSRegular {N : ℕ} (os : EuclideanOSPackage N) : Prop :=
  ∀ (n : ℕ) (ops : Fin n → os.Obs),
    ContinuousOn (os.schwingerN n ops) { xs : Fin n → Spacetime4D | Function.Injective xs }

/-- Canonical scalar `actionObs` satisfies `OSReflectRotateCompatible` unconditionally. -/
theorem actionObs_reflectRotateCompatible {N : ℕ} (os : EuclideanOSPackage N) (R : SO4) :
    os.obsReflect (os.obsRotate R os.actionObs) =
      os.obsRotate (timeReflectSO4 R) (os.obsReflect os.actionObs) := by
  rw [os.actionObs_rotate R, os.actionObs_reflect, os.actionObs_rotate (timeReflectSO4 R)]

private lemma schwingerN_cast {N : ℕ} (os : EuclideanOSPackage N) {n m : ℕ} (h : n = m)
    (ops : Fin m → os.Obs) (xs : Fin m → Spacetime4D) :
    os.schwingerN n (ops ∘ Fin.cast h) (xs ∘ Fin.cast h) = os.schwingerN m ops xs := by
  subst h
  rfl

private def blockSwapEquiv (r₁ r₂ : ℕ) : Fin (r₁ + r₂) ≃ Fin (r₂ + r₁) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin r₁) (Fin r₂)).trans finSumFinEquiv)

private lemma append_comp_blockSwap {α : Type*} {r₁ r₂ : ℕ}
    (B : Fin r₂ → α) (A : Fin r₁ → α) :
    Fin.append B A ∘ blockSwapEquiv r₁ r₂ = Fin.append A B := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [blockSwapEquiv, finSumFinEquiv_symm_apply_castAdd]
  · simp [blockSwapEquiv, finSumFinEquiv_symm_apply_natAdd]

/-- **Kernel verification of `(A.2)` closure:** `OSReflectionInvariant os` + `OS3` implies exact
symmetry `M_ab = M_ba` of the real OS Gram form on all positive-time injective configurations. -/
theorem os_gram_symmetric_of_reflectionInvariant {N : ℕ} {os : EuclideanOSPackage N}
    (hRefl : OSReflectionInvariant os) (r₁ r₂ : ℕ)
    (ops₁ : Fin r₁ → os.Obs) (ops₂ : Fin r₂ → os.Obs)
    (xs₁ : Fin r₁ → Spacetime4D) (xs₂ : Fin r₂ → Spacetime4D)
    (h₁ : Function.Injective xs₁) (hp₁ : ∀ i, 0 < xs₁ i 0)
    (h₂ : Function.Injective xs₂) (hp₂ : ∀ j, 0 < xs₂ j 0) :
    os.schwingerN (r₁ + r₂) (Fin.append (os.obsReflect ∘ ops₁) ops₂)
        (Fin.append (timeReflect ∘ xs₁) xs₂) =
      os.schwingerN (r₂ + r₁) (Fin.append (os.obsReflect ∘ ops₂) ops₁)
        (Fin.append (timeReflect ∘ xs₂) xs₁) := by
  have hInj₁₂ : Function.Injective (Fin.append (timeReflect ∘ xs₁) xs₂) :=
    YMSpec.V3Content.append_reflect_injective xs₁ xs₂ h₁ hp₁ h₂ hp₂
  have hInj₂₁ : Function.Injective (Fin.append (timeReflect ∘ xs₂) xs₁) :=
    YMSpec.V3Content.append_reflect_injective xs₂ xs₁ h₂ hp₂ h₁ hp₁
  have hOpsRefl :
      os.obsReflect ∘ Fin.append (os.obsReflect ∘ ops₁) ops₂ =
        Fin.append ops₁ (os.obsReflect ∘ ops₂) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [os.obsReflect_involutive]
    · simp
  have hXsRefl :
      timeReflect ∘ Fin.append (timeReflect ∘ xs₁) xs₂ =
        Fin.append xs₁ (timeReflect ∘ xs₂) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [YMSpec.V3Content.timeReflect_timeReflect]
    · simp
  let hComm : r₁ + r₂ = r₂ + r₁ := Nat.add_comm r₁ r₂
  let σ : Equiv.Perm (Fin (r₁ + r₂)) :=
    (blockSwapEquiv r₁ r₂).trans (finCongr hComm.symm)
  have hCastOps :
      (Fin.append (os.obsReflect ∘ ops₂) ops₁ ∘ Fin.cast hComm) ∘ σ =
        Fin.append ops₁ (os.obsReflect ∘ ops₂) := by
    rw [← append_comp_blockSwap (os.obsReflect ∘ ops₂) ops₁]
    funext k
    simp [σ, finCongr]
  have hCastXs :
      (Fin.append (timeReflect ∘ xs₂) xs₁ ∘ Fin.cast hComm) ∘ σ =
        Fin.append xs₁ (timeReflect ∘ xs₂) := by
    rw [← append_comp_blockSwap (timeReflect ∘ xs₂) xs₁]
    funext k
    simp [σ, finCongr]
  have hInjCast : Function.Injective (Fin.append (timeReflect ∘ xs₂) xs₁ ∘ Fin.cast hComm) :=
    hInj₂₁.comp (finCongr hComm).injective
  calc os.schwingerN (r₁ + r₂) (Fin.append (os.obsReflect ∘ ops₁) ops₂)
          (Fin.append (timeReflect ∘ xs₁) xs₂)
      = os.schwingerN (r₁ + r₂) (os.obsReflect ∘ Fin.append (os.obsReflect ∘ ops₁) ops₂)
          (timeReflect ∘ Fin.append (timeReflect ∘ xs₁) xs₂) :=
        (hRefl (r₁ + r₂) _ _ hInj₁₂).symm
    _ = os.schwingerN (r₁ + r₂) (Fin.append ops₁ (os.obsReflect ∘ ops₂))
          (Fin.append xs₁ (timeReflect ∘ xs₂)) := by
        rw [hOpsRefl, hXsRefl]
    _ = os.schwingerN (r₁ + r₂)
          ((Fin.append (os.obsReflect ∘ ops₂) ops₁ ∘ Fin.cast hComm) ∘ σ)
          ((Fin.append (timeReflect ∘ xs₂) xs₁ ∘ Fin.cast hComm) ∘ σ) := by
        rw [hCastOps, hCastXs]
    _ = os.schwingerN (r₁ + r₂)
          (Fin.append (os.obsReflect ∘ ops₂) ops₁ ∘ Fin.cast hComm)
          (Fin.append (timeReflect ∘ xs₂) xs₁ ∘ Fin.cast hComm) :=
        os.os3_permutation_symmetry (r₁ + r₂) σ _ _ hInjCast
    _ = os.schwingerN (r₂ + r₁) (Fin.append (os.obsReflect ∘ ops₂) ops₁)
          (Fin.append (timeReflect ∘ xs₂) xs₁) :=
        schwingerN_cast os hComm _ _

/-! ## Published Classical Osterwalder–Schrader Supply & Open-Surface Reduction -/

/-- **Published Classical Osterwalder–Schrader Supply (`Prop` structure, NOT axioms).**
* `os_hilbert_reconstruction`: Osterwalder–Schrader (*CMP* **31**, 1973; *CMP* **42**, 1975;
  Glimm–Jaffe 1987, Thm. 6.1.3 & §19.1–19.3) GNS quotient reconstruction of `(ℋ, Ω, T, U_space,
  osState, core, H, D_space)` from `OS0'–OS3` together with `OSReflectionInvariant os` (real OS Gram
  symmetry) and `OSRegular os` (non-coincident continuity / temperedness), gap-free.
* `os_lorentz_mass_shell_of_semigroup_gap`: Osterwalder–Schrader (1973 §4–5; 1975 Thm. 4.1;
  Lüscher–Mack 1975; Glimm–Jaffe 1987 §19.4) analytic continuation of `os.os1_iso4_covariance`
  (`SO(4) ⋉ ℝ^4`) under `OSReflectionInvariant os`, `OSReflectRotateCompatible os`, and
  `OSRegular os` to Minkowski Poincaré boosts on `(R.H, R.D_space)`, upgrading any rest-energy
  semigroup decay rate `m ≥ 0` on `R.vacuum^⊥` to the relativistic mass hyperboloid
  `m^2 ‖ψ‖^2 + ∑_j ‖D_space j ψ‖^2 ≤ ‖H ψ‖^2` on `R.core ∩ R.vacuum^⊥`. -/
structure OpenLiteratureStatements : Prop where
  os_hilbert_reconstruction :
    ∀ (N : ℕ) (os : EuclideanOSPackage N),
      OSReflectionInvariant os →
      OSRegular os →
      Nonempty (OSHilbertReconstruction N os)
  os_lorentz_mass_shell_of_semigroup_gap :
    ∀ (N : ℕ) (os : EuclideanOSPackage N),
      OSReflectionInvariant os →
      OSReflectRotateCompatible os →
      OSRegular os →
      ∀ (R : OSHilbertReconstruction N os) (m : ℝ),
        0 ≤ m →
        (∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
          ‖R.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) →
        ∀ (ψ : R.core), inner ℝ R.vacuum ψ.1 = 0 →
          (m ^ 2) * ‖ψ.1‖ ^ 2 + ∑ j : Fin 3, ‖R.D_space j ψ‖ ^ 2 ≤ ‖R.H ψ‖ ^ 2

/-- Unconditional massless forward-light-cone corollary (`m = 0`): `R.T_contraction` plus
`lit.os_lorentz_mass_shell_of_semigroup_gap` forces `∑_j ‖D_space j ψ‖^2 ≤ ‖H ψ‖^2` on `Ω^⊥`. -/
theorem os_lightcone_spectrum_condition (lit : OpenLiteratureStatements)
    {N : ℕ} {os : EuclideanOSPackage N}
    (hRefl : OSReflectionInvariant os)
    (hCompat : OSReflectRotateCompatible os)
    (hReg : OSRegular os)
    (R : OSHilbertReconstruction N os)
    (ψ : R.core) (hOrth : inner ℝ R.vacuum ψ.1 = 0) :
    ∑ j : Fin 3, ‖R.D_space j ψ‖ ^ 2 ≤ ‖R.H ψ‖ ^ 2 := by
  have hContr : ∀ (t : ℝ) (φ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum φ = 0 →
      ‖R.T t φ‖ ≤ Real.exp (-(0 : ℝ) * t) * ‖φ‖ := fun t φ ht _ => by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact R.T_contraction t φ ht
  have h0 :=
    lit.os_lorentz_mass_shell_of_semigroup_gap N os hRefl hCompat hReg R 0 le_rfl hContr ψ hOrth
  linarith

/-- Discharges `OSSpectralGapTransferLeaf` by combining `PATH-T2` (`semigroup_mass_gap_of_schedule`
and `gapTransferLeaf_of_schedule`) with `lit.os_lorentz_mass_shell_of_semigroup_gap`. -/
theorem gapTransferLeaf_of_literature_and_schedule
    (lit : OpenLiteratureStatements) {N : ℕ}
    (D : ContinuumSchwingerData N) (hN : IsNonAbelianSUN N)
    (hRefl : OSReflectionInvariant (D.toEuclideanOSPackage hN))
    (hCompat : OSReflectRotateCompatible (D.toEuclideanOSPackage hN))
    (hReg : OSRegular (D.toEuclideanOSPackage hN))
    (R : OSHilbertReconstruction N (D.toEuclideanOSPackage hN))
    (hSched : ScheduleOneSidedRPDecay (D.toEuclideanOSPackage hN) D.Δ) :
    OSSpectralGapTransferLeaf D hN R :=
  gapTransferLeaf_of_schedule R hSched
    (lit.os_lorentz_mass_shell_of_semigroup_gap N (D.toEuclideanOSPackage hN)
      hRefl hCompat hReg R D.Δ D.Δ_pos.le (semigroup_mass_gap_of_schedule R hSched))

/-- Exact `SU(N)` (`N ≥ 2`) reduction to `D` + `(hRefl, hCompat, hReg)` (`O-CONT`),
`OpenLiteratureStatements` (published OS), and `ScheduleOneSidedRPDecay` (`O-GAP`). -/
theorem clay_sun_of_continuum_literature_and_schedule {N : ℕ} (hN : IsNonAbelianSUN N)
    (D : ContinuumSchwingerData N)
    (lit : OpenLiteratureStatements)
    (hRefl : OSReflectionInvariant (D.toEuclideanOSPackage hN))
    (hCompat : OSReflectRotateCompatible (D.toEuclideanOSPackage hN))
    (hReg : OSRegular (D.toEuclideanOSPackage hN))
    (hSched : ScheduleOneSidedRPDecay (D.toEuclideanOSPackage hN) D.Δ) :
    ClayYangMillsSUN N := by
  rcases lit.os_hilbert_reconstruction N (D.toEuclideanOSPackage hN) hRefl hReg with ⟨R⟩
  exact ⟨hN, ⟨wightman_of_os_hilbert_and_gap_leaf D hN R
    (gapTransferLeaf_of_literature_and_schedule lit D hN hRefl hCompat hReg R hSched)⟩⟩

/-- **Exact `SU(2)` Open-Surface Reduction (`ClayComplete = false`, `D`, `hRefl`, `hCompat`,
`hReg`, and `hSched` OPEN):**
Reduces `StatementsV3.ClayYangMillsSU2` to continuum Schwinger data `D : ContinuumSchwingerData 2`,
its reflection/rotation/continuity OS compatibility properties `(hRefl, hCompat, hReg)` on
`D.toEuclideanOSPackage isNonAbelianSU2`, published classical OS statements
`OpenLiteratureStatements`, and the single decisive schedule inequality
`ScheduleOneSidedRPDecay (D.toEuclideanOSPackage isNonAbelianSU2) D.Δ`. -/
theorem clay_su2_of_continuum_literature_and_schedule
    (D : ContinuumSchwingerData 2)
    (lit : OpenLiteratureStatements)
    (hRefl : OSReflectionInvariant (D.toEuclideanOSPackage isNonAbelianSU2))
    (hCompat : OSReflectRotateCompatible (D.toEuclideanOSPackage isNonAbelianSU2))
    (hReg : OSRegular (D.toEuclideanOSPackage isNonAbelianSU2))
    (hSched : ScheduleOneSidedRPDecay (D.toEuclideanOSPackage isNonAbelianSU2) D.Δ) :
    ClayYangMillsSU2 :=
  clay_sun_of_continuum_literature_and_schedule isNonAbelianSU2 D lit hRefl hCompat hReg hSched

/-! ## Scope Witness: `semigroup_mass_gap` Alone Does Not Imply `poincare_mass_shell_gap` -/

/-- Standard basis vector of `ℝ³`. -/
abbrev e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := e i

/-- Flat-band contraction semigroup `diag(1, e^{-Δ t}, e^{-Δ t})` on `ℝ³`. -/
def flatT (Δ t : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (1 - Real.exp (-Δ * t)) • (innerSL ℝ (e3 0)).smulRight (e3 0) +
    Real.exp (-Δ * t) • ContinuousLinearMap.id ℝ _

/-- Flat-band Hamiltonian `diag(0, Δ, Δ)` on `ℝ³`. -/
def flatH (Δ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Δ • ContinuousLinearMap.id ℝ _ - Δ • (innerSL ℝ (e3 0)).smulRight (e3 0)

/-- Non-zero skew-symmetric momentum generator `D₀(e₁) = Δ e₂, D₀(e₂) = -Δ e₁` commuting with `flatT`. -/
def flatD (Δ : ℝ) (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  if j = 0 then
    Δ • ((innerSL ℝ (e3 1)).smulRight (e3 2) - (innerSL ℝ (e3 2)).smulRight (e3 1))
  else 0

lemma flatT_apply (Δ t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatT Δ t x = ((1 - Real.exp (-Δ * t)) * inner ℝ (e3 0) x) • e3 0 + Real.exp (-Δ * t) • x := by
  simp [flatT, smul_smul]

lemma flatH_apply (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatH Δ x = Δ • x - (Δ * inner ℝ (e3 0) x) • e3 0 := by
  simp [flatH, smul_smul]

lemma flatD_zero_apply (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatD Δ 0 x = (Δ * inner ℝ (e3 1) x) • e3 2 - (Δ * inner ℝ (e3 2) x) • e3 1 := by
  simp [flatD, smul_sub, smul_smul]

/-- **Non-redundancy of `os_lorentz_mass_shell_of_semigroup_gap` with `PATH-T2`:**
For every `Δ > 0`, `(flatT Δ, flatH Δ, flatD Δ)` on `ℝ³` satisfies the full contraction-semigroup
law (`flatT Δ 0 = id` and `flatT Δ (s + t) = flatT Δ s ∘ flatT Δ t`), vacuum invariance
`flatT Δ t (e3 0) = e3 0`, commutation `flatT Δ t ∘ flatD Δ j = flatD Δ j ∘ flatT Δ t`, the exact
generator relation `HasDerivWithinAt (flatT Δ · x) (-(flatH Δ x)) (Set.Ici 0) 0`, skew-symmetry of
`flatD Δ j`, and `semigroup_mass_gap` `‖flatT Δ t ψ‖ ≤ exp(-Δ * t) * ‖ψ‖` on `(e3 0)^⊥`, yet
violates the Poincaré mass-shell inequality at `ψ = e3 1 ⊥ e3 0` (`2 Δ² ≤ Δ²` is false). -/
theorem semigroupGap_without_iso4_not_massShell {Δ : ℝ} (hΔ : 0 < Δ) :
    flatT Δ 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    (∀ s t : ℝ, flatT Δ (s + t) = (flatT Δ s).comp (flatT Δ t)) ∧
    (∀ t : ℝ, flatT Δ t (e3 0) = e3 0) ∧
    (∀ (t : ℝ) (j : Fin 3), (flatT Δ t).comp (flatD Δ j) = (flatD Δ j).comp (flatT Δ t)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      HasDerivWithinAt (fun t : ℝ => flatT Δ t x) (-(flatH Δ x)) (Set.Ici 0) 0) ∧
    (∀ (t : ℝ) (ψ : EuclideanSpace ℝ (Fin 3)), 0 ≤ t → inner ℝ (e3 0) ψ = 0 →
      ‖flatT Δ t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖) ∧
    (∀ (j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)),
      inner ℝ (flatD Δ j x) y = -inner ℝ x (flatD Δ j y)) ∧
    inner ℝ (e3 0) (e3 1) = 0 ∧
    ¬ ((Δ ^ 2) * ‖e3 1‖ ^ 2 +
        ∑ j : Fin 3, ‖flatD Δ j (e3 1)‖ ^ 2 ≤ ‖flatH Δ (e3 1)‖ ^ 2) := by
  refine ⟨?_, fun s t => ?_, fun t => ?_, fun t j => ?_, fun x => ?_,
    fun t ψ _ hOrth => ?_, fun j x y => ?_, by rw [inner_e]; simp, ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [flatT_apply]
  · refine ContinuousLinearMap.ext fun x => ?_
    have h00 : inner ℝ (e3 0) (e3 0) = 1 := by rw [e3, inner_e, if_pos rfl]
    rw [ContinuousLinearMap.comp_apply, flatT_apply, flatT_apply, flatT_apply,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, h00, mul_one,
      show -Δ * (s + t) = -Δ * s + -Δ * t by ring, Real.exp_add]
    module
  · rw [flatT_apply, e3, inner_e, if_pos rfl]
    module
  · by_cases hj : j = 0
    · subst hj
      refine ContinuousLinearMap.ext fun x => ?_
      have h02 : inner ℝ (e3 0) (e3 2) = 0 := by rw [e3, e3, inner_e]; simp
      have h01 : inner ℝ (e3 0) (e3 1) = 0 := by rw [e3, e3, inner_e]; simp
      have h10 : inner ℝ (e3 1) (e3 0) = 0 := by rw [e3, e3, inner_e]; simp
      have h20 : inner ℝ (e3 2) (e3 0) = 0 := by rw [e3, e3, inner_e]; simp
      simp only [ContinuousLinearMap.comp_apply, flatD_zero_apply, flatT_apply,
        inner_sub_right, inner_add_right, real_inner_smul_right, h02, h01, h10, h20]
      module
    · refine ContinuousLinearMap.ext fun x => ?_
      simp [flatD, hj]
  · let x₀ : EuclideanSpace ℝ (Fin 3) := inner ℝ (e3 0) x • e3 0
    let xPerp : EuclideanSpace ℝ (Fin 3) := x - x₀
    have hEq : (fun t : ℝ => flatT Δ t x) = fun t : ℝ => x₀ + Real.exp (-Δ * t) • xPerp := by
      funext t
      dsimp [x₀, xPerp]
      rw [flatT_apply]
      module
    have hLin : HasDerivAt (fun t : ℝ => -Δ * t) (-Δ * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (-Δ)
    have hExp : HasDerivAt (fun t : ℝ => Real.exp (-Δ * t)) (Real.exp (-Δ * 0) * (-Δ * 1)) 0 :=
      (Real.hasDerivAt_exp (-Δ * 0)).comp 0 hLin
    have hSmul : HasDerivAt (fun t : ℝ => x₀ + Real.exp (-Δ * t) • xPerp)
        ((Real.exp (-Δ * 0) * (-Δ * 1)) • xPerp) 0 :=
      (hExp.smul_const xPerp).const_add x₀
    have hDerivEq : (Real.exp (-Δ * 0) * (-Δ * 1)) • xPerp = -(flatH Δ x) := by
      simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
      dsimp [xPerp, x₀]
      rw [flatH_apply]
      module
    rw [hEq, ← hDerivEq]
    exact hSmul.hasDerivWithinAt
  · have hApp : flatT Δ t ψ = Real.exp (-Δ * t) • ψ := by
      simp [flatT, hOrth]
    rw [hApp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  · by_cases hj : j = 0
    · subst hj
      rw [flatD_zero_apply, flatD_zero_apply, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm x (e3 1), real_inner_comm x (e3 2)]
      ring
    · simp [flatD, hj]
  · have hH1 : flatH Δ (e3 1) = Δ • e3 1 := by
      simp [flatH, e3, inner_e]
    have hD0 : flatD Δ 0 (e3 1) = Δ • e3 2 := by
      simp [flatD, e3, inner_e]
    have hD1 : flatD Δ 1 (e3 1) = 0 := by simp [flatD]
    have hD2 : flatD Δ 2 (e3 1) = 0 := by simp [flatD]
    rw [Fin.sum_univ_three, hH1, hD0, hD1, hD2, norm_smul, norm_smul, norm_e, norm_e, norm_zero,
      Real.norm_of_nonneg hΔ.le, mul_one]
    nlinarith [mul_pos hΔ hΔ]

/-! ## `Gate K1` Group-Type Guard: `StatementsV3.SUN 1` Is Trivial (`{1}`) -/

/-- `StatementsV3.SUN 1 = specialUnitaryGroup (Fin 1) ℂ` has a single element (`det = 1` on `1 × 1`
matrices), so 4D `U(1)` calibration Props must use `AbelianU1 := Matrix.unitaryGroup (Fin 1) ℂ`. -/
theorem sun_one_subsingleton : Subsingleton (SUN 1) := by
  refine ⟨fun A B => Subtype.ext (Matrix.ext fun i j => ?_)⟩
  fin_cases i; fin_cases j
  have hA : A.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using A.2.2
  have hB : B.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using B.2.2
  exact hA.trans hB.symm

/-- Genuine compact Abelian `U(1)` carrier (`1 × 1` unitary matrices) for `Gate K1` calibration. -/
abbrev AbelianU1 : Type := Matrix.unitaryGroup (Fin 1) ℂ

end YMCentre.Literature

end
