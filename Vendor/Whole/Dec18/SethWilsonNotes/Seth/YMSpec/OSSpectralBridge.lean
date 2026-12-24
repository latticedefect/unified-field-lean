import Mathlib
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.Overview
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.OSReconstruction

/-!
# OS Hilbert Reconstruction & Spectral-Gap Transfer Leaf (`YMSpec/OSSpectralBridge.lean`)

Separates Osterwalder–Schrader GNS Hilbert/generator reconstruction from the Euclidean-to-Hilbert
spectral-gap transfer over the constructed continuum limit `D.toEuclideanOSPackage hN` (`TASK-010B`),
with **zero `sorry`, zero custom axioms, and zero `native_decide`**:
1. `OSHilbertReconstruction`: OS GNS Hilbert space (`HilbertState`, `vacuum`), contraction semigroup
   `T`, spatial translations `U_space`, multi-point `osState` Gram embedding, and dense `(H, D_space)`
   generator core **without** assuming `semigroup_mass_gap`, `poincare_mass_shell_gap`, `H_vacuum`,
   `D_space_vacuum`, or `hamiltonian_mass_gap`.
2. **Proved generator properties:**
   - `OSHilbertReconstruction.H_vacuum`: `R.H ⟨R.vacuum, R.vacuum_mem_core⟩ = 0` from `T(t) Ω = Ω`,
   - `OSHilbertReconstruction.D_space_vacuum`: `R.D_space j ⟨R.vacuum, R.vacuum_mem_core⟩ = 0` from
     `U_space (s e_j) Ω = Ω`,
   - `hamiltonian_mass_gap`: `D.Δ * ‖ψ.1‖ ^ 2 ≤ inner ℝ ψ.1 (R.H ψ)` on `R.core ∩ R.vacuum^⊥` proved
     from `hGap.semigroup_mass_gap` via right-derivative slope comparison on `Set.Ioi 0`.
3. **Explicit OPEN gap-transfer leaf (`OSSpectralGapTransferLeaf`):**
   Isolates `semigroup_mass_gap` and `poincare_mass_shell_gap` on the specific OS Hilbert space `R`
   of `D.toEuclideanOSPackage hN` (no universal `∀ os` quantification).

**Referee Honesty Note (`AGENTS.md` Iron Law 1):**
Inhabiting `(D, R, hGap)` for `N = 2` is logically equivalent to constructing
`StatementsV3.ClayYangMillsSU2` along `D.schwingerLim`. Only `H_vacuum`, `D_space_vacuum`, and
`hamiltonian_mass_gap` (given `hGap.semigroup_mass_gap`) are proved here; `D : ContinuumSchwingerData 2`,
`R : OSHilbertReconstruction 2 _`, and `hGap : OSSpectralGapTransferLeaf D _ R` are all **OPEN**
(`clay_complete = false`, `0 / 6` seams `PROVED`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMSpec

open StatementsV3

/-- Osterwalder–Schrader GNS Hilbert space, contraction semigroup `T(t)`, spatial translations
`U_space(a)`, multi-point positive-time state map `osState`, and dense `(H, D_space)` generator core
over `os : EuclideanOSPackage N`. Carries **zero** mass-gap fields (`semigroup_mass_gap`,
`hamiltonian_mass_gap`, and `poincare_mass_shell_gap` are excluded here). -/
structure OSHilbertReconstruction (N : ℕ) (os : EuclideanOSPackage N) where
  HilbertState : Type
  [instNormedAddCommGroup : NormedAddCommGroup HilbertState]
  [instInnerProductSpace : InnerProductSpace ℝ HilbertState]
  [instCompleteSpace : CompleteSpace HilbertState]
  vacuum : HilbertState
  vacuum_normalized : ‖vacuum‖ = 1
  T : ℝ → (HilbertState →L[ℝ] HilbertState)
  T_zero : T 0 = ContinuousLinearMap.id ℝ HilbertState
  T_add : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  T_vacuum : ∀ (t : ℝ), 0 ≤ t → T t vacuum = vacuum
  T_selfAdjoint :
    ∀ (t : ℝ) (ψ φ : HilbertState), 0 ≤ t → inner ℝ (T t ψ) φ = inner ℝ ψ (T t φ)
  T_contraction : ∀ (t : ℝ) (ψ : HilbertState), 0 ≤ t → ‖T t ψ‖ ≤ ‖ψ‖
  U_space : (Fin 3 → ℝ) → (HilbertState →L[ℝ] HilbertState)
  U_space_zero : U_space 0 = ContinuousLinearMap.id ℝ HilbertState
  U_space_add : ∀ (a b : Fin 3 → ℝ), U_space (a + b) = (U_space a).comp (U_space b)
  U_space_isometry : ∀ (a : Fin 3 → ℝ) (ψ : HilbertState), ‖U_space a ψ‖ = ‖ψ‖
  U_space_vacuum : ∀ (a : Fin 3 → ℝ), U_space a vacuum = vacuum
  T_comm_U_space :
    ∀ (t : ℝ) (a : Fin 3 → ℝ), 0 ≤ t → (T t).comp (U_space a) = (U_space a).comp (T t)
  osState : (r : ℕ) → (Fin r → os.Obs) → (Fin r → Spacetime4D) → HilbertState
  osState_zero :
    ∀ (ops : Fin 0 → os.Obs) (xs : Fin 0 → Spacetime4D), osState 0 ops xs = vacuum
  os_inner_product :
    ∀ (r₁ r₂ : ℕ) (ops₁ : Fin r₁ → os.Obs) (ops₂ : Fin r₂ → os.Obs)
      (xs₁ : Fin r₁ → Spacetime4D) (xs₂ : Fin r₂ → Spacetime4D),
      Function.Injective xs₁ → (∀ (i : Fin r₁), 0 < xs₁ i 0) →
      Function.Injective xs₂ → (∀ (j : Fin r₂), 0 < xs₂ j 0) →
      inner ℝ (osState r₁ ops₁ xs₁) (osState r₂ ops₂ xs₂) =
        os.schwingerN (r₁ + r₂)
          (Fin.append (os.obsReflect ∘ ops₁) ops₂)
          (Fin.append (timeReflect ∘ xs₁) xs₂)
  osState_time_shift :
    ∀ (t : ℝ), 0 ≤ t →
      ∀ (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
        Function.Injective xs → (∀ (i : Fin r), 0 < xs i 0) →
        T t (osState r ops xs) = osState r ops (fun i => xs i + euclideanTimePoint t)
  osState_space_shift :
    ∀ (a : Fin 3 → ℝ) (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
      Function.Injective xs → (∀ (i : Fin r), 0 < xs i 0) →
      U_space a (osState r ops xs) = osState r ops (fun i => xs i + euclideanSpacePoint a)
  os_span_dense :
    Dense ((Submodule.span ℝ
      { ψ : HilbertState |
        ∃ (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
          Function.Injective xs ∧ (∀ (i : Fin r), 0 < xs i 0) ∧
          ψ = osState r ops xs }) : Set HilbertState)
  core : Submodule ℝ HilbertState
  core_dense : Dense (core : Set HilbertState)
  vacuum_mem_core : vacuum ∈ core
  T_mem_core : ∀ (t : ℝ), 0 ≤ t → ∀ (ψ : core), T t ψ.1 ∈ core
  U_space_mem_core : ∀ (a : Fin 3 → ℝ) (ψ : core), U_space a ψ.1 ∈ core
  H : core →ₗ[ℝ] HilbertState
  H_symmetric : ∀ (ψ φ : core), inner ℝ (H ψ) φ.1 = inner ℝ ψ.1 (H φ)
  H_generates_T :
    ∀ (ψ : core), HasDerivWithinAt (fun t : ℝ => T t ψ.1) (-(H ψ)) (Set.Ici 0) 0
  D_space : Fin 3 → (core →ₗ[ℝ] HilbertState)
  D_space_skewSymmetric :
    ∀ (j : Fin 3) (ψ φ : core), inner ℝ (D_space j ψ) φ.1 = -inner ℝ ψ.1 (D_space j φ)
  D_space_generates_U :
    ∀ (j : Fin 3) (ψ : core),
      HasDerivAt (fun s : ℝ => U_space (Pi.single j s) ψ.1) (D_space j ψ) 0

attribute [instance]
  OSHilbertReconstruction.instNormedAddCommGroup
  OSHilbertReconstruction.instInnerProductSpace
  OSHilbertReconstruction.instCompleteSpace

/-- `H` annihilates the vacuum vector because `T(t) Ω = Ω` for all `t ≥ 0`. -/
theorem OSHilbertReconstruction.H_vacuum {N : ℕ} {os : EuclideanOSPackage N}
    (R : OSHilbertReconstruction N os) : R.H ⟨R.vacuum, R.vacuum_mem_core⟩ = 0 := by
  let vacCore : R.core := ⟨R.vacuum, R.vacuum_mem_core⟩
  have hConst : HasDerivWithinAt (fun t : ℝ => R.T t R.vacuum) 0 (Set.Ici 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) R.vacuum).hasDerivWithinAt).congr
      (fun t ht => R.T_vacuum t ht) (R.T_vacuum 0 le_rfl)
  exact neg_eq_zero.mp (by
    simpa using congrArg (fun L => L (1 : ℝ)) ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq (R.H_generates_T vacCore) hConst))

/-- Every spatial momentum generator `D_space j` annihilates the translation-invariant vacuum `Ω`. -/
theorem OSHilbertReconstruction.D_space_vacuum {N : ℕ} {os : EuclideanOSPackage N}
    (R : OSHilbertReconstruction N os) (j : Fin 3) :
    R.D_space j ⟨R.vacuum, R.vacuum_mem_core⟩ = 0 := by
  have hGen := R.D_space_generates_U j ⟨R.vacuum, R.vacuum_mem_core⟩
  rw [show (fun s : ℝ => R.U_space (Pi.single j s) R.vacuum) = fun _ : ℝ => R.vacuum from
    funext fun s => R.U_space_vacuum (Pi.single j s)] at hGen
  exact hGen.unique (hasDerivAt_const (0 : ℝ) R.vacuum)

/-- **OPEN Spectral-Gap Transfer Leaf (`OSSpectralGapTransferLeaf`):**
Isolates the transfer from Euclidean `OS1`/`OS2`/`OS4` clustering at rate `D.Δ` on the constructed
continuum limit `D.toEuclideanOSPackage hN` to contraction-semigroup decay `semigroup_mass_gap` and
the relativistic Poincaré mass-shell dispersion bound `poincare_mass_shell_gap` on `R`. -/
structure OSSpectralGapTransferLeaf {N : ℕ}
    (D : ContinuumSchwingerData N) (hN : IsNonAbelianSUN N)
    (R : OSHilbertReconstruction N (D.toEuclideanOSPackage hN)) : Prop where
  semigroup_mass_gap :
    ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-D.Δ * t) * ‖ψ‖
  poincare_mass_shell_gap :
    ∀ (ψ : R.core), inner ℝ R.vacuum ψ.1 = 0 →
      (D.Δ ^ 2) * ‖ψ.1‖ ^ 2 + ∑ j : Fin 3, ‖R.D_space j ψ‖ ^ 2 ≤ ‖R.H ψ‖ ^ 2

/-- Semigroup exponential decay `hGap.semigroup_mass_gap` plus `R.H_generates_T` forces the
Hamiltonian quadratic-form mass gap `D.Δ * ‖ψ.1‖² ≤ ⟨ψ, R.H ψ⟩` on `R.core ∩ R.vacuum^⊥`. -/
theorem hamiltonian_mass_gap {N : ℕ}
    (D : ContinuumSchwingerData N) (hN : IsNonAbelianSUN N)
    (R : OSHilbertReconstruction N (D.toEuclideanOSPackage hN))
    (hGap : OSSpectralGapTransferLeaf D hN R)
    (ψ : R.core) (hOrth : inner ℝ R.vacuum ψ.1 = 0) :
    D.Δ * ‖ψ.1‖ ^ 2 ≤ inner ℝ ψ.1 (R.H ψ) := by
  let f : ℝ → ℝ := fun t => inner ℝ ψ.1 (R.T t ψ.1)
  let g : ℝ → ℝ := fun t => Real.exp (-D.Δ * t) * ‖ψ.1‖ ^ 2
  have hf0 : f 0 = ‖ψ.1‖ ^ 2 := by
    dsimp [f]; rw [R.T_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hg0 : g 0 = ‖ψ.1‖ ^ 2 := by simp [g]
  have hSlopeLe : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope f 0 t ≤ slope g 0 t := by
    refine eventually_mem_nhdsWithin.mono fun t ht => ?_
    have htPos : 0 < t := ht
    have hft : f t ≤ g t := calc
      f t = inner ℝ ψ.1 (R.T t ψ.1) := rfl
      _ ≤ ‖ψ.1‖ * ‖R.T t ψ.1‖ := real_inner_le_norm ψ.1 (R.T t ψ.1)
      _ ≤ ‖ψ.1‖ * (Real.exp (-D.Δ * t) * ‖ψ.1‖) :=
          mul_le_mul_of_nonneg_left
            (hGap.semigroup_mass_gap t ψ.1 (le_of_lt htPos) hOrth) (norm_nonneg ψ.1)
      _ = g t := by dsimp [g]; ring
    rw [slope_def_field, slope_def_field, sub_zero, hf0, hg0]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt htPos)
  have hNotMem : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := fun h => lt_irrefl 0 (Set.mem_Ioi.mp h)
  have hfSlope : Filter.Tendsto (slope f 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-inner ℝ ψ.1 (R.H ψ))) := by
    have hTSlope := (hasDerivWithinAt_iff_tendsto_slope' hNotMem).mp
      ((R.H_generates_T ψ).mono Set.Ioi_subset_Ici_self)
    have hCont : Continuous (fun v : R.HilbertState => inner ℝ ψ.1 v) :=
      continuous_const.inner continuous_id
    have h1 := (hCont.tendsto (-(R.H ψ))).comp hTSlope
    rw [inner_neg_right] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp_apply, slope, vsub_eq_sub, real_inner_smul_right, inner_sub_right,
      smul_eq_mul, f]
  have hgDeriv : HasDerivWithinAt g (-D.Δ * ‖ψ.1‖ ^ 2) (Set.Ioi 0) 0 := by
    have hLin : HasDerivAt (fun t : ℝ => -D.Δ * t) (-D.Δ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-D.Δ)
    have hExp : HasDerivAt g ((Real.exp (-D.Δ * 0) * (-D.Δ)) * ‖ψ.1‖ ^ 2) 0 :=
      hLin.exp.mul_const (‖ψ.1‖ ^ 2)
    have hVal : (Real.exp (-D.Δ * 0) * (-D.Δ)) * ‖ψ.1‖ ^ 2 = -D.Δ * ‖ψ.1‖ ^ 2 := by simp
    rw [hVal] at hExp
    exact hExp.hasDerivWithinAt
  have hgSlope := (hasDerivWithinAt_iff_tendsto_slope' hNotMem).mp hgDeriv
  have hNegLe : -inner ℝ ψ.1 (R.H ψ) ≤ -D.Δ * ‖ψ.1‖ ^ 2 :=
    le_of_tendsto_of_tendsto hfSlope hgSlope hSlopeLe
  linarith

/-- Assembles `StatementsV3.WightmanMassGapQFT N` from `(D, hN, R, hGap)`, plugging in the proved
`R.H_vacuum`, `R.D_space_vacuum`, and `hamiltonian_mass_gap D hN R hGap` theorems. -/
def wightman_of_os_hilbert_and_gap_leaf {N : ℕ}
    (D : ContinuumSchwingerData N) (hN : IsNonAbelianSUN N)
    (R : OSHilbertReconstruction N (D.toEuclideanOSPackage hN))
    (hGap : OSSpectralGapTransferLeaf D hN R) : WightmanMassGapQFT N where
  osData := D.toEuclideanOSPackage hN; HilbertState := R.HilbertState; vacuum := R.vacuum
  vacuum_normalized := R.vacuum_normalized; T := R.T; T_zero := R.T_zero; T_add := R.T_add
  T_vacuum := R.T_vacuum; T_selfAdjoint := R.T_selfAdjoint; T_contraction := R.T_contraction
  U_space := R.U_space; U_space_zero := R.U_space_zero; U_space_add := R.U_space_add
  U_space_isometry := R.U_space_isometry; U_space_vacuum := R.U_space_vacuum
  T_comm_U_space := R.T_comm_U_space; osState := R.osState; osState_zero := R.osState_zero
  os_inner_product := R.os_inner_product; osState_time_shift := R.osState_time_shift
  osState_space_shift := R.osState_space_shift; os_span_dense := R.os_span_dense
  Δ := D.Δ; Δ_eq_os := rfl; Δ_pos := D.Δ_pos
  semigroup_mass_gap := hGap.semigroup_mass_gap; core := R.core; core_dense := R.core_dense
  vacuum_mem_core := R.vacuum_mem_core; T_mem_core := R.T_mem_core
  U_space_mem_core := R.U_space_mem_core; H := R.H; H_vacuum := R.H_vacuum
  H_symmetric := R.H_symmetric; H_generates_T := R.H_generates_T
  D_space := R.D_space; D_space_vacuum := R.D_space_vacuum
  D_space_skewSymmetric := R.D_space_skewSymmetric
  D_space_generates_U := R.D_space_generates_U
  hamiltonian_mass_gap := hamiltonian_mass_gap D hN R hGap
  poincare_mass_shell_gap := hGap.poincare_mass_shell_gap

theorem isNonAbelianSU2 : IsNonAbelianSUN 2 := by unfold IsNonAbelianSUN; omega

/-- Legacy abstract-`YMLatticeModel` `O-CONT` bundle tied strictly to the constructed
`(schwingerFromLattice hSigma hGap).toEuclideanOSPackage` (no universal `∀ os`). All three fields
(`schwingerFromLattice`, `hilbertRecon`, `gapTransfer`) are OPEN obligations. -/
structure OCONTSeamBundle (M : YMLatticeModel) (OIR : SeamOIR M) where
  schwingerFromLattice :
    (∀ (β : ℝ), 0 < β → 0 < OIR.ir.sigma (M.S_W β)) →
    (∀ (β : ℝ), 0 < β → 0 < M.m0_lat (M.S_W β)) →
      ContinuumSchwingerData 2
  hilbertRecon :
    ∀ (hSigma : ∀ (β : ℝ), 0 < β → 0 < OIR.ir.sigma (M.S_W β))
      (hGap : ∀ (β : ℝ), 0 < β → 0 < M.m0_lat (M.S_W β)),
      OSHilbertReconstruction 2
        ((schwingerFromLattice hSigma hGap).toEuclideanOSPackage isNonAbelianSU2)
  gapTransfer :
    ∀ (hSigma : ∀ (β : ℝ), 0 < β → 0 < OIR.ir.sigma (M.S_W β))
      (hGap : ∀ (β : ℝ), 0 < β → 0 < M.m0_lat (M.S_W β)),
      OSSpectralGapTransferLeaf (schwingerFromLattice hSigma hGap) isNonAbelianSU2
        (hilbertRecon hSigma hGap)

/-- Discharges `SeamOCONT` from `OCONTSeamBundle` (`0 sorry`, conditional on the 3 open fields). -/
def OCONTSeamBundle.toSeamOCONT {M : YMLatticeModel} {OIR : SeamOIR M}
    (B : OCONTSeamBundle M OIR) : SeamOCONT M OIR where
  reconstruct := fun hSigma hGap =>
    wightman_of_os_hilbert_and_gap_leaf
      (B.schwingerFromLattice hSigma hGap) isNonAbelianSU2
      (B.hilbertRecon hSigma hGap) (B.gapTransfer hSigma hGap)

end YMSpec

end
