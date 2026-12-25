import Mathlib
import Vendor.Nov02.CascadeBridge
import Vendor.Whole.Dec24.GolayTheta.Shells
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ThetaMF

/-!
# The Leech theta series has the shells of the Golay sheet pair as coefficients

The ported Leech lattice `Λ = RH.LeechLattice.Λ ⊂ ℝ²⁴` is even and unimodular (`leech_evenNormSq`, `leech_unimodular`), so its
theta series is a level-one modular form of weight 12 (`thetaSeries_is_modularForm_weight12`, by Poisson summation). Here
its `q`-expansion is read off:

* `card_shell`: the vectors `v ∈ Λ` with `‖v‖² = 2m` are as many as `RH.TwoSheets.golayShell m`, through `v = x/√8`
  (`mem_Λ_iff`, `norm_sq_leechVec`) and `RH.GolayTheta.golayShell_eq_rL`, `rL_leechQ_int`.
* `hasSum_theta`: `Θ_Λ(τ) = Σ_m golayShell m · q^m`.
* **`exists_thetaForm`**: a form of weight 12 on `𝒮ℒ` that is `Θ_Λ` as a function and has `golayShell n` as its `n`-th
  `q`-coefficient. This proves `RH.TwoSheets.GolayThetaModular` (`RH.GolayTheta.golayThetaModular`).

Used by name: `RH.CascadeBridge.D16Rung.hasSum_fibre_gen` (a sum over a set regrouped by a function to `ℕ`),
`summable_thetaTerm`, Mathlib's `ModularFormClass.qExpansion_coeff_unique`.
-/

set_option autoImplicit false

namespace RH.GolayTheta

open Matrix UpperHalfPlane ModularForm RH.PlaneJoins RH.LeechLattice
open RH.TwoSheets (golayShell)
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24 (leech_evenNormSq leech_unimodular)
open scoped MatrixGroups Real

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

theorem leechVec_injective : Function.Injective leechVec := by
  intro x x' h
  have h8 : (Real.sqrt 8)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
  have h1 := smul_right_injective ℝ²⁴ h8 h
  funext i
  have h2 := congrArg (fun v : ℝ²⁴ => v i) h1
  simpa using h2

/-- **The shells of `Λ` are those of the Golay sheet pair.** `f` is the half norm: `‖x‖² = 2 f x`. -/
theorem card_shell (f : Λ → ℕ) (hf : ∀ x : Λ, ‖(x : ℝ²⁴)‖ ^ 2 = 2 * (f x : ℝ)) (m : ℕ) :
    Nat.card (f ⁻¹' {m}) = golayShell m := by
  rw [golayShell_eq_rL, rL_leechQ_int, ← Nat.card_coe_set_eq]
  have hmem : ∀ x ∈ leechInt, leechVec x ∈ Λ := fun x hx => (mem_Λ_iff _).2 ⟨x, hx, rfl⟩
  have key : ∀ (x : Fin 24 → ℤ) (hx : x ∈ leechInt), f ⟨leechVec x, hmem x hx⟩ = m ↔ x ⬝ᵥ x = 16 * (m : ℤ) := by
    intro x hx
    have h : ((x ⬝ᵥ x : ℤ) : ℝ) / 8 = 2 * (f ⟨leechVec x, hmem x hx⟩ : ℝ) :=
      (norm_sq_leechVec x).symm.trans (hf ⟨leechVec x, hmem x hx⟩)
    constructor
    · intro h1
      rw [h1] at h
      have : ((x ⬝ᵥ x : ℤ) : ℝ) = ((16 * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · intro h1
      rw [h1] at h
      push_cast at h
      have : (f ⟨leechVec x, hmem x hx⟩ : ℝ) = m := by linarith
      exact_mod_cast this
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : {x : Fin 24 → ℤ | x ∈ leechInt ∧ x ⬝ᵥ x = 16 * (m : ℤ)} =>
      (⟨⟨leechVec x.1, hmem x.1 x.2.1⟩, (key x.1 x.2.1).2 x.2.2⟩ : f ⁻¹' {m})) ⟨?_, ?_⟩)).symm
  · intro x x' h
    exact Subtype.ext (leechVec_injective (congrArg (fun z : f ⁻¹' {m} => (z.1 : ℝ²⁴)) h))
  · rintro ⟨⟨v, hv⟩, h⟩
    obtain ⟨x, hx, rfl⟩ := (mem_Λ_iff v).1 hv
    exact ⟨⟨x, hx, (key x hx).1 h⟩, rfl⟩

/-- **The `q`-expansion of the Leech theta series**: `Θ_Λ(τ) = Σ_m golayShell m · q^m`. -/
theorem hasSum_theta (τ : UpperHalfPlane) :
    HasSum (fun m : ℕ => (golayShell m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (thetaSeriesUHP Λ τ) := by
  choose f hf using fun x : Λ => leech_evenNormSq x x.2
  have h := (summable_thetaTerm (L := Λ) τ.im_pos).hasSum
  have h' : HasSum (fun x : Λ => (fun m : ℕ => Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f x)) (thetaSeriesUHP Λ τ) := by
    refine h.congr_fun fun x => ?_
    simp only [Function.Periodic.qParam, thetaTerm]
    rw [hf x, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (RH.CascadeBridge.D16Rung.hasSum_fibre_gen f _ h').congr_fun fun m => ?_
  rw [smul_eq_mul, card_shell f hf m]

/-- **The Leech theta series, as a form of weight 12 on `𝒮ℒ` whose `q`-coefficients are the shells of the Golay sheet
pair.** -/
theorem exists_thetaForm :
    ∃ F : ModularForm 𝒮ℒ 12, (∀ τ : UpperHalfPlane, F τ = thetaSeriesUHP Λ τ) ∧
      ∀ n, (qExpansion 1 F).coeff n = (golayShell n : ℂ) := by
  have h : ∃ F : ModularForm 𝒮ℒ 12, ∀ τ : UpperHalfPlane, F τ = thetaSeriesUHP Λ τ := by
    have h := NiemeierRootless.thetaSeries_is_modularForm_weight12 (L := Λ) leech_evenNormSq leech_unimodular
    rwa [CongruenceSubgroup.Gamma_one_coe_eq_SL] at h
  obtain ⟨F, hF⟩ := h
  refine ⟨F, hF, fun n => ?_⟩
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := F)
    (fun τ => by rw [hF]; exact hasSum_theta τ) n).symm

end RH.GolayTheta

#print axioms RH.GolayTheta.card_shell
#print axioms RH.GolayTheta.hasSum_theta
#print axioms RH.GolayTheta.exists_thetaForm
