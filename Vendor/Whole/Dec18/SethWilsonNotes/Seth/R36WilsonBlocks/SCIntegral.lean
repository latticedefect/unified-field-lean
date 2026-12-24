import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCBound

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

private theorem sc_int (F : C(Ω, ℝ)) : Integrable F H :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def scAvg (β : ℝ) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun F := (∫ x, F x ∂H) / wilsonPartitionFunction 2 L β
  map_add' F G := by
    simp only [ContinuousMap.add_apply, integral_add (sc_int F) (sc_int G), add_div]
  map_smul' c F := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      integral_const_mul, mul_div_assoc]

private theorem sc_mono (β : ℝ) {F G : C(Ω, ℝ)} (h : ∀ x, F x ≤ G x) :
    scAvg β F ≤ scAvg β G :=
  div_le_div_of_nonneg_right (integral_mono (sc_int F) (sc_int G) h)
    (wilsonPartitionFunction_pos 2 L β).le

private theorem sc_entry (d : Fin 4) (β : ℝ) (U V : C(Ω, ℝ)) :
    scAvg β (U*V*mass β) = ⟪physical d β U, physical d β V⟫ := by
  rw [physical_entry]
  rfl

private theorem sc_cancel (β : ℝ) (A : Finset (Link L)) (J V : C(Ω, ℝ))
    (hj : Supports Aᶜ J) :
    scAvg β (J * (V - refresh A V)) = 0 := by
  rw [mul_sub, map_sub]
  exact sub_eq_zero.mpr (congrArg (fun t : ℝ => t / wilsonPartitionFunction 2 L β)
    (refresh_mul A J V hj))

/-- We remove only the faces incident to e in the comparison measure.
The common exterior correction and both signed mixed terms are kept. -/
theorem sc_continuous (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768)
    (e : Link L) (U V : C(Ω, ℝ)) (hu : Supports ({e} : Finset (Link L))ᶜ U) :
    2 * ⟪physical d β U, physical d β V - physical d β (refresh {e} V)⟫ ≤
      1/256 * (‖physical d β U‖^2 + ‖physical d β V‖^2) := by
  let A : Finset (Link L) := {e}
  let R := piece β (faces L \ nearFaces A)
  let N := refresh A V
  let M : C(Ω, ℝ) := mass β
  have hs (J : C(Ω, ℝ)) (hj : Supports Aᶜ J) : Supports Aᶜ (J*R) :=
    fun x y h => congrArg₂ (fun a b : ℝ => a*b) (hj x y h) (far_support β A x y h)
  have he : scAvg β ((2 : ℝ) • (U*(V-N)*M)) ≤
      scAvg β ((2 : ℝ) • (U*R*(V-N)) +
        (1/256 : ℝ) • ((U*U*M + V*V*M) - N*R*(V-N))) := by
    apply sc_mono
    intro x
    simp only [M, mass_split β A, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply]
    exact density_pair (U x) (V x) (N x) (R x) _ (Real.exp_pos _).le (single_density β hb e x)
  rw [map_smul, map_add, map_smul, map_smul, map_sub, map_add,
    sc_cancel β A (U*R) V (hs U hu), sc_cancel β A (N*R) V (hs N (refresh_support A V)),
    sc_entry d β, sc_entry d β, sc_entry d β, physical_sub] at he
  simpa only [smul_eq_mul, mul_zero, zero_add, sub_zero, real_inner_self_eq_norm_sq] using he

end R35.Block
