import Vendor.Whole.Jan01.CuspBridge.GPS
import Vendor.Whole.Dec29.GLnGalois.Statement

/-!
# The cusp bridge: Gelfand and Piatetski-Shapiro on `GL_n(𝔸_K)`, for gln's `IsCuspForm`

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

`GPS.lean` proves the bound on `G¹ = {g ∈ GL_n(𝔸_K) : |det g| = 1}`. Here the statement is put on gln's group
`G K n = GL_n(𝔸_K)` (the same type as Alpöge's `AdelicGLn.AdelicGL K n`). `GL_n(𝔸_K) = G¹ × A_G` with `A_G ≅ ℝ_{>0}` the
split centre (Alpöge's `glNormOneSplitting`, through `centralSection`), so a function `F` on `G¹` and a unitary character
`χ` of `A_G` give one function on `GL_n(𝔸_K)`, `lift χ F (g¹ · c(s)) = χ(s) F(g¹)` (`lift`), which

* restricts to `F` on `G¹` (`lift_coe`), is `χ`-equivariant under the split centre (`lift_central`),
* is left `GL_n(K)`-invariant when `F` is left `Γ₁`-invariant (`lift_rational`),
* is continuous when `F` and `χ` are (`continuous_lift`), and bounded by the bound of `F` (`norm_lift_le`).

**Main theorem** (`gps`, every number field `K`, every `n ≥ 2`, so `GL₂` over `ℚ`): for `φ ∈ L²(GL_n(K)\G¹) =
L²(GL_n(K) A_G \ GL_n(𝔸_K))` cuspidal, `f` a smoothing `β ⋆_∞ (U-average of g)` as in `GPS.lean`, and `χ` a continuous
unitary character of `A_G`, the function `Φ = lift χ (f ⋆ φ)` on gln's `G K n` has gln's fields `cont`, `inv` and
`bdd` of `IsCuspForm` (in gln's own words: `Continuous Φ`, `Φ (GeneralLinearGroup.map (algebraMap K (Ad K)) γ * g) = Φ g`,
`∃ C, ∀ g, ‖Φ g‖ ≤ C`), is `χ`-equivariant under `A_G`, and equals `f ⋆ φ` on `G¹`.

Not here: gln's field `cen` for every central idele (it needs the central character of `φ` on the norm-one ideles), `cusp`
(the transfer of the vanishing constant term to gln's fundamental-domain form) and `ne` (an approximate identity), and the
identification of `lift χ (f ⋆ φ)` with a convolution `α * φ̃` over `GL_n(𝔸_K)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.GPS

open MeasureTheory Set Filter Topology Function
open NumberField
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.RightCosetSpace
open RH.GLnGalois.RamanujanSelberg

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-! ## 1. The lift through the split centre -/

/-- A function on `G¹` and a character of the split centre `A_G ≅ ℝ_{>0}` give a function on `GL_n(𝔸_K)`:
`g¹ · c(s) ↦ χ(s) F(g¹)`. -/
def lift (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) (F : normOneGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) : ℂ :=
  χ (glNormOneSplitting (K := K) hn g).2 * F (glNormOneSplitting (K := K) hn g).1

lemma splitting_coe (hn : 0 < n) (x : normOneGL K n) :
    glNormOneSplitting (K := K) hn (x : AdelicGLn.AdelicGL K n) = (x, 1) := by
  have h : (glNormOneSplitting (K := K) hn).symm (x, 1) = (x : AdelicGLn.AdelicGL K n) := by
    rw [glNormOneSplitting_symm_apply, map_one, mul_one]
  rw [← h]
  exact (glNormOneSplitting (K := K) hn).apply_symm_apply _

lemma splitting_central (hn : 0 < n) (s : {r : ℝ // 0 < r}) :
    glNormOneSplitting (K := K) hn (centralSection K n s) = (1, s) := by
  have h : (glNormOneSplitting (K := K) hn).symm (1, s) = centralSection K n s := by
    rw [glNormOneSplitting_symm_apply, OneMemClass.coe_one, one_mul]
  rw [← h]
  exact (glNormOneSplitting (K := K) hn).apply_symm_apply _

theorem lift_coe (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) (F : normOneGL K n → ℂ) (x : normOneGL K n) :
    lift hn χ F (x : AdelicGLn.AdelicGL K n) = F x := by
  rw [lift, splitting_coe, map_one, one_mul]

theorem lift_central (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) (F : normOneGL K n → ℂ)
    (s : {r : ℝ // 0 < r}) (g : AdelicGLn.AdelicGL K n) :
    lift hn χ F (centralSection K n s * g) = χ s * lift hn χ F g := by
  rw [lift, lift, map_mul, splitting_central, Prod.fst_mul, Prod.snd_mul, one_mul, map_mul, mul_assoc]

theorem lift_rational (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) {F : normOneGL K n → ℂ}
    (hF : ∀ γ ∈ rationalGLOne K n, ∀ x, F (γ * x) = F x) (γ : GL (Fin n) K) (g : AdelicGLn.AdelicGL K n) :
    lift hn χ F (AdelicGLn.diagonal K n γ * g) = lift hn χ F g := by
  set γ₁ : normOneGL K n := ⟨AdelicGLn.diagonal K n γ, rationalGL_le_normOneGL ⟨γ, rfl⟩⟩
  have hγ₁ : γ₁ ∈ rationalGLOne K n := Subgroup.mem_subgroupOf.2 ⟨γ, rfl⟩
  have h : AdelicGLn.diagonal K n γ = (γ₁ : AdelicGLn.AdelicGL K n) := rfl
  rw [lift, lift, h, map_mul, splitting_coe, Prod.fst_mul, Prod.snd_mul, one_mul, hF γ₁ hγ₁]

theorem continuous_lift (hn : 0 < n) {χ : {r : ℝ // 0 < r} →* ℂ} (hχ : Continuous χ) {F : normOneGL K n → ℂ}
    (hF : Continuous F) : Continuous (lift (K := K) hn χ F) := by
  have he := (glNormOneSplitting (K := K) hn).continuous
  exact (hχ.comp (continuous_snd.comp he)).mul (hF.comp (continuous_fst.comp he))

theorem norm_lift_le (hn : 0 < n) {χ : {r : ℝ // 0 < r} →* ℂ} (hχ : ∀ s, ‖χ s‖ = 1) {F : normOneGL K n → ℂ}
    {C : ℝ} (hF : ∀ x, ‖F x‖ ≤ C) (g : AdelicGLn.AdelicGL K n) : ‖lift hn χ F g‖ ≤ C := by
  rw [lift, norm_mul, hχ, one_mul]
  exact hF _

/-- Alpöge's rational points are gln's. -/
lemma diagonal_eq_map (γ : GL (Fin n) K) :
    AdelicGLn.diagonal K n γ = Matrix.GeneralLinearGroup.map (algebraMap K (Ad K)) γ := rfl

/-! ## 2. Gelfand and Piatetski-Shapiro for gln -/

variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]

/-- **Gelfand and Piatetski-Shapiro on `GL_n(𝔸_K)`, in gln's words** (`n ≥ 2`, every number field; `GL₂(𝔸_ℚ)` is
`K = ℚ`, `n = 2`). For `φ ∈ L²(GL_n(K) A_G \ GL_n(𝔸_K))` cuspidal, the smoothing `f ⋆ φ` (`f = β ⋆_∞ (U-average of g)`),
extended to `GL_n(𝔸_K)` by a continuous unitary character `χ` of the split centre, is continuous, left `GL_n(K)`-invariant
and bounded: gln's fields `cont`, `inv`, `bdd` of `IsCuspForm`. -/
theorem gps (hn : 2 ≤ n) {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (χ : {r : ℝ // 0 < r} →* ℂ) (hχc : Continuous χ) (hχ : ∀ s, ‖χ s‖ = 1)
    {φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)} (hφ : φ ∈ cuspidalL2 μ) :
    ∃ Φ : G K n → ℂ,
      (∀ x : normOneGL K n, Φ (x : G K n) =
        rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x) ∧
      Continuous Φ ∧
      (∀ (γ : GL (Fin n) K) (h : G K n),
        Φ (Matrix.GeneralLinearGroup.map (algebraMap K (Ad K)) γ * h) = Φ h) ∧
      (∃ C, ∀ h, ‖Φ h‖ ≤ C) ∧
      ∀ (s : {r : ℝ // 0 < r}) (h : G K n), Φ (centralSection K n s * h) = χ s * Φ h := by
  have hn0 : 0 < n := by omega
  obtain ⟨hcont, ⟨C, hC⟩, hinv⟩ := bounded_continuous_rconv μ ν hn hβ hβc hβu U hU g hφ
  refine ⟨lift hn0 χ (rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ),
    fun x => lift_coe hn0 χ _ x, continuous_lift hn0 hχc hcont, fun γ h => ?_,
    ⟨C, norm_lift_le hn0 hχ hC⟩, fun s h => lift_central hn0 χ _ s h⟩
  rw [← diagonal_eq_map]
  exact lift_rational hn0 χ hinv γ h

end RH.CuspBridge.GPS

end

#print axioms RH.CuspBridge.GPS.gps
