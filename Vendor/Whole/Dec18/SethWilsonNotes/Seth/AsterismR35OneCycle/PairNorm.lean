import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceErasures

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35.Pair

noncomputable section

variable {L : ℕ} {β : ℝ} {μ ν ρ : Fin 4}

/-- The exact squared Haar norm of the second normalized face. -/
def M (β : ℝ) : ℝ := ∫ V, (plaqWeight β V / Zβ β) ^ 2 ∂(sunHaar 2)

theorem normalized_mean (β : ℝ) :
    (∫ V, plaqWeight β V / Zβ β ∂(sunHaar 2)) = 1 := by
  rw [integral_div]
  exact div_self (Zβ_pos β).ne'

/-- The first nontrivial character coefficient is positive, so the continuous
normalized weight is not constant. Its Haar variance is strictly positive. -/
theorem one_lt_M (hβ : 0 < β) : 1 < M β := by
  let d := fun V => plaqWeight β V / Zβ β
  have hc : Continuous d := (continuous_plaqWeight β).div_const _
  obtain ⟨V, hV⟩ : ∃ V, d V ≠ 1 := by
    by_contra! he
    have hw (V : SUN 2) : plaqWeight β V = Zβ β :=
      (div_eq_one_iff_eq (Zβ_pos β).ne').mp (he V)
    have hχ := char_orthonormal openSU2CharacterStatements 1 0
    norm_num [chiK_zero] at hχ
    have hp := aW_pos hβ 1
    simp only [aW, hw, integral_const_mul, hχ, mul_zero, lt_self_iff_false] at hp
  have hg : Continuous fun V => (d V - 1) ^ 2 := (hc.sub continuous_const).pow 2
  have hp := hg.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := sunHaar 2)
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _)
    (x := V) (pow_ne_zero 2 (sub_ne_zero.mpr hV))
  have he (V : SUN 2) : (d V - 1) ^ 2 = (d V ^ 2 - 2 * d V) + 1 := by ring
  have hi : Integrable (fun V => d V ^ 2) (sunHaar 2) := integrable_sunHaar (hc.pow 2)
  have hj := (integrable_sunHaar hc).const_mul (2 : ℝ)
  simp_rw [he] at hp
  erw [integral_add (hi.sub hj) (integrable_const _), integral_sub hi hj,
    integral_const_mul, integral_const, probReal_univ, one_smul,
    show (∫ V, d V ∂(sunHaar 2)) = 1 from normalized_mean β] at hp
  change 1 < ∫ V, d V ^ 2 ∂(sunHaar 2)
  linarith only [hp]

/-- The plaquettes (μ,ν) and (ρ,ν) share a ν link at x. Their μ and ρ links are private. -/
theorem private_link (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) :
    (x, μ) ∉ plaqLinks x ρ ν := by
  simp [plaqLinks, Prod.ext_iff, hμν, hμρ]

theorem density_update (β : ℝ) (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ)
    (U : LatticeConfig 2 L) (V : SUN 2) :
    Face.density β x ρ ν (linkUpdate U x μ V) = Face.density β x ρ ν U := by
  unfold Face.density
  rw [plaquetteHolonomy_linkUpdate_of_notMem U V (private_link x hμν hμρ)]

theorem erase_density (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hμν : μ ≠ ν) :
    Face.erase x μ (Face.density β x μ ν) = fun _ => 1 := by
  have h := (Face.erase_plaquette hL x hμν (fun V => plaqWeight β V / Zβ β)).1
  rw [normalized_mean] at h
  exact h

def product (β : ℝ) (x : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  Face.density β x μ ν U * Face.density β x ρ ν U

/-- Subtract spin zero on A while retaining all of B. -/
def residual (β : ℝ) (x : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  product β x μ ν ρ U - Face.erase x μ (product β x μ ν ρ) U

theorem residual_eq (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (U : LatticeConfig 2 L) :
    residual β x μ ν ρ U = (Face.density β x μ ν U - 1) * Face.density β x ρ ν U := by
  have he := congrFun (erase_density hL β x hμν) U
  unfold Face.erase at he
  simp only [residual, product, Face.erase, density_update β x hμν hμρ,
    integral_mul_const, he, sub_mul]

/-- The inner square mean always uses a fresh Haar value of the private ρ link. -/
def mixedNorm (β : ℝ) (x : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  Real.sqrt (Face.erase x ρ (fun W => residual β x μ ν ρ W ^ 2) U)

theorem mixedNorm_eq (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (U : LatticeConfig 2 L) :
    mixedNorm β x μ ν ρ U = Real.sqrt (M β) * wilsonFaceMagnitude β x μ ν U := by
  have he : Face.erase x ρ (fun W => Face.density β x ρ ν W ^ 2) U = M β :=
    congrFun (Face.erase_plaquette hL x hρν (fun V => (plaqWeight β V / Zβ β)^2)).1 U
  unfold Face.erase at he
  simp only [mixedNorm, Face.erase, residual_eq hL β x hμν hμρ,
    density_update β x hρν hμρ.symm, mul_pow, integral_const_mul, he]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]
  rfl

end

end R35.Pair
