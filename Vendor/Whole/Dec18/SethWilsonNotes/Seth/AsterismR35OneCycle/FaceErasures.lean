import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonFace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphReadings

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35.Face

noncomputable section

variable {L : ℕ} {μ ν : Fin 4} {β : ℝ}

/-- Average one link of an actual lattice configuration against probability Haar. -/
def erase (x : LatticeSite L) (ρ : Fin 4) (f : LatticeConfig 2 L → ℝ)
    (U : LatticeConfig 2 L) : ℝ :=
  ∫ V, f (linkUpdate U x ρ V) ∂(sunHaar 2)

/-- The signed component outside both one-link averages. -/
def mixed (x : LatticeSite L) (μ ν : Fin 4) (f : LatticeConfig 2 L → ℝ)
    (U : LatticeConfig 2 L) : ℝ :=
  f U - erase x μ f U - erase x ν f U + erase x μ (erase x ν f) U

def density (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  plaqWeight β (plaquetteHolonomy U x μ ν) / Zβ β

def mode (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (k : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  wilsonMode β k * chiK k (plaquetteHolonomy U x μ ν)

theorem mode_hasSum (hβ : 0 < β) (x : LatticeSite L) (μ ν : Fin 4) (U : LatticeConfig 2 L) :
    HasSum (fun k => mode β x μ ν k U) (density β x μ ν U) :=
  wilson_normalized_hasSum hβ _

private theorem erase_const (x : LatticeSite L) (ρ : Fin 4) (c : ℝ) :
    erase x ρ (fun _ => c) = fun _ => c := by
  funext U
  rw [erase, integral_const, probReal_univ, one_smul]

/-- The base μ link is the first factor. The base ν link is the inverse last factor. -/
theorem erase_plaquette (hL : 2 ≤ L) (x : LatticeSite L) (hμν : μ ≠ ν) (g : SUN 2 → ℝ) :
    erase x μ (fun U => g (plaquetteHolonomy U x μ ν)) =
      (fun _ => ∫ V, g V ∂(sunHaar 2)) ∧
    erase x ν (fun U => g (plaquetteHolonomy U x μ ν)) =
      (fun _ => ∫ V, g V ∂(sunHaar 2)) := by
  constructor
  · funext U
    simp only [erase, plaquetteHolonomy_linkUpdate_base hL U x hμν]
    exact integral_mul_right_eq_self (μ := sunHaar 2) g _
  · funext U
    let W := U x μ * U (latticeShift x μ) ν * (U (latticeShift x ν) μ)⁻¹
    have he (V : SUN 2) : plaquetteHolonomy (linkUpdate U x ν V) x μ ν = W * V⁻¹ := by
      unfold plaquetteHolonomy W
      rw [linkUpdate_same, linkUpdate_of_ne U V (by simp [Prod.ext_iff, hμν]),
        linkUpdate_of_ne U V (by simp [Prod.ext_iff, latticeShift_ne_self hL x μ]),
        linkUpdate_of_ne U V (by simp [Prod.ext_iff, hμν])]
    simp only [erase, he]
    exact (integral_inv_eq_self (fun V => g (W * V)) (sunHaar 2)).trans
      (integral_mul_left_eq_self (μ := sunHaar 2) g W)

/-- The two averages and either iteration retain the vacuum alone. -/
theorem erase_mode (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (k : ℕ) :
    let f := mode β x μ ν k
    let v : LatticeConfig 2 L → ℝ := fun _ => if k = 0 then 1 else 0
    erase x μ f = v ∧ erase x ν f = v ∧
      erase x μ (erase x ν f) = v ∧ erase x ν (erase x μ f) = v := by
  have hχ := char_orthonormal openSU2CharacterStatements k 0
  simp only [chiK_zero, mul_one] at hχ
  have he : (∫ V, wilsonMode β k * chiK k V ∂(sunHaar 2)) = if k = 0 then 1 else 0 := by
    rw [integral_const_mul, hχ]
    by_cases hk : k = 0
    · simp [hk, wilsonMode, cHat_zero hβ]
    · simp [hk]
  obtain ⟨hμ, hν⟩ := erase_plaquette hL x hμν (fun V => wilsonMode β k * chiK k V)
  rw [he] at hμ hν
  dsimp only
  exact ⟨hμ, hν, by rw [show erase x ν (mode β x μ ν k) = _ from hν, erase_const],
    by rw [show erase x μ (mode β x μ ν k) = _ from hμ, erase_const]⟩

/-- The signed mixed component of the entire normalized weight, before absolute value. -/
theorem mixed_density (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hμν : μ ≠ ν)
    (U : LatticeConfig 2 L) :
    mixed x μ ν (density β x μ ν) U = density β x μ ν U - 1 := by
  have he : (∫ V, plaqWeight β V / Zβ β ∂(sunHaar 2)) = 1 := by
    rw [integral_div]
    exact div_self (Zβ_pos β).ne'
  obtain ⟨hμ, hν⟩ := erase_plaquette hL x hμν (fun V => plaqWeight β V / Zβ β)
  rw [he] at hμ hν
  rw [mixed, show erase x μ (density β x μ ν) = _ from hμ,
    show erase x ν (density β x μ ν) = _ from hν, erase_const]
  ring

theorem mixed_abs_eq (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hμν : μ ≠ ν) :
    (fun U => |mixed x μ ν (density β x μ ν) U|) = wilsonFaceMagnitude β x μ ν := by
  funext U
  rw [mixed_density hL β x hμν]
  rfl

variable [NeZero L]

def energy (f : LatticeConfig 2 L → ℝ) : ℝ := ∫ U, f U ^ 2 ∂(latticeHaar 2 L)

/-- The total, both-erased, ν-erased and μ-erased readings use the same mode.
Erasing ν retains the μ side, and erasing μ retains the ν side. -/
def slice (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (k : ℕ) : GraphSlice :=
  let f := mode β x μ ν k
  ⟨energy f, energy (erase x μ (erase x ν f)), energy (erase x ν f), energy (erase x μ f)⟩

theorem energy_mode (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hμν : μ ≠ ν) (k : ℕ) :
    energy (mode β x μ ν k) = wilsonMode β k ^ 2 := by
  have hc : Continuous (fun V => (wilsonMode β k * chiK k V)^2) :=
    (continuous_const.mul (continuous_chiK k)).pow 2
  unfold energy mode
  rw [integral_plaquette hL _ hc x hμν]
  simp_rw [mul_pow, sq (chiK k _)]
  rw [integral_const_mul, char_orthonormal openSU2CharacterStatements]
  simp

theorem slice_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (k : ℕ) :
    slice β x μ ν k = ⟨wilsonMode β k ^ 2, if k = 0 then 1 else 0,
      if k = 0 then 1 else 0, if k = 0 then 1 else 0⟩ := by
  obtain ⟨hμ, hν, hμν', _⟩ := erase_mode hL hβ x hμν k
  have hv : energy (L := L) (fun _ => if k = 0 then 1 else 0) = if k = 0 then 1 else 0 := by
    rw [energy, integral_const, probReal_univ, one_smul]
    split <;> norm_num
  unfold slice
  dsimp only
  rw [energy_mode hL β x hμν, hμν', hν, hμ, hv]

end

end R35.Face
