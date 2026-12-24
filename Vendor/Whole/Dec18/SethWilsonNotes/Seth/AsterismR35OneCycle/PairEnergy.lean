import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairNorm

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35.Pair

noncomputable section

variable {L : ℕ} {μ ν ρ : Fin 4} {β : ℝ}

/-- Mode k of A times the entire normalized density of the adjacent face B. -/
def mode (β : ℝ) (x : LatticeSite L) (μ ν ρ : Fin 4) (k : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  Face.mode β x μ ν k U * Face.density β x ρ ν U

theorem mode_hasSum (hβ : 0 < β) (x : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig 2 L) :
    HasSum (fun k => mode β x μ ν ρ k U) (product β x μ ν ρ U) :=
  (Face.mode_hasSum hβ x μ ν U).mul_right _

theorem residual_hasSum (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (U : LatticeConfig 2 L) :
    HasSum (fun n => mode β x μ ν ρ (n + 1) U) (residual β x μ ν ρ U) := by
  have h := (hasSum_nat_add_iff' 1).mpr (mode_hasSum hβ x μ ν ρ U)
  have he : mode β x μ ν ρ 0 U = Face.density β x ρ ν U := by
    simp [mode, Face.mode, wilsonMode, chiK_zero, cHat_zero hβ]
  rw [Finset.sum_range_one, he, product] at h
  rw [residual_eq hL β x hμν hμρ, sub_mul, one_mul]
  exact h

/-- Erasing μ keeps B only at spin zero. Erasing ρ keeps the mode of A. -/
theorem erase_mode (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (k : ℕ) :
    let f := mode β x μ ν ρ k
    let c : ℝ := if k = 0 then 1 else 0
    Face.erase x μ f = (fun U => c * Face.density β x ρ ν U) ∧
    Face.erase x ρ f = Face.mode β x μ ν k ∧
    Face.erase x μ (Face.erase x ρ f) = (fun _ => c) ∧
    Face.erase x ρ (Face.erase x μ f) = (fun _ => c) := by
  have ha := (Face.erase_mode hL hβ x hμν k).1
  have hb := erase_density hL β x hρν
  have hμ : Face.erase x μ (mode β x μ ν ρ k) =
      (fun U => (if k = 0 then 1 else 0) * Face.density β x ρ ν U) := by
    funext U
    have he := congrFun ha U
    unfold Face.erase at he
    simp only [Face.erase, mode, density_update β x hμν hμρ, integral_mul_const, he]
  have hρ : Face.erase x ρ (mode β x μ ν ρ k) = Face.mode β x μ ν k := by
    funext U
    have he := congrFun hb U
    unfold Face.erase at he
    have hfix (V : SUN 2) : Face.mode β x μ ν k (linkUpdate U x ρ V) = Face.mode β x μ ν k U := by
      unfold Face.mode
      rw [plaquetteHolonomy_linkUpdate_of_notMem U V (private_link x hρν hμρ.symm)]
    simp only [Face.erase, mode, hfix, integral_const_mul, he, mul_one]
  refine ⟨hμ, hρ, ?_, ?_⟩
  · rw [hρ, ha]
  · rw [hμ]
    funext U
    have he := congrFun hb U
    unfold Face.erase at he
    simp only [Face.erase, integral_const_mul, he, mul_one]

variable [NeZero L]

/-- Four integrals of squares, each taken under the original product Haar law. -/
def slice (β : ℝ) (x : LatticeSite L) (μ ν ρ : Fin 4) (k : ℕ) : GraphSlice :=
  let f := mode β x μ ν ρ k
  ⟨Face.energy f, Face.energy (Face.erase x μ (Face.erase x ρ f)),
    Face.energy (Face.erase x ρ f), Face.energy (Face.erase x μ f)⟩

theorem energy_density (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hρν : ρ ≠ ν) :
    Face.energy (Face.density β x ρ ν) = M β :=
  integral_plaquette hL (fun V => (plaqWeight β V / Zβ β)^2)
    (((continuous_plaqWeight β).div_const _).pow 2) x hρν

/-- Factorization uses the private μ link even though the faces share (x,ν). -/
theorem energy_mode (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (k : ℕ) :
    Face.energy (mode β x μ ν ρ k) = M β * wilsonMode β k ^ 2 := by
  let a := fun V => (wilsonMode β k * chiK k V)^2
  let b := fun V => (plaqWeight β V / Zβ β)^2
  have ca : Continuous a := (continuous_const.mul (continuous_chiK k)).pow 2
  have cb : Continuous b := ((continuous_plaqWeight β).div_const _).pow 2
  have ha : (∫ V, a V ∂(sunHaar 2)) = wilsonMode β k ^ 2 :=
    (integral_plaquette hL a ca x hμν).symm.trans (Face.energy_mode hL β x hμν k)
  have e := integral_plaquette_mul hL a b ca cb x x hμν (private_link x hμν hμρ)
  rw [ha, integral_plaquette hL b cb x hρν, mul_comm] at e
  unfold Face.energy mode
  simp only [mul_pow]
  exact e

theorem slice_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (k : ℕ) :
    let c : ℝ := if k = 0 then 1 else 0
    slice β x μ ν ρ k =
      ⟨M β * wilsonMode β k ^ 2, c, wilsonMode β k ^ 2, M β * c⟩ := by
  obtain ⟨hμ, hρ, hboth, _⟩ := erase_mode hL hβ x hμν hμρ hρν k
  dsimp only [slice]
  rw [energy_mode hL β x hμν hμρ hρν, hboth, hρ, hμ, Face.energy_mode hL β x hμν k]
  by_cases hk : k = 0
  · simp only [hk, if_true, one_mul, mul_one]
    rw [energy_density hL β x hρν]
    simp [Face.energy]
  · simp [hk, Face.energy]

end

end R35.Pair
