import Vendor.Whole.Dec27.CMTorus.CornerJoins

/-!
# The stabilizer of a shape is the unit group of its torus, and the corner weights are `|Aut(E)|/2`

Tom, 2026-12-27: "prove as much as you can", after the corners were wired. `RH.CMCorners.corner_weights` says
`2w = |Stab|` at the two corners and cites Deuring for "the class weight is the corner's stabilizer order": `Aut(E)` was
not in the tree. Here it is, at every shape.

* `coords_unique`: coordinates in `ℤτ + ℤ` are unique.
* **`smul_eq_self_iff`**: `g ∈ SL₂(ℤ)` fixes `τ` exactly when `(cτ + d)τ = aτ + b`: `cτ + d` multiplies the periods with
  matrix `g`.
* **`normSq_denom_of_fix`**: then `|cτ + d|² = ad − bc = 1`.
* `autSet τ`: the endomorphisms of norm one (the automorphisms of `E_τ` fixing the origin). **`stabEquivAut`**: the
  stabilizer of `τ` in `SL₂(ℤ)` is in bijection with `autSet τ`, `g ↦ cτ + d`.
* **`card_aut_I`** `= 4`, **`card_aut_ρ`** `= 6`, from Mathlib's stabilizers (`RH.CMCorners.mem_stabI`, `stabI_card`,
  `mem_stabρ`, `stabρ_card`).
* **`corner_weights_aut`**: the Brandt class weights of `RH.Exchange167` at the corners are `|Aut(E)|/2`;
  **`eichler_weights_aut`**: Eichler's elliptic terms are `H(4) = 2/|Aut(E_i)|`, `H(3) = 2/|Aut(E_ρ)|`
  (`RH.CMCorners.eichler_one_corners`).

**Triviality check.** `smul_eq_self_iff` is the Möbius formula cleared of its denominator; `normSq_denom_of_fix` is one
identity in the real and imaginary parts. The bijection is the content: an element of the modular group fixing a point is
the same thing as a symmetry of the torus of that shape, and the counts 4 and 6 come from Mathlib's stabilizer theorems, not
from a list of units.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

open scoped MatrixGroups

-- an import makes `Classical.decEq` global, and `SL(2, ℤ)` then carries a different `DecidableEq (Fin 2)` from Mathlib's
-- action on `ℍ`; the computable instances are used here
attribute [-instance] Classical.decEq Classical.propDecidable

/-- **Coordinates in `ℤτ + ℤ` are unique.** -/
theorem coords_unique {z : ℂ} (hz : z.im ≠ 0) {m n m' n' : ℤ} (h : (m : ℂ) * z + n = m' * z + n') :
    m = m' ∧ n = n' := by
  have him := congrArg Complex.im h
  simp [hz] at him
  subst him
  refine ⟨rfl, ?_⟩
  have : (n : ℂ) = n' := by linear_combination h
  exact_mod_cast this

/-- The denominator `cτ + d` of an element of `SL₂(ℤ)` does not vanish on `ℍ`. -/
theorem denom_ne_zero_SL (τ : UpperHalfPlane) (g : SL(2, ℤ)) : ((g 1 0 : ℂ) * τ + g 1 1) ≠ 0 := by
  intro h
  have hτ := (UpperHalfPlane.im_pos τ).ne'
  have him := congrArg Complex.im h
  simp [hτ] at him
  have hre := congrArg Complex.re h
  simp [him] at hre
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, him, hre] at hdet
  simp at hdet

/-- **`g` fixes `τ` exactly when `cτ + d` multiplies the periods with matrix `g`**: `(cτ + d)τ = aτ + b`. -/
theorem smul_eq_self_iff (τ : UpperHalfPlane) (g : SL(2, ℤ)) :
    g • τ = τ ↔ ((g 1 0 : ℂ) * τ + g 1 1) * τ = (g 0 0 : ℂ) * τ + g 0 1 := by
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff (denom_ne_zero_SL τ g)]
  constructor <;> intro h <;> linear_combination -h

/-- **The fixer has norm one**: if `(cτ + d)τ = aτ + b` then `|cτ + d|² = ad − bc`. -/
theorem normSq_denom_of_fix {τ : ℂ} (hτ : τ.im ≠ 0) {a b c d : ℤ} (h : ((c : ℂ) * τ + d) * τ = a * τ + b) :
    Complex.normSq ((c : ℂ) * τ + d) = a * d - b * c := by
  have hre : (c : ℝ) * (τ.re ^ 2 - τ.im ^ 2) + d * τ.re - a * τ.re - b = 0 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have him' : (2 * (c : ℝ) * τ.re + d - a) * τ.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have him : 2 * (c : ℝ) * τ.re + d - a = 0 := (mul_eq_zero.1 him').resolve_right hτ
  rw [Complex.normSq_apply]
  simp
  linear_combination (-(c : ℝ)) * hre + ((c : ℝ) * τ.re + d) * him

/-- The automorphisms of `E_τ` fixing the origin: the endomorphisms of norm one. -/
def autSet (τ : ℂ) : Set ℂ := {α | α ∈ endSet τ ∧ Complex.normSq α = 1}

/-- The fixer `cτ + d` of an element of the stabilizer. -/
def fixer (τ : UpperHalfPlane) (g : SL(2, ℤ)) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

theorem fixer_mem (τ : UpperHalfPlane) (g : SL(2, ℤ)) (hg : g • τ = τ) : fixer τ g ∈ autSet τ := by
  have hfix := (smul_eq_self_iff τ g).1 hg
  refine ⟨⟨⟨g 1 0, g 1 1, rfl⟩, ⟨g 0 0, g 0 1, hfix⟩⟩, ?_⟩
  rw [fixer, normSq_denom_of_fix (UpperHalfPlane.im_pos τ).ne' hfix]
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
  push_cast at this
  linarith

/-- The coordinates `(c, d)` of `α = cτ + d` and `(a, b)` of `ατ = aτ + b`, for `α ∈ endSet τ`. -/
def cC {τ α : ℂ} (h : α ∈ endSet τ) : ℤ := h.1.choose
def cD {τ α : ℂ} (h : α ∈ endSet τ) : ℤ := h.1.choose_spec.choose
def cA {τ α : ℂ} (h : α ∈ endSet τ) : ℤ := h.2.choose
def cB {τ α : ℂ} (h : α ∈ endSet τ) : ℤ := h.2.choose_spec.choose

theorem cCD_spec {τ α : ℂ} (h : α ∈ endSet τ) : α = (cC h : ℂ) * τ + cD h := h.1.choose_spec.choose_spec

theorem cAB_spec {τ α : ℂ} (h : α ∈ endSet τ) : α * τ = (cA h : ℂ) * τ + cB h := h.2.choose_spec.choose_spec

/-- The element of `SL₂(ℤ)` of an automorphism. -/
def toSL (τ : UpperHalfPlane) {α : ℂ} (h : α ∈ autSet τ) : SL(2, ℤ) :=
  ⟨!![cA h.1, cB h.1; cC h.1, cD h.1], by
    rw [Matrix.det_fin_two_of]
    have hfix : ((cC h.1 : ℂ) * τ + cD h.1) * τ = (cA h.1 : ℂ) * τ + cB h.1 := by
      rw [← cCD_spec h.1]; exact cAB_spec h.1
    have hn := normSq_denom_of_fix (UpperHalfPlane.im_pos τ).ne' hfix
    rw [← cCD_spec h.1] at hn
    have h2 : Complex.normSq α = 1 := h.2
    have : ((cA h.1 * cD h.1 - cB h.1 * cC h.1 : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this⟩

theorem toSL_fix (τ : UpperHalfPlane) {α : ℂ} (h : α ∈ autSet τ) : toSL τ h • τ = τ := by
  rw [smul_eq_self_iff]
  show ((cC h.1 : ℂ) * τ + cD h.1) * τ = (cA h.1 : ℂ) * τ + cB h.1
  rw [← cCD_spec h.1]
  exact cAB_spec h.1

/-- **The stabilizer of `τ` in `SL₂(ℤ)` is the group of automorphisms of `E_τ`**, `g ↦ cτ + d`. -/
def stabEquivAut (τ : UpperHalfPlane) : {g : SL(2, ℤ) // g • τ = τ} ≃ autSet τ where
  toFun g := ⟨fixer τ g.1, fixer_mem τ g.1 g.2⟩
  invFun α := ⟨toSL τ α.2, toSL_fix τ α.2⟩
  left_inv g := by
    obtain ⟨g, hg⟩ := g
    have hτ := (UpperHalfPlane.im_pos τ).ne'
    have hm : fixer τ g ∈ autSet τ := fixer_mem τ g hg
    have e1 := coords_unique hτ (cCD_spec hm.1).symm
    have hfix := (smul_eq_self_iff τ g).1 hg
    have e2 := coords_unique hτ ((cAB_spec hm.1).symm.trans hfix)
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact e2.1
    · exact e2.2
    · exact e1.1
    · exact e1.2
  right_inv α := by
    obtain ⟨α, hα⟩ := α
    apply Subtype.ext
    show ((cC hα.1 : ℂ) * τ + cD hα.1) = α
    exact (cCD_spec hα.1).symm

/-- **`|Aut(E_i)| = 4`**, from Mathlib's stabilizer of `i`. -/
theorem card_aut_I : Nat.card (autSet Complex.I) = 4 := by
  have e : Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.I = UpperHalfPlane.I} = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => RH.CMCorners.mem_stabI (g := g)),
      Nat.card_eq_fintype_card, Fintype.card_coe, RH.CMCorners.stabI_card]
  rw [Nat.card_congr (stabEquivAut UpperHalfPlane.I), UpperHalfPlane.coe_I] at e
  exact e

/-- **`|Aut(E_ρ)| = 6`**, `ρ = e^{2πi/3}`, from Mathlib's stabilizer of `ρ`. -/
theorem card_aut_ρ : Nat.card (autSet (UpperHalfPlane.ρ : ℂ)) = 6 := by
  have e : Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.ρ = UpperHalfPlane.ρ} = 6 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => RH.CMCorners.mem_stabρ (g := g)),
      Nat.card_eq_fintype_card, Fintype.card_coe, RH.CMCorners.stabρ_card]
  rw [Nat.card_congr (stabEquivAut UpperHalfPlane.ρ)] at e
  exact e

/-- **The Brandt class weights at the corners are `|Aut(E)|/2`**: `2w = |Aut(E_i)|` at class 0, `2w = |Aut(E_ρ)|` at
class 11 (`RH.CMCorners.corner_weights`, Deuring's identification of the weight with the stabilizer order now read as the
automorphism group of the CM curve). -/
theorem corner_weights_aut :
    2 * RH.Exchange167.w 0 = (Nat.card (autSet Complex.I) : ℤ) ∧
      2 * RH.Exchange167.w 11 = (Nat.card (autSet (UpperHalfPlane.ρ : ℂ)) : ℤ) := by
  rw [card_aut_I, card_aut_ρ]
  have h := RH.CMCorners.corner_weights
  rw [RH.CMCorners.stabI_card, RH.CMCorners.stabρ_card] at h
  exact_mod_cast h

/-- **Eichler's elliptic terms are `2/|Aut(E)|`**: in `Tr B(1) = 2H(0) + 2H(3) + H(4)` at 167,
`H(4) = 2/|Aut(E_i)|` and `H(3) = 2/|Aut(E_ρ)|`. -/
theorem eichler_weights_aut :
    RH.CMCorners.hurwitz167 4 = 2 / (Nat.card (autSet Complex.I) : ℚ) ∧
      RH.CMCorners.hurwitz167 3 = 2 / (Nat.card (autSet (UpperHalfPlane.ρ : ℂ)) : ℚ) := by
  obtain ⟨-, -, h4, h3⟩ := RH.CMCorners.eichler_one_corners
  obtain ⟨w0, w11⟩ := corner_weights_aut
  rw [card_aut_I] at w0 ⊢
  rw [card_aut_ρ] at w11 ⊢
  have e0 : (RH.Exchange167.w 0 : ℚ) = 2 := by
    have : RH.Exchange167.w 0 = 2 := by omega
    exact_mod_cast this
  have e11 : (RH.Exchange167.w 11 : ℚ) = 3 := by
    have : RH.Exchange167.w 11 = 3 := by omega
    exact_mod_cast this
  rw [h4, h3, e0, e11]
  norm_num

end RH.CMTorus.HodgeLocus
