import Vendor.Whole.Dec12.OpenaiErh.ConstructionE8
import Definitions.Def_RH_E8Absorption
import Definitions.Def_U64_Designs
import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots

/-!
# One E8: construction A of the code and the doubled coordinates

* `inE8Dbl_iff_isE8`, `inE8_iff_inE8Dbl`, `e8RootsDbl_eq`: the three doubled-coordinate `E8`s of the record
  (`RH.GluedGenus.InE8Dbl`, `RH.Thesis.PackingE8.InE8`, `RH.E8Absorption.IsE8`) and their root sets are one.
* `e8Dbl`: the doubled `E8` as an additive subgroup of `ℤ⁸`.
* `dot_Φ`: the Cartan coordinates `RH.E8Absorption.Φ` carry `4 E₈` to the dot product.
* **`cA_doubled`**: construction A of the rung-3 code (`RH.OpenAIERH.Tensor.cA`) is isomorphic to the doubled `E8`, the dot
  product multiplied by `2`.
* **`cA_roots`**, **`card_cA_roots`**: the vectors of `cA` of dot square `4` go to the 240 roots `e8RootsDbl`.
-/

set_option autoImplicit false

namespace RH.ColourLattice

open Matrix RH.E8Absorption

/-! ## The three doubled `E8`s -/

/-- The doubled `E8` of the glued genus is the doubled `E8` of the absorption chain.

On the path: `RH.GluedGenus.InE8Dbl` (tetracode, wall flux, designs) and `RH.E8Absorption.IsE8` (the Cartan coordinates `Φ`)
are one predicate. -/
theorem inE8Dbl_iff_isE8 (x : Fin 8 → ℤ) : RH.GluedGenus.InE8Dbl x ↔ IsE8 x := Iff.rfl

/-- The doubled `E8` of the theta series is the doubled `E8` of the glued genus.

On the path: `RH.Thesis.PackingE8.InE8` (the `E8` theta series) and `RH.GluedGenus.InE8Dbl` are one predicate. -/
theorem inE8_iff_inE8Dbl (x : Fin 8 → ℤ) : RH.Thesis.PackingE8.InE8 x ↔ RH.GluedGenus.InE8Dbl x := Iff.rfl

/-- The 240 roots of the glued genus are the 240 roots of the theta series.

On the path: `RH.GluedGenus.e8RootsDbl` and `RH.Thesis.PackingE8.e8RootsDbl` are one finite set. -/
theorem e8RootsDbl_eq : RH.GluedGenus.e8RootsDbl = RH.Thesis.PackingE8.e8RootsDbl := rfl

/-- The doubled `E8`, `{x ∈ ℤ⁸ : all xᵢ of one parity, Σ xᵢ ≡ 0 mod 4}`, as an additive subgroup. -/
def e8Dbl : AddSubgroup (Fin 8 → ℤ) where
  carrier := {x | RH.GluedGenus.InE8Dbl x}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := ha.1 i
      have h2 := hb.1 i
      simp only [Pi.add_apply]
      omega
    · have h1 := ha.2
      have h2 := hb.2
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      omega
  zero_mem' := ⟨fun i => by simp, by simp⟩
  neg_mem' := by
    intro a ha
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := ha.1 i
      simp only [Pi.neg_apply]
      omega
    · have h1 := ha.2
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      omega

theorem mem_e8Dbl {x : Fin 8 → ℤ} : x ∈ e8Dbl ↔ RH.GluedGenus.InE8Dbl x := Iff.rfl

/-! ## Construction A is the doubled `E8` -/

theorem Φ_add (a b : Fin 8 → ℤ) : Φ (a + b) = Φ a + Φ b := by
  funext i
  fin_cases i <;> simp [Φ] <;> ring

/-- The Cartan coordinates carry `4 E₈` to the dot product: `Φ c ⬝ Φ c' = 4 (c ⬝ E₈ c')`. -/
theorem dot_Φ (c c' : Fin 8 → ℤ) : Φ c ⬝ᵥ Φ c' = 4 * (c ⬝ᵥ (CartanMatrix.E₈ *ᵥ c')) := by
  simp [Φ, dotProduct, mulVec, CartanMatrix.E₈, Fin.sum_univ_succ]
  ring

/-- The Cartan coordinates as an isomorphism `ℤ⁸ ≃ e8Dbl`. -/
def phiEquiv : (Fin 8 → ℤ) ≃+ e8Dbl where
  toFun v := ⟨Φ v, Φ_isE8 v⟩
  invFun x := Ψ x
  left_inv := Ψ_Φ
  right_inv x := Subtype.ext (Φ_Ψ x.2)
  map_add' a b := Subtype.ext (Φ_add a b)

/-- **Construction A of the code is the doubled `E8`**: there is an additive isomorphism `cA ≃ e8Dbl` that multiplies the
dot product by `2`.

On the path: joins the code `E8` (`RH.OpenAIERH.Tensor.constructionA_e8`, behind `RH.AbsoluteShtuka.e8` and the Kneser
neighbours) to the doubled `E8` of `RH.GluedGenus` on which the tetracode charges and the wall's glue are read. -/
theorem cA_doubled : ∃ f : RH.OpenAIERH.Tensor.cA ≃+ e8Dbl, ∀ y y' : RH.OpenAIERH.Tensor.cA,
    ((f y : e8Dbl) : Fin 8 → ℤ) ⬝ᵥ ((f y' : e8Dbl) : Fin 8 → ℤ) = 2 * ((y : Fin 8 → ℤ) ⬝ᵥ (y' : Fin 8 → ℤ)) := by
  obtain ⟨e, he, -⟩ := RH.OpenAIERH.Tensor.constructionA_e8
  refine ⟨e.symm.trans phiEquiv, fun y y' => ?_⟩
  have h1 := he (e.symm y) (e.symm y')
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h1
  show Φ (e.symm y) ⬝ᵥ Φ (e.symm y') = _
  rw [dot_Φ, h1]
  ring

/-- **The roots of the code `E8` are the 240 roots**: under the isomorphism of `cA_doubled`, a vector of `cA` has dot square
`4` exactly when its image is in `e8RootsDbl`.

On the path: the norm-4 vectors of construction A, the code's `E8` roots, are the roots that `RH.ColourGlue.roots_states`
reads as colour states. -/
theorem cA_roots : ∃ f : RH.OpenAIERH.Tensor.cA ≃+ e8Dbl, ∀ y : RH.OpenAIERH.Tensor.cA,
    (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4 ↔ ((f y : e8Dbl) : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl := by
  obtain ⟨f, hf⟩ := cA_doubled
  refine ⟨f, fun y => ?_⟩
  rw [e8RootsDbl_eq, RH.ColourGlue.mem_e8RootsDbl]
  have h := hf y y
  have h2 : ((f y : e8Dbl) : Fin 8 → ℤ) ⬝ᵥ ((f y : e8Dbl) : Fin 8 → ℤ) = ∑ k, ((f y : e8Dbl) : Fin 8 → ℤ) k ^ 2 := by
    simp [dotProduct, sq]
  rw [h2] at h
  constructor
  · intro hy
    exact ⟨(f y).2, by rw [h, hy]; norm_num⟩
  · rintro ⟨-, h8⟩
    omega

/-- **Construction A of the code has 240 vectors of dot square `4`.**

On the path: the count `240 = 4 · 6 + 8 · 27` of the colour reading (`RH.ColourGlue`) holds for the code `E8` of
`RH.OpenAIERH.Tensor`. -/
theorem card_cA_roots :
    Nat.card {y : RH.OpenAIERH.Tensor.cA // (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4} = 240 := by
  obtain ⟨f, hf⟩ := cA_roots
  have hsub : ∀ x : Fin 8 → ℤ, x ∈ RH.GluedGenus.e8RootsDbl → x ∈ e8Dbl := fun x h => by
    rw [e8RootsDbl_eq, RH.ColourGlue.mem_e8RootsDbl] at h
    exact h.1
  let e1 : {y : RH.OpenAIERH.Tensor.cA // (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4} ≃
      {x : e8Dbl // (x : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl} :=
    Equiv.subtypeEquiv (p := fun y : RH.OpenAIERH.Tensor.cA => (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4)
      (q := fun x : e8Dbl => (x : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl) f.toEquiv fun y => hf y
  let e2 : {x : e8Dbl // (x : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl} ≃
      {x : Fin 8 → ℤ // x ∈ e8Dbl ∧ x ∈ RH.GluedGenus.e8RootsDbl} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Fin 8 → ℤ => x ∈ e8Dbl)
      (fun x : Fin 8 → ℤ => x ∈ RH.GluedGenus.e8RootsDbl)
  let e3 : {x : Fin 8 → ℤ // x ∈ e8Dbl ∧ x ∈ RH.GluedGenus.e8RootsDbl} ≃
      {x : Fin 8 → ℤ // x ∈ RH.GluedGenus.e8RootsDbl} :=
    Equiv.subtypeEquivRight fun x => ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_finsetCard, e8RootsDbl_eq,
    RH.Thesis.PackingE8.e8RootsDbl_card]

end RH.ColourLattice
