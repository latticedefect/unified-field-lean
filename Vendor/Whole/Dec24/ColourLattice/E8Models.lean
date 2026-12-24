import Vendor.Whole.Dec12.OpenaiErh.ConstructionE8
import Definitions.Def_RH_E8Absorption
import Definitions.Def_U64_Designs
import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8Jitterbug

/-!
# One E8: construction A of the code and the doubled coordinates

* `inE8Dbl_iff_isE8`, `inE8_iff_inE8Dbl`, `e8RootsDbl_eq`, `mem_e8Int_iff`: the three doubled-coordinate `E8`s of the
  record (`RH.GluedGenus.InE8Dbl`, `RH.Thesis.PackingE8.InE8`, `RH.E8Absorption.IsE8`), their root sets, and the subgroup
  `RH.E8Jitterbug.e8Int` of the Kneser steps are one.
* `dot_Φ`: the Cartan coordinates `RH.E8Absorption.Φ` carry `4 E₈` to the dot product.
* **`cAEquiv`**, **`cAEquiv_dot`**, **`cA_roots`**, **`cA_doubled`**: construction A of the rung-3 code
  (`RH.OpenAIERH.Tensor.cA`) is isomorphic to `e8Int`, the dot product multiplied by `2`, its vectors of dot square `4`
  going to the 240 roots `e8RootsDbl`; **`card_cA_roots`** counts them.
* **`e8Iso`**, **`quarterDot_e8Iso`**, **`map_e8_eq_e8Q`**: over `ℚ`, a linear isometry `(ℚ⁸, ½ x · y) ≃ (ℚ⁸, ¼ x · y)`
  carrying `RH.AbsoluteShtuka.e8` onto `RH.E8Jitterbug.e8Q`.
* **`kneserMap`**, **`kneserMap_L'`**: a Kneser datum carried along a linear isometry, with its neighbour.
* **`e8Kneser_roots`**: the roots of the neighbour of `RH.AbsoluteShtuka.e8Kneser p` at an odd prime are, through
  `e8Iso`, the `oldRoots` and `newRoots / p` of `RH.E8Jitterbug.neighbour_roots`.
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

/-- A vector lies in the doubled `E8` subgroup `RH.E8Jitterbug.e8Int` exactly when it satisfies `RH.GluedGenus.InE8Dbl`.

On the path: the subgroup of the Kneser steps (`RH.E8Jitterbug.e8Q = e8Int.map castVec` in `neighbour_roots`) is the
doubled `E8` of the glued genus. -/
theorem mem_e8Int_iff {x : Fin 8 → ℤ} : x ∈ RH.E8Jitterbug.e8Int ↔ RH.GluedGenus.InE8Dbl x := Iff.rfl

/-! ## Construction A is the doubled `E8` -/

theorem Φ_add (a b : Fin 8 → ℤ) : Φ (a + b) = Φ a + Φ b := by
  funext i
  fin_cases i <;> simp [Φ] <;> ring

/-- The Cartan coordinates carry `4 E₈` to the dot product: `Φ c ⬝ Φ c' = 4 (c ⬝ E₈ c')`. -/
theorem dot_Φ (c c' : Fin 8 → ℤ) : Φ c ⬝ᵥ Φ c' = 4 * (c ⬝ᵥ (CartanMatrix.E₈ *ᵥ c')) := by
  simp [Φ, dotProduct, mulVec, CartanMatrix.E₈, Fin.sum_univ_succ]
  ring

/-- The Cartan coordinates as an isomorphism `ℤ⁸ ≃ e8Int`. -/
def phiEquiv : (Fin 8 → ℤ) ≃+ RH.E8Jitterbug.e8Int where
  toFun v := ⟨Φ v, Φ_isE8 v⟩
  invFun x := Ψ x
  left_inv := Ψ_Φ
  right_inv x := Subtype.ext (Φ_Ψ x.2)
  map_add' a b := Subtype.ext (Φ_add a b)

/-- The isomorphism `cA ≃ e8Int`: the inverse of the isometry of `RH.OpenAIERH.Tensor.constructionA_e8`, then `Φ`. -/
noncomputable def cAEquiv : RH.OpenAIERH.Tensor.cA ≃+ RH.E8Jitterbug.e8Int :=
  (Classical.choose RH.OpenAIERH.Tensor.constructionA_e8).symm.trans phiEquiv

/-- `cAEquiv` multiplies the dot product by `2`.

On the path: joins the code `E8` (`RH.OpenAIERH.Tensor.constructionA_e8`, behind `RH.AbsoluteShtuka.e8` and the Kneser
neighbours) to the doubled `E8` `RH.E8Jitterbug.e8Int` on which the tetracode charges and the wall's glue are read. -/
theorem cAEquiv_dot (y y' : RH.OpenAIERH.Tensor.cA) :
    ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) ⬝ᵥ ((cAEquiv y' : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) =
      2 * ((y : Fin 8 → ℤ) ⬝ᵥ (y' : Fin 8 → ℤ)) := by
  have he := (Classical.choose_spec RH.OpenAIERH.Tensor.constructionA_e8).1
  set e := Classical.choose RH.OpenAIERH.Tensor.constructionA_e8
  have h1 := he (e.symm y) (e.symm y')
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h1
  show Φ (e.symm y) ⬝ᵥ Φ (e.symm y') = _
  rw [dot_Φ, h1]
  ring

/-- **The roots of the code `E8` are the 240 roots**: a vector of `cA` has dot square `4` exactly when its image under
`cAEquiv` is in `e8RootsDbl`.

On the path: the norm-4 vectors of construction A, the code's `E8` roots, are the roots that `RH.ColourGlue.roots_states`
reads as colour states. -/
theorem cA_roots (y : RH.OpenAIERH.Tensor.cA) :
    (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4 ↔
      ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl := by
  rw [e8RootsDbl_eq, RH.ColourGlue.mem_e8RootsDbl]
  have h := cAEquiv_dot y y
  have h2 : ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) ⬝ᵥ ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) =
      ∑ k, ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) k ^ 2 := by
    simp [dotProduct, sq]
  rw [h2] at h
  constructor
  · intro hy
    exact ⟨(cAEquiv y).2, by rw [h, hy]; norm_num⟩
  · rintro ⟨-, h8⟩
    omega

/-- **Construction A of the code is the doubled `E8`**: one additive isomorphism `cA ≃ e8Int` multiplies the dot product
by `2` and carries the vectors of dot square `4` onto the 240 roots `e8RootsDbl`.

On the path: joins the code `E8` (`RH.OpenAIERH.Tensor.constructionA_e8`, behind `RH.AbsoluteShtuka.e8` and the Kneser
neighbours) to the doubled `E8` `RH.E8Jitterbug.e8Int` of the glued genus, roots to roots. -/
theorem cA_doubled : ∃ f : RH.OpenAIERH.Tensor.cA ≃+ RH.E8Jitterbug.e8Int,
    (∀ y y' : RH.OpenAIERH.Tensor.cA,
      ((f y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) ⬝ᵥ ((f y' : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) =
        2 * ((y : Fin 8 → ℤ) ⬝ᵥ (y' : Fin 8 → ℤ))) ∧
    ∀ y : RH.OpenAIERH.Tensor.cA,
      (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4 ↔
        ((f y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl :=
  ⟨cAEquiv, cAEquiv_dot, cA_roots⟩

/-- **Construction A of the code has 240 vectors of dot square `4`.**

On the path: the count `240 = 4 · 6 + 8 · 27` of the colour reading (`RH.ColourGlue`) holds for the code `E8` of
`RH.OpenAIERH.Tensor`. -/
theorem card_cA_roots :
    Nat.card {y : RH.OpenAIERH.Tensor.cA // (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4} = 240 := by
  have hsub : ∀ x : Fin 8 → ℤ, x ∈ RH.GluedGenus.e8RootsDbl → x ∈ RH.E8Jitterbug.e8Int := fun x h => by
    rw [e8RootsDbl_eq, RH.ColourGlue.mem_e8RootsDbl] at h
    exact h.1
  let e1 : {y : RH.OpenAIERH.Tensor.cA // (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4} ≃
      {x : RH.E8Jitterbug.e8Int // (x : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl} :=
    Equiv.subtypeEquiv (p := fun y : RH.OpenAIERH.Tensor.cA => (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4)
      (q := fun x : RH.E8Jitterbug.e8Int => (x : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl) cAEquiv.toEquiv
      fun y => cA_roots y
  let e2 : {x : RH.E8Jitterbug.e8Int // (x : Fin 8 → ℤ) ∈ RH.GluedGenus.e8RootsDbl} ≃
      {x : Fin 8 → ℤ // x ∈ RH.E8Jitterbug.e8Int ∧ x ∈ RH.GluedGenus.e8RootsDbl} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Fin 8 → ℤ => x ∈ RH.E8Jitterbug.e8Int)
      (fun x : Fin 8 → ℤ => x ∈ RH.GluedGenus.e8RootsDbl)
  let e3 : {x : Fin 8 → ℤ // x ∈ RH.E8Jitterbug.e8Int ∧ x ∈ RH.GluedGenus.e8RootsDbl} ≃
      {x : Fin 8 → ℤ // x ∈ RH.GluedGenus.e8RootsDbl} :=
    Equiv.subtypeEquivRight fun x => ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_finsetCard, e8RootsDbl_eq,
    RH.Thesis.PackingE8.e8RootsDbl_card]

/-! ## The two rational `E8`s: `RH.AbsoluteShtuka.e8` with `½ x · y` and `RH.E8Jitterbug.e8Q` with `¼ x · y` -/

section Rational

open RH.AbsoluteShtuka (castVec halfDot)

/-- `u ↦ 2u`, from `ℤ⁸` into `cA`. -/
def twoInto : (Fin 8 → ℤ) →+ RH.OpenAIERH.Tensor.cA where
  toFun u := ⟨(2 : ℤ) • u, RH.AbsoluteShtuka.two_smul_mem_cA u⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' a b := Subtype.ext (smul_add _ a b)

/-- `u ↦ cAEquiv (2u)`, an additive map `ℤ⁸ → ℤ⁸`. -/
noncomputable def twoMap : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) :=
  RH.E8Jitterbug.e8Int.subtype.comp ((cAEquiv : RH.OpenAIERH.Tensor.cA →+ RH.E8Jitterbug.e8Int).comp twoInto)

theorem twoMap_apply (u : Fin 8 → ℤ) :
    twoMap u = ((cAEquiv (twoInto u) : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) := rfl

theorem twoMap_dot (u u' : Fin 8 → ℤ) : twoMap u ⬝ᵥ twoMap u' = 8 * (u ⬝ᵥ u') := by
  rw [twoMap_apply, twoMap_apply, cAEquiv_dot]
  show 2 * (((2 : ℤ) • u) ⬝ᵥ ((2 : ℤ) • u')) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem twoMap_of_mem (y : RH.OpenAIERH.Tensor.cA) :
    twoMap (y : Fin 8 → ℤ) = (2 : ℤ) • ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) := by
  have h : twoInto (y : Fin 8 → ℤ) = (2 : ℤ) • y := Subtype.ext rfl
  rw [twoMap_apply, h, map_zsmul]
  rfl

theorem twoMap_eq_sum (u : Fin 8 → ℤ) : twoMap u = ∑ i, u i • twoMap (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (u i) : Fin 8 → ℤ) = u i • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  rw [this, map_zsmul]

/-- The columns of `e8Iso`: `½ cAEquiv (2 eᵢ)`. -/
noncomputable def isoCol (i : Fin 8) : Fin 8 → ℚ := (1 / 2 : ℚ) • castVec 8 (twoMap (Pi.single i 1))

/-- The `ℚ`-linear map with columns `isoCol`. -/
noncomputable def isoLin : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) := Fintype.linearCombination ℚ isoCol

theorem isoLin_castVec_int (u : Fin 8 → ℤ) : isoLin (castVec 8 u) = (1 / 2 : ℚ) • castVec 8 (twoMap u) := by
  rw [twoMap_eq_sum u]
  funext j
  simp only [isoLin, Fintype.linearCombination_apply, isoCol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_zsmul, RH.E8Jitterbug.castVec_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul]
  ring

theorem quarterDot_isoLin_int (u u' : Fin 8 → ℤ) :
    RH.E8Jitterbug.quarterDot (isoLin (castVec 8 u)) (isoLin (castVec 8 u')) = halfDot 8 (castVec 8 u) (castVec 8 u') := by
  rw [isoLin_castVec_int, isoLin_castVec_int, RH.E8Jitterbug.quarterDot_apply, smul_dotProduct, dotProduct_smul,
    RH.AbsoluteShtuka.castVec_dot, twoMap_dot, RH.AbsoluteShtuka.halfDot_castVec, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem castVec_single (i : Fin 8) : castVec 8 (Pi.single i 1) = Pi.single i (1 : ℚ) := by
  funext j
  rw [RH.E8Jitterbug.castVec_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `isoLin` carries `½ x · y` to `¼ x · y`. -/
theorem quarterDot_isoLin (x x' : Fin 8 → ℚ) :
    RH.E8Jitterbug.quarterDot (isoLin x) (isoLin x') = halfDot 8 x x' := by
  have hB : RH.E8Jitterbug.quarterDot.compl₁₂ isoLin isoLin = halfDot 8 := by
    refine LinearMap.ext_basis (Pi.basisFun ℚ (Fin 8)) (Pi.basisFun ℚ (Fin 8)) fun i j => ?_
    rw [LinearMap.compl₁₂_apply, Pi.basisFun_apply, Pi.basisFun_apply, ← castVec_single, ← castVec_single]
    exact quarterDot_isoLin_int _ _
  have := LinearMap.congr_fun₂ hB x x'
  rwa [LinearMap.compl₁₂_apply] at this

theorem isoLin_injective : Function.Injective isoLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := quarterDot_isoLin x x
  rw [hx, map_zero, RH.AbsoluteShtuka.halfDot_apply] at h
  exact dotProduct_self_eq_zero.mp (by linarith)

/-- **The isometry of the two rational `E8`s**: a `ℚ`-linear automorphism of `ℚ⁸` with `isoLin` as its map. -/
noncomputable def e8Iso : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ) := LinearEquiv.ofInjectiveEndo isoLin isoLin_injective

theorem e8Iso_apply (x : Fin 8 → ℚ) : e8Iso x = isoLin x := rfl

/-- `e8Iso` carries `½ x · y` to `¼ x · y`.

On the path: the form `RH.AbsoluteShtuka.halfDot 8` of the absolute shtuka's `E8` and the form `RH.E8Jitterbug.quarterDot`
of the jitterbug's `E8` are one form under `e8Iso`. -/
theorem quarterDot_e8Iso (x x' : Fin 8 → ℚ) : RH.E8Jitterbug.quarterDot (e8Iso x) (e8Iso x') = halfDot 8 x x' :=
  quarterDot_isoLin x x'

/-- On `cA`, `e8Iso` is `cAEquiv`: `e8Iso (castVec y) = castVec (cAEquiv y)`. -/
theorem e8Iso_castVec (y : RH.OpenAIERH.Tensor.cA) :
    e8Iso (castVec 8 (y : Fin 8 → ℤ)) = castVec 8 ((cAEquiv y : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ) := by
  rw [e8Iso_apply, isoLin_castVec_int, twoMap_of_mem, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  norm_num

/-- **The absolute shtuka's `E8` is the jitterbug's `E8`**: `e8Iso` carries `RH.AbsoluteShtuka.e8 = cA.map castVec` onto
`RH.E8Jitterbug.e8Q = e8Int.map castVec`.

On the path: joins the lattice of `RH.AbsoluteShtuka.e8Kneser` (the Kneser step behind `e8Shtuka`) to the lattice on which
`RH.E8Jitterbug.neighbour_roots` and `jitter_eq` read the Hecke operator `T(p²)`. -/
theorem map_e8_eq_e8Q :
    RH.AbsoluteShtuka.e8.map (e8Iso : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) = RH.E8Jitterbug.e8Q := by
  ext x
  simp only [AddSubgroup.mem_map, RH.AbsoluteShtuka.e8, RH.E8Jitterbug.e8Q]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, (cAEquiv ⟨y, hy⟩).2, (e8Iso_castVec ⟨y, hy⟩).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨castVec 8 ((cAEquiv.symm ⟨z, hz⟩ : RH.OpenAIERH.Tensor.cA) : Fin 8 → ℤ),
      ⟨_, (cAEquiv.symm ⟨z, hz⟩).2, rfl⟩, ?_⟩
    show e8Iso _ = _
    rw [e8Iso_castVec, AddEquiv.apply_symm_apply]

end Rational

/-! ## Kneser data along an isometry -/

section Transport

open RH.AbsoluteShtuka

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {B : LinearMap.BilinForm ℚ V} {B' : LinearMap.BilinForm ℚ W}

/-- A Kneser datum for `B` carried along a linear isometry `g : (V, B) ≃ (W, B')`: the lattice `g L`, the prime `p`, and
the vectors `g v`, `g y`. -/
def kneserMap (g : V ≃ₗ[ℚ] W) (hg : ∀ x x', B' (g x) (g x') = B x x') (K : KneserData B) : KneserData B' where
  L := K.L.map (g : V →+ W)
  p := K.p
  hp := K.hp
  v := g K.v
  y := g K.y
  hv := AddSubgroup.mem_map_of_mem _ K.hv
  hy := AddSubgroup.mem_map_of_mem _ K.hy
  hyv := (hg K.y K.v).trans K.hyv
  hvv := by
    obtain ⟨z, hz⟩ := K.hvv
    exact ⟨z, (hg K.v K.v).trans hz⟩
  symm x x' := by
    obtain ⟨a, rfl⟩ := g.surjective x
    obtain ⟨b, rfl⟩ := g.surjective x'
    rw [hg, hg]
    exact K.symm a b
  integral := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨z, hz⟩ := K.integral a ha b hb
    exact ⟨z, (hg a b).trans hz⟩
  even := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, hz⟩ := K.even a ha
    exact ⟨z, (hg a a).trans hz⟩

theorem kneserMap_L (g : V ≃ₗ[ℚ] W) (hg : ∀ x x', B' (g x) (g x') = B x x') (K : KneserData B) :
    (kneserMap g hg K).L = K.L.map (g : V →+ W) := rfl

theorem kneserMap_v (g : V ≃ₗ[ℚ] W) (hg : ∀ x x', B' (g x) (g x') = B x x') (K : KneserData B) :
    (kneserMap g hg K).v = g K.v := rfl

/-- **The neighbour of a carried Kneser datum is the carried neighbour**: `(g K).L' = g (K.L')`.

On the path: the Kneser step commutes with isometries, so a statement about the neighbours of one model of a lattice
holds for every isometric model. -/
theorem kneserMap_L' (g : V ≃ₗ[ℚ] W) (hg : ∀ x x', B' (g x) (g x') = B x x') (K : KneserData B) :
    (kneserMap g hg K).L' = K.L'.map (g : V →+ W) := by
  simp only [KneserData.L', kneserL', AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
  congr 1
  · ext x
    simp only [kneserM, AddSubgroup.mem_map, AddSubgroup.mem_mk]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, z, hz⟩
      exact ⟨a, ⟨ha, z, (hg a K.v).symm.trans hz⟩, rfl⟩
    · rintro ⟨a, ⟨ha, z, hz⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, z, (hg a K.v).trans hz⟩
  · show AddSubgroup.zmultiples ((K.p : ℚ)⁻¹ • g K.v) = AddSubgroup.zmultiples (g ((K.p : ℚ)⁻¹ • K.v))
    rw [map_smul]

end Transport

/-! ## The roots of the absolute shtuka's Kneser neighbour -/

section Roots

open RH.AbsoluteShtuka (castVec halfDot)

/-- The absolute shtuka's Kneser step of `E8` at `p`, carried by `e8Iso` to the doubled coordinates. -/
noncomputable def e8KneserQ (p : ℕ) (hp : p.Prime) : RH.AbsoluteShtuka.KneserData RH.E8Jitterbug.quarterDot :=
  kneserMap e8Iso quarterDot_e8Iso (RH.AbsoluteShtuka.e8Kneser p hp)

theorem e8KneserQ_L (p : ℕ) (hp : p.Prime) : (e8KneserQ p hp).L = RH.E8Jitterbug.e8Q := map_e8_eq_e8Q

/-- The vector `v₀` of the absolute shtuka's Kneser step at `p` in doubled coordinates: `cAEquiv (e8V p)`. -/
noncomputable def e8V0 (p : ℕ) : Fin 8 → ℤ :=
  ((cAEquiv ⟨RH.AbsoluteShtuka.e8V p, RH.AbsoluteShtuka.e8V_mem p⟩ : RH.E8Jitterbug.e8Int) : Fin 8 → ℤ)

theorem e8KneserQ_v (p : ℕ) (hp : p.Prime) : (e8KneserQ p hp).v = castVec 8 (e8V0 p) :=
  e8Iso_castVec ⟨RH.AbsoluteShtuka.e8V p, RH.AbsoluteShtuka.e8V_mem p⟩

/-- **The roots of the absolute shtuka's Kneser neighbour are the jitterbug's roots.** At an odd prime `p`, a vector `w`
with `½ w · w = 2` lies in the neighbour `L'` of `RH.AbsoluteShtuka.e8Kneser p` exactly when `e8Iso w` is a root `r` of
`E8` with `r ⊥ v₀` mod `p` (`oldRoots`), or `e8Iso w = z / p` with `z ∈ newRoots`, where `v₀ = e8V0 p`.

On the path: joins the Kneser step behind `RH.AbsoluteShtuka.e8Shtuka` to `RH.E8Jitterbug.neighbour_roots`, whose old and
new roots carry the harmonic weights that `jitter_eq` sums to the Hecke operator `T(p²)` on `Δ`. -/
theorem e8Kneser_roots {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {w : Fin 8 → ℚ} (hw : halfDot 8 w w = 2) :
    w ∈ (RH.AbsoluteShtuka.e8Kneser p Fact.out).L' ↔
      (∃ r ∈ RH.E8Jitterbug.oldRoots (RH.E8Jitterbug.red p (e8V0 p)), e8Iso w = castVec 8 r) ∨
      (∃ z ∈ RH.E8Jitterbug.newRoots (RH.E8Jitterbug.red p (e8V0 p)), e8Iso w = (p : ℚ)⁻¹ • castVec 8 z) := by
  have hmem : w ∈ (RH.AbsoluteShtuka.e8Kneser p Fact.out).L' ↔ e8Iso w ∈ (e8KneserQ p Fact.out).L' := by
    rw [e8KneserQ, kneserMap_L']
    exact (AddSubgroup.mem_map_iff_mem (f := (e8Iso : (Fin 8 → ℚ) →+ (Fin 8 → ℚ))) e8Iso.injective).symm
  rw [hmem]
  exact RH.E8Jitterbug.neighbour_roots hp2 (e8KneserQ p Fact.out) (e8KneserQ_L p Fact.out) rfl
    (e8KneserQ_v p Fact.out) ((quarterDot_e8Iso w w).trans hw)

end Roots

end RH.ColourLattice
