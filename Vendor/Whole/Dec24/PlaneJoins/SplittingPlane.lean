import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.EichlerPlane
import Lib.Weil.MixedModel.AdaptedSplitting
import Lib.General.LinearAlgebra.ExtendColumns

/-!
# The plane of a Kneser step is a hyperbolic splitting of grh-compact

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree".

`RH.D16Rung.kneser_plane` carries a Kneser neighbour `L' ⊕ U` onto `L ⊕ U` by
`nbrIso = shearE (v/p) ∘ boostU p ∘ shearF y`. grh-compact (`Ports/GrhCompact`) splits hermitian spaces into hyperbolic
planes plus a complement (`Space.Splitting`, `hypSum`, `removePlanes`, `Space.witt`). This file puts the step into
their language: as matrices over `ℚ`, after base change to any star ring in which `ℚ` is fixed, as an element of their
unitary group `U`, and as a second splitting of `hypSum Unit V` over the same `V`.

* `spMat`, `spMat_mulVec`, `spMat_comp`, `spMat_isom`: a linear map of `V ⊕ U = (n → ℚ) × ℚ × ℚ` as a matrix on
  `n ⊕ Fin 2`, and an isometry of `formU (frm J)` gives `Mᵀ * Jp J * M = Jp J`.
* `spShearE`, `spShearF`, `spBoost`, `spStep`: the three moves and the step as matrices; `spStep_eq`: the step matrix is
  the product of the three; `*_mulVec`, `*_isom`: what they do to `tov X`, and that each keeps `Jp J`.
* `spShearE_eichler`: the shear matrix is grh-compact's `eichlerMap` (from `RH.PlaneJoins.shear_eichler`);
  `spShearE_unitary`: grh-compact's `exists_unitary_eq_eichlerMap` gives it as an element of `U (Jp J)`.
* `spJp_hyperbolicGram`: `Jp J` reindexed is grh-compact's `hyperbolicGram Unit J` (one plane round `J`).
* `spMap_unitary`, `spStep_U`: for a ring hom `c : ℚ →+* E` into a commutative star ring with `star (c q) = c q` (every
  field of characteristic zero with a star ring structure, `spRat_star`, so every CM field), the step is unitary for
  the base-changed form and is an element of `U ((Jp J).map c)`.
* `spHypSum_J`: for a grh-compact `Space V` whose matrix is `J.map c`, `(hypSum Unit V).J` is `(Jp J).map c` reindexed.
* `spMove`, `spStepSplitting`: a splitting moved by an isometry is a splitting over the same complement; the step moves
  grh-compact's own `removePlanes Unit V` (whose `l, k` are the two null vectors and `i` the basis of `V`) to a second
  splitting of `hypSum Unit V` over `V`.
* `spWitt_splittings`: any two splittings of one space over one complement differ by an element of `U` (grh-compact's
  `Space.witt` applied to their frames).
* `spStep_lattice`: the step matrix carries the frame lattice of the neighbour, `tov '' (L' ⊕ U)`, onto that of the
  lattice, `tov '' (L ⊕ U)` (`RH.D16Rung.map_nbrIso`).

Why it is here: the report "no statement carries `plusU` to grh-compact's splittings" is answered by these joins. What
the search found (statements read): `Space J x` has `J : Matrix n n E`, `x : GL n (𝔸 E)` with
`x.1ᴴ * J.map toAdele * x.1 = stdForm E s` (signs at infinity, the identity at the finite places), over `[CMType E]`;
`Space.Splitting` asks only the Gram identities and the rank count, no integrality; integrality is the separate
class `IsBaseAdapted` (`IsOrthoIntegral` of the adelic frame). The tree's instance is `CMType (P.E s)` in
`Ports/GrhCompact/New/Data/Different.lean`. No base-change map from a rational form was in the tree; `spMap_unitary`
and `spHypSum_J` are it.

Not here: an adelic point for `(Jp J).map c` (a `Space` needs signs and a point; `spHypSum_J` takes `V` as given);
`IsBaseAdapted` for `spStepSplitting` (the step has `1/p` entries, so it is not integral at `p`); the Siegel–Weil and
exchange statements (`siegel_weil` needs a `CompleteSplitting`, the exchange theorems an `IsBaseAdapted` splitting).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka

section Mat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `tov` as a linear map. -/
def spTovL : ((n → ℚ) × ℚ × ℚ) →ₗ[ℚ] (n ⊕ Fin 2 → ℚ) where
  toFun := tov
  map_add' X Y := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  map_smul' c X := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl

/-- Its inverse. -/
def spFromv (u : n ⊕ Fin 2 → ℚ) : (n → ℚ) × ℚ × ℚ := (fun i => u (Sum.inl i), u (Sum.inr 0), u (Sum.inr 1))

/-- The inverse as a linear map. -/
def spFromvL : (n ⊕ Fin 2 → ℚ) →ₗ[ℚ] ((n → ℚ) × ℚ × ℚ) where
  toFun := spFromv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spTov_fromv (u : n ⊕ Fin 2 → ℚ) : tov (spFromv u) = u := by
  funext i
  rcases i with i | i
  · rfl
  · fin_cases i <;> rfl

theorem spFromv_tov (X : (n → ℚ) × ℚ × ℚ) : spFromv (tov X) = X := rfl

/-- A linear map of `V ⊕ U` as a matrix on `n ⊕ Fin 2`. -/
def spMat (f : ((n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((n → ℚ) × ℚ × ℚ)) : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ :=
  LinearMap.toMatrix' (spTovL ∘ₗ f ∘ₗ spFromvL)

theorem spMat_mulVec (f : ((n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((n → ℚ) × ℚ × ℚ)) (X : (n → ℚ) × ℚ × ℚ) :
    spMat f *ᵥ tov X = tov (f X) := by
  rw [spMat, LinearMap.toMatrix'_mulVec]
  rfl

theorem spMat_ext {A B : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ} (h : ∀ X, A *ᵥ tov X = B *ᵥ tov X) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have := h (spFromv (Pi.single i 1))
  rwa [spTov_fromv] at this

theorem spMat_comp (f g : ((n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((n → ℚ) × ℚ × ℚ)) : spMat (f ∘ₗ g) = spMat f * spMat g :=
  spMat_ext fun X => by rw [← mulVec_mulVec, spMat_mulVec, spMat_mulVec, spMat_mulVec]; rfl

/-- Two matrices with the same bilinear values on all `tov X`, `tov Y` are equal. -/
theorem spBil_ext {A B : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ}
    (h : ∀ X Y, tov X ⬝ᵥ (A *ᵥ tov Y) = tov X ⬝ᵥ (B *ᵥ tov Y)) : A = B := by
  apply spMat_ext
  intro Y
  funext i
  have := h (spFromv (Pi.single i 1)) Y
  rw [spTov_fromv, single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  exact this

/-- **An isometry of `formU (frm J)` is a matrix keeping `Jp J`.** -/
theorem spMat_isom (J : Matrix n n ℚ) (f : ((n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((n → ℚ) × ℚ × ℚ))
    (hf : ∀ X Y, formU (frm J) (f X) (f Y) = formU (frm J) X Y) : (spMat f)ᵀ * Jp J * spMat f = Jp J := by
  apply spBil_ext
  intro X Y
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    spMat_mulVec, spMat_mulVec, Jp_form, Jp_form, hf]

/-- The shear along `e` as a matrix. -/
def spShearE (J : Matrix n n ℚ) (w : n → ℚ) := spMat (shearE (frm J) w)
/-- The shear along `f` as a matrix. -/
def spShearF (J : Matrix n n ℚ) (u : n → ℚ) := spMat (shearF (frm J) u)
/-- The boost as a matrix. -/
def spBoost (n : Type*) [Fintype n] [DecidableEq n] (c : ℚ) := spMat (boostU (V := n → ℚ) c)
/-- The step of the neighbour walk as a matrix. -/
def spStep (J : Matrix n n ℚ) (p : ℚ) (v y : n → ℚ) := spMat (nbrIso (frm J) p v y)

theorem spShearE_mulVec (J : Matrix n n ℚ) (w : n → ℚ) (X) : spShearE J w *ᵥ tov X = tov (shearE (frm J) w X) :=
  spMat_mulVec _ X
theorem spShearF_mulVec (J : Matrix n n ℚ) (u : n → ℚ) (X) : spShearF J u *ᵥ tov X = tov (shearF (frm J) u X) :=
  spMat_mulVec _ X
theorem spBoost_mulVec (c : ℚ) (X : (n → ℚ) × ℚ × ℚ) : spBoost n c *ᵥ tov X = tov (boostU c X) :=
  spMat_mulVec _ X
theorem spStep_mulVec (J : Matrix n n ℚ) (p : ℚ) (v y : n → ℚ) (X) :
    spStep J p v y *ᵥ tov X = tov (nbrIso (frm J) p v y X) := spMat_mulVec _ X

/-- **The step matrix is the product of the three moves.** -/
theorem spStep_eq (J : Matrix n n ℚ) (p : ℚ) (v y : n → ℚ) :
    spStep J p v y = spShearE J (p⁻¹ • v) * spBoost n p * spShearF J y := by
  rw [Matrix.mul_assoc, spShearE, spBoost, spShearF, ← spMat_comp, ← spMat_comp]
  rfl

section Isom
variable (J : Matrix n n ℚ) (hJ : ∀ x y, frm J x y = frm J y x)
include hJ

theorem spShearE_isom (w : n → ℚ) : (spShearE J w)ᵀ * Jp J * spShearE J w = Jp J :=
  spMat_isom J _ (formU_shearE _ hJ w)
theorem spShearF_isom (u : n → ℚ) : (spShearF J u)ᵀ * Jp J * spShearF J u = Jp J :=
  spMat_isom J _ (formU_shearF _ hJ u)
theorem spStep_isom {p : ℚ} (hp : p ≠ 0) (v y : n → ℚ) : (spStep J p v y)ᵀ * Jp J * spStep J p v y = Jp J :=
  spMat_isom J _ (formU_nbrIso _ hJ hp v y)

/-- **The shear matrix is grh-compact's Eichler map** (`RH.PlaneJoins.shear_eichler`). -/
theorem spShearE_eichler (w : n → ℚ) :
    spShearE J w = eichlerMap (Jp J) (tov (0, 1, 0)) (tov (-w, 0, 0)) (frm J w w / 2) :=
  spMat_ext fun X => by rw [spShearE_mulVec, shear_eichler J hJ w X]

end Isom

theorem spBoost_isom (J : Matrix n n ℚ) {c : ℚ} (hc : c ≠ 0) : (spBoost n c)ᵀ * Jp J * spBoost n c = Jp J :=
  spMat_isom J _ (formU_boostU _ hc)

/-- A symmetric matrix gives a symmetric form. -/
theorem spFrm_symm {J : Matrix n n ℚ} (hJ : Jᵀ = J) (x y : n → ℚ) : frm J x y = frm J y x := by
  show x ⬝ᵥ J *ᵥ y = y ⬝ᵥ J *ᵥ x
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hJ]

/-- **The shear is an element of grh-compact's unitary group `U (Jp J)`**, through their
`exists_unitary_eq_eichlerMap` (Eichler maps are isometries). -/
theorem spShearE_unitary {J : Matrix n n ℚ} (hJ : Jᵀ = J) (w : n → ℚ) :
    ∃ g : U (Jp J), (g : Matrix _ _ ℚ) = spShearE J w := by
  have hJp : (Jp J)ᴴ = Jp J := by
    rw [conjTranspose_eq_transpose_of_trivial, Jp, fromBlocks_transpose, hJ]
    congr 1 <;> first | simp | (ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have st : ∀ u : n ⊕ Fin 2 → ℚ, star u = u := fun u => star_trivial u
  obtain ⟨g, hg⟩ := exists_unitary_eq_eichlerMap (J := Jp J) (x := tov (0, 1, 0)) (u := tov (-w, 0, 0))
    (ς := frm J w w / 2) hJp
    (by rw [st, Jp_form]; simp [formU])
    (by rw [st, Jp_form]; simp [formU])
    (by rw [st, Jp_form, star_trivial]; simp [formU, frm, mulVec_neg, dotProduct_neg]; try ring)
  exact ⟨g, by rw [hg, spShearE_eichler J (spFrm_symm hJ)]⟩

/-! ## One plane round `J` is grh-compact's `hyperbolicGram` -/

/-- `Unit ⊕ n ⊕ Unit ≃ n ⊕ Fin 2`: `e`, the basis of `V`, `f`. -/
def spIdx : Unit ⊕ n ⊕ Unit ≃ n ⊕ Fin 2 where
  toFun := Sum.elim (fun _ => Sum.inr 0) (Sum.elim Sum.inl (fun _ => Sum.inr 1))
  invFun := Sum.elim (fun i => Sum.inr (Sum.inl i)) ![Sum.inl (), Sum.inr (Sum.inr ())]
  left_inv := by rintro (_ | i | _) <;> rfl
  right_inv := by
    rintro (i | k)
    · rfl
    · fin_cases k <;> rfl

/-- **`Jp J` is `hyperbolicGram Unit J`** up to the reindexing `spIdx`. -/
theorem spJp_hyperbolicGram (J : Matrix n n ℚ) : (Jp J).submatrix spIdx spIdx = hyperbolicGram Unit J := by
  ext (a | i | a) (b | j | b) <;> simp [Jp, hyperbolicGram, spIdx]

/-! ## Base change to a star ring -/

section Base
variable {E : Type*} [CommRing E] [StarRing E]

/-- In a field of characteristic zero with a star ring structure, `star` fixes `ℚ`. -/
theorem spRat_star {F : Type*} [Field F] [CharZero F] [StarRing F] (q : ℚ) : star (Rat.castHom F q) = Rat.castHom F q := by
  have := map_ratCast (starRingEnd F) q
  simpa using this

/-- **The step is unitary after base change**: for `c : ℚ →+* E` with `star (c q) = c q`, a matrix keeping `Jp J`
keeps `(Jp J).map c` for the hermitian form. -/
theorem spMap_unitary (c : ℚ →+* E) (hc : ∀ q, star (c q) = c q) {J : Matrix n n ℚ}
    {M : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ} (h : Mᵀ * Jp J * M = Jp J) :
    (M.map c)ᴴ * (Jp J).map c * M.map c = (Jp J).map c := by
  have hM : (M.map c)ᴴ = Mᵀ.map c := by ext i j; simp [conjTranspose_apply, hc]
  rw [hM, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem spJp_isUnit {J : Matrix n n ℚ} (hJu : IsUnit J) : IsUnit (Jp J) := by
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).1 hJu)
  have h2 : !![(0 : ℚ), 1; 1, 0] * !![(0 : ℚ), 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h : Jp J * fromBlocks J⁻¹ 0 0 !![(0 : ℚ), 1; 1, 0] = 1 := by
    rw [Jp, fromBlocks_multiply]
    simp [h1, h2]
  exact ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, rfl⟩

/-- **The step is an element of grh-compact's unitary group of the base-changed form.** -/
theorem spStep_U (c : ℚ →+* E) (hc : ∀ q, star (c q) = c q) {J : Matrix n n ℚ} (hJu : IsUnit J)
    (hJ : ∀ x y, frm J x y = frm J y x) {p : ℚ} (hp : p ≠ 0) (v y : n → ℚ) :
    ∃ g : U ((Jp J).map c), (g : Matrix _ _ E) = (spStep J p v y).map c :=
  ⟨U.of ((spJp_isUnit hJu).map c.mapMatrix) _ (spMap_unitary c hc (spStep_isom J hJ hp v y)), rfl⟩

end Base

end Mat

/-! ## The two splittings of `hypSum Unit V` -/

section Split

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- `(Unit ⊕ Unit) ⊕ n ≃ n ⊕ Fin 2`: grh-compact's first plane vector to `e`, the second to `f`. -/
def spIdx2 (n : Type) : (Unit ⊕ Unit) ⊕ n ≃ n ⊕ Fin 2 where
  toFun := Sum.elim (Sum.elim (fun _ => Sum.inr 0) (fun _ => Sum.inr 1)) Sum.inl
  invFun := Sum.elim Sum.inr ![Sum.inl (Sum.inl ()), Sum.inl (Sum.inr ())]
  left_inv := by rintro ((_ | _) | i) <;> rfl
  right_inv := by
    rintro (i | k)
    · rfl
    · fin_cases k <;> rfl

/-- **grh-compact's `hypSum Unit V` is `J` plus the plane**, for a `Space V` whose matrix is the base change of `J`. -/
theorem spHypSum_J {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) :
    (hypSum Unit V).J = ((Jp J).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) := by
  ext ((a | a) | i) ((b | b) | j) <;> simp [hypSum, Space.sum_J, hypSpace_J, Jp, spIdx2, hV]

/-- A splitting moved by an isometry of the big space is a splitting over the same complement. -/
def spMove {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s}
    {V₀ : Space E n₀ s₀} (D : W.Splitting V₀ p) (g : Matrix n n E) (hg : gᴴ * W.J * g = W.J) :
    W.Splitting V₀ p :=
  have key : ∀ {a b : Type} (A : Matrix n a E) (B : Matrix n b E), (g * A)ᴴ * W.J * (g * B) = Aᴴ * W.J * B := by
    intro a b A B
    rw [conjTranspose_mul, show Aᴴ * gᴴ * W.J * (g * B) = Aᴴ * (gᴴ * W.J * g) * B by
      simp only [Matrix.mul_assoc], hg]
  { k := g * D.k, l := g * D.l, i := g * D.i
    gram_kk := by rw [key]; exact D.gram_kk
    gram_ll := by rw [key]; exact D.gram_ll
    gram_lk := by rw [key]; exact D.gram_lk
    gram_ii := by rw [key]; exact D.gram_ii
    gram_ik := by rw [key]; exact D.gram_ik
    gram_il := by rw [key]; exact D.gram_il
    card_eq := D.card_eq }

/-- The step, base-changed and reindexed to `hypSum Unit V`, keeps its form. -/
theorem spStep_hypSum {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) (hJ : ∀ x y, frm J x y = frm J y x) {p : ℚ} (hp : p ≠ 0) (v y : n → ℚ) :
    (((spStep J p v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n))ᴴ * (hypSum Unit V).J *
      ((spStep J p v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) = (hypSum Unit V).J := by
  rw [spHypSum_J V J hV, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    spMap_unitary _ (spRat_star (F := E)) (spStep_isom J hJ hp v y)]

/-- **The second splitting**: grh-compact's `removePlanes Unit V` (frames: the two null vectors of the plane and the
basis of `V`) moved by the step. It is a splitting of `hypSum Unit V` over the same `V`. -/
noncomputable def spStepSplitting {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
    (J : Matrix n n ℚ) (hV : V.J = J.map (Rat.castHom E)) (hJ : ∀ x y, frm J x y = frm J y x) {p : ℚ} (hp : p ≠ 0)
    (v y : n → ℚ) : (hypSum Unit V).Splitting V Unit :=
  spMove (removePlanes Unit V) _ (spStep_hypSum V J hV hJ hp v y)

theorem spStepSplitting_frames {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
    (J : Matrix n n ℚ) (hV : V.J = J.map (Rat.castHom E)) (hJ : ∀ x y, frm J x y = frm J y x) {p : ℚ} (hp : p ≠ 0)
    (v y : n → ℚ) :
    let g := ((spStep J p v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n)
    (spStepSplitting V J hV hJ hp v y).k = g * (removePlanes Unit V).k ∧
      (spStepSplitting V J hV hJ hp v y).l = g * (removePlanes Unit V).l ∧
      (spStepSplitting V J hV hJ hp v y).i = g * (removePlanes Unit V).i := ⟨rfl, rfl, rfl⟩

/-- **Two splittings of one space over one complement differ by a unitary** (grh-compact's `Space.witt` on the frames
`(l, k, i)`, whose Gram matrix is `(hypSum p V₀).J` by `gram_eq_hypSum`). -/
theorem spWitt_splittings {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
    {W : Space E n s} {V₀ : Space E n₀ s₀} (D D' : W.Splitting V₀ p) :
    ∃ g : U W.J, g.1.1 * ((D.l.fromCols D.k).fromCols D.i) = (D'.l.fromCols D'.k).fromCols D'.i :=
  W.witt (.of_isUnit_gram (D.gram_eq_hypSum ▸ Space.isUnit_J _))
    (.of_isUnit_gram (D'.gram_eq_hypSum ▸ Space.isUnit_J _)) (D.gram_eq_hypSum.trans D'.gram_eq_hypSum.symm)

end Split

/-! ## The frame lattice of the neighbour goes to that of the lattice -/

/-- **The step matrix carries `tov '' (L' ⊕ U)` onto `tov '' (L ⊕ U)`** (`RH.D16Rung.map_nbrIso`). -/
theorem spStep_lattice {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℚ}
    (hJ : ∀ x y, frm J x y = frm J y x) {L : AddSubgroup (n → ℚ)} (hint : RH.AbsoluteShtuka.IsIntegral (frm J) L)
    (hev : RH.AbsoluteShtuka.IsEven (frm J) L) {p : ℕ} (hp : p ≠ 0) {v y : n → ℚ} (hv : v ∈ L) (hy : y ∈ L)
    {t z : ℤ} (hyv : frm J y v = 1 + p * t) (hvv : frm J v v = 2 * p ^ 2 * z) :
    (fun u => spStep J p v y *ᵥ u) '' (tov '' (plusU (kneserL' (frm J) L p v) : Set ((n → ℚ) × ℚ × ℚ))) =
      tov '' (plusU L : Set ((n → ℚ) × ℚ × ℚ)) := by
  rw [Set.image_image]
  simp_rw [spStep_mulVec]
  rw [← Set.image_image tov (nbrIso (frm J) p v y)]
  congr 1
  have h := congrArg (SetLike.coe : AddSubgroup ((n → ℚ) × ℚ × ℚ) → Set ((n → ℚ) × ℚ × ℚ))
    (map_nbrIso hJ hint hev hp hv hy hyv hvv)
  simpa [AddSubgroup.coe_map] using h

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.spMat_isom
#print axioms RH.PlaneJoins.spStep_eq
#print axioms RH.PlaneJoins.spStep_isom
#print axioms RH.PlaneJoins.spShearE_eichler
#print axioms RH.PlaneJoins.spShearE_unitary
#print axioms RH.PlaneJoins.spJp_hyperbolicGram
#print axioms RH.PlaneJoins.spMap_unitary
#print axioms RH.PlaneJoins.spStep_U
#print axioms RH.PlaneJoins.spHypSum_J
#print axioms RH.PlaneJoins.spStep_hypSum
#print axioms RH.PlaneJoins.spStepSplitting
#print axioms RH.PlaneJoins.spStepSplitting_frames
#print axioms RH.PlaneJoins.spWitt_splittings
#print axioms RH.PlaneJoins.spStep_lattice
