import Vendor.Whole.Dec29.SymplecticCodes.Steane
import Vendor.Whole.Dec24.WittSixteen.RankEight.Lagrangian

/-!
# The stabilizer codes' symplectic form is the polar form of WittSixteen's hyperbolic quadratic form

`RH.SymplecticCodes` (2026-12-29) put the tree's codes on `F₂^{2k}` with the symplectic form `ω((x, z), (x', z')) =
x · z' + z · x'`, and proved that a self-dual code `C` gives a Lagrangian `C × C` (`css_lagrangian_iff_selfDual`), the Golay
code one of `F₂^{48}` (`golay_css_lagrangian`). The tree had, since 2026-12-24, the quadratic side in
`RH.WittSixteen.Lagr`: a matrix `U` over `F₂` gives the quadratic form `qf U x = x · U x` with polar form
`bf U x y = x · (U + Uᵀ) y` (`RH.PlaneJoins.qf_add`), and `exists_lagrangian_two` finds half-rank subspaces on which `qf`
vanishes (totally singular), for the form of an even unimodular lattice mod 2. Over `F₂` the two are one:

* `hyp k`: the block matrix `(0, 1; 0, 0)` on `F₂^{k+k}` (columns ordered as `RH.SymplecticCodes.Jfin`), `glue u` the pair
  `(x, z)` as one word.
* **`qf_hyp`**: `qf (hyp k) (x, z) = x · z`, the hyperbolic quadratic form. **`bf_hyp`**: its polar form is `ω`.
* **`css_totally_singular`**: for a self-orthogonal code `C`, `qf (hyp k)` vanishes on `C × C`: the CSS subspace is not only
  isotropic for `ω` but totally singular for the quadratic form whose polar form `ω` is. **`golay_totally_singular`**: the Golay
  Lagrangian of `F₂^{48}` is a 24-dimensional totally singular subspace of the hyperbolic form, the object
  `RH.WittSixteen.Lagr.exists_lagrangian_two` produces, here explicit.

Why it matters: a stabilizer state needs only `ω`, but a quadratic refinement (`q(x, z) = x · z`) is what tells a real Pauli
operator from `±i` times one; the CSS states of self-dual codes see `q = 0`, the even case.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymplecticCodes

open Matrix Module RH.PlaneJoins RH.OpenAIERH.Tensor RH.CodeLadder

variable {k : ℕ}

/-- The hyperbolic block matrix `(0, 1; 0, 0)` on `F₂^{k+k}`. -/
def hyp (k : ℕ) : Matrix (Fin (k + k)) (Fin (k + k)) (ZMod 2) :=
  (Matrix.fromBlocks 0 1 0 0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm

/-- A pair `(x, z)` as one word of `F₂^{k+k}`. -/
def glue (u : (Fin k → ZMod 2) × (Fin k → ZMod 2)) : Fin (k + k) → ZMod 2 := Fin.append u.1 u.2

theorem glue_comp (u : (Fin k → ZMod 2) × (Fin k → ZMod 2)) : glue u ∘ finSumFinEquiv = Sum.elim u.1 u.2 := by
  funext s
  rcases s with i | i
  · show Fin.append u.1 u.2 (finSumFinEquiv (Sum.inl i)) = u.1 i
    rw [finSumFinEquiv_apply_left, Fin.append_left]
  · show Fin.append u.1 u.2 (finSumFinEquiv (Sum.inr i)) = u.2 i
    rw [finSumFinEquiv_apply_right, Fin.append_right]

theorem dot_equiv (x y : Fin (k + k) → ZMod 2) :
    x ⬝ᵥ y = (x ∘ finSumFinEquiv) ⬝ᵥ (y ∘ finSumFinEquiv) := by
  unfold dotProduct
  exact (Fintype.sum_equiv finSumFinEquiv _ _ fun s => rfl).symm

theorem hyp_mulVec (v : Fin (k + k) → ZMod 2) :
    (hyp k *ᵥ v) ∘ finSumFinEquiv = Sum.elim (v ∘ finSumFinEquiv ∘ Sum.inr) (0 : Fin k → ZMod 2) := by
  funext s
  unfold hyp
  rw [Function.comp_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [Matrix.fromBlocks_mulVec]
  rcases s with i | i <;> simp [Matrix.mulVec, dotProduct]

/-- **The hyperbolic quadratic form**: `qf (hyp k) (x, z) = x · z`. -/
theorem qf_hyp (u : (Fin k → ZMod 2) × (Fin k → ZMod 2)) : qf (hyp k) (glue u) = u.1 ⬝ᵥ u.2 := by
  unfold qf
  rw [dot_equiv, glue_comp]
  have h : (hyp k *ᵥ glue u) ∘ finSumFinEquiv = Sum.elim u.2 0 := by
    rw [hyp_mulVec, ← Function.comp_assoc, glue_comp, Sum.elim_comp_inr]
  rw [h]
  simp [dotProduct, Fintype.sum_sum_type]

theorem hypT_mulVec (v : Fin (k + k) → ZMod 2) :
    ((hyp k)ᵀ *ᵥ v) ∘ finSumFinEquiv = Sum.elim (0 : Fin k → ZMod 2) (v ∘ finSumFinEquiv ∘ Sum.inl) := by
  funext s
  unfold hyp
  rw [Function.comp_apply, Matrix.transpose_submatrix, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  rcases s with i | i <;> simp [Matrix.mulVec, dotProduct]

/-- **Its polar form is the symplectic form `ω`.** -/
theorem bf_hyp (u v : (Fin k → ZMod 2) × (Fin k → ZMod 2)) :
    RH.WittSixteen.Lagr.bf (hyp k) (glue u) (glue v) = sympForm u v := by
  unfold RH.WittSixteen.Lagr.bf
  rw [sympForm_zmod2, Matrix.add_mulVec, dot_equiv, glue_comp]
  have e1 : (hyp k *ᵥ glue v) ∘ finSumFinEquiv = Sum.elim v.2 (0 : Fin k → ZMod 2) := by
    rw [hyp_mulVec, ← Function.comp_assoc, glue_comp, Sum.elim_comp_inr]
  have e2 : ((hyp k)ᵀ *ᵥ glue v) ∘ finSumFinEquiv = Sum.elim (0 : Fin k → ZMod 2) v.1 := by
    rw [hypT_mulVec, ← Function.comp_assoc, glue_comp, Sum.elim_comp_inl]
  have h : (hyp k *ᵥ glue v + (hyp k)ᵀ *ᵥ glue v) ∘ finSumFinEquiv = Sum.elim v.2 v.1 := by
    funext s
    have a1 := congrFun e1 s
    have a2 := congrFun e2 s
    simp only [Function.comp_apply] at a1 a2
    simp only [Function.comp_apply, Pi.add_apply, a1, a2]
    rcases s with i | i <;> simp
  rw [h]
  simp [dotProduct, Fintype.sum_sum_type, add_comm]

/-- **A self-orthogonal code's CSS subspace is totally singular** for the hyperbolic form. -/
theorem css_totally_singular (C : Submodule (ZMod 2) (Fin k → ZMod 2)) (hC : RH.AmplituhedronCodes.SelfOrth C)
    (u : (Fin k → ZMod 2) × (Fin k → ZMod 2)) (hu : u ∈ css C C) : qf (hyp k) (glue u) = 0 := by
  rw [qf_hyp]
  exact hC u.1 hu.1 u.2 hu.2

/-- **The Golay Lagrangian of `F₂^{48}` is a 24-dimensional totally singular subspace of the hyperbolic form.** -/
theorem golay_totally_singular :
    finrank (ZMod 2) (css (rowCode golayGen) (rowCode golayGen)) = 24 ∧
      ∀ u ∈ css (rowCode golayGen) (rowCode golayGen), qf (hyp 24) (glue u) = 0 ∧
        ∀ v ∈ css (rowCode golayGen) (rowCode golayGen), RH.WittSixteen.Lagr.bf (hyp 24) (glue u) (glue v) = 0 :=
  ⟨finrank_golay_css, fun u hu => ⟨css_totally_singular _ RH.AmplituhedronCodes.golay_selfDual.1 u hu,
    fun v hv => by rw [bf_hyp]; exact golay_css_lagrangian.1 u hu v hv⟩⟩

end RH.SymplecticCodes
