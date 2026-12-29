import Vendor.Whole.Dec29.SymplecticCodes.CSS
import Vendor.Whole.Dec29.AmplituhedronCodes.Glue

/-!
# Self-dual codes give Lagrangians of `F₂^{2n}`; the Golay Lagrangian of `F₂^{48}`; the Steane code `[[7, 1, 3]]`

The tree's binary codes, read through `CSS.lean`.

**Self-dual codes** (the tree's `RH.AmplituhedronCodes.SelfOrth`, `SelfDual`).
* `orth_rowCode`: the dual of a row code is the kernel of its generator; `selfOrth_iff_le_orth`.
* **`css_isotropic_iff_selfOrth`**, **`css_lagrangian_iff_selfDual`**: `C × C` is isotropic exactly when `C` is self-orthogonal,
  and a Lagrangian of `F₂^{2m}` exactly when `C` is self-dual. **`selfDual_css_orthogonal`**: then `C × C` is its own symplectic
  complement.
* **`golay_css_lagrangian`**, `finrank_golay_css`: the Golay code (`RH.AmplituhedronCodes.golay_selfDual`) gives a 24-dimensional
  Lagrangian of `F₂^{48}`. `glue_css_lagrangian`: gluing two legs (`glue_selfDual`) keeps it Lagrangian.
* **`abjm_css_lagrangian`**: for `R Rᵀ = 1` over `F₂`, the code of the tree's `gauge R = (1 | R)` (ABJM's chart at `q = 2`,
  `gauge_null_iff`) gives the Lagrangian `C × C` of `F₂^{4k}`: the null orthogonal Grassmannian of §13.2 maps into the null
  symplectic Grassmannian of §17 by `C ↦ C × C` (`gauge_mul_gaugeR` gives the dimension).

**The Steane code.**
* `sim7Gen`: the simplex code `[7, 3]`, the last three rows of the tree's `ham7Gen` (Hamming `[7, 4, 3]`). `sim7_le_ham7`;
  **`orth_ham7`**, **`orth_sim7`**: each is the dual of the other, by `CodeLadder.finrank_ker` and the dimension.
* `steane = css sim sim`. **`steane_isotropic`**, **`finrank_steane`** (`6` checks on `7` qubits), **`orthogonal_steane`**
  (the normalizer is Hamming × Hamming), **`steane_one_qubit`** (`7 − 6 = 1`; the normalizer is `2 · 1` dimensions larger).
* **`steane_distance`**: every element of the normalizer that is not in the stabilizer has symplectic weight at least 3, from
  the tree's `ham7_dist`. **`steane_distance_attained`**: the `X`-operator on the Hamming word `0101010` has weight exactly 3.

**What it says.** At `q = 2` the codes the tree built for `E₈` and the Leech lattice are stabilizer data: a self-dual code `C`
is a point of ABJM's null orthogonal Grassmannian and `C × C` a point of the null symplectic Grassmannian. The Golay code is a
stabilizer state on 24 qubits (`X`- and `Z`-checks both from `G₂₄`), and the Hamming code with its dual is Steane's `[[7, 1, 3]]`
(the qubit and stabilizer-state language is a reading of `Isotropic`, `Lagrangian`, `swt`; the Pauli group is not built).

**What is not here.** That `C × C` for `C` self-dual has a gauge `(1 | S)` (it does not: it meets `{0} × F₂^m` in `{0} × C`); the
Golay code's quantum distance as a `[[24, 0]]` state; transversal gates.

**Triviality check.** `css_lagrangian_iff_selfDual` is dimension bookkeeping (`finrank_css`); the content it carries is
`lagrangian_iff_orthogonal_eq` (via `selfDual_css_orthogonal`). `orth_ham7`, `orth_sim7` use the dimension count, not an
enumeration. `steane_distance` is the Hamming distance passed through `css_swt_ge`; `steane_distance_attained` and the matrix
identities (`sim7_R`, `sim7_eq_mul`, `ham7_mul_sim7`, `logicalX_not_mem`) are kernel checks on explicit `F₂` matrices. No
statement is vacuous: the distance bound is attained.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymplecticCodes

open Matrix Module Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.AmplituhedronCodes

/-! ## 1. Binary codes: the dual of a row code is the kernel -/

section Binary

variable {k n : ℕ}

/-- **The dual of a row code is the kernel of its generator.** -/
theorem orth_rowCode (gen : Matrix (Fin k) (Fin n) (ZMod 2)) :
    orth (rowCode gen) = LinearMap.ker (Matrix.mulVecLin gen) := by
  ext y
  rw [mem_orth, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    funext i
    exact h _ (RH.PrimeLadder.row_mem gen i)
  · rintro h _ ⟨v, rfl⟩
    rw [Matrix.vecMulLinear_apply, ← dotProduct_mulVec, h, dotProduct_zero]

/-- If `B Aᵀ = 0`, every word of `A` is in the kernel of `B`. -/
theorem rowCode_le_ker_of_mul (A : Matrix (Fin k) (Fin n) (ZMod 2)) {m : ℕ} (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : B * Aᵀ = 0) : rowCode A ≤ LinearMap.ker (Matrix.mulVecLin B) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply, ← mulVec_transpose, mulVec_mulVec, h,
    zero_mulVec]

/-- **A code is self-orthogonal exactly when it lies in its dual.** -/
theorem selfOrth_iff_le_orth {m : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2)) : SelfOrth C ↔ C ≤ orth C :=
  ⟨fun h _ hy x hx => h x hx _ hy, fun h x hx _ hy => h hy x hx⟩

end Binary

/-! ## 2. Self-dual codes are Lagrangians: the null orthogonal Grassmannian at `q = 2` inside the symplectic one -/

section SelfDual

variable {m : ℕ}

/-- **`C × C` is isotropic exactly when `C` is self-orthogonal.** -/
theorem css_isotropic_iff_selfOrth (C : Submodule (ZMod 2) (Fin m → ZMod 2)) : Isotropic (css C C) ↔ SelfOrth C := by
  rw [css_isotropic_iff, selfOrth_iff_le_orth]

/-- **`C × C` is a Lagrangian of `F₂^{2m}` exactly when `C` is self-dual.** -/
theorem css_lagrangian_iff_selfDual (C : Submodule (ZMod 2) (Fin m → ZMod 2)) : Lagrangian (css C C) ↔ SelfDual C := by
  rw [Lagrangian, css_isotropic_iff_selfOrth, finrank_css, Fintype.card_fin, SelfDual, two_mul]

/-- **A self-dual code gives a Lagrangian**, its own symplectic complement. -/
theorem selfDual_css_orthogonal {C : Submodule (ZMod 2) (Fin m → ZMod 2)} (hC : SelfDual C) :
    sympForm.orthogonal (css C C) = css C C :=
  lagrangian_iff_orthogonal_eq.1 ((css_lagrangian_iff_selfDual C).2 hC)

/-- **The Golay code gives a Lagrangian of `F₂^{48}`**: `G₂₄ × G₂₄`, 24-dimensional and isotropic. -/
theorem golay_css_lagrangian : Lagrangian (css (rowCode golayGen) (rowCode golayGen)) :=
  (css_lagrangian_iff_selfDual _).2 golay_selfDual

/-- The Golay Lagrangian has dimension 24, half of 48. -/
theorem finrank_golay_css : finrank (ZMod 2) (css (rowCode golayGen) (rowCode golayGen)) = 24 :=
  golay_css_lagrangian.2.trans (Fintype.card_fin 24)

/-- **Gluing two legs keeps the Lagrangian**: the CSS subspace of a glued self-dual code is a Lagrangian two dimensions
smaller (`RH.AmplituhedronCodes.glue_selfDual`). -/
theorem glue_css_lagrangian {n : ℕ} {C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)} (hC : SelfDual C) :
    Lagrangian (css (glue C) (glue C)) :=
  (css_lagrangian_iff_selfDual _).2 (glue_selfDual hC)

/-- A right inverse of the tree's `gauge R`: the identity on the first `k` coordinates. -/
def gaugeR (k : ℕ) : Matrix (Fin (k + k)) (Fin k) (ZMod 2) :=
  Matrix.of fun j a => Fin.addCases (fun b => (1 : Matrix (Fin k) (Fin k) (ZMod 2)) b a) (fun _ => 0) j

theorem gauge_mul_gaugeR {k : ℕ} (R : Matrix (Fin k) (Fin k) (ZMod 2)) :
    RH.AmplituhedronCodes.gauge R * gaugeR k = 1 := by
  ext i a
  simp only [mul_apply, Fin.sum_univ_add, RH.AmplituhedronCodes.gauge, gaugeR, of_apply, Fin.addCases_left,
    Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero]
  simp [one_apply]

/-- **ABJM's null orthogonal Grassmannian at `q = 2` sits in the null symplectic one**: for `R Rᵀ = 1` the code `C` of
`(1 | R)` is self-dual (`RH.AmplituhedronCodes.gauge_null_iff`), and `C × C` is a Lagrangian of `F₂^{4k}`. -/
theorem abjm_css_lagrangian {k : ℕ} (R : Matrix (Fin k) (Fin k) (ZMod 2)) (hR : R * Rᵀ = 1) :
    Lagrangian (css (rowCode (RH.AmplituhedronCodes.gauge R)) (rowCode (RH.AmplituhedronCodes.gauge R))) := by
  refine (css_lagrangian_iff_selfDual _).2 ⟨fun x hx y hy => rowCode_orth _ ((gauge_null_iff R).2 hR) hx hy, ?_⟩
  rw [finrank_rowCode (RH.AmplituhedronCodes.gauge R) (gaugeR k) (gauge_mul_gaugeR R), two_mul]

end SelfDual

/-! ## 3. The Steane code -/

section Steane

/-- **The simplex code `[7, 3, 4]`**: the last three rows of the Hamming generator `ham7Gen`, the three coordinate
functions on the seven nonzero points of `F₂³`. -/
def sim7Gen : Matrix (Fin 3) (Fin 7) (ZMod 2) := ham7Gen.submatrix Fin.succ id

/-- A right inverse of `sim7Gen`: the points `1`, `2`, `4`. -/
def sim7R : Matrix (Fin 7) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0]

theorem sim7_R : sim7Gen * sim7R = 1 := by decide +kernel

theorem finrank_sim7 : finrank (ZMod 2) (rowCode sim7Gen) = 3 := finrank_rowCode sim7Gen sim7R sim7_R

theorem finrank_ham7 : finrank (ZMod 2) (rowCode ham7Gen) = 4 := finrank_rowCode ham7Gen ham7R ham7_R

theorem sim7_eq_mul : sim7Gen = (!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 3) (Fin 4) (ZMod 2)) * ham7Gen := by
  decide +kernel

/-- **The simplex code lies in the Hamming code.** -/
theorem sim7_le_ham7 : rowCode sim7Gen ≤ rowCode ham7Gen := by
  rw [sim7_eq_mul]
  exact RH.PrimeLadder.rowCode_mul_le _ _

theorem ham7_mul_sim7 : ham7Gen * sim7Genᵀ = 0 := by decide +kernel

theorem sim7_mul_ham7 : sim7Gen * ham7Genᵀ = 0 := by decide +kernel

/-- **The dual of the Hamming code is the simplex code.** -/
theorem orth_ham7 : orth (rowCode ham7Gen) = rowCode sim7Gen := by
  rw [orth_rowCode]
  refine (Submodule.eq_of_le_of_finrank_eq (rowCode_le_ker_of_mul sim7Gen ham7Gen ham7_mul_sim7) ?_).symm
  rw [finrank_sim7, finrank_ker ham7Gen ham7R ham7_R]

/-- **The dual of the simplex code is the Hamming code.** -/
theorem orth_sim7 : orth (rowCode sim7Gen) = rowCode ham7Gen := by
  rw [orth_rowCode]
  refine (Submodule.eq_of_le_of_finrank_eq (rowCode_le_ker_of_mul ham7Gen sim7Gen sim7_mul_ham7) ?_).symm
  rw [finrank_ham7, finrank_ker sim7Gen sim7R sim7_R]

/-- **The Steane code**: the CSS subspace of the simplex code, `X`-checks and `Z`-checks both from `[7, 3]`. -/
def steane : Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)) := css (rowCode sim7Gen) (rowCode sim7Gen)

/-- **The Steane stabilizer is isotropic**: the simplex code lies in its dual, the Hamming code. -/
theorem steane_isotropic : Isotropic steane :=
  (css_isotropic_iff _ _).2 (orth_sim7 ▸ sim7_le_ham7)

/-- **Six independent checks** on seven qubits. -/
theorem finrank_steane : finrank (ZMod 2) steane = 6 := by
  rw [steane, finrank_css, finrank_sim7]

/-- **The normalizer of the Steane code is Hamming × Hamming**: the operators that commute with every check. -/
theorem orthogonal_steane : sympForm.orthogonal steane = css (rowCode ham7Gen) (rowCode ham7Gen) := by
  rw [steane, orthogonal_css, orth_sim7]

theorem finrank_steane_normalizer : finrank (ZMod 2) (css (rowCode ham7Gen) (rowCode ham7Gen)) = 8 := by
  rw [finrank_css, finrank_ham7]

/-- **One logical qubit**: `7 − 6 = 1`, and the normalizer has `2 · 1` dimensions more than the stabilizer. -/
theorem steane_one_qubit :
    7 - finrank (ZMod 2) steane = 1 ∧
      finrank (ZMod 2) (sympForm.orthogonal steane) = finrank (ZMod 2) steane + 2 * 1 := by
  rw [orthogonal_steane, finrank_steane_normalizer, finrank_steane]
  exact ⟨rfl, rfl⟩

/-- **Distance at least 3**: every operator that commutes with the checks but is not a check acts on at least three
qubits. From the Hamming distance `ham7_dist`. -/
theorem steane_distance :
    ∀ u ∈ sympForm.orthogonal steane, u ∉ steane → 3 ≤ swt u := by
  rw [orthogonal_steane]
  refine css_swt_ge (fun x hx hxs => ?_) (fun z hz hzs => ?_)
  · have hx0 : x ≠ 0 := fun h => hxs (h ▸ Submodule.zero_mem _)
    exact ham7_dist x hx hx0
  · have hz0 : z ≠ 0 := fun h => hzs (h ▸ Submodule.zero_mem _)
    exact ham7_dist z hz hz0

/-- A Hamming word of weight 3: `r₀ + r₁ = 0101010`. -/
theorem logicalX_mem : (![1, 1, 0, 0] ᵥ* ham7Gen) ∈ rowCode ham7Gen := ⟨![1, 1, 0, 0], rfl⟩

theorem logicalX_not_mem : (![1, 1, 0, 0] ᵥ* ham7Gen) ∉ rowCode sim7Gen := by
  rintro ⟨w, hw⟩
  rw [Matrix.vecMulLinear_apply] at hw
  revert w
  decide +kernel

/-- **Distance exactly 3**: the logical operator `X` on `0101010` commutes with every check, is not a check, and acts on
three qubits. -/
theorem steane_distance_attained :
    ∃ u ∈ sympForm.orthogonal steane, u ∉ steane ∧ swt u = 3 := by
  refine ⟨(![1, 1, 0, 0] ᵥ* ham7Gen, 0), ?_, fun h => logicalX_not_mem h.1, by decide +kernel⟩
  rw [orthogonal_steane]
  exact ⟨logicalX_mem, Submodule.zero_mem _⟩

end Steane

end RH.SymplecticCodes

end
