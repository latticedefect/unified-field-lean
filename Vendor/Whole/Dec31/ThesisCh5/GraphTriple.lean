import Mathlib
import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.5.10: the finite real Brandt-graph spectral triple

Thesis chapter 5 (September text, `new-physics@df9e46f0c`), §5.5.10; work list `dag/plans/2026-12-31_thesis_ch5_lean_todo.md`,
items 255–263, 266.

**Why things are (the chapter's argument).** `B₂(167)` is not symmetric, but it is *reversible*: with the integer photon weights
`m = 6/w` (`RH.Thesis.Ramanujan167.mass167`, 3 at `j = 1728`, 2 at `j = 0`, 6 elsewhere) it satisfies detailed balance
`m_i B_ij = m_j B_ji` (`RH.Exchange167.photon_balance_two`). That one fact does everything here. The conductance
`c_(i,j) = m_i B_ij` of an oriented pair is then symmetric under reversing the pair (`conductance_swap`), and the oriented
incidence `(d f)(i,j) = f_j − f_i` squares, in the weighted inner products, to exactly the chapter's Hamiltonian:
`d* d = 3I − B₂(167)` (`brandt_dstar_mul_incid`). So `H = 3I − B` is not a chosen sign-and-shift convention: it is the
Laplacian of the network whose edge conductances are the reversible flux, and the 3 is the row sum (the photon eigenvalue).
A graph Laplacian `d*d` is not a Dirac operator; its square root is: `𝒟 = [[0, d*], [d, 0]]` on vertices ⊕ oriented pairs,
odd for the grading (`grading_anticomm`), self-adjoint for the weighted product (`weighted_dirac_symm`), with `𝒟²` equal to
`H` on the vertex block (`brandt_dirac_sq_vertex`). Reversing orientation (`swapMat`) with a sign is a real structure that
commutes with `𝒟` and the grading and squares to 1 (`real_structure_dirac`, `real_structure_sq`): the KO-dimension-0 signs
`(+, +, +)`. The algebra `C(V)` acting at the source of an edge, and its opposite at the target, satisfy the first-order
condition (`order_one`), because every incidence entry keeps either its source or its target label.

**What this is not** (the chapter's own §5.5.10): a commutative finite graph triple, not the Standard Model's finite real
triple; nothing about `ℂ ⊕ ℍ ⊕ M₃(ℂ)` follows from it.

**In the tree before this file.** The Hamiltonian, symmetrised Euclidean-ly (`RH.Thesis.RicciClip.H167_isPositive`,
`H167_ker_eq_span_photon`); detailed balance (`RH.Exchange167.photon_balance_two`, `detailed_balance_two`,
`RH.Thesis.Connect167.thesis_eichler_relation`); the row sums (`RH.Exchange167.rowsum_two`). No incidence factorisation
`d*d = 3I − B` and no Dirac operator for the network were in the tree (searched `search_tree.sh`, the declaration index of
`Vendor/ Definitions/ Theorems/ Ports/` for incidence, coboundary, dstar, spectral triple: only `Def_RH_Triangle_Horn.SpectralTriple`,
a different object). The generic statements here are fresh; the level-167 ones are those statements at the tree's matrix
and weights, joined by name.

Over ℚ complex conjugation is trivial, so the chapter's antilinear `J_B` is here the linear involution it restricts to on
real vectors.
-/

namespace RH.ThesisCh5.Triple

open Matrix

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The oriented incidence of all ordered pairs: `(d f)(a, b) = f b − f a`. Loops `(a, a)` give the zero row. -/
def incid (V R : Type*) [DecidableEq V] [CommRing R] : Matrix (V × V) V R :=
  fun e i => (if e.2 = i then 1 else 0) - (if e.1 = i then 1 else 0)

/-- The conductance of an oriented pair: the stationary flux `m_a B_ab`. -/
def conductance {R : Type*} [CommRing R] (m : V → R) (B : Matrix V V R) : V × V → R :=
  fun e => m e.1 * B e.1 e.2

omit [Fintype V] [DecidableEq V] in
/-- **Detailed balance makes the conductance an edge function**: reversing the pair does not change it. -/
theorem conductance_swap {R : Type*} [CommRing R] (m : V → R) (B : Matrix V V R)
    (hbal : ∀ i j, m i * B i j = m j * B j i) (e : V × V) : conductance m B e.swap = conductance m B e := by
  simp [conductance, hbal e.2 e.1]

/-- **The incidence squares to the weighted Laplacian.** For a reversible matrix with constant row sum `q`,
`dᵀ diag(c) d = 2 · diag(m) (qI − B)`. -/
theorem incid_sq {R : Type*} [CommRing R] (B : Matrix V V R) (m : V → R) (q : R)
    (hbal : ∀ i j, m i * B i j = m j * B j i) (hrow : ∀ i, ∑ j, B i j = q) :
    (incid V R)ᵀ * Matrix.diagonal (conductance m B) * incid V R =
      (2 : R) • (Matrix.diagonal m * (q • (1 : Matrix V V R) - B)) := by
  ext i k
  have hcol : ∑ a, m a * B a i = m i * q := by
    rw [← hrow i, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => (hbal a i)
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, incid, conductance, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.smul_apply, Matrix.sub_apply,
    one_apply, smul_eq_mul]
  simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : i = k
  · subst h; simp [hcol, ← Finset.mul_sum, hrow]; ring
  · simp [h, hbal k i]; ring

/-- Reversal of the orientation of a pair. -/
def swapMat (V R : Type*) [DecidableEq V] [CommRing R] : Matrix (V × V) (V × V) R :=
  fun e e' => if e' = e.swap then 1 else 0

theorem swapMat_mul_incid {R : Type*} [CommRing R] : swapMat V R * incid V R = -incid V R := by
  ext e i
  simp [Matrix.mul_apply, swapMat, incid, Finset.sum_ite_eq']

theorem swapMat_sq {R : Type*} [CommRing R] : swapMat V R * swapMat V R = 1 := by
  ext e e'
  simp only [Matrix.mul_apply, swapMat, one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single e.swap]
  · simp [eq_comm]
  · intro b _ hb; simp [hb]
  · simp

variable {K : Type*} [Field K]

/-- The weighted adjoint of the incidence: `d* = diag(m)⁻¹ dᵀ diag(c/2)`, the adjoint of `d` for the vertex product
`Σ m_i f_i g_i` and the edge product `Σ (c_e/2) ω_e η_e`. -/
def dstar (m : V → K) (B : Matrix V V K) : Matrix V (V × V) K :=
  Matrix.diagonal (fun i => (m i)⁻¹) * ((incid V K)ᵀ * Matrix.diagonal (fun e => conductance m B e / 2))

/-- **`d*d = qI − B`** for every reversible matrix of row sum `q` with nonvanishing weights. -/
theorem dstar_mul_incid [CharZero K] (B : Matrix V V K) (m : V → K) (q : K) (hm : ∀ i, m i ≠ 0)
    (hbal : ∀ i j, m i * B i j = m j * B j i) (hrow : ∀ i, ∑ j, B i j = q) :
    dstar m B * incid V K = q • (1 : Matrix V V K) - B := by
  have hc : Matrix.diagonal (fun e => conductance m B e / 2) = (2 : K)⁻¹ • Matrix.diagonal (conductance m B) := by
    ext e e'; simp [diagonal_apply, div_eq_mul_inv, mul_comm]
  have hinv : Matrix.diagonal (fun i => (m i)⁻¹) * Matrix.diagonal m = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [diagonal_apply, one_apply, hm]
  have : dstar m B * incid V K = (2 : K)⁻¹ • (Matrix.diagonal (fun i => (m i)⁻¹) *
      ((incid V K)ᵀ * Matrix.diagonal (conductance m B) * incid V K)) := by
    simp only [dstar, hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [this, incid_sq B m q hbal hrow, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero),
    one_smul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- Reversing orientation negates `d*` as well (this is where detailed balance enters). -/
theorem dstar_mul_swapMat (m : V → K) (B : Matrix V V K) (hbal : ∀ i j, m i * B i j = m j * B j i) :
    dstar m B * swapMat V K = -dstar m B := by
  have h : (incid V K)ᵀ * Matrix.diagonal (fun e => conductance m B e / 2) * swapMat V K =
      -((incid V K)ᵀ * Matrix.diagonal (fun e => conductance m B e / 2)) := by
    ext i e
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, swapMat, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.neg_apply]
    rw [Finset.sum_eq_single e.swap]
    · simp only [Prod.swap_swap, if_true, conductance_swap m B hbal]
      simp [incid]; ring
    · intro b _ hb
      have : ¬ e = b.swap := fun h => hb (by rw [h, Prod.swap_swap])
      simp [this]
    · simp
  simp only [dstar, Matrix.mul_assoc] at h ⊢
  rw [h, Matrix.mul_neg]

/-- The Dirac operator on vertices ⊕ oriented pairs. -/
def dirac (m : V → K) (B : Matrix V V K) : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K :=
  Matrix.fromBlocks 0 (dstar m B) (incid V K) 0

/-- The grading: `+1` on vertices, `−1` on oriented pairs. -/
def grading : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K := Matrix.fromBlocks 1 0 0 (-1)

/-- The real structure: identity on vertices, minus the orientation reversal on pairs. -/
def realStr : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K := Matrix.fromBlocks 1 0 0 (-swapMat V K)

/-- The vertex and edge weights of the two inner products. -/
def weight (m : V → K) (B : Matrix V V K) : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K :=
  Matrix.fromBlocks (Matrix.diagonal m) 0 0 (Matrix.diagonal fun e => conductance m B e / 2)

theorem dirac_sq (m : V → K) (B : Matrix V V K) :
    dirac m B * dirac m B = Matrix.fromBlocks (dstar m B * incid V K) 0 0 (incid V K * dstar m B) := by
  simp [dirac, Matrix.fromBlocks_multiply]

/-- `γ𝒟 = −𝒟γ`: the Dirac operator is odd. -/
theorem grading_anticomm (m : V → K) (B : Matrix V V K) :
    (grading : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K) * dirac m B = -(dirac m B * grading) := by
  simp [dirac, grading, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

theorem grading_sq : (grading : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K) * grading = 1 := by
  simp [grading, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- **`𝒟` is self-adjoint** for the weighted inner product: `W𝒟` is a symmetric matrix. -/
theorem weighted_dirac_symm (m : V → K) (B : Matrix V V K) (hm : ∀ i, m i ≠ 0) :
    (weight m B * dirac m B)ᵀ = weight m B * dirac m B := by
  have hmd : Matrix.diagonal m * dstar m B =
      (incid V K)ᵀ * Matrix.diagonal (fun e => conductance m B e / 2) := by
    rw [dstar, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have : (fun i => m i * (m i)⁻¹) = fun _ => (1 : K) := funext fun i => mul_inv_cancel₀ (hm i)
    rw [this, Matrix.diagonal_one, Matrix.one_mul]
  simp only [weight, dirac, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, transpose_zero, hmd, transpose_mul, transpose_transpose,
    Matrix.diagonal_transpose]

/-- **The real structure**: `J² = 1`, `J𝒟 = 𝒟J`, `Jγ = γJ` (KO-dimension 0). -/
theorem real_structure_sq : (realStr : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K) * realStr = 1 := by
  simp [realStr, Matrix.fromBlocks_multiply, swapMat_sq, Matrix.fromBlocks_one]

theorem real_structure_dirac (m : V → K) (B : Matrix V V K) (hbal : ∀ i j, m i * B i j = m j * B j i) :
    realStr * dirac m B = dirac m B * realStr := by
  simp [realStr, dirac, Matrix.fromBlocks_multiply, swapMat_mul_incid, Matrix.mul_neg,
    dstar_mul_swapMat m B hbal]

theorem real_structure_grading :
    (realStr : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K) * grading = grading * realStr := by
  simp [realStr, grading, Matrix.fromBlocks_multiply]

/-- `C(V)` acting at the source of each oriented pair. -/
def repSource (a : V → K) : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K :=
  Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal fun e => a e.1)

/-- The opposite action, `J π(b) J⁻¹`: at the target. -/
def repTarget (b : V → K) : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K :=
  Matrix.fromBlocks (Matrix.diagonal b) 0 0 (Matrix.diagonal fun e => b e.2)

theorem order_zero (a b : V → K) : repSource a * repTarget b = repTarget b * repSource a := by
  simp [repSource, repTarget, Matrix.diagonal_mul_diagonal, mul_comm]

omit [Fintype V] in
/-- The incidence keeps its source or its target label: `d_(e,i)(a_i − a_{e₁})(b_i − b_{e₂}) = 0`. -/
theorem incid_labels (a b : V → K) (e : V × V) (i : V) :
    incid V K e i * (a i - a e.1) * (b i - b e.2) = 0 := by
  by_cases h2 : e.2 = i
  · subst h2; simp
  · by_cases h1 : e.1 = i
    · subst h1; simp
    · simp [incid, h1, h2]

/-- **The first-order condition** `[[𝒟, π(a)], π°(b)] = 0`: every entry of `𝒟` keeps its source label or its target label
(`incid_labels`), so the commutator with the source action is killed by the target action. -/
theorem order_one (m : V → K) (B : Matrix V V K) (a b : V → K) :
    (dirac m B * repSource a - repSource a * dirac m B) * repTarget b -
      repTarget b * (dirac m B * repSource a - repSource a * dirac m B) = 0 := by
  have hR : ∀ (X : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K), X * repTarget b =
      Matrix.of fun r s => X r s * Sum.elim b (fun e => b e.2) s := by
    intro X; ext r (j | e) <;> simp [repTarget, Matrix.mul_apply, diagonal_apply]
  have hL : ∀ (X : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K), repTarget b * X =
      Matrix.of fun r s => Sum.elim b (fun e => b e.2) r * X r s := by
    intro X; ext (j | e) s <;> simp [repTarget, Matrix.mul_apply, diagonal_apply]
  have hR' : ∀ (X : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K), X * repSource a =
      Matrix.of fun r s => X r s * Sum.elim a (fun e => a e.1) s := by
    intro X; ext r (j | e) <;> simp [repSource, Matrix.mul_apply, diagonal_apply]
  have hL' : ∀ (X : Matrix (V ⊕ (V × V)) (V ⊕ (V × V)) K), repSource a * X =
      Matrix.of fun r s => Sum.elim a (fun e => a e.1) r * X r s := by
    intro X; ext (j | e) s <;> simp [repSource, Matrix.mul_apply, diagonal_apply]
  rw [hR, hL, hR', hL']
  ext (i | e) (j | e')
  · simp [dirac]
  · simp only [dirac, Matrix.of_apply, Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, dstar, Matrix.diagonal_mul, Matrix.mul_diagonal, transpose_apply]
    have := incid_labels a b e' i
    linear_combination ((m i)⁻¹ * (conductance m B e' / 2)) * this
  · simp only [dirac, Matrix.of_apply, Matrix.sub_apply, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply]
    have := incid_labels a b e j
    linear_combination this
  · simp [dirac]

end General


section Level167

open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

/-- The photon weights `mass167 = 6/w` over ℚ. -/
def massQ : Fin 15 → ℚ := fun i => (mass167 i : ℚ)

theorem massQ_ne_zero : ∀ i, massQ i ≠ 0 := by
  have h : ∀ i, mass167 i ≠ 0 := by decide
  intro i; simpa [massQ] using h i

/-- Detailed balance over ℚ: the tree's `RH.Exchange167.photon_balance_two`. -/
theorem balanceQ : ∀ i j, massQ i * RH.Exchange167.B2Q i j = massQ j * RH.Exchange167.B2Q j i := by
  intro i j
  simp only [massQ, RH.Exchange167.B2Q, Matrix.map_apply]
  exact_mod_cast RH.Exchange167.photon_balance_two i j

/-- Row sums 3 over ℚ: the tree's `RH.Exchange167.rowsum_two`. -/
theorem rowQ : ∀ i, ∑ j, RH.Exchange167.B2Q i j = 3 := by
  intro i
  simp only [RH.Exchange167.B2Q, Matrix.map_apply]
  exact_mod_cast RH.Exchange167.rowsum_two i

/-- **§5.5.10 over ℤ**: `dᵀ diag(m_a B_ab) d = 2 diag(m)(3I − B₂(167))`, from the tree's detailed balance and row sums. -/
theorem brandt_incid_sq :
    (incid (Fin 15) ℤ)ᵀ * Matrix.diagonal (conductance mass167 B167) * incid (Fin 15) ℤ =
      (2 : ℤ) • (Matrix.diagonal mass167 * ((3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) - B167)) :=
  incid_sq B167 mass167 3 RH.Exchange167.photon_balance_two RH.Exchange167.rowsum_two

/-- **§5.5.10: `d*d = 3I − B₂(167) = H`.** The chapter's Hamiltonian is the weighted Laplacian of the 2-isogeny
network. -/
theorem brandt_dstar_mul_incid :
    dstar massQ RH.Exchange167.B2Q * incid (Fin 15) ℚ = (3 : ℚ) • 1 - RH.Exchange167.B2Q :=
  dstar_mul_incid _ _ 3 massQ_ne_zero balanceQ rowQ

/-- **`𝒟²` on the vertex block is `H`.** -/
theorem brandt_dirac_sq_vertex :
    (dirac massQ RH.Exchange167.B2Q * dirac massQ RH.Exchange167.B2Q).toBlocks₁₁ =
      (3 : ℚ) • 1 - RH.Exchange167.B2Q := by
  rw [dirac_sq, Matrix.toBlocks_fromBlocks₁₁, brandt_dstar_mul_incid]

/-- **The triple at 167**: `𝒟` odd, self-adjoint for the weighted product, commuting with the real structure, with the
first-order condition. -/
theorem brandt_triple :
    grading * dirac massQ RH.Exchange167.B2Q = -(dirac massQ RH.Exchange167.B2Q * grading) ∧
    (weight massQ RH.Exchange167.B2Q * dirac massQ RH.Exchange167.B2Q)ᵀ =
      weight massQ RH.Exchange167.B2Q * dirac massQ RH.Exchange167.B2Q ∧
    realStr * dirac massQ RH.Exchange167.B2Q = dirac massQ RH.Exchange167.B2Q * realStr ∧
    (realStr : Matrix (Fin 15 ⊕ (Fin 15 × Fin 15)) _ ℚ) * realStr = 1 ∧
    (∀ a b : Fin 15 → ℚ,
      (dirac massQ RH.Exchange167.B2Q * repSource a - repSource a * dirac massQ RH.Exchange167.B2Q) * repTarget b -
        repTarget b * (dirac massQ RH.Exchange167.B2Q * repSource a -
          repSource a * dirac massQ RH.Exchange167.B2Q) = 0) :=
  ⟨grading_anticomm _ _, weighted_dirac_symm _ _ massQ_ne_zero, real_structure_dirac _ _ balanceQ,
    real_structure_sq, fun a b => order_one _ _ a b⟩

/-- **38 oriented non-loop support edges**; the 15 + 38 = 53 of the chapter's `𝒦` are the vertices and these. -/
theorem oriented_edges :
    (Finset.univ.filter fun e : Fin 15 × Fin 15 => e.1 ≠ e.2 ∧ B167 e.1 e.2 ≠ 0).card = 38 := by
  decide +kernel

end Level167

end RH.ThesisCh5.Triple
