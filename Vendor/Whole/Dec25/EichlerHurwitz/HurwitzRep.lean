import Vendor.Whole.Dec25.EichlerHurwitz.SymPower
import Vendor.Nov02.DLadderFour

/-!
# The Hurwitz order on binary forms of degree `n`: the representation, its character, its adjoint

Part A1 and A2 of the link between ym_gap's half-step sums and the Hecke eigenvalues of level 2, for every `n` and every
norm `m`.

**Used by name.** The tree's Hurwitz order `RH.DLadder.Four.ℌ` (`Vendor/Nov02/DLadderFour.lean`, the `ℤ`-span of
`1, i, j, ω` in `ℍ[ℚ]`; by `RH.ColourLattice.hur_eq_hurwitzOrder` the same set as the other two Hurwitz orders of the tree)
with `crd`, `crd_spec`, `hq_re`, `nrm`, `nrm_cast`, `hstar`, `hstar_val`, `hstar_hstar`, `nrm_hstar`, `S`, `mem_S`;
`RH.EichlerHurwitz.symMat` and its lemmas (`SymPower.lean`, on grh-compact's `symPowMatrix`); the tree's `Sym^n` trace
`RH.LefschetzTau.symTrace` and `RH.RankinPower.symTrace_eq_symSum`.

**Here.**
* `qmat : ℍ[ℚ] →+* M₂(ℂ)`, `x₀ + x₁i + x₂j + x₃k ↦ [[x₀ + x₁i, x₂ + x₃i], [−x₂ + x₃i, x₀ − x₁i]]` (ym_gap's embedding);
  `qmat_star` (conjugation is `ᴴ`), `trace_qmat` (`2 Re`), `det_qmat` (the norm), `qmat_natCast`.
* `ρ n x = symMat n (qmat x)` for `x ∈ ℌ`: `ρ_mul`, `ρ_one`, `ρ_natCast` (`ρ n c = cⁿ`), **`trace_ρ`**
  (`tr ρ n x = symTrace n (tr x) (N x)`, `tr x = htr x = 2 Re x ∈ ℤ`), `trace_ρ_eq_symSum` (`= ∑ αⁱβ^{n−i}` for any
  `α + β = tr x`, `αβ = N x`), **`gram_mul_ρ_hstar`** (`G ρ(x̄) = ρ(x)ᴴ G`: the Fock form, positive, is invariant and
  `ρ(x̄)` is the adjoint of `ρ(x)`); `ρU n x = √G ρ(x) √G⁻¹` with `ρU_mul`, `ρU_one`, **`ρU_hstar`** (`ρU(x̄) = ρU(x)ᴴ`).
* `B n m = ∑_{x ∈ S m} ρ n x`, `heckeTr n m = ∑_{x ∈ S m} symTrace n (tr x) m`; **`trace_B`**: `tr B n m = heckeTr n m`.
  **Self-adjoint**: `B_conjTranspose_mul_gram` (`Bᴴ G = G B`), `isHermitian_gram_mul_B`; `BU n m = √G B √G⁻¹`
  (`BU_eq`) with **`BU_isHermitian`** and **`isSymmetric_BU`** (a symmetric operator on `EuclideanSpace ℂ (Fin (n+1))`,
  the form in which `Mathlib.Analysis.InnerProductSpace.JointEigenspace` takes it).

The instances: grh-compact's port makes `Classical.decEq` an instance (`Lib.General.LinearAlgebra.Base`); it is erased
here, so that equality of Hurwitz quaternions is decided by `Classical.propDecidable` as in `DLadderFour`'s statements,
and the computable equality of `Fin n` is put back.
-/

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerHurwitz

open RH.DLadder.Four Matrix Finset Quaternion

/-- The matrix of a rational quaternion. -/
def qmatFun (q : ℍ[ℚ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

/-- **The matrix of a quaternion**, `x₀ + x₁i + x₂j + x₃k ↦ [[x₀ + x₁i, x₂ + x₃i], [−x₂ + x₃i, x₀ − x₁i]]` (ym_gap's
`HalfStepOperators.m11, m12, m21, m22`), a ring homomorphism `ℍ[ℚ] → M₂(ℂ)`. -/
def qmat : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := qmatFun
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qmatFun, Complex.ext_iff]
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qmatFun, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qmatFun, Complex.ext_iff]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qmatFun, Complex.ext_iff] <;> ring

lemma qmat_apply (q : ℍ[ℚ]) : qmat q = qmatFun q := rfl

/-- Conjugation is the conjugate transpose. -/
theorem qmat_star (q : ℍ[ℚ]) : qmat (star q) = (qmat q)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qmat_apply, qmatFun, Complex.ext_iff, Matrix.conjTranspose_apply]

theorem trace_qmat (q : ℍ[ℚ]) : (qmat q).trace = ((2 * q.re : ℚ) : ℂ) := by
  rw [Matrix.trace_fin_two, qmat_apply]
  simp [qmatFun, Complex.ext_iff]
  ring

theorem det_qmat (q : ℍ[ℚ]) : (qmat q).det = ((Quaternion.normSq q : ℚ) : ℂ) := by
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  push_cast
  apply Complex.ext <;> simp [qmat_apply, qmatFun, pow_two] <;> ring

theorem qmat_natCast (k : ℕ) : qmat (k : ℍ[ℚ]) = (k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]

/-! ## The representation of the Hurwitz order on binary forms of degree `n` -/

/-- The trace `2 Re x` of a Hurwitz quaternion, an integer: for `x = m + n i + r j + s ω` it is `2m + s`. -/
def htr (x : ℌ) : ℤ := 2 * (crd x).1 + (crd x).2.2.2

theorem htr_cast (x : ℌ) : ((htr x : ℤ) : ℚ) = 2 * (x : ℍ[ℚ]).re := by
  rw [crd_spec x, hq_re, htr]; push_cast; ring

/-- **`ρ n x`**: the action of the Hurwitz quaternion `x` on the binary forms of degree `n`, the `n`-th symmetric power
of its matrix. -/
def ρ (n : ℕ) (x : ℌ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := symMat n (qmat x)

theorem ρ_mul (n : ℕ) (x y : ℌ) : ρ n (x * y) = ρ n x * ρ n y := by
  rw [ρ, Subring.coe_mul, map_mul, symMat_mul]; rfl

theorem ρ_one (n : ℕ) : ρ n 1 = 1 := by
  rw [ρ, Subring.coe_one, map_one, symMat_one]

/-- **`ρ n c = cⁿ`** for a rational integer `c`. -/
theorem ρ_natCast (n k : ℕ) : ρ n (k : ℌ) = ((k : ℂ) ^ n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rw [ρ, Subring.coe_natCast, qmat_natCast, symMat_smul_one]

/-- **The Fock form is invariant**: `ρ n x̄` is the adjoint of `ρ n x` for `⟨u, v⟩ = uᴴ G v`, `G = gram n`. -/
theorem gram_mul_ρ_hstar (n : ℕ) (x : ℌ) : gram n * ρ n (hstar x) = (ρ n x)ᴴ * gram n := by
  rw [ρ, hstar_val, qmat_star, gram_mul_symMat_conjTranspose]; rfl

/-- `ρ n x` in an orthonormal basis of the Fock form. -/
def ρU (n : ℕ) (x : ℌ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := symMatU n (qmat x)

theorem ρU_mul (n : ℕ) (x y : ℌ) : ρU n (x * y) = ρU n x * ρU n y := by
  rw [ρU, Subring.coe_mul, map_mul, symMatU_mul]; rfl

theorem ρU_one (n : ℕ) : ρU n 1 = 1 := by
  rw [ρU, Subring.coe_one, map_one, symMatU_one]

/-- **`ρU n x̄ = (ρU n x)ᴴ`**: in the orthonormal basis `ρ` is a `*`-representation. -/
theorem ρU_hstar (n : ℕ) (x : ℌ) : ρU n (hstar x) = (ρU n x)ᴴ := by
  rw [ρU, hstar_val, qmat_star, symMatU_conjTranspose]; rfl

theorem ρU_eq (n : ℕ) (x : ℌ) : ρU n x = gramSqrt n * ρ n x * gramSqrtInv n := rfl

/-- **The character of `ρ n`**: for `α + β = tr x = 2 Re x`, `αβ = N x`, `tr ρ n x = ∑_{i ≤ n} αⁱβ^{n−i}`. -/
theorem trace_ρ_eq_symSum (n : ℕ) (x : ℌ) (α β : ℂ) (h1 : α + β = htr x) (h2 : α * β = nrm x) :
    (ρ n x).trace = RH.RankinPower.symSum α β n := by
  obtain ⟨α', β', h1', h2', h⟩ := exists_trace_symMat n (qmat x)
  have ht : (qmat x).trace = ((htr x : ℤ) : ℂ) := by
    rw [trace_qmat, ← htr_cast, Rat.cast_intCast]
  have hd : (qmat x).det = ((nrm x : ℤ) : ℂ) := by
    rw [det_qmat, ← nrm_cast]; push_cast; rfl
  rw [ρ, h, ← RH.RankinPower.symTrace_eq_symSum (htr x) (nrm x) α' β' (h1'.trans ht) (h2'.trans hd),
    RH.RankinPower.symTrace_eq_symSum (htr x) (nrm x) α β h1 (by rw [h2]; push_cast; rfl)]

/-- **The character of `ρ n`, by the tree's `Sym^n` trace**: `tr ρ n x = h_n(tr x, N x)`, `RH.LefschetzTau.symTrace`
(`h₀ = 1`, `h₁ = t`, `h_{k+2} = t h_{k+1} − N h_k`). -/
theorem trace_ρ (n : ℕ) (x : ℌ) : (ρ n x).trace = (RH.LefschetzTau.symTrace n (htr x) (nrm x) : ℂ) := by
  obtain ⟨α, β, h1, h2, h⟩ := exists_trace_symMat n (qmat x)
  have ht : (qmat x).trace = ((htr x : ℤ) : ℂ) := by
    rw [trace_qmat, ← htr_cast, Rat.cast_intCast]
  have hd : (qmat x).det = ((nrm x : ℤ) : ℂ) := by
    rw [det_qmat, ← nrm_cast]; push_cast; rfl
  rw [ρ, h, RH.RankinPower.symTrace_eq_symSum (htr x) (nrm x) α β (h1.trans ht) (h2.trans hd)]

/-! ## The sums over the Hurwitz quaternions of norm `m` -/

/-- **`B n m = ∑_{N x = m} ρ n x`**, the sum over the Hurwitz quaternions of norm `m` (`RH.DLadder.Four.S m`) of their
action on the binary forms of degree `n` (ym_gap's `opSum n m`, up to its factor `2ⁿ` from doubled coordinates). -/
def B (n m : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ x ∈ S m, ρ n x

/-- **`heckeTr n m = ∑_{N x = m} h_n(tr x, m)`**, ym_gap's `HalfStepLetters.heckeTr` for every norm. -/
def heckeTr (n m : ℕ) : ℤ := ∑ x ∈ S m, RH.LefschetzTau.symTrace n (htr x) m

/-- **`tr B n m = heckeTr n m`.** -/
theorem trace_B (n m : ℕ) : (B n m).trace = heckeTr n m := by
  rw [B, Matrix.trace_sum, heckeTr, Int.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [trace_ρ, mem_S.mp hx]

/-- Conjugation permutes the elements of norm `m`. -/
lemma sum_S_hstar {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℌ → M) :
    ∑ x ∈ S m, f (hstar x) = ∑ x ∈ S m, f x :=
  Finset.sum_nbij' hstar hstar (fun x hx => by rw [mem_S, nrm_hstar]; exact mem_S.mp hx)
    (fun x hx => by rw [mem_S, nrm_hstar]; exact mem_S.mp hx) (fun x _ => hstar_hstar x)
    (fun x _ => hstar_hstar x) (fun x _ => rfl)

lemma gram_conjTranspose (n : ℕ) : (gram n)ᴴ = gram n := by
  rw [gram, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

/-- **`B n m` is self-adjoint for the Fock form**: `B n mᴴ · G = G · B n m`. -/
theorem B_conjTranspose_mul_gram (n m : ℕ) : (B n m)ᴴ * gram n = gram n * B n m := by
  rw [B, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x ∈ S m, (ρ n x)ᴴ * gram n = ∑ x ∈ S m, gram n * ρ n (hstar x) :=
        Finset.sum_congr rfl fun x _ => (gram_mul_ρ_hstar n x).symm
    _ = ∑ x ∈ S m, gram n * ρ n x := sum_S_hstar m (fun x => gram n * ρ n x)

theorem isHermitian_gram_mul_B (n m : ℕ) : (gram n * B n m).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, gram_conjTranspose, B_conjTranspose_mul_gram]

/-- `B n m` in an orthonormal basis of the Fock form. -/
def BU (n m : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ x ∈ S m, ρU n x

theorem BU_eq (n m : ℕ) : BU n m = gramSqrt n * B n m * gramSqrtInv n := by
  rw [BU, B, Finset.mul_sum, Finset.sum_mul]; rfl

/-- **`BU n m` is Hermitian.** -/
theorem BU_isHermitian (n m : ℕ) : (BU n m).IsHermitian := by
  rw [Matrix.IsHermitian, BU, Matrix.conjTranspose_sum]
  calc ∑ x ∈ S m, (ρU n x)ᴴ = ∑ x ∈ S m, ρU n (hstar x) :=
        Finset.sum_congr rfl fun x _ => (ρU_hstar n x).symm
    _ = ∑ x ∈ S m, ρU n x := sum_S_hstar m (ρU n)

/-- **`BU n m` is a symmetric operator** on `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isSymmetric_BU (n m : ℕ) : (Matrix.toEuclideanLin (BU n m)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (BU_isHermitian n m)

end RH.EichlerHurwitz

#print axioms RH.EichlerHurwitz.ρ_mul
#print axioms RH.EichlerHurwitz.ρ_natCast
#print axioms RH.EichlerHurwitz.trace_ρ
#print axioms RH.EichlerHurwitz.trace_ρ_eq_symSum
#print axioms RH.EichlerHurwitz.gram_mul_ρ_hstar
#print axioms RH.EichlerHurwitz.ρU_hstar
#print axioms RH.EichlerHurwitz.trace_B
#print axioms RH.EichlerHurwitz.B_conjTranspose_mul_gram
#print axioms RH.EichlerHurwitz.BU_isHermitian
#print axioms RH.EichlerHurwitz.isSymmetric_BU
