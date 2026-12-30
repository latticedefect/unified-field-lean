import Vendor.Whole.Dec30.OneRule.GoldenPlane
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Every integer: a Hecke family through `B₂(167)` has every eigenvalue in `ℤ[φ]`

Tom, 2026-12-30: "now do it for all prime and intergers".

**What the tree has.** Brandt matrices at every prime, on the class set of a quaternion order
(`CerednikDrinfeld.classSetHeckeMatrix _ (QuaternionAlgebra.primeHeckeSet Λ ℓ)`), and the theorem that they commute at coprime
primes (`QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime`, proved, in
`intake/raw/thesis_rh/lean_rh_final/FLTPort/`, not built at this pin). What it does not have is the bijection between that class
set at 167 and `Fin 15` under which the matrix at 2 is `brandt167`. So the statement here is for every family of whole
matrices with the Hecke relations, commuting prime operators, and `T₂ = B₂(167)`; the Brandt family at 167 is one, by those two
facts.

LMFDB (167.2.a.a, read 2026-12-30): dimension 2, Hecke field `x² − x − 1`, Hecke ring index 1, Atkin–Lehner eigenvalue `+1`,
analytic rank 1, traces `−1, −1, −1` at `n = 2, 3, 4`; 167.2.a.b: dimension 12, eigenvalue `−1`. So the golden plane is the
whole `+1` part of Atkin–Lehner, and its coefficient ring is exactly `ℤ[φ]`.

* **`commute_all`**: every `T n`, `n ≥ 1`, commutes with `B₂(167)`: by induction over prime powers and coprime products
  (`Nat.recOnPrimeCoprime`), with the commutant of `B₂` closed under products, sums and whole multiples.
* **`golden_every_n`**: so every `T n` acts by `a + bφ` and `a + b(1 − φ)` on the two waves, `a, b ∈ ℤ`.
* **`eigen_mul`**, **`eigen_pow`**: on a common eigenvector the eigenvalues follow the Hecke relations,
  `λ_{mn} = λ_m λ_n` for coprime `m, n` and `λ_{p^{k+2}} = λ_p λ_{p^{k+1}} − c_p λ_{p^k}`.
* **`shadow_integral`**: the two conjugate eigenvalues add to `2a + b` and multiply to `a² + ab − b²`, whole numbers: what is
  seen over `ℤ` is the trace and the norm.

**Triviality check.** With `golden_traces` in hand this is bookkeeping; the content is that the induction needs only the prime
operators to commute with one another, so a single fact about the Hecke algebra gives every integer.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneRule

open Matrix RH.Connect.BrandtGolden

/-- **A Hecke family through `B₂(167)`**: whole `15 × 15` matrices with `T₁ = 1`, `T_{mn} = T_m T_n` for coprime `m, n`,
`T_{p^{k+2}} = T_p T_{p^{k+1}} − c_p T_{p^k}` (`c_p = p` away from the level, `0` at it), commuting prime operators, and
`T₂ = B₂(167)`. -/
structure HeckeFamily where
  T : ℕ → Matrix (Fin 15) (Fin 15) ℤ
  c : ℕ → ℤ
  one : T 1 = 1
  mul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n
  pow : ∀ p k, p.Prime → T (p ^ (k + 2)) = T p * T (p ^ (k + 1)) - c p • T (p ^ k)
  comm : ∀ p q, p.Prime → q.Prime → Commute (T p) (T q)
  two : T 2 = brandt167

variable (F : HeckeFamily)

theorem HeckeFamily.prime_comm {p : ℕ} (hp : p.Prime) : Commute (F.T p) brandt167 := by
  rw [← F.two]; exact F.comm p 2 hp Nat.prime_two

theorem HeckeFamily.prime_pow_comm {p : ℕ} (hp : p.Prime) (k : ℕ) : Commute (F.T (p ^ k)) brandt167 := by
  induction k using Nat.twoStepInduction with
  | zero => rw [pow_zero, F.one]; exact Commute.one_left _
  | one => rw [pow_one]; exact F.prime_comm hp
  | more k h0 h1 =>
    rw [F.pow p k hp]
    exact ((F.prime_comm hp).mul_left h1).sub_left (h0.smul_left (F.c p))

/-- **Every `T n` commutes with `B₂(167)`.** -/
theorem HeckeFamily.commute_all : ∀ n, 0 < n → Commute (F.T n) brandt167 := by
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | prime_pow p k hp => intro _; exact F.prime_pow_comm hp k
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [F.mul a b hab]
    exact (iha (by omega)).mul_left (ihb (by omega))

/-- **Every eigenvalue at every integer is in `ℤ[φ]`**, and the two waves are conjugate. -/
theorem HeckeFamily.golden_every_n (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℤ, matR (F.T n) *ᵥ wave (-Real.goldenRatio) = ((a : ℝ) + b * Real.goldenRatio) • wave (-Real.goldenRatio) ∧
      matR (F.T n) *ᵥ wave (Real.goldenRatio - 1) = ((a : ℝ) + b * (1 - Real.goldenRatio)) • wave (Real.goldenRatio - 1) :=
  golden_traces (F.T n) (F.commute_all n hn).eq

theorem matR_mul (A B : Matrix (Fin 15) (Fin 15) ℤ) : matR (A * B) = matR A * matR B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem matR_sub (A B : Matrix (Fin 15) (Fin 15) ℤ) : matR (A - B) = matR A - matR B := by
  ext i j; simp [Matrix.map_apply]

theorem matR_smul (c : ℤ) (A : Matrix (Fin 15) (Fin 15) ℤ) : matR (c • A) = (c : ℝ) • matR A := by
  ext i j; simp only [matR, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

/-- **Multiplicative**: on a common eigenvector, `λ_{mn} = λ_m λ_n` for coprime `m, n`. -/
theorem HeckeFamily.eigen_mul {m n : ℕ} (h : Nat.Coprime m n) {u : Fin 15 → ℝ} {α β : ℝ}
    (hm : matR (F.T m) *ᵥ u = α • u) (hn : matR (F.T n) *ᵥ u = β • u) : matR (F.T (m * n)) *ᵥ u = (α * β) • u := by
  rw [F.mul m n h, matR_mul, ← mulVec_mulVec, hn, mulVec_smul, hm, smul_smul, mul_comm]

/-- **The prime-power recursion**: `λ_{p^{k+2}} = λ_p λ_{p^{k+1}} − c_p λ_{p^k}`. -/
theorem HeckeFamily.eigen_pow {p k : ℕ} (hp : p.Prime) {u : Fin 15 → ℝ} {α β γ : ℝ}
    (h1 : matR (F.T p) *ᵥ u = α • u) (h2 : matR (F.T (p ^ (k + 1))) *ᵥ u = β • u) (h3 : matR (F.T (p ^ k)) *ᵥ u = γ • u) :
    matR (F.T (p ^ (k + 2))) *ᵥ u = (α * β - (F.c p : ℝ) * γ) • u := by
  rw [F.pow p k hp, matR_sub, matR_smul, matR_mul, sub_mulVec, ← mulVec_mulVec, h2, mulVec_smul, h1, smul_mulVec, h3,
    smul_smul, smul_smul, ← sub_smul, mul_comm β α]

/-- **The shadow over `ℤ`**: the two conjugate eigenvalues add to `2a + b` and multiply to `a² + ab − b²`. -/
theorem shadow_integral (a b : ℤ) :
    ((a : ℝ) + b * Real.goldenRatio) + ((a : ℝ) + b * (1 - Real.goldenRatio)) = ((2 * a + b : ℤ) : ℝ) ∧
      ((a : ℝ) + b * Real.goldenRatio) * ((a : ℝ) + b * (1 - Real.goldenRatio)) = ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℝ) := by
  constructor
  · push_cast; ring
  · push_cast; linear_combination (-(b : ℝ) ^ 2) * phi_sq

end RH.OneRule
