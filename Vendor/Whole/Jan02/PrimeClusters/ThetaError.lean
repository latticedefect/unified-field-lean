import Mathlib

-- Ported from google-deepmind/formal-papers (Apache-2.0), commit 8391c739c56881e15eedc60678b787bd7d558f9f,
-- PaperLib/NumberTheory/Sieve/BombieriVinogradov.lean: only the definitions of the error of `θ` in progressions.

/-!
# The error of `θ` in arithmetic progressions: definitions

`thetaIntMod x q a` is the sum of `log p` over primes `p ≤ x`, `p ≡ a mod q`; `maxThetaModError x q` is the largest
`|θ(x; q, a) − θ(x)/φ(q)|` over the classes `a` prime to `q`. DeepMind's own proof of Bombieri–Vinogradov is not ported:
its statement is `ThetaBombieriVinogradov` here, and `ThetaBV.lean` proves it from the tree's primes in progressions.
-/

open Finset

namespace Chebyshev

/-- Modular progression Chebyshev prime-log function $\vartheta(x; q, a)$ on `ZMod q`. -/
noncomputable def thetaMod (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p

/-- Definitional formula for `Chebyshev.thetaMod`. -/
theorem thetaMod_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaMod q a x =
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p := by
  rfl

/-- Integer-residue progression Chebyshev prime-log function $\vartheta(x; q, a)$. -/
noncomputable def thetaIntMod (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p

/-- Definitional formula for `Chebyshev.thetaIntMod`. -/
theorem thetaIntMod_def (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaIntMod x q a =
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p := by rfl

/-- Bridge identifying `Chebyshev.thetaIntMod` with `Chebyshev.thetaMod` on `ZMod q`. -/
@[simp, grind =]
theorem thetaIntMod_eq_thetaMod (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaIntMod x q a = thetaMod q (a : ZMod q) x := by
  rw [thetaIntMod_def, thetaMod_def]
  refine sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]

/-- Maximum coprime progression error $E_\vartheta(x; q)$ relative to $\vartheta(x)/\varphi(q)$. -/
noncomputable def maxThetaModError (x : ℝ) (q : ℕ) : ℝ :=
  ((((range q).filter (·.Coprime q)).sup
    fun a : ℕ ↦ Real.toNNReal |thetaIntMod x q a - Chebyshev.theta x / q.totient| : NNReal) : ℝ)

/-- Definitional formula for `Chebyshev.maxThetaModError`. -/
theorem maxThetaModError_def (x : ℝ) (q : ℕ) : maxThetaModError x q =
    ((((range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal |thetaIntMod x q a - Chebyshev.theta x / q.totient| : NNReal) : ℝ) := by rfl

/-- At modulus $q = 0$, `Chebyshev.maxThetaModError` vanishes. -/
@[simp, grind =] theorem maxThetaModError_zero_right (x : ℝ) : maxThetaModError x 0 = 0 := by
  simp [maxThetaModError_def]

/-- Nonnegativity of `Chebyshev.maxThetaModError`. -/
@[simp] theorem maxThetaModError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxThetaModError x q :=
  NNReal.coe_nonneg _

/-- Residue congruence invariance of `Chebyshev.thetaIntMod`. -/
theorem thetaIntMod_congr (x : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    thetaIntMod x q a = thetaIntMod x q b := by
  simp only [thetaIntMod_eq_thetaMod, (ZMod.intCast_eq_intCast_iff a b q).mpr hab]

/-- Canonical coprime representative in $[0, q)$ for $a \in \mathbb{Z}$ coprime to $q \ge 1$. -/
theorem exists_mem_range_coprime_modEq {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    ∃ r ∈ (range q).filter (·.Coprime q), (r : ℤ) ≡ a [ZMOD q] := by
  have hq_pos : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  let r : ℕ := (a % (q : ℤ)).toNat
  have hr_mod : (r : ℤ) ≡ a [ZMOD q] :=
    Int.toNat_of_nonneg (Int.emod_nonneg a hq_pos.ne') ▸ Int.mod_modEq a q
  refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (by have := Int.emod_lt_of_pos a hq_pos; omega), ?_⟩,
    hr_mod⟩
  have hcast : ((r : ℕ) : ZMod q) = (a : ZMod q) := by
    simpa using (ZMod.intCast_eq_intCast_iff (r : ℤ) a q).mpr hr_mod
  rw [← ZMod.isUnit_iff_coprime, hcast]
  rcases hc with ⟨u, v, huv⟩
  have hcast2 := congr_arg (Int.cast : ℤ → ZMod q) huv
  push_cast at hcast2
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hcast2
  exact IsUnit.of_mul_eq_one (u : ZMod q) hcast2

/-- Pointwise progression error bound for `Chebyshev.thetaIntMod` on coprime classes ($q \ge 1$). -/
theorem abs_thetaIntMod_sub_le_maxThetaModError (x : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    |thetaIntMod x q a - Chebyshev.theta x / q.totient| ≤ maxThetaModError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← thetaIntMod_congr x q hr_mod, maxThetaModError_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal |thetaIntMod x q b - Chebyshev.theta x / q.totient|) hr_mem)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Upper-bound criterion for `Chebyshev.maxThetaModError`. -/
theorem maxThetaModError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (range q).filter (·.Coprime q),
      |thetaIntMod x q a - Chebyshev.theta x / q.totient| ≤ B) :
    maxThetaModError x q ≤ B := by
  rw [maxThetaModError_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (h a ha)

/-- **Bombieri–Vinogradov for `θ`**, as a statement: DeepMind's `exists_sum_Icc_maxThetaModError_le` word for word. It is the one
analytic input of the sieve. Proved in `ThetaBV.lean` from the tree's primes in progressions. -/
def ThetaBombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 Q, Chebyshev.maxThetaModError x q) ≤ C * x / (Real.log x) ^ A

end Chebyshev
