import Mathlib

/-!
# A monodromy string is a spin: the lowering operator on `Sym^r` of the plane

Mined from OpenAI's release of 31 December 2026, "The arithmetic tensor curve": paper V ("Weight–monodromy and Frobenius
semisimplicity"), §1 and Theorems 1.1, 1.3; paper IX ("Higgs bundles, logarithmic connections, and orders of vanishing"),
Example 9.3 (the nodal curve `y² + xy = x³ + p`).

**Theirs.** The positions along a monodromy string come from a symmetric power of the standard representation of `SU(2)`
(V, §1). On `Sym^r` of the nodal curve's plane, monodromy `N` sends `e₂ ↦ e₁ ↦ 0`, and on the lift of `e₂^r` the string
has `N^{r+1}` landing on `r! e₁^r`; at `r = 3` the images are `e₂³, 3e₁e₂², 6e₁²e₂, 6e₁³` (IX, Example 9.3). The weight
`w(V) = (2/(d[F:ℚ])) Σ h` is an integer (V, Theorem 1.1) and a nonzero grade has `|j| ≤ min(w − 2a, 2b − w)` (Theorem 1.3).

**Proved here**, on `MvPolynomial (Fin 2) ℚ` with `e₁ = X 0`, `e₂ = X 1` and `N = e₁ ∂/∂e₂` (`lower`):
* **`lower_monomial`**: `N(e₁^a e₂^b) = b · e₁^{a+1} e₂^{b−1}`.
* **`string_iterate`**: `N^k (e₂^r) = r(r−1)⋯(r−k+1) · e₁^k e₂^{r−k}` for `k ≤ r`.
* **`string_length`**: `N^r (e₂^r) = r! e₁^r ≠ 0` and `N^{r+1} (e₂^r) = 0`: the string has length exactly `r + 1`,
  the dimension of spin `r/2`.
* **`string_three`**: OpenAI's `r = 3` row, `e₂³ ↦ 3e₁e₂² ↦ 6e₁²e₂ ↦ 6e₁³ ↦ 0`.
* **`sym_weight`**: the Hodge–Tate labels `0, 1, …, r` of `Sym^r` of an elliptic curve give `2 Σ h = r (r + 1)`, so
  `w(Sym^r) = r`; and **`sym_bound`**: with labels in `[0, r]`, `min(w − 2a, 2b − w) = r`, attained by the string above.

**What it teaches.** At a prime of bad reduction the string of `Sym^r` is the spin-`r/2` representation: `r + 1` positions,
`N^r ≠ 0`, `N^{r+1} = 0`, and the Frobenius eigenvalues step by `q` along it. That is the `SU(2)` of the tree's
`RH.PrimePlaquette` (spin `k/2` weighted `r^k/(k + 1)`, `returnLaw_ratio`): the prime's `SU(2)` and the monodromy `SU(2)` are
one group, and the length of a string is `2 · spin + 1` (Tom: spin `= (N − 1)/2`).

**Not proved here.** The weight–monodromy theorem itself, the Frobenius eigenvalues along the string, and the identification
with `PrimePlaquette`'s `SU(2)`, which is OpenAI's statement (V, §1) read against ours, not a Lean join.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KummerPhoton

open MvPolynomial

/-- **Monodromy on the plane's symmetric powers**: `N = e₁ ∂/∂e₂`. -/
def lower : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  LinearMap.mulLeft ℚ (X 0) ∘ₗ (pderiv 1 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) _).toLinearMap

theorem lower_apply (f : MvPolynomial (Fin 2) ℚ) : lower f = X 0 * pderiv 1 f := rfl

/-- **`N(e₁^a e₂^b) = b e₁^{a+1} e₂^{b−1}`.** -/
theorem lower_monomial (a b : ℕ) :
    lower (X 0 ^ a * X 1 ^ b) = (b : ℚ) • (X 0 ^ (a + 1) * X 1 ^ (b - 1)) := by
  rw [lower_apply, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, smul_eq_C_mul, map_natCast]
  simp only [pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_zero, add_zero, smul_eq_mul,
    nsmul_eq_mul, mul_one, mul_zero]
  ring

/-- **The string**: `N^k (e₂^r) = r(r−1)⋯(r−k+1) e₁^k e₂^{r−k}`. -/
theorem string_iterate (r : ℕ) : ∀ k, k ≤ r →
    (⇑lower)^[k] (X 1 ^ r) = (r.descFactorial k : ℚ) • (X 0 ^ k * X 1 ^ (r - k)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), map_smul, lower_monomial, smul_smul, Nat.descFactorial_succ]
    congr 1
    push_cast [Nat.cast_sub (show k ≤ r by omega)]; ring

/-- **The string has length exactly `r + 1`**: `N^r (e₂^r) = r! e₁^r ≠ 0`, `N^{r+1} (e₂^r) = 0`. -/
theorem string_length (r : ℕ) :
    (⇑lower)^[r] (X 1 ^ r) = (r.factorial : ℚ) • X 0 ^ r ∧ (⇑lower)^[r] (X 1 ^ r) ≠ 0 ∧
      (⇑lower)^[r + 1] (X 1 ^ r) = 0 := by
  have h := string_iterate r r le_rfl
  rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    refine smul_ne_zero (by exact_mod_cast r.factorial_ne_zero) ?_
    exact pow_ne_zero _ (X_ne_zero 0)
  · rw [Function.iterate_succ_apply', h, map_smul]
    have : lower (X 0 ^ r) = 0 := by
      have := lower_monomial r 0
      simpa using this
    rw [this, smul_zero]

/-- **OpenAI's row at `r = 3`**: `e₂³ ↦ 3e₁e₂² ↦ 6e₁²e₂ ↦ 6e₁³ ↦ 0`. -/
theorem string_three :
    lower (X 1 ^ 3) = (3 : ℚ) • (X 0 * X 1 ^ 2) ∧
      (⇑lower)^[2] (X 1 ^ 3) = (6 : ℚ) • (X 0 ^ 2 * X 1) ∧
      (⇑lower)^[3] (X 1 ^ 3) = (6 : ℚ) • X 0 ^ 3 ∧
      (⇑lower)^[4] (X 1 ^ 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := string_iterate 3 1 (by norm_num)
    simpa [Nat.descFactorial] using this
  · have := string_iterate 3 2 (by norm_num)
    simp only [Nat.descFactorial] at this
    rw [this]; norm_num
  · have := (string_length 3).1
    rw [this]; norm_num [Nat.factorial]
  · exact (string_length 3).2.2

/-- **The weight of `Sym^r`**: labels `0, …, r` once each give `2 Σ h = r (r + 1)`, so `w = 2 Σ h/(r + 1) = r`. -/
theorem sym_weight (r : ℕ) : 2 * (∑ i ∈ Finset.range (r + 1), i) = r * (r + 1) := by
  rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]; ring

/-- **The bound of V, Theorem 1.3, for `Sym^r`**: with labels in `[0, r]` and `w = r`, `min(w − 2a, 2b − w) = r`. -/
theorem sym_bound (r : ℕ) : min ((r : ℤ) - 2 * 0) (2 * r - r) = r := by
  simp; omega

end RH.KummerPhoton

#print axioms RH.KummerPhoton.lower_monomial
#print axioms RH.KummerPhoton.string_iterate
#print axioms RH.KummerPhoton.string_length
#print axioms RH.KummerPhoton.string_three
#print axioms RH.KummerPhoton.sym_weight
#print axioms RH.KummerPhoton.sym_bound
