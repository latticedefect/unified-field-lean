import Vendor.Whole.Dec25.SpinCharacters.OneFunction
import Vendor.Whole.Dec25.SpinCharacters.Table

/-!
# The spin characters, 4: the two angles, and Eichler's link as a double character identity

Two angles meet in Eichler's link at the Hurwitz order.
* **The quaternion's angle.** A Hurwitz quaternion `x` of norm `m` divided by `√m` is a unit quaternion, an element of
  `SU(2)`; its class angle `θ_x ∈ [0, π]` has `cos θ_x = tr x / (2√m)` (`hurwitzAngle`; `|tr x| ≤ 2√m` because
  `(tr x)² ≤ 4 N x`, `htr_sq_le`). The character of `Sym^n` at `x` is `√m^n χ_n(θ_x)` (`symTrace_eq_angle`), so the
  Hurwitz sum is `heckeTr n m = √m^n ∑_{N x = m} χ_n(θ_x)` (`heckeTr_eq_angles`).
* **The form's angle.** A normalized Hecke eigenform of weight `k` has at a good prime `p` two roots
  `α + β = a(p)`, `αβ = p^{k−1}` (`exists_roots`, always over `ℂ`), and `a(p^r) = ∑_{i ≤ r} αⁱβ^{r−i}` for every `r`
  (`qCoeff_prime_pow_eq_symSum`, from the Hecke relation alone, for every weight and level; for the joint eigenvectors
  of Part C, `eigenval_prime_pow_eq_symSum`). When `a(p) = 2 p^{(k−1)/2} cos φ` (Ramanujan) this is
  `p^{r(k−1)/2} χ_r(φ)` (`qCoeff_prime_pow_angle`).

**The double character identity** (`double_character`): for `n ≥ 1` there are `invDim n` normalized Hecke eigenforms
`g_i` of weight `n + 2` on `Γ₀(2)` with, for every `m ≥ 1`,
`√m^n · ∑_{N x = m} χ_n(θ_x) = 24 · ∑_i a_{g_i}(m)`:
a character of spin `n/2` in the quaternions' angles on the left. At `m = p^k`, `p` odd (`double_character_prime_pow`),
the right side is `24 ∑_i h_k(α_i, β_i)`, characters of spin `k/2` in the forms' roots; under Ramanujan for the `g_i`
(a hypothesis, `double_character_angles`) it is `24 ∑_i p^{k(n+1)/2} χ_k(φ_i)`: spin `n/2` in the quaternion's angle on
one side, spin `k/2` in the form's angle on the other.

**Used by name.** `OneFunction.lean`: `symSum_eq_of_rec`, `symSum_angle`, `angle_roots_add`, `angle_roots_mul`;
`RH.BoostRotation.heckePow`, `heckePow_rotation`, `su2Char`; Part A: `heckeTr`, `htr`, `S`, `mem_S`, `dbl`, `sq4_dbl`
(`Vendor/Nov02/DLadderFour.lean`); Part C: `eichler_link_all`, `eigenval`, `eigenval_prime_pow`,
`IsNormalizedEigenformWt` (`qCoeff_one`, `qCoeff_prime_pow_of_not_dvd`); `ModularFormClass.qCoeff`.

**Unconditional**: everything except `double_character_angles` and `qCoeff_prime_pow_angle`, whose hypothesis (the
form's `a(p)` written as `2 p^{(k−1)/2} cos φ` with `φ` real: Deligne's bound) is stated in the theorem.

The instances: as in Part C (grh-compact's `Classical.decEq` erased).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.SpinCharacters

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open RH.RankinPower (symSum)
open RH.BoostRotation (su2Char)

/-! ## The quaternion's angle -/

/-- The boost-rotation harmonic at integers is the tree's `LefschetzTau.symTrace`. -/
theorem heckePow_intCast (t q : ℤ) :
    ∀ n, RH.BoostRotation.heckePow (q : ℝ) (t : ℝ) n = (RH.LefschetzTau.symTrace n t q : ℝ)
  | 0 => by simp [RH.BoostRotation.heckePow, RH.LefschetzTau.symTrace]
  | 1 => by simp [RH.BoostRotation.heckePow, RH.LefschetzTau.symTrace]
  | n + 2 => by
    simp only [RH.BoostRotation.heckePow, RH.LefschetzTau.symTrace]
    rw [heckePow_intCast t q (n + 1), heckePow_intCast t q n]
    push_cast
    ring

/-- **The class angle of a Hurwitz quaternion of norm `m`**: `θ_x = arccos(tr x / (2√m)) ∈ [0, π]`. -/
def hurwitzAngle (m : ℕ) (x : ℌ) : ℝ := Real.arccos (((htr x : ℤ) : ℝ) / (2 * Real.sqrt m))

theorem hurwitzAngle_mem (m : ℕ) (x : ℌ) : hurwitzAngle m x ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- **`(tr x)² ≤ 4 N x`**: the trace of a Hurwitz quaternion of norm `m` is at most `2√m`. -/
theorem htr_sq_le {m : ℕ} {x : ℌ} (hx : x ∈ S m) : ((htr x : ℤ) : ℝ) ^ 2 ≤ 4 * m := by
  have h := sq4_dbl x
  rw [mem_S.mp hx] at h
  have e : htr x = (dbl x).1 := rfl
  have key : (htr x) ^ 2 ≤ 4 * (m : ℤ) := by
    rw [e]
    generalize dbl x = v at h ⊢
    obtain ⟨a, b, c, d⟩ := v
    simp only [sq4] at h
    dsimp only
    nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  exact_mod_cast key

/-- **`2√m cos θ_x = tr x`**. -/
theorem two_sqrt_mul_cos_hurwitzAngle {m : ℕ} (hm : 0 < m) {x : ℌ} (hx : x ∈ S m) :
    2 * Real.sqrt m * Real.cos (hurwitzAngle m x) = ((htr x : ℤ) : ℝ) := by
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hss : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
  have h1 : (((htr x : ℤ) : ℝ) / (2 * Real.sqrt m)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), mul_pow, hss]
    calc ((htr x : ℤ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) := htr_sq_le hx
      _ = 2 ^ 2 * (m : ℝ) := by norm_num
  have h2 := (sq_le_one_iff_abs_le_one _).1 h1
  rw [hurwitzAngle, Real.cos_arccos (abs_le.1 h2).1 (abs_le.1 h2).2]
  have := hs.ne'
  field_simp

/-- **The character of `Sym^n` at `x` is `√m^n χ_n(θ_x)`**. -/
theorem symTrace_eq_angle (n : ℕ) {m : ℕ} (hm : 0 < m) {x : ℌ} (hx : x ∈ S m) :
    ((RH.LefschetzTau.symTrace n (htr x) m : ℤ) : ℝ) = Real.sqrt m ^ n * su2Char n (hurwitzAngle m x) := by
  rw [← RH.BoostRotation.heckePow_rotation (by positivity : (0 : ℝ) ≤ m), two_sqrt_mul_cos_hurwitzAngle hm hx]
  have := heckePow_intCast (htr x) (m : ℤ) n
  push_cast at this
  exact this.symm

/-- **The Hurwitz sum in the quaternions' angles**: `heckeTr n m = √m^n ∑_{N x = m} χ_n(θ_x)`, `m ≥ 1`. -/
theorem heckeTr_eq_angles (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (heckeTr n m : ℝ) = Real.sqrt m ^ n * ∑ x ∈ S m, su2Char n (hurwitzAngle m x) := by
  rw [heckeTr, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => symTrace_eq_angle n hm hx

/-! ## The form's angle -/

/-- **Two roots always exist over `ℂ`**: `α + β = a`, `αβ = P`. -/
theorem exists_roots (a P : ℂ) : ∃ α β : ℂ, α + β = a ∧ α * β = P := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (a ^ 2 - 4 * P)
  exact ⟨(a + z) / 2, (a - z) / 2, by ring, by linear_combination (1 / 4 : ℂ) * hz⟩

/-- **The coefficients of a Hecke eigenform at prime powers are spin characters in its roots**: for a normalized Hecke
eigenform of any weight `k` and level `N` and a prime `p ∤ N`, with `α + β = a(p)`, `αβ = p^{k−1}`,
`a(p^r) = ∑_{i ≤ r} αⁱβ^{r−i}` for every `r`. No hypothesis beyond the Hecke relations. -/
theorem qCoeff_prime_pow_eq_symSum {k : ℤ} {N : ℕ} {f : CuspForm (Gamma0 N) k}
    (hf : IsNormalizedEigenformWt k N f) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {α β : ℂ}
    (h1 : α + β = qCoeff f p) (h2 : α * β = (p : ℂ) ^ (k - 1)) (r : ℕ) :
    qCoeff f (p ^ r) = symSum α β r := by
  refine (symSum_eq_of_rec α β (fun r => qCoeff f (p ^ r)) ?_ ?_ (fun r => ?_) r).symm
  · simp only [pow_zero]; exact hf.qCoeff_one
  · simp only [pow_one]; exact h1.symm
  · rw [hf.qCoeff_prime_pow_of_not_dvd p r hp hpN, h1, h2]

/-- **The same for the joint eigenvectors of Part C**: for an invariant eigenvector (`λ(1) = 1`) and an odd prime
`p`, with `α + β = λ(p)`, `αβ = p^{n+1}`, `λ(p^r) = h_r(α, β)` for every `r` (from `eigenval_prime_pow`). -/
theorem eigenval_prime_pow_eq_symSum (n : ℕ) (a : Idx n) (h1a : eigenval n a 1 = 1) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {α β : ℂ} (h1 : α + β = eigenval n a p) (h2 : α * β = (p : ℂ) ^ (n + 1)) (r : ℕ) :
    eigenval n a (p ^ r) = symSum α β r := by
  refine (symSum_eq_of_rec α β (fun r => eigenval n a (p ^ r)) ?_ ?_ (fun r => ?_) r).symm
  · simp only [pow_zero]; exact h1a
  · simp only [pow_one]; exact h1.symm
  · rw [eigenval_prime_pow n a hp hp2 r, h1, h2]

/-- **Under Ramanujan the roots are an angle**: if `a(p) = 2 p^{(k−1)/2} cos φ` (with `P = p^{k−1}` real), then
`a(p^r) = √P^r χ_r(φ)`. -/
theorem qCoeff_prime_pow_angle {k : ℤ} {N : ℕ} {f : CuspForm (Gamma0 N) k}
    (hf : IsNormalizedEigenformWt k N f) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {P φ : ℝ} (hP0 : 0 ≤ P)
    (hP : (P : ℂ) = (p : ℂ) ^ (k - 1)) (ha : qCoeff f p = ((2 * Real.sqrt P * Real.cos φ : ℝ) : ℂ)) (r : ℕ) :
    qCoeff f (p ^ r) = ((Real.sqrt P ^ r * su2Char r φ : ℝ) : ℂ) := by
  rw [qCoeff_prime_pow_eq_symSum hf hp hpN ((angle_roots_add P φ).trans ha.symm)
    ((angle_roots_mul hP0 φ).trans hP) r, symSum_angle hP0]

/-! ## The double character identity -/

/-- **Eichler's link as a double character identity**: for `n ≥ 1` there are `invDim n` normalized Hecke eigenforms
`g_i` of weight `n + 2` on `Γ₀(2)` with, for every `m ≥ 1`,
`√m^n ∑_{N x = m} χ_n(θ_x) = 24 ∑_i a_{g_i}(m)`. At `m = p` prime it is `p^{n/2} ∑_{x ∈ S p} χ_n(θ_x) = 24 ∑_i a_i(p)`. -/
theorem double_character (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ m : ℕ, 0 < m →
        ((Real.sqrt m ^ n * ∑ x ∈ S m, su2Char n (hurwitzAngle m x) : ℝ) : ℂ) =
          24 * ∑ i, (qExpansion 1 (g i)).coeff m := by
  obtain ⟨g, h1, -, h3⟩ := eichler_link_all n hn
  exact ⟨g, h1, fun m hm => by rw [← heckeTr_eq_angles n hm, Complex.ofReal_intCast, h3 m]⟩

/-- **At prime powers: spin `n/2` in the quaternions' angles, spin `k/2` in the forms' roots.** For an odd prime `p`
and roots `α_i + β_i = a_i(p)`, `α_i β_i = p^{n+1}` of each form,
`√(p^k)^n ∑_{N x = p^k} χ_n(θ_x) = 24 ∑_i h_k(α_i, β_i)`. -/
theorem double_character_prime_pow (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ α β : Fin (invDim n) → ℂ,
        (∀ i, α i + β i = (qExpansion 1 (g i)).coeff p) → (∀ i, α i * β i = (p : ℂ) ^ (n + 1)) →
        ∀ k : ℕ, ((Real.sqrt ((p ^ k : ℕ) : ℝ) ^ n * ∑ x ∈ S (p ^ k), su2Char n (hurwitzAngle (p ^ k) x) : ℝ) : ℂ) =
          24 * ∑ i, symSum (α i) (β i) k := by
  obtain ⟨g, h1, h3⟩ := double_character n hn
  refine ⟨g, h1, fun p hp hp2 α β hα hβ k => ?_⟩
  rw [h3 (p ^ k) (pow_pos hp.pos k)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpN : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h2 : α i * β i = (p : ℂ) ^ ((n : ℤ) + 2 - 1) := by
    rw [show ((n : ℤ) + 2 - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact hβ i
  exact qCoeff_prime_pow_eq_symSum (h1 i) hp hpN (hα i) h2 k

/-- **Both sides as `SU(2)` characters at angles** (conditional on Ramanujan for the forms at `p`, stated as the
hypothesis `a_i(p) = 2 p^{(n+1)/2} cos φ_i`): `√(p^k)^n ∑_{N x = p^k} χ_n(θ_x) = 24 ∑_i p^{k(n+1)/2} χ_k(φ_i)`. -/
theorem double_character_angles (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ φ : Fin (invDim n) → ℝ,
        (∀ i, (qExpansion 1 (g i)).coeff p = ((2 * Real.sqrt ((p : ℝ) ^ (n + 1)) * Real.cos (φ i) : ℝ) : ℂ)) →
        ∀ k : ℕ, Real.sqrt ((p ^ k : ℕ) : ℝ) ^ n * ∑ x ∈ S (p ^ k), su2Char n (hurwitzAngle (p ^ k) x) =
          24 * ∑ i, Real.sqrt ((p : ℝ) ^ (n + 1)) ^ k * su2Char k (φ i) := by
  obtain ⟨g, h1, h3⟩ := double_character_prime_pow n hn
  refine ⟨g, h1, fun p hp hp2 φ hφ k => ?_⟩
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ (n + 1) := by positivity
  have h := h3 p hp hp2 (fun i => (Real.sqrt ((p : ℝ) ^ (n + 1)) : ℂ) * Complex.exp (φ i * Complex.I))
    (fun i => (Real.sqrt ((p : ℝ) ^ (n + 1)) : ℂ) * Complex.exp (-φ i * Complex.I))
    (fun i => (angle_roots_add _ (φ i)).trans (hφ i).symm)
    (fun i => by rw [angle_roots_mul hP0 (φ i)]; push_cast; rfl) k
  simp only [symSum_angle hP0] at h
  exact_mod_cast h

end RH.SpinCharacters

#print axioms RH.SpinCharacters.htr_sq_le
#print axioms RH.SpinCharacters.two_sqrt_mul_cos_hurwitzAngle
#print axioms RH.SpinCharacters.symTrace_eq_angle
#print axioms RH.SpinCharacters.heckeTr_eq_angles
#print axioms RH.SpinCharacters.qCoeff_prime_pow_eq_symSum
#print axioms RH.SpinCharacters.eigenval_prime_pow_eq_symSum
#print axioms RH.SpinCharacters.qCoeff_prime_pow_angle
#print axioms RH.SpinCharacters.double_character
#print axioms RH.SpinCharacters.double_character_prime_pow
#print axioms RH.SpinCharacters.double_character_angles
