import Vendor.Whole.Dec25.NoEscape.LevelBootstrap
import Vendor.Whole.Dec25.EichlerLink.Link

/-!
# No escape of mass, the arithmetic half, for the forms of the Hurwitz walk

For every normalized Hecke eigenform `f` of weight `k = w + 1` and level `N` in the tree's sense
(`RH.EichlerLink.IsNormalizedEigenformWt`, `Vendor/Whole/Dec25/EichlerLink/Eigenform.lean`), the normalized coefficients
`b(m) = a_f(m) / m^{w/2}` satisfy Hecke's recursion with the level `N`:
`b(p) b(n) = b(pn) + [p ∤ N] [p ∣ n] b(n/p)` (`heckeLevel_normCoeff`). So, when every prime of `N` is at most `2⁵⁹`,
Soundararajan's arithmetic theorem holds for `b` with the constant of level one (`mass_ratio_eigenform`):

  `y · (∑_{m ≤ x/y} |a_f(m)|²/m^w)⁴ ≤ (2³²)⁴ · (∑_{m ≤ x} |a_f(m)|²/m^w)⁴`.

Applied to Eichler's link (`link_mass_ratio`): for every spin `n ≥ 1`, the `invDim n` eigenforms `g_i` of weight `n + 2` on
`Γ₀(2)` of `RH.EichlerLink.eichler_link`, whose coefficients sum to the Hurwitz sums `heckeTr n m / 24`, all satisfy this
bound with `w = n + 1`, with **one constant `2¹²⁸` for every spin `n` and every `i`**.

Used by name: `IsNormalizedEigenformWt` and its fields `qCoeff_one`, `qCoeff_mul_of_coprime`, `qCoeff_prime_pow_of_not_dvd`,
`qCoeff_prime_pow_of_dvd` (`EichlerLink/Eigenform.lean`); `eichler_link` (`EichlerLink/Link.lean`); `qCoeff`
(`Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean`); `HeckeLevel`, `mass_ratio_level` (`LevelBootstrap.lean`); `A`
(`HeckeSums.lean`).

New: `sqrtC`, `normCoeff`, `eigen_hecke` (Hecke's relation `a(p) a(n) = a(pn) + [p ∤ N][p ∣ n] p^w a(n/p)` from the four
fields of the structure, by `n = p^r m`), `heckeLevel_normCoeff`, `norm_sq_normCoeff`, `mass_ratio_eigenform`,
`link_mass_ratio`.

Triviality: the bound is the level theorem applied to these coefficients; what is special to the forms is only the recursion,
which is the content of `heckeLevel_normCoeff` (multiplicativity plus the two prime-power relations of the structure). The
theorem holds for every normalized eigenform of small level, so it says nothing that singles out the forms of the link
beyond that they are eigenforms; for `n` odd or `n ∈ {2, 4, 10}` there are no forms (`invDim n = 0`) and the clause on them is
empty.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.GravityLaw.NoEscapeProof

open Finset CongruenceSubgroup UpperHalfPlane ModularFormClass RH.EichlerLink RH.EichlerHurwitz

/-- `√m` as a complex number. -/
def sqrtC (m : ℕ) : ℂ := ((√(m : ℝ) : ℝ) : ℂ)

theorem sqrtC_mul (m n : ℕ) : sqrtC (m * n) = sqrtC m * sqrtC n := by
  unfold sqrtC
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

theorem sqrtC_sq (m : ℕ) : sqrtC m ^ 2 = m := by
  unfold sqrtC
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  ring

theorem sqrtC_ne_zero {m : ℕ} (hm : 0 < m) : sqrtC m ≠ 0 := by
  unfold sqrtC
  exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'

/-- The normalized coefficients `b(m) = a_f(m) / m^{w/2}`. -/
def normCoeff {N : ℕ} {k : ℤ} (w : ℕ) (f : CuspForm (Gamma0 N) k) (m : ℕ) : ℂ := qCoeff f m / sqrtC m ^ w

/-- `|b(m)|² = |a_f(m)|² / m^w`. -/
theorem norm_sq_normCoeff {N : ℕ} {k : ℤ} (w : ℕ) (f : CuspForm (Gamma0 N) k) (m : ℕ) :
    ‖normCoeff w f m‖ ^ 2 = ‖qCoeff f m‖ ^ 2 / (m : ℝ) ^ w := by
  rw [normCoeff, norm_div, norm_pow, div_pow, ← pow_mul, mul_comm w 2, pow_mul]
  congr 2
  unfold sqrtC
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Hecke's relation for a normalized eigenform**, at every prime and every `n ≥ 1`:
`a(p) a(n) = a(pn) + [p ∤ N] [p ∣ n] p^w a(n/p)`, `w = k − 1`. -/
theorem eigen_hecke {N : ℕ} {k : ℤ} {w : ℕ} (hw : k - 1 = w) {f : CuspForm (Gamma0 N) k}
    (hf : IsNormalizedEigenformWt k N f) {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    qCoeff f p * qCoeff f n = qCoeff f (p * n) +
      (if p ∣ N then 0 else 1) * (if p ∣ n then (p : ℂ) ^ w * qCoeff f (n / p) else 0) := by
  obtain ⟨r, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hcop : ∀ j : ℕ, Nat.Coprime (p ^ j) m := fun j =>
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have e1 : qCoeff f (p ^ r * m) = qCoeff f (p ^ r) * qCoeff f m := hf.qCoeff_mul_of_coprime _ _ (hcop r)
  have e2 : qCoeff f (p * (p ^ r * m)) = qCoeff f (p ^ (r + 1)) * qCoeff f m := by
    rw [← mul_assoc, ← pow_succ']
    exact hf.qCoeff_mul_of_coprime _ _ (hcop (r + 1))
  rw [e1, e2]
  rcases r with _ | r
  · have hnd : ¬ p ∣ p ^ 0 * m := by simpa using hpm
    rw [if_neg hnd, mul_zero, add_zero]
    simp only [pow_zero, zero_add, pow_one, hf.qCoeff_one, one_mul]
  · have hd : p ∣ p ^ (r + 1) * m := (dvd_pow_self p (Nat.succ_ne_zero r)).mul_right m
    rw [if_pos hd]
    have hdiv : p ^ (r + 1) * m / p = p ^ r * m := by
      rw [pow_succ, mul_comm (p ^ r) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [hdiv, hf.qCoeff_mul_of_coprime _ _ (hcop r)]
    by_cases hN : p ∣ N
    · rw [if_pos hN, zero_mul, add_zero, hf.qCoeff_prime_pow_of_dvd p r hp hN]
      ring
    · rw [if_neg hN, one_mul, hf.qCoeff_prime_pow_of_not_dvd p r hp hN, hw, zpow_natCast]
      ring

/-- **The normalized coefficients of a normalized eigenform satisfy Hecke's recursion with the level**: bad primes those
of `N`, `ε = 0` there. -/
theorem heckeLevel_normCoeff {N : ℕ} {k : ℤ} {w : ℕ} (hw : k - 1 = w) {f : CuspForm (Gamma0 N) k}
    (hf : IsNormalizedEigenformWt k N f) (hN : N ≠ 0) : HeckeLevel N.primeFactors 0 (normCoeff w f) := by
  refine ⟨?_, fun p hp n hn => ?_⟩
  · simp [normCoeff, sqrtC, hf.qCoeff_one]
  · have h := eigen_hecke hw hf hp hn
    have hmem : (p ∈ N.primeFactors) ↔ p ∣ N := by
      rw [Nat.mem_primeFactors]; exact ⟨fun h => h.2.1, fun h => ⟨hp, h, hN⟩⟩
    have hsp := sqrtC_ne_zero hp.pos
    have hsn := sqrtC_ne_zero hn
    have hite : (if p ∈ N.primeFactors then (0 : ℕ → ℂ) p else 1) = if p ∣ N then 0 else 1 := by
      simp only [Pi.zero_apply, hmem]
    rw [hite]
    simp only [normCoeff]
    rw [div_mul_div_comm, h, sqrtC_mul]
    by_cases hd : p ∣ n
    · obtain ⟨q, rfl⟩ := hd
      have hq : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < p * q)
      have hsq := sqrtC_ne_zero hq
      simp only [if_pos (dvd_mul_right p q), Nat.mul_div_cancel_left q hp.pos, sqrtC_mul]
      have hpw : (p : ℂ) ^ w = sqrtC p ^ w * sqrtC p ^ w := by
        rw [← mul_pow, ← sq, sqrtC_sq]
      rw [hpw]
      field_simp
      ring
    · simp only [if_neg hd, mul_zero, add_zero, mul_pow]

/-- **Soundararajan's arithmetic theorem for a normalized eigenform of level `N`** (all primes of `N` at most `2⁵⁹`):
`y (∑_{m ≤ x/y} |a(m)|²/m^w)⁴ ≤ (2³²)⁴ (∑_{m ≤ x} |a(m)|²/m^w)⁴` for `y ≥ 1`. -/
theorem mass_ratio_eigenform {N : ℕ} {k : ℤ} {w : ℕ} (hw : k - 1 = w) {f : CuspForm (Gamma0 N) k}
    (hf : IsNormalizedEigenformWt k N f) (hN : N ≠ 0) (hsmall : ∀ p ∈ N.primeFactors, p ≤ 2 ^ 59) (x : ℝ) {y : ℝ}
    (hy : 1 ≤ y) : y * A (normCoeff w f) (x / y) ^ 4 ≤ bigB ^ 4 * A (normCoeff w f) x ^ 4 :=
  mass_ratio_level (heckeLevel_normCoeff hw hf hN) hsmall x hy

/-- **The arithmetic half of no escape of mass for the forms of the Hurwitz walk, uniform in the spin.** For every `n ≥ 1`,
the eigenforms `g_i` of Eichler's link (`heckeTr n m = 24 ∑_i a_{g_i}(m)`) satisfy, for every `i`, `x` and `y ≥ 1`,
`y (∑_{m ≤ x/y} |a_{g_i}(m)|²/m^{n+1})⁴ ≤ (2³²)⁴ (∑_{m ≤ x} |a_{g_i}(m)|²/m^{n+1})⁴`, one constant for all `n` and `i`. -/
theorem link_mass_ratio (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      (∀ m, 1 ≤ m → (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      (∀ i m, ‖normCoeff (n + 1) (g i) m‖ ^ 2 = ‖qCoeff (g i) m‖ ^ 2 / (m : ℝ) ^ (n + 1)) ∧
      ∀ i (x y : ℝ), 1 ≤ y →
        y * A (normCoeff (n + 1) (g i)) (x / y) ^ 4 ≤ bigB ^ 4 * A (normCoeff (n + 1) (g i)) x ^ 4 := by
  obtain ⟨g, h1, h2⟩ := eichler_link n hn
  refine ⟨g, h1, h2, fun i m => norm_sq_normCoeff _ _ m, fun i x y hy => ?_⟩
  refine mass_ratio_eigenform (by push_cast; ring) (h1 i) two_ne_zero ?_ x hy
  intro p hp
  have : p ∣ 2 := (Nat.mem_primeFactors.1 hp).2.1
  have := Nat.le_of_dvd two_pos this
  omega

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.eigen_hecke
#print axioms RH.GravityLaw.NoEscapeProof.heckeLevel_normCoeff
#print axioms RH.GravityLaw.NoEscapeProof.mass_ratio_eigenform
#print axioms RH.GravityLaw.NoEscapeProof.link_mass_ratio
