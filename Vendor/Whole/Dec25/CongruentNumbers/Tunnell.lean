import Vendor.Whole.Dec25.CongruentNumbers.TunnellJacobi
import Vendor.Whole.Dec25.CongruentNumbers.TunnellTorsion
import Vendor.Whole.Dec25.CongruentNumbers.SixModEight
import Vendor.Whole.Dec25.CongruentNumbers.Genocchi
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied

/-!
# Tunnell's criterion for congruent numbers

**`isCongruent_iff_curveL_eq_zero`** (no hypothesis): a positive integer `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`.
It is the torsion of the curve (`TunnellTorsion.lean`: `n` congruent ⟺ a point of infinite order) with the rank statement of
Birch and Swinnerton-Dyer, proved in the tree for every elliptic curve over `ℚ` (`RH.DensityFunctional.curveL_one_eq_zero_iff`,
from OpenAI's `weakBSD`).

**`isCongruent_iff_tunnellCondition`**: for squarefree `n`, under Tunnell's central value formula (`TunnellCentralValue`),
`n` is congruent ⟺ `#{x² + t y² + 8z² = m} = 2 #{x² + t y² + 32z² = m}`, with `(m, t) = (n, 2)` for `n` odd and `(n/2, 4)` for `n`
even (`TunnellCondition`, `TunnellCounts.lean`).

The chain: `n` congruent ⟺ `L(E_n, 1) = 0` (proved here) ⟺ `a(n) = 0` (Tunnell's formula `L(E_n, 1) = β a(n)²/(4√n)`, `β > 0`)
⟺ `2R(t, 32; m) − R(t, 8; m) = 0` (`two_mul_coeff_tunnellSeries_eq`, with Jacobi's triple product for `η(8z)η(16z)`
proved in `TunnellJacobi.lean`, `etaThetaIdentity`) ⟺ Tunnell's condition.

Only the vanishing of the formula is used: **`TunnellVanishing`**, `L(E_n, 1) = 0 ⟺ a(n) = 0`. It follows from the formula
(`TunnellCentralValue.vanishing`), and **`tunnellVanishing_iff`**: it is *equivalent* to Tunnell's criterion for every
squarefree `n`. So the open statement is exactly the vanishing half of Tunnell's Theorem 3 (Waldspurger's
theorem for the Shimura lift of the weight-`2` form of level `32` to the weight-`3/2` forms `g`, `h`).

With no hypothesis:
* **`isCongruent_iff_tunnellCondition_of_mod_eight`**: for squarefree `n ≡ 5, 6, 7 mod 8` the criterion holds, both sides true
  (`isCongruent_of_mod_eight`, OpenAI's modularity with the root number `−1`; `tunnellCondition_of_mod_eight`, both counts `0`).
* `curveL_eq_zero_of_mod_eight`: `L(E_n, 1) = 0` for squarefree `n ≡ 5, 6, 7 mod 8`;
  `curveL_ne_zero_of_prime`, `curveL_ne_zero_of_two_mul_prime`, `curveL_ne_zero_of_mul_primes`: `L(E_n, 1) ≠ 0` for Genocchi's
  families `p ≡ 3`, `2p` with `p ≡ 5`, `pq` with `p, q ≡ 3 mod 8` (the descent of `Genocchi.lean`).
* `not_tunnellCondition_one`, `_two`, `_three` (`TunnellCounts.lean`): for `1, 2, 3` Tunnell's condition fails, as it must.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open PowerSeries RH.DensityFunctional

/-! ## 1. Congruent ⟺ `L(E_n, 1) = 0`, with no hypothesis -/

/-- **A positive integer `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`.** -/
theorem isCongruent_iff_curveL_eq_zero {n : ℕ} (hn : 0 < n) [(curve (n : ℚ)).IsElliptic] :
    IsCongruent n ↔ curveL (curve (n : ℚ)) 1 = 0 :=
  (isCongruent_iff_exists_not_isOfFinAddOrder hn).trans (curveL_one_eq_zero_iff _).symm

theorem curveL_ne_zero_of_not_isCongruent {n : ℕ} (hn : 0 < n) [(curve (n : ℚ)).IsElliptic]
    (h : ¬ IsCongruent n) : curveL (curve (n : ℚ)) 1 ≠ 0 :=
  fun h0 => h ((isCongruent_iff_curveL_eq_zero hn).2 h0)

/-- `L(E_n, 1) = 0` for every squarefree `n ≡ 5, 6, 7 mod 8`. -/
theorem curveL_eq_zero_of_mod_eight {n : ℕ} (hsq : Squarefree n) (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    [(curve (n : ℚ)).IsElliptic] : curveL (curve (n : ℚ)) 1 = 0 :=
  (isCongruent_iff_curveL_eq_zero (by omega)).1 (isCongruent_of_mod_eight hsq h)

/-- `L(E_p, 1) ≠ 0` for every prime `p ≡ 3 mod 8`. -/
theorem curveL_ne_zero_of_prime {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) [(curve (p : ℚ)).IsElliptic] :
    curveL (curve (p : ℚ)) 1 ≠ 0 :=
  curveL_ne_zero_of_not_isCongruent (by omega) (not_isCongruent_prime hp8)

/-- `L(E_{2p}, 1) ≠ 0` for every prime `p ≡ 5 mod 8`. -/
theorem curveL_ne_zero_of_two_mul_prime {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    [(curve ((2 * p : ℕ) : ℚ)).IsElliptic] : curveL (curve ((2 * p : ℕ) : ℚ)) 1 ≠ 0 :=
  curveL_ne_zero_of_not_isCongruent (by omega) (by push_cast; exact not_isCongruent_two_mul_prime hp8)

/-- `L(E_{pq}, 1) ≠ 0` for distinct primes `p, q ≡ 3 mod 8`. -/
theorem curveL_ne_zero_of_mul_primes {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) [(curve ((p * q : ℕ) : ℚ)).IsElliptic] : curveL (curve ((p * q : ℕ) : ℚ)) 1 ≠ 0 :=
  curveL_ne_zero_of_not_isCongruent (Nat.mul_pos (by omega) (by omega))
    (by push_cast; exact not_isCongruent_mul_primes hp8 hq8 hpq)

/-! ## 2. Tunnell's formula, and what it gives -/

/-- Tunnell's period `β = ∫₁^∞ dx/√(x³ − x) = Γ(1/4)²/√(8π) = 2.6220575…` (the lemniscate constant). -/
noncomputable def tunnellPeriod : ℝ := Real.Gamma (1 / 4) ^ 2 / Real.sqrt (8 * Real.pi)

theorem tunnellPeriod_pos : 0 < tunnellPeriod := by
  unfold tunnellPeriod
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- **Tunnell's central value formula** (Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*, Invent.
Math. 72 (1983), Theorem 3, from Waldspurger's theorem): for squarefree odd `n`, `L(E_n, 1) = β a(n)² / (4√n)`, and for
squarefree odd `m`, `L(E_{2m}, 1) = β b(m)² / (2√(2m))`, where `Σ a(n) qⁿ = η(8z)η(16z)θ(2z)` and `Σ b(n) qⁿ = η(8z)η(16z)θ(4z)`
(`tunnellSeries 2`, `tunnellSeries 4`) and `β = Γ(1/4)²/√(8π)`. Checked numerically (Sage, `E.lseries().at1()`) for the
squarefree `n ≤ 65` odd and `2m ≤ 58` even. -/
def TunnellCentralValue : Prop :=
  (∀ n : ℕ, Squarefree n → n % 2 = 1 → ∀ [(curve (n : ℚ)).IsElliptic],
      curveL (curve (n : ℚ)) 1 = ((tunnellPeriod * ((coeff n (tunnellSeries 2) : ℤ) : ℝ) ^ 2 / (4 * Real.sqrt n) : ℝ) : ℂ)) ∧
  (∀ m : ℕ, Squarefree m → m % 2 = 1 → ∀ [(curve ((2 * m : ℕ) : ℚ)).IsElliptic],
      curveL (curve ((2 * m : ℕ) : ℚ)) 1 =
        ((tunnellPeriod * ((coeff m (tunnellSeries 4) : ℤ) : ℝ) ^ 2 / (2 * Real.sqrt (2 * m)) : ℝ) : ℂ))

/-- **The vanishing half of Tunnell's formula**: `L(E_n, 1) = 0 ⟺ a(n) = 0` (`n` odd) and `L(E_{2m}, 1) = 0 ⟺ b(m) = 0`. -/
def TunnellVanishing : Prop :=
  (∀ n : ℕ, Squarefree n → n % 2 = 1 → ∀ [(curve (n : ℚ)).IsElliptic],
      curveL (curve (n : ℚ)) 1 = 0 ↔ coeff n (tunnellSeries 2) = 0) ∧
  (∀ m : ℕ, Squarefree m → m % 2 = 1 → ∀ [(curve ((2 * m : ℕ) : ℚ)).IsElliptic],
      curveL (curve ((2 * m : ℕ) : ℚ)) 1 = 0 ↔ coeff m (tunnellSeries 4) = 0)

theorem central_eq_zero_iff {c : ℝ} (hc : 0 < c) (a : ℤ) :
    ((tunnellPeriod * (a : ℝ) ^ 2 / c : ℝ) : ℂ) = 0 ↔ a = 0 := by
  rw [Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff two_ne_zero, Int.cast_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h tunnellPeriod_pos.ne'
    · exact h
    · exact absurd h hc.ne'
  · intro h
    exact Or.inl (Or.inr h)

/-- The formula gives its vanishing half, `β` being positive. -/
theorem TunnellCentralValue.vanishing (hT : TunnellCentralValue) : TunnellVanishing := by
  refine ⟨fun n hsq hodd _ => ?_, fun m hsq hodd _ => ?_⟩
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [hT.1 n hsq hodd]
    exact central_eq_zero_iff (by positivity) _
  · have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [hT.2 m hsq hodd]
    exact central_eq_zero_iff (by positivity) _

/-- `a_t(m) = 0` is Tunnell's count condition, for `m` odd (Jacobi's triple product, `etaThetaIdentity`). -/
theorem coeff_eq_zero_iff {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t) (hm : m % 2 = 1) :
    coeff m (tunnellSeries t) = 0 ↔ repCount t 8 m = 2 * repCount t 32 m := by
  have h := two_mul_coeff_tunnellSeries_eq etaThetaIdentity ht ht1 hm
  constructor <;> intro h' <;> omega

/-- A squarefree even `n` is `2m` with `m` odd and squarefree. -/
theorem squarefree_two_mul {m : ℕ} (hsq : Squarefree (2 * m)) : Squarefree m ∧ m % 2 = 1 := by
  refine ⟨hsq.of_mul_right, ?_⟩
  by_contra h
  obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have := hsq 2 ⟨k, by ring⟩
  exact absurd this (by decide)

/-- **Tunnell's criterion from the vanishing half of Tunnell's formula.** -/
theorem isCongruent_iff_tunnellCondition_of_vanishing (hV : TunnellVanishing) {n : ℕ}
    (hn : 0 < n) (hsq : Squarefree n) : IsCongruent n ↔ TunnellCondition n := by
  have hnQ : (n : ℚ) ≠ 0 := by positivity
  have : (curve (n : ℚ)).IsElliptic := curve_isElliptic hnQ
  rw [isCongruent_iff_curveL_eq_zero hn]
  unfold TunnellCondition
  by_cases hodd : n % 2 = 1
  · rw [if_pos hodd, hV.1 n hsq hodd, coeff_eq_zero_iff even_two (by norm_num) hodd]
  · obtain ⟨m, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨hmsq, hm⟩ := squarefree_two_mul hsq
    rw [if_neg hodd, Nat.mul_div_cancel_left m two_pos, hV.2 m hmsq hm,
      coeff_eq_zero_iff (by decide) (by norm_num) hm]

/-- **Tunnell's criterion**: for squarefree `n`, under Tunnell's central value formula, `n` is congruent exactly when `#{x² + t y² + 8z² = m} = 2 #{x² + t y² + 32z² = m}`, with `(m, t) = (n, 2)`
for `n` odd and `(n/2, 4)` for `n` even. -/
theorem isCongruent_iff_tunnellCondition (hT : TunnellCentralValue) {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) : IsCongruent n ↔ TunnellCondition n :=
  isCongruent_iff_tunnellCondition_of_vanishing hT.vanishing hn hsq

/-- **The vanishing half of Tunnell's formula is equivalent to Tunnell's criterion.** -/
theorem tunnellVanishing_iff :
    TunnellVanishing ↔ ∀ n : ℕ, 0 < n → Squarefree n → (IsCongruent n ↔ TunnellCondition n) := by
  refine ⟨fun hV n hn hsq => isCongruent_iff_tunnellCondition_of_vanishing hV hn hsq, fun hC => ?_⟩
  refine ⟨fun n hsq hodd _ => ?_, fun m hsq hodd _ => ?_⟩
  · have h := hC n (by omega) hsq
    unfold TunnellCondition at h
    rw [if_pos hodd, isCongruent_iff_curveL_eq_zero (by omega)] at h
    rw [h, coeff_eq_zero_iff even_two (by norm_num) hodd]
  · have hsq2 : Squarefree (2 * m) := Nat.squarefree_mul_iff.2
      ⟨(Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)), Nat.prime_two.prime.squarefree, hsq⟩
    have h := hC (2 * m) (by omega) hsq2
    unfold TunnellCondition at h
    rw [if_neg (by omega), Nat.mul_div_cancel_left m two_pos, isCongruent_iff_curveL_eq_zero (by omega)] at h
    rw [h, coeff_eq_zero_iff (by decide) (by norm_num) hodd]

/-- **Tunnell's criterion holds for every squarefree `n ≡ 5, 6, 7 mod 8`**, with no hypothesis: both sides are true. -/
theorem isCongruent_iff_tunnellCondition_of_mod_eight {n : ℕ} (hsq : Squarefree n)
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : IsCongruent n ↔ TunnellCondition n :=
  ⟨fun _ => tunnellCondition_of_mod_eight h, fun _ => isCongruent_of_mod_eight hsq h⟩

end RH.CongruentNumber
