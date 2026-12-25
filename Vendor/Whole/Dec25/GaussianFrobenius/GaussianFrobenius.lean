import Vendor.Whole.Dec25.CongruentNumbers.PointCount
import Vendor.Whole.Dec14.CodeDescent.CodeDescent

/-!
# The Frobenius of the congruent-number curves is a Gaussian integer

`E_d : y² = x³ − d²x` over a finite field `F` of odd order `q`, with trace `a(E_d) = q + 1 − #E_d(F)` (`RH.CongruentNumber.trace`).

* **`trace_eq_zero_of_mod_four`**: for `q ≡ 3 mod 4` the trace of `y² = x³ − x` is `0` (supersingular).
* **`trace_sq_add_sq`** (Jacobsthal): for `q ≡ 1 mod 4` there is an integer `c` with `a² + c² = 4q`; the proof is a double count of
  Jacobsthal's sums `φ(t) = ∑ χ(x³ + tx)`: `φ(k²t) = χ(k) φ(t)`, `∑_t φ(t)² = q(q − 1)(1 + χ(−1))`.
* **`exists_gaussian_frobenius`**: so `a = 2 Re π` for a Gaussian integer `π` of norm `q`, and the local polynomial factors,
  `1 − aX + qX² = (1 − πX)(1 − π̄X)` (`euler_factor_gaussian`): the Frobenius is `π`. Hasse's bound for these curves follows,
  `a² ≤ 4q`, with nothing cited (`trace_sq_le`).
* **`congruent_frobenius`**: for every `d ≠ 0` the same holds for `y² = x³ − d²x`, with `π` replaced by `χ(d) π`
  (`RH.CongruentNumber.trace_twist`); for `q ≡ 3 mod 4` its trace is `0`.
* **`frobenius_in_rung_one`**: `π` is a vector of norm `q` of `Λ₁ = ℤ²`, the first rung of the code tower
  (`RH.CodeDescent.lam 1`, with `RH.CodeDescent.gauss_norm`): the curve's trace is twice the first coordinate of a vector of
  that shell.

By name: `RH.CongruentNumber.card_shortCurve`, `trace_shortCurve`, `trace_twist`; `RH.CodeDescent.gauss`, `gauss_norm`, `lam_one_top`;
Mathlib's `quadraticChar` lemmas and `FiniteField.isSquare_neg_one_iff`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaussianFrobenius

open Finset RH.CongruentNumber

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

/-- Jacobsthal's sum `φ(t) = ∑ χ(x³ + tx)`. -/
def jac (t : F) : ℤ := ∑ x : F, χ (x ^ 3 + t * x)

theorem chi_cube (x : F) : χ (x ^ 3) = χ x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [map_pow, pow_succ, quadraticChar_sq_one hx, one_mul]

/-- `φ(k²t) = χ(k) φ(t)`. -/
theorem jac_scale {k : F} (hk : k ≠ 0) (t : F) : jac (k ^ 2 * t) = χ k * jac t := by
  unfold jac
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ k hk) _ _ fun y => ?_
  show χ k * χ (y ^ 3 + t * y) = χ ((k * y) ^ 3 + k ^ 2 * t * (k * y))
  have e : (k * y) ^ 3 + k ^ 2 * t * (k * y) = k ^ 3 * (y ^ 3 + t * y) := by ring
  rw [e, map_mul, map_pow, show χ k ^ 3 = χ k ^ 2 * χ k by ring, quadraticChar_sq_one hk, one_mul]

theorem jac_zero (hF : ringChar F ≠ 2) : jac (0 : F) = 0 := by
  unfold jac
  simp only [zero_mul, add_zero, chi_cube]
  exact quadraticChar_sum_zero hF

/-- `∑_s χ(s(s + 1)) = −1`. -/
theorem sum_chi_succ (hF : ringChar F ≠ 2) : ∑ s : F, χ (s * (s + 1)) = -1 := by
  have h1 : ∑ s : F, χ (s * (s + 1)) = ∑ s : F, χ (s⁻¹ * (s⁻¹ + 1)) :=
    (Fintype.sum_equiv (Equiv.inv F) _ _ fun s => by simp).symm
  have h2 : ∀ s : F, χ (s⁻¹ * (s⁻¹ + 1)) = χ (1 + s) - if s = 0 then 1 else 0 := fun s => by
    by_cases hs : s = 0
    · simp [hs]
    · rw [if_neg hs, sub_zero]
      have e : s⁻¹ * (s⁻¹ + 1) = (s⁻¹) ^ 2 * (1 + s) := by field_simp
      rw [e, map_mul, quadraticChar_sq_one' (inv_ne_zero hs), one_mul]
  have h3 : ∑ s : F, χ (1 + s) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Fintype.sum_equiv (Equiv.addLeft 1) _ _ fun s => rfl
  rw [h1]
  simp only [h2]
  rw [sum_sub_distrib, h3, sum_ite_eq' univ (0 : F) (fun _ => (1 : ℤ))]
  simp

/-- **The pair sum**: `∑_t χ((t + a)(t + b))` is `q − 1` if `a = b` and `−1` otherwise. -/
theorem sum_chi_pair (hF : ringChar F ≠ 2) (a b : F) :
    ∑ t : F, χ ((t + a) * (t + b)) = if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    have h1 : ∀ t : F, χ ((t + a) * (t + a)) = 1 - if t + a = 0 then 1 else 0 := fun t => by
      by_cases ht : t + a = 0
      · simp [ht]
      · rw [if_neg ht, sub_zero, ← sq, quadraticChar_sq_one' ht]
    simp only [h1]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h2 : ∑ t : F, (if t + a = 0 then (1 : ℤ) else 0) = 1 := by
      have e : ∀ t : F, (t + a = 0) ↔ (t = -a) := fun t => by rw [add_eq_zero_iff_eq_neg]
      simp only [e]
      rw [sum_ite_eq' univ (-a) (fun _ => (1 : ℤ))]
      simp
    rw [h2]
  · have hc : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have h1 : ∑ t : F, χ ((t + a) * (t + b)) = ∑ s : F, χ (((b - a) * s) * ((b - a) * s + (b - a))) := by
      refine (Fintype.sum_equiv ((Equiv.mulLeft₀ (b - a) hc).trans (Equiv.addRight (-a))) _ _ fun s => ?_).symm
      show χ (((b - a) * s) * ((b - a) * s + (b - a))) = χ (((b - a) * s + -a + a) * ((b - a) * s + -a + b))
      congr 1; ring
    have h2 : ∀ s : F, χ (((b - a) * s) * ((b - a) * s + (b - a))) = χ (s * (s + 1)) := fun s => by
      have e : ((b - a) * s) * ((b - a) * s + (b - a)) = (b - a) ^ 2 * (s * (s + 1)) := by ring
      rw [e, map_mul, quadraticChar_sq_one' hc, one_mul]
    rw [h1]
    simp only [h2]
    exact sum_chi_succ hF

theorem sum_chi_mul (hF : ringChar F ≠ 2) : ∑ x : F, ∑ y : F, χ (x * y) = 0 := by
  simp only [map_mul, ← mul_sum, quadraticChar_sum_zero hF, mul_zero, sum_const_zero]

/-- The diagonal `x² = y²`. -/
theorem sum_chi_diag (hF : ringChar F ≠ 2) (x : F) :
    ∑ y : F, χ (x * y) * (if x ^ 2 = y ^ 2 then (1 : ℤ) else 0) = if x = 0 then 0 else 1 + χ (-1) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx]
    have hne : x ≠ -x := fun h => hx (by
      have h2 : (2 : F) * x = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2).resolve_left (Ring.two_ne_zero hF))
    have e : ∀ y : F, (x ^ 2 = y ^ 2) ↔ y ∈ ({x, -x} : Finset F) := fun y => by
      rw [mem_insert, mem_singleton, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]
    simp only [e, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem univ, univ_inter, sum_pair hne, ← sq, quadraticChar_sq_one' hx]
    rw [show x * -x = -1 * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx, mul_one]

/-- **`∑_t φ(t)² = q(q − 1)(1 + χ(−1))`.** -/
theorem sum_jac_sq (hF : ringChar F ≠ 2) :
    ∑ t : F, jac t ^ 2 = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) * (1 + χ (-1)) := by
  have key : ∀ t : F, jac t ^ 2 = ∑ x : F, ∑ y : F, χ (x * y) * χ ((t + x ^ 2) * (t + y ^ 2)) := fun t => by
    unfold jac
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← map_mul, ← map_mul]
    congr 1; ring
  simp only [key]
  rw [sum_comm]
  have h1 : ∀ x : F, ∑ t : F, ∑ y : F, χ (x * y) * χ ((t + x ^ 2) * (t + y ^ 2)) =
      ∑ y : F, χ (x * y) * ((Fintype.card F : ℤ) * (if x ^ 2 = y ^ 2 then 1 else 0) - 1) := fun x => by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, sum_chi_pair hF]
    split_ifs <;> ring
  simp only [h1, mul_sub, mul_one, sum_sub_distrib, sum_chi_mul hF, sub_zero]
  have h2 : ∀ x : F, ∑ y : F, χ (x * y) * ((Fintype.card F : ℤ) * (if x ^ 2 = y ^ 2 then 1 else 0)) =
      (Fintype.card F : ℤ) * (if x = 0 then 0 else 1 + χ (-1)) := fun x => by
    rw [← sum_chi_diag hF x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp only [h2, ← mul_sum]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hc : ((univ.filter fun x : F => ¬x = 0).card : ℤ) = Fintype.card F - 1 := by
    rw [filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos]
    simp
  rw [hc]; ring

/-! ## The curve -/

theorem two_ne (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := Ring.two_ne_zero hF

instance isElliptic_one [hF : Fact (ringChar F ≠ 2)] : (shortCurve (-1 : F) 0).IsElliptic := by
  refine ⟨(isUnit_iff_ne_zero).2 ?_⟩
  have h : (shortCurve (-1 : F) 0).Δ = 2 ^ 6 := by
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  rw [h]
  exact pow_ne_zero _ (two_ne hF.out)

theorem trace_eq_neg_jac [hF : Fact (ringChar F ≠ 2)] : trace (shortCurve (-1 : F) 0) = -jac (-1 : F) := by
  rw [trace_shortCurve hF.out]
  unfold jac
  simp only [add_zero]

/-- **Supersingular for `q ≡ 3 mod 4`**: the trace of `y² = x³ − x` is `0`. -/
theorem trace_eq_zero_of_mod_four [hF : Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 3) :
    trace (shortCurve (-1 : F) 0) = 0 := by
  have hm : χ (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 (fun h => (FiniteField.isSquare_neg_one_iff.1 h) hq)
  rw [trace_eq_neg_jac, neg_eq_zero]
  have h : jac (-1 : F) = -jac (-1 : F) := by
    unfold jac
    conv_lhs => rw [← Fintype.sum_equiv (Equiv.neg F) _ _ fun x => rfl]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.neg_apply]
    rw [show (-x) ^ 3 + -1 * -x = -1 * (x ^ 3 + -1 * x) by ring, map_mul, hm]
    ring
  linarith

/-- **Jacobsthal**: for `q ≡ 1 mod 4`, `a² + c² = 4q` with `a` the trace of `y² = x³ − x`. -/
theorem trace_sq_add_sq [hF : Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) :
    ∃ c : ℤ, trace (shortCurve (-1 : F) 0) ^ 2 + c ^ 2 = 4 * Fintype.card F := by
  have hF' := hF.out
  have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.2 (by omega)
  have hm : χ (-1) = 1 := (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2 hsq
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF'
  have hn0 : n ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hn; norm_num at hn
  refine ⟨jac n, ?_⟩
  -- the value of `φ(t)²` on the two square classes
  have hcls : ∀ t : F, t ≠ 0 → 2 * jac t ^ 2 = (1 + χ t) * jac (1 : F) ^ 2 + (1 - χ t) * jac n ^ 2 := fun t ht => by
    rcases quadraticChar_dichotomy ht with h | h
    · obtain ⟨k, rfl⟩ := (quadraticChar_one_iff_isSquare ht).1 h
      have hk : k ≠ 0 := fun hk => ht (by simp [hk])
      have e : k * k = k ^ 2 * 1 := by ring
      rw [h, e, jac_scale hk, mul_pow, quadraticChar_sq_one hk]
      ring
    · have hinv : χ n⁻¹ = -1 := by
        have := map_mul χ n n⁻¹
        rw [mul_inv_cancel₀ hn0, map_one, hn] at this
        linarith
      have h2 : χ (t / n) = 1 := by rw [div_eq_mul_inv, map_mul, h, hinv]; norm_num
      obtain ⟨k, hk⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero ht hn0)).1 h2
      have hk0 : k ≠ 0 := fun hk0 => by rw [hk0, mul_zero, div_eq_zero_iff] at hk; exact hk.elim ht hn0
      have e : t = k ^ 2 * n := by rw [sq, ← hk]; field_simp
      rw [h, e, jac_scale hk0, mul_pow, quadraticChar_sq_one hk0]
      ring
  have hsum := sum_jac_sq hF'
  rw [hm] at hsum
  set A := jac (1 : F) ^ 2 with hAdef
  set B := jac n ^ 2 with hBdef
  have h2sum : ∑ t : F, 2 * jac t ^ 2 = ∑ t : F, ((A + B) + (A - B) * χ t) - (A + B) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : F)), ← add_sum_erase univ _ (mem_univ (0 : F))]
    rw [jac_zero hF', quadraticChar_zero]
    rw [sum_congr rfl fun t ht => (hcls t (ne_of_mem_erase ht)).trans (by ring : _ = (A + B) + (A - B) * χ t)]
    ring
  rw [← mul_sum, hsum, sum_add_distrib, ← mul_sum, quadraticChar_sum_zero hF', sum_const, card_univ, nsmul_eq_mul] at h2sum
  have hq1 : (1 : ℤ) < Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    exact_mod_cast this
  have hA : A + B = 4 * Fintype.card F := by
    have : ((Fintype.card F : ℤ) - 1) * (jac (1 : F) ^ 2 + jac n ^ 2) = ((Fintype.card F : ℤ) - 1) * (4 * Fintype.card F) := by
      linarith
    exact mul_left_cancel₀ (by linarith) this
  -- `φ(−1)² = φ(1)²`
  obtain ⟨i, hi⟩ := hsq
  have hi0 : i ≠ 0 := fun h => by rw [h, mul_zero] at hi; exact one_ne_zero (neg_eq_zero.1 hi)
  have hj : jac (-1 : F) ^ 2 = jac (1 : F) ^ 2 := by
    rw [show (-1 : F) = i ^ 2 * 1 by rw [hi]; ring, jac_scale hi0, mul_pow, quadraticChar_sq_one hi0, one_mul]
  rw [trace_eq_neg_jac, neg_sq, hj]
  exact hA

theorem even_of_sq_add_sq {a c q : ℤ} (h : a ^ 2 + c ^ 2 = 4 * q) : Even a ∧ Even c := by
  have hsq : ∀ x : ℤ, (Even x → x ^ 2 % 4 = 0) ∧ (Odd x → x ^ 2 % 4 = 1) := fun x => by
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
    · rw [hk, show (k + k) ^ 2 = 4 * k ^ 2 by ring]; simp
    · rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
  have hA := hsq a
  have hC := hsq c
  generalize a ^ 2 = A at h hA
  generalize c ^ 2 = C at h hC
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd c with hc | hc
  · exact ⟨ha, hc⟩
  · have := hA.1 ha; have := hC.2 hc; omega
  · have := hA.2 ha; have := hC.1 hc; omega
  · have := hA.2 ha; have := hC.2 hc; omega

/-- **The Frobenius of `y² = x³ − x` is a Gaussian integer**: for `q ≡ 1 mod 4`, `a = 2 Re π` with `N(π) = q`. -/
theorem exists_gaussian_frobenius [hF : Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) :
    ∃ π : GaussianInt, π.norm = Fintype.card F ∧ trace (shortCurve (-1 : F) 0) = 2 * π.re := by
  obtain ⟨c, hc⟩ := trace_sq_add_sq hq
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := even_of_sq_add_sq hc
  refine ⟨⟨A, B⟩, ?_, by rw [hA]; ring⟩
  rw [Zsqrtd.norm_def]
  rw [hA, hB] at hc
  simp only
  linarith

/-- **The local polynomial factors through `π`**: `1 − aX + qX² = (1 − πX)(1 − π̄X)` over `ℤ[i]`. -/
theorem euler_factor_gaussian {a q : ℤ} {π : GaussianInt} (hn : π.norm = q) (ha : a = 2 * π.re) :
    (1 - Polynomial.C π * Polynomial.X) * (1 - Polynomial.C (star π) * Polynomial.X) =
      1 - Polynomial.C (a : GaussianInt) * Polynomial.X + Polynomial.C (q : GaussianInt) * Polynomial.X ^ 2 := by
  have h1 : π + star π = (a : GaussianInt) := by
    rw [ha]; ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have h2 : π * star π = (q : GaussianInt) := by rw [← hn, Zsqrtd.norm_eq_mul_conj]
  rw [← h1, ← h2]
  simp only [map_add, map_mul]
  ring

/-- **Hasse's bound for `y² = x³ − x`, with nothing cited**: `a² ≤ 4q`. -/
theorem trace_sq_le [hF : Fact (ringChar F ≠ 2)] : trace (shortCurve (-1 : F) 0) ^ 2 ≤ 4 * Fintype.card F := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF.out
  rcases (show Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 by omega) with h | h
  · obtain ⟨c, hc⟩ := trace_sq_add_sq h
    nlinarith [sq_nonneg c]
  · rw [trace_eq_zero_of_mod_four h]; positivity

/-! ## Every congruent-number curve -/

instance isElliptic_d [hF : Fact (ringChar F ≠ 2)] {d : F} [hd : Fact (d ≠ 0)] : (shortCurve (-d ^ 2) (0 : F)).IsElliptic := by
  refine ⟨(isUnit_iff_ne_zero).2 ?_⟩
  have h : (shortCurve (-d ^ 2) (0 : F)).Δ = 2 ^ 6 * d ^ 6 := by
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (two_ne hF.out)) (pow_ne_zero _ hd.out)

/-- **The congruent-number curves**: for `d ≠ 0`, `y² = x³ − d²x` has trace `0` if `q ≡ 3 mod 4`, and trace `2 Re π` with
`N(π) = q`, `π ∈ ℤ[i]`, if `q ≡ 1 mod 4`. -/
theorem congruent_frobenius [hF : Fact (ringChar F ≠ 2)] {d : F} [hd : Fact (d ≠ 0)] :
    (Fintype.card F % 4 = 3 → trace (shortCurve (-d ^ 2) (0 : F)) = 0) ∧
    (Fintype.card F % 4 = 1 → ∃ π : GaussianInt, π.norm = Fintype.card F ∧ trace (shortCurve (-d ^ 2) (0 : F)) = 2 * π.re) := by
  have ht := trace_twist hF.out hd.out (F := F)
  refine ⟨fun h => by rw [ht, trace_eq_zero_of_mod_four h, mul_zero], fun h => ?_⟩
  obtain ⟨π, hn, hπ⟩ := exists_gaussian_frobenius h
  rcases quadraticChar_dichotomy hd.out with hχ | hχ
  · exact ⟨π, hn, by rw [ht, hχ, hπ, one_mul]⟩
  · refine ⟨-π, by rw [Zsqrtd.norm_neg, hn], ?_⟩
    rw [ht, hχ, hπ, Zsqrtd.re_neg]; ring

/-- **The Frobenius is a vector of the first rung of the code tower**: for `q ≡ 1 mod 4` there is `y ∈ Λ₁ = ℤ²` with `y · y = q`
whose first coordinate is half the trace of `y² = x³ − x`. -/
theorem frobenius_in_rung_one [hF : Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) :
    ∃ y : Fin (2 ^ 1) → ℤ, y ∈ RH.CodeDescent.lam 1 ∧ y ⬝ᵥ y = Fintype.card F ∧
      trace (shortCurve (-1 : F) 0) = 2 * y ⟨0, by norm_num⟩ := by
  obtain ⟨π, hn, hπ⟩ := exists_gaussian_frobenius hq
  obtain ⟨y, rfl⟩ := RH.CodeDescent.gauss_surjective π
  refine ⟨y, RH.CodeDescent.lam_one_top y, ?_, ?_⟩
  · rw [← RH.CodeDescent.gauss_norm, hn]
  · rw [hπ]; rfl

end RH.GaussianFrobenius

#print axioms RH.GaussianFrobenius.sum_jac_sq
#print axioms RH.GaussianFrobenius.trace_eq_zero_of_mod_four
#print axioms RH.GaussianFrobenius.trace_sq_add_sq
#print axioms RH.GaussianFrobenius.exists_gaussian_frobenius
#print axioms RH.GaussianFrobenius.euler_factor_gaussian
#print axioms RH.GaussianFrobenius.trace_sq_le
#print axioms RH.GaussianFrobenius.congruent_frobenius
#print axioms RH.GaussianFrobenius.frobenius_in_rung_one
