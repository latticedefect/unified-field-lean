import Vendor.Whole.Dec24.LehmerClasses.TauCongruences
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Wilton's congruence `Δ ≡ η(z) η(23z) (mod 23)`, and `a(n) = 0` off the squares mod 23

With `E_N = ∏_{k<N} (1 − X^{k+1})` (`eulerProd`) and `a(n)` the coefficient of `Xⁿ` in
`X E_n(X) E_n(X²³)` (`a23`, the product `q ∏ (1 − qᵐ)(1 − q²³ᵐ) = η(z) η(23z)` cut at `n`):

* **`wilton_mod23`**: over `𝔽₂₃`, `X E_N(X)²⁴ = X E_N(X) E_N(X)²³ = X E_N(X) E_N(X²³)` (Frobenius,
  `map_frobenius_expand`, `ZMod.frobenius_zmod`), at every `N`; with the tree's `τ(n) = [Xⁿ] X E_n(X)²⁴`
  (`RH.EtaExpansion.tau_eq_coeff`), **`τ(n) ≡ a(n) (mod 23)`** for every `n ≥ 1` (`tau_mod23`). This is the step of
  `.lake/ym_gap/YMGap/Wilton23.lean` (`wilton`, `tau_mod_23`), joined here to the tree's `τ`.
* **Euler's pentagonal theorem** (Mathlib, `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq`) gives
  `[Xᵐ] E_N = [Xᵐ] Σ (−1)ᵏ X^{k(3k−1)/2}` for `m ≤ N` (`eulerProd_coeff`). So a nonzero term of `a(n)` is
  `n − 1 = k(3k−1)/2 + 23 l(3l−1)/2`, i.e. `24n = (6k − 1)² + 23(6l − 1)²` (`twentyFour_mul`), and `n` is a square
  mod 23. **`a(n) = 0` when `n` is not a square mod 23** (`a23_eq_zero`), so **`23 ∣ τ(p)` for every prime `p` with
  `(p/23) = −1`** (`tau_dvd23_of_nonsquare`).

The other half, `a(p) ∈ {2, −1}` at the primes `p ≠ 23` that are squares mod 23, is Hecke's identity
`η(z) η(23z) = ½ (θ_{x²+xy+6y²} − θ_{2x²+xy+3y²})` (`HeckeEtaTheta23`) with Dirichlet's count of the representations of a
split prime by the two classes of discriminant `−23` (`SplitCount23`); both are named here as open statements, and
**`WiltonSplit` follows from them** (`wiltonSplit_of_hecke`). Under `WiltonSplit`, **`τ(p) = 0` forces `p` to be a
non-square mod 23** (`tau_zero_nonsquare23`): `23 ∣ τ(p) = 0` and `a(p) ∈ {2, −1}` is not `0` mod 23.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LehmerClasses

open Polynomial Finset

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-! ## 1. Wilton's congruence -/

/-- Euler's product cut at `N`: `∏_{k<N} (1 − X^{k+1})`. -/
def eulerProd (N : ℕ) : ℤ[X] := ∏ k ∈ range N, (1 - X ^ (k + 1))

/-- `η(z) η(23z) = q ∏ (1 − qᵐ)(1 − q²³ᵐ)`, cut at `N`: `X E_N(X) E_N(X²³)`. -/
def etaEta23 (N : ℕ) : ℤ[X] := X * eulerProd N * expand ℤ 23 (eulerProd N)

/-- `a(n)`, the coefficient of `qⁿ` in `η(z) η(23z)`. -/
def a23 (n : ℕ) : ℤ := (etaEta23 n).coeff n

theorem etaProd_eq_eulerProd (N : ℕ) : RH.EtaExpansion.etaProd N = eulerProd N ^ 24 := by
  rw [RH.EtaExpansion.etaProd, eulerProd, Finset.prod_pow]

/-- Frobenius over `𝔽₂₃`: `f(X)²³ = f(X²³)`. -/
theorem pow23_eq_expand (f : (ZMod 23)[X]) : f ^ 23 = expand (ZMod 23) 23 f := by
  have h := map_frobenius_expand (R := ZMod 23) (p := 23) f
  rw [ZMod.frobenius_zmod, Polynomial.map_id] at h
  exact h.symm

/-- **Wilton's congruence, at every truncation**: `X E_N(X)²⁴ ≡ X E_N(X) E_N(X²³) (mod 23)`. -/
theorem wilton_mod23 (N : ℕ) :
    (X * RH.EtaExpansion.etaProd N).map (Int.castRingHom (ZMod 23)) =
      (etaEta23 N).map (Int.castRingHom (ZMod 23)) := by
  rw [etaProd_eq_eulerProd, etaEta23, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_expand, ← pow23_eq_expand, show (24 : ℕ) = 1 + 23 from rfl, pow_add, pow_one,
    mul_assoc]

/-- **`τ(n) ≡ a(n) (mod 23)`** for every `n ≥ 1`, with `Σ a(n) qⁿ = η(z) η(23z)`. -/
theorem tau_mod23 {n : ℕ} (hn : 0 < n) : (23 : ℤ) ∣ RH.Rank16Holonomy.tau n - a23 n := by
  rw [RH.EtaExpansion.tau_eq_coeff hn]
  have h := congrArg (fun p : (ZMod 23)[X] => p.coeff n) (wilton_mod23 n)
  simp only [Polynomial.coeff_map, eq_intCast] at h
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd ((X * RH.EtaExpansion.etaProd n).coeff n - a23 n) 23).1
    (by push_cast; rw [h, a23, sub_self])
  exact_mod_cast h'

/-! ## 2. Euler's pentagonal theorem on the truncated product -/

theorem eulerProd_succ (N : ℕ) : eulerProd (N + 1) = eulerProd N * (1 - X ^ (N + 1)) := by
  rw [eulerProd, prod_range_succ, ← eulerProd]

theorem eulerProd_coeff_succ {m N : ℕ} (h : m ≤ N) : (eulerProd (N + 1)).coeff m = (eulerProd N).coeff m := by
  rw [eulerProd_succ, mul_sub, mul_one, coeff_sub, show eulerProd N * X ^ (N + 1) = X ^ (N + 1) * eulerProd N by ring,
    coeff_X_pow_mul', if_neg (by omega), sub_zero]

theorem eulerProd_coeff_stable {m N M : ℕ} (h : m ≤ N) (hNM : N ≤ M) :
    (eulerProd M).coeff m = (eulerProd N).coeff m := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih => rw [eulerProd_coeff_succ (by omega), ih]

theorem eulerProd_coe (N : ℕ) :
    ((eulerProd N : ℤ[X]) : PowerSeries ℤ) = ∏ k ∈ range N, (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, eulerProd, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- **Euler's pentagonal theorem on `E_N`**: `[Xᵐ] E_N = [Xᵐ] Σ (−1)ᵏ X^{k(3k−1)/2}` for `m ≤ N`. -/
theorem eulerProd_coeff {m N : ℕ} (h : m ≤ N) :
    (eulerProd N).coeff m = PowerSeries.coeff m (PowerSeries.pentagonalSeries ℤ) := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  set M := N + s₀.sup id + 1 with hM
  have hsub : s₀ ≤ range M := fun x hx => by
    have := Finset.le_sup (f := id) hx
    rw [Finset.mem_range]
    simp only [id] at this
    omega
  have h1 := hs₀ (range M) hsub
  rw [← eulerProd_coe, Polynomial.coeff_coe] at h1
  rw [← eulerProd_coeff_stable h (show N ≤ M by omega), h1]

/-- A nonzero coefficient of `E_N` sits at a pentagonal number: `2m = k(3k − 1)`. -/
theorem eulerProd_coeff_ne_zero {m N : ℕ} (h : m ≤ N) (hne : (eulerProd N).coeff m ≠ 0) :
    ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) := by
  rw [eulerProd_coeff h] at hne
  have : m ∈ Set.range pentagonal := by
    by_contra hm
    exact hne (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm)
  obtain ⟨k, rfl⟩ := this
  exact ⟨k, two_mul_natCast_pentagonal k⟩

/-! ## 3. `a(n) = 0` off the squares mod 23 -/

/-- `24 n = (6k − 1)² + 23 (6l − 1)²` when `n − 1 = k(3k−1)/2 + 23 l(3l−1)/2`. -/
theorem twentyFour_mul {i j : ℕ} {k l : ℤ} (hk : 2 * (i : ℤ) = k * (3 * k - 1)) (hl : 2 * (j : ℤ) = l * (3 * l - 1)) :
    24 * ((i + 23 * j + 1 : ℕ) : ℤ) = (6 * k - 1) ^ 2 + 23 * (6 * l - 1) ^ 2 := by
  push_cast
  linear_combination 12 * hk + 276 * hl

/-- The coefficient of `qⁿ` in `η(z) η(23z)` as a sum over `n − 1 = i + 23 j`. -/
theorem a23_eq_sum {n : ℕ} (hn : 0 < n) :
    a23 n = ∑ x ∈ antidiagonal (n - 1),
      (eulerProd n).coeff x.1 * (if 23 ∣ x.2 then (eulerProd n).coeff (x.2 / 23) else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [a23, etaEta23, mul_assoc, coeff_X_mul, coeff_mul, Nat.succ_sub_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_expand (by norm_num)]

/-- **`a(n) = 0` when `n` is not a square mod 23.** -/
theorem a23_eq_zero {n : ℕ} (hn : ¬ IsSquare (n : ZMod 23)) : a23 n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd ⟨0, by simp⟩ hn
  rw [a23_eq_sum hpos]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = n - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_contra hne
  have h1 : (eulerProd n).coeff x.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  by_cases h23 : 23 ∣ x.2
  swap
  · exact h2 (if_neg h23)
  rw [if_pos h23] at h2
  obtain ⟨j, hj⟩ := h23
  rw [hj, Nat.mul_div_cancel_left _ (by norm_num)] at h2
  obtain ⟨k, hk⟩ := eulerProd_coeff_ne_zero (by omega) h1
  obtain ⟨l, hl⟩ := eulerProd_coeff_ne_zero (by omega) h2
  have e := twentyFour_mul hk hl
  rw [show x.1 + 23 * j + 1 = n by omega] at e
  apply hn
  refine ⟨((6 * k - 1 : ℤ) : ZMod 23), ?_⟩
  have e' := congrArg (fun z : ℤ => (z : ZMod 23)) e
  push_cast at e'
  rw [show (24 : ZMod 23) = 1 by decide, show (23 : ZMod 23) = 0 by decide] at e'
  push_cast
  linear_combination e'

/-- **`23 ∣ τ(p)` for every prime `p` that is not a square mod 23** (`(p/23) = −1`). -/
theorem tau_dvd23_of_nonsquare {p : ℕ} (hp : p.Prime) (hsq : ¬ IsSquare (p : ZMod 23)) :
    (23 : ℤ) ∣ RH.Rank16Holonomy.tau p := by
  have h := tau_mod23 hp.pos
  rwa [a23_eq_zero hsq, sub_zero] at h

/-! ## 4. The split primes: Hecke's identity and Dirichlet's count, named -/

/-- The representations of `n` by `x² + xy + 6y²` (each lies in the box `|x|, |y| ≤ n`). -/
def rQ1 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun v => v.1 ^ 2 + v.1 * v.2 + 6 * v.2 ^ 2 = (n : ℤ)).card

/-- The representations of `n` by `2x² + xy + 3y²`. -/
def rQ2 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun v => 2 * v.1 ^ 2 + v.1 * v.2 + 3 * v.2 ^ 2 = (n : ℤ)).card

/-- **Hecke's identity** (open here): `η(z) η(23z) = ½ (θ_{x²+xy+6y²} − θ_{2x²+xy+3y²})`, coefficient by coefficient,
`2 a(n) = r_{Q₁}(n) − r_{Q₂}(n)` for `n ≥ 1`. -/
def HeckeEtaTheta23 : Prop := ∀ n : ℕ, 1 ≤ n → 2 * a23 n = (rQ1 n : ℤ) - rQ2 n

/-- **Dirichlet's count at a split prime** (open here): a prime `p ≠ 23` that is a square mod 23 has
`(r_{Q₁}(p), r_{Q₂}(p)) = (4, 0)` (it splits into principal primes of `ℚ(√−23)`) or `(0, 2)` (it does not). -/
def SplitCount23 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 23 → IsSquare (p : ZMod 23) → (rQ1 p = 4 ∧ rQ2 p = 0) ∨ (rQ1 p = 0 ∧ rQ2 p = 2)

/-- **Wilton at the split primes**: `a(p) = 2` or `a(p) = −1` at every prime `p ≠ 23` that is a square mod 23. -/
def WiltonSplit : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 23 → IsSquare (p : ZMod 23) → a23 p = 2 ∨ a23 p = -1

/-- **`WiltonSplit` follows from Hecke's identity and Dirichlet's count.** -/
theorem wiltonSplit_of_hecke (hH : HeckeEtaTheta23) (hD : SplitCount23) : WiltonSplit := by
  intro p hp h23 hsq
  have h := hH p hp.one_lt.le
  rcases hD p hp h23 hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1, h2] at h
    push_cast at h
    omega
  · right
    rw [h1, h2] at h
    push_cast at h
    omega

/-- **Under `WiltonSplit`, `τ(p) = 0` forces `p` to be a non-square mod 23** (given `p ≠ 23`). -/
theorem tau_zero_nonsquare23 (hW : WiltonSplit) {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (h0 : RH.Rank16Holonomy.tau p = 0) : ¬ IsSquare (p : ZMod 23) := by
  intro hsq
  have h := tau_mod23 hp.pos
  rw [h0, zero_sub, dvd_neg] at h
  rcases hW p hp h23 hsq with ha | ha <;> rw [ha] at h <;> norm_num at h

end RH.LehmerClasses
