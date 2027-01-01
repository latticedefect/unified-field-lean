import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.MainTerm

/-!
# Prop. 1, the average over the classes: `|S_a − qⁿ/φ(g)| ≤ (the class comparison) + n m`

Lichtman, p. 3: "The logarithmic derivative of the Euler product gives `Σ_{F ∈ M_n} Λ(F) = qⁿ`. Removing powers of primes dividing
`g` gives the average `φ(g)⁻¹ Σ*_b S_b(1) = (qⁿ − E_g(n))/φ(g)`, `E_g(n) ≤ m`." Here with `E_g(n) ≤ n m` (enough for Prop. 1):

* `unitRes g`, the unit residues modulo `g` (`φ(g)` of them); **`sum_progSum_unitRes`**: `Σ_{b unit} S_b = Σ_{(F, g) = 1} Λ(F)`;
* **`sum_lambda_not_coprime_le`**: the prime powers of degree `n` not prime to `g` weigh at most `n m`;
* **`progSum_sub_avg_le`**: from the class comparison `ClassComparison`, `|S_a − qⁿ/φ(g)| ≤ n 2^{D+5n+2} q^{(D+1)/2} + n m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem lowPoly_modByMonic {g : F[X]} (hg : g.Monic) (c : Fin g.natDegree → F) :
    lowPoly g.natDegree c %ₘ g = lowPoly g.natDegree c :=
  (modByMonic_eq_self_iff hg).2 ((degree_lowPoly_lt c).trans_eq (degree_eq_natDegree hg.ne_zero).symm)

theorem isCoprime_modByMonic_iff {g f : F[X]} : IsCoprime (f %ₘ g) g ↔ IsCoprime f g := by
  conv_rhs => rw [← modByMonic_add_div f g]
  rw [IsCoprime.add_mul_left_left_iff]

/-- The unit residues modulo `g`: the coefficient vectors `c` with `lowPoly (deg g) c` prime to `g`. -/
def unitRes (g : F[X]) : Finset (Fin g.natDegree → F) :=
  haveI := Classical.decPred (fun c : Fin g.natDegree → F => IsCoprime (lowPoly g.natDegree c) g)
  univ.filter fun c : Fin g.natDegree → F => IsCoprime (lowPoly g.natDegree c) g

theorem card_unitRes (g : F[X]) : (unitRes g).card = polyTotient g := rfl

theorem mem_unitRes {g : F[X]} {c : Fin g.natDegree → F} : c ∈ unitRes g ↔ IsCoprime (lowPoly g.natDegree c) g := by
  unfold unitRes; simp only [mem_filter, mem_univ, true_and]

open Classical in
/-- **`Σ_{b unit} S_b = Σ_{(F, g) = 1} Λ(F)`.** -/
theorem sum_progSum_unitRes (n : ℕ) {g : F[X]} (hg : g.Monic) :
    ∑ b ∈ unitRes g, (progSum F n g (lowPoly g.natDegree b) : ℝ) =
      ∑ c : Fin n → F, if IsCoprime (monicOf n c) g then (polyLambda (monicOf n c) : ℝ) else 0 := by
  classical
  unfold progSum
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  set r := monicOf n c %ₘ g with hrdef
  set b0 : Fin g.natDegree → F := fun i => r.coeff i with hb0
  have hr : lowPoly g.natDegree b0 = r := lowPoly_coeff_of_degree_lt (by
    rw [← degree_eq_natDegree hg.ne_zero]; exact degree_modByMonic_lt _ hg)
  have hiff : ∀ b : Fin g.natDegree → F, r = lowPoly g.natDegree b %ₘ g ↔ b = b0 := by
    intro b
    rw [lowPoly_modByMonic hg, ← hr]
    exact ⟨fun h => (lowPoly_injective _ h).symm, fun h => by rw [h]⟩
  rw [sum_congr rfl fun b _ => if_congr (hiff b) rfl rfl, sum_ite_eq']
  have hmem : b0 ∈ unitRes g ↔ IsCoprime (monicOf n c) g := by
    rw [mem_unitRes, hr, isCoprime_modByMonic_iff]
  by_cases hc : IsCoprime (monicOf n c) g
  · rw [if_pos (hmem.2 hc), if_pos hc]
  · rw [if_neg (mt hmem.1 hc), if_neg hc]

/-- `Λ(f) ≤ deg f` for monic `f`. -/
theorem polyLambda_le_natDegree {f : F[X]} (hf : f.Monic) : polyLambda f ≤ f.natDegree := by
  by_cases h0 : polyLambda f = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨P, hP, hnorm, k, hk, hfac⟩ := exists_of_polyLambda_ne_zero h0
  have hPm : P.Monic := by rw [← hnorm]; exact Polynomial.monic_normalize hP.ne_zero
  have hfk : f = P ^ k := by
    rw [← prod_normalizedFactors_of_monic hf, hfac, Multiset.prod_replicate]
  rw [hfk, polyLambda_pow hP hPm hk, hPm.natDegree_pow]
  exact Nat.le_mul_of_pos_left _ hk

open Classical in
/-- **The prime powers of degree `n` not prime to `g` weigh at most `n · ω(g) ≤ n m`.** -/
theorem sum_lambda_not_coprime_le (n : ℕ) {g : F[X]} (hg0 : g ≠ 0) :
    ∑ c : Fin n → F, (if IsCoprime (monicOf n c) g then 0 else (polyLambda (monicOf n c) : ℝ)) ≤
      n * (primeDivisors g).card := by
  classical
  set S := univ.filter fun c : Fin n → F => ¬ IsCoprime (monicOf n c) g ∧ polyLambda (monicOf n c) ≠ 0
  have hS : ∑ c : Fin n → F, (if IsCoprime (monicOf n c) g then 0 else (polyLambda (monicOf n c) : ℝ)) =
      ∑ c ∈ S, (polyLambda (monicOf n c) : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : IsCoprime (monicOf n c) g
    · rw [if_pos hc, if_neg (fun h => h.1 hc)]
    · by_cases hl : polyLambda (monicOf n c) = 0
      · rw [if_neg hc, if_neg (fun h => h.2 hl), hl]; simp
      · rw [if_neg hc, if_pos ⟨hc, hl⟩]
  rw [hS]
  have hle : ∀ c ∈ S, (polyLambda (monicOf n c) : ℝ) ≤ n := fun c _ => by
    have := polyLambda_le_natDegree (monicOf_monic_natDegree n c).1
    rw [(monicOf_monic_natDegree n c).2] at this
    exact_mod_cast this
  -- `S` is covered by the prime divisors of `g`: `P ↦ P^{n / deg P}`
  have hcard : S.card ≤ (primeDivisors g).card := by
    refine Finset.card_le_card_of_surjOn (fun P : F[X] => fun i : Fin n => (P ^ (n / P.natDegree)).coeff i) ?_
    intro c hc
    rw [Finset.mem_coe, mem_filter] at hc
    obtain ⟨-, hcop, hl⟩ := hc
    obtain ⟨hmon, hdeg⟩ := monicOf_monic_natDegree n c
    obtain ⟨P, hP, hnorm, k, hk, hfac⟩ := exists_of_polyLambda_ne_zero hl
    have hPm : P.Monic := by rw [← hnorm]; exact Polynomial.monic_normalize hP.ne_zero
    have hfk : monicOf n c = P ^ k := by
      rw [← prod_normalizedFactors_of_monic hmon, hfac, Multiset.prod_replicate]
    have hdvd : P ∣ g := by
      by_contra hnd
      have hPg : IsCoprime P g := (Irreducible.coprime_iff_not_dvd hP).2 hnd
      exact hcop (hfk ▸ hPg.pow_left)
    have hd : 1 ≤ P.natDegree := natDegree_pos_of_monic_irreducible hPm hP
    have hkn : n / P.natDegree = k := by
      have h1 : k * P.natDegree = n := by rw [← hdeg, hfk, hPm.natDegree_pow]
      rw [← h1, Nat.mul_div_cancel _ (by omega)]
    refine ⟨P, Finset.mem_coe.2 (mem_primeDivisors_of_dvd hg0 hPm hP hdvd), ?_⟩
    funext i
    show (P ^ (n / P.natDegree)).coeff i = c i
    rw [hkn, ← hfk]
    exact monicOf_coeff_fin c i
  calc ∑ c ∈ S, (polyLambda (monicOf n c) : ℝ) ≤ ∑ c ∈ S, (n : ℝ) := sum_le_sum hle
    _ = S.card * n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (primeDivisors g).card * n := by gcongr
    _ = n * (primeDivisors g).card := mul_comm _ _

theorem card_primeDivisors_le_natDegree {g : F[X]} (hg0 : g ≠ 0) : (primeDivisors g).card ≤ g.natDegree := by
  calc (primeDivisors g).card = ∑ P ∈ primeDivisors g, 1 := by rw [card_eq_sum_ones]
    _ ≤ ∑ P ∈ primeDivisors g, P.natDegree := sum_le_sum fun P hP => by
        have := monic_irreducible_of_mem_primeDivisors hP
        exact natDegree_pos_of_monic_irreducible this.1 this.2
    _ ≤ g.natDegree := sum_natDegree_primeDivisors_le hg0

/-- **Prop. 1 before the numerics**: from the class comparison,
`|S_a − qⁿ/φ(g)| ≤ n 2^{D+5n+2} q^{(D+1)/2} + n m`, `D = n − m`. -/
theorem progSum_sub_avg_le (hI : ClassComparison F) (hF : ringChar F ≠ 2) {n : ℕ} {g a : F[X]} (hg : g.Monic)
    (hs : Squarefree g) (hm1 : 1 ≤ g.natDegree) (hmn : g.natDegree < n) (ha : IsCoprime a g) :
    |(progSum F n g a : ℝ) - (Fintype.card F : ℝ) ^ n / polyTotient g| ≤
      n * 2 ^ (n - g.natDegree + 5 * n + 2) * (Fintype.card F : ℝ) ^ (((n - g.natDegree : ℕ) + 1 : ℝ) / 2) +
        n * g.natDegree := by
  classical
  set B := (n : ℝ) * 2 ^ (n - g.natDegree + 5 * n + 2) * (Fintype.card F : ℝ) ^ (((n - g.natDegree : ℕ) + 1 : ℝ) / 2)
  -- `φ(g) ≥ 1`: the residue `1`
  have hone : (fun i : Fin g.natDegree => (1 : F[X]).coeff i) ∈ unitRes g := by
    rw [mem_unitRes, lowPoly_coeff_of_degree_lt (by
      rw [degree_one]; exact_mod_cast (show 0 < g.natDegree by omega))]
    exact isCoprime_one_left
  have hφ : (1 : ℝ) ≤ polyTotient g := by
    rw [← card_unitRes]; exact_mod_cast Finset.card_pos.2 ⟨_, hone⟩
  have hφ0 : (0 : ℝ) < polyTotient g := by linarith
  -- the total
  have htot : ∑ b ∈ unitRes g, (progSum F n g (lowPoly g.natDegree b) : ℝ) =
      (Fintype.card F : ℝ) ^ n - ∑ c : Fin n → F,
        (if IsCoprime (monicOf n c) g then 0 else (polyLambda (monicOf n c) : ℝ)) := by
    rw [sum_progSum_unitRes n hg]
    have hall : ∑ c : Fin n → F, (polyLambda (monicOf n c) : ℝ) = (Fintype.card F : ℝ) ^ n := by
      have := sum_polyLambda_monicOf F n (by omega)
      exact_mod_cast this
    rw [← hall, eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  set E := ∑ c : Fin n → F, (if IsCoprime (monicOf n c) g then 0 else (polyLambda (monicOf n c) : ℝ))
  have hE0 : 0 ≤ E := sum_nonneg fun c _ => by split_ifs <;> positivity
  have hE : E ≤ n * g.natDegree := (sum_lambda_not_coprime_le n hg.ne_zero).trans (by
    gcongr; exact_mod_cast card_primeDivisors_le_natDegree hg.ne_zero)
  -- each comparison
  have hcmp : ∀ b ∈ unitRes g, |(progSum F n g a : ℝ) - progSum F n g (lowPoly g.natDegree b)| ≤ B :=
    fun b hb => hI hF n g a _ hg hs hm1 hmn ha (mem_unitRes.1 hb)
  -- `S_a − qⁿ/φ = φ⁻¹ Σ_b (S_a − S_b) − E/φ`
  have hid : (progSum F n g a : ℝ) - (Fintype.card F : ℝ) ^ n / polyTotient g =
      (polyTotient g : ℝ)⁻¹ * ∑ b ∈ unitRes g, ((progSum F n g a : ℝ) - progSum F n g (lowPoly g.natDegree b)) -
        E / polyTotient g := by
    rw [sum_sub_distrib, htot, sum_const, card_unitRes, nsmul_eq_mul]
    field_simp
    ring
  rw [hid]
  calc |(polyTotient g : ℝ)⁻¹ * ∑ b ∈ unitRes g, ((progSum F n g a : ℝ) - progSum F n g (lowPoly g.natDegree b)) -
        E / polyTotient g|
      ≤ |(polyTotient g : ℝ)⁻¹ * ∑ b ∈ unitRes g, ((progSum F n g a : ℝ) - progSum F n g (lowPoly g.natDegree b))| +
          |E / polyTotient g| := abs_sub _ _
    _ ≤ B + n * g.natDegree := by
        gcongr
        · rw [abs_mul, abs_of_pos (inv_pos.2 hφ0)]
          calc (polyTotient g : ℝ)⁻¹ * |∑ b ∈ unitRes g, ((progSum F n g a : ℝ) - progSum F n g (lowPoly g.natDegree b))|
              ≤ (polyTotient g : ℝ)⁻¹ * ∑ b ∈ unitRes g, B := by
                gcongr
                exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hcmp)
            _ = B := by rw [sum_const, card_unitRes, nsmul_eq_mul]; field_simp
        · rw [abs_of_nonneg (div_nonneg hE0 hφ0.le), div_le_iff₀ hφ0]
          nlinarith

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_progSum_unitRes
#print axioms RH.TwinEveryDegree.progSum_sub_avg_le
