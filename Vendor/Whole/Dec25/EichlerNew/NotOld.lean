import Vendor.Whole.Dec25.EichlerNew.AtkinLehner

/-!
# The open half of Eichler's link, N2: the forms with `a(2)² = 2^{k−2}` are not old (in the coefficient language)

Weight `k = n + 2`. A normalized eigenform of level 1, `f = Σ a(m) qᵐ`, has `a(4) = a(2)² − 2^{k−1}`; at level 2 its
old space is spanned by `f(τ)` and `f(2τ)`, whose coefficients are `a(m)` and `a(m/2)` (`0` for odd `m`). What is new:

* `levelOne_relation_false`: no normalized eigenform of level 2 (`IsNormalizedEigenformWt k 2`) satisfies the level-1
  relation at 2, `a(4) = a(2)² − 2^{k−1}`. This is **true by construction**: the level-2 relation is `a(4) = a(2)²`,
  and the two together say `2^{k−1} = 0`. It is a real statement only about *which recursion* holds, not about the form.
* **`oldCombination_sq`**, the real content: if `c(m) = x a(m) + y a(m/2)` (any combination of `f(τ)`, `f(2τ)`) is
  normalized (`c(1) = 1`, which forces `x = 1`), satisfies the level-2 relation at 2 (`c(4) = c(2)²`) and has
  `c(2)² = 2ⁿ`, then `y = −2c(2)` and **`a(2)² = 9 · 2ⁿ`**, i.e. `a(2) = ±3 · 2^{n/2}`.
* **`not_old_of_deligne`**: Deligne's bound at 2 for level 1, `|a(2)| ≤ 2 · 2^{(k−1)/2}`, i.e. `|a(2)|² ≤ 8 · 2ⁿ`, rules
  that out (`9 > 8`). Deligne's bound is not in the tree (searched: `Deligne`, `ramanujan_tau`, `Ramanujan.*bound`, the
  tree's `flt_ramanujan` is weight 2 at prime level); it is the named hypothesis `DeligneAtTwo n t`.
  So: **conditional on `DeligneAtTwo` for the level-1 eigenforms of weight `n + 2`, no combination of `f(τ)`, `f(2τ)`
  normalized and with `a(2)² = 2ⁿ` is an eigenform at 2**, while every `g_i` of the link has `a(2)² = 2ⁿ`
  (`eichler_link_atkinLehner`). That is the coefficient form of "the `g_i` are new".
* Unconditionally (`old_eigen_two`): the eigenvalue at 2 of such a combination is a root of
  `X² − a(2) X + 2^{k−1}`, so `c(2) · y = −2^{k−1}`; this is the `U₂` matrix `[[a(2), 1], [−2^{k−1}, 0]]` on
  `⟨f(τ), f(2τ)⟩`, whose roots have product `2^{k−1} ≠ 2^{k−2}`.

**Used by name.** `RH.EichlerLink.IsNormalizedEigenformWt` (`EichlerLink/Eigenform.lean`); `ModularFormClass.qCoeff`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerNew

open RH.EichlerLink RH.EichlerHurwitz CongruenceSubgroup UpperHalfPlane ModularFormClass

/-- **True by construction**: a normalized eigenform of level 2 never satisfies the level-1 Hecke relation at 2. -/
theorem levelOne_relation_false {k : ℤ} (f : CuspForm (Gamma0 2) k) (hf : IsNormalizedEigenformWt k 2 f) :
    qCoeff f 4 ≠ qCoeff f 2 ^ 2 - (2 : ℂ) ^ (k - 1) := by
  intro h
  have h2 := hf.qCoeff_prime_pow_of_dvd 2 0 Nat.prime_two dvd_rfl
  rw [show (2 : ℕ) ^ (0 + 2) = 4 by norm_num, pow_one] at h2
  rw [h2, sq] at h
  have : (2 : ℂ) ^ (k - 1) = 0 := by linear_combination h
  exact zpow_ne_zero _ two_ne_zero this

/-- The combination `x f(τ) + y f(2τ)` in coefficients. -/
def oldComb (a : ℕ → ℂ) (x y : ℂ) (m : ℕ) : ℂ := x * a m + y * (if 2 ∣ m then a (m / 2) else 0)

theorem oldComb_one (a : ℕ → ℂ) (x y : ℂ) : oldComb a x y 1 = x * a 1 := by simp [oldComb]
theorem oldComb_two (a : ℕ → ℂ) (x y : ℂ) : oldComb a x y 2 = x * a 2 + y * a 1 := by simp [oldComb]
theorem oldComb_four (a : ℕ → ℂ) (x y : ℂ) : oldComb a x y 4 = x * a 4 + y * a 2 := by
  simp [oldComb, show (2 : ℕ) ∣ 4 by norm_num]

/-- **The `U₂` eigenvalue of an old eigenform**: if `a` is a level-1 normalized eigen-sequence at 2 (`a(1) = 1`,
`a(4) = a(2)² − 2^{n+1}`) and `c = f(τ) + y f(2τ)` satisfies the level-2 relation `c(4) = c(2)²`, then
`c(2) · y = −2^{n+1}` (and `c(2)` is a root of `X² − a(2) X + 2^{n+1}`). -/
theorem old_eigen_two (n : ℕ) (a : ℕ → ℂ) (h1 : a 1 = 1) (h4 : a 4 = a 2 ^ 2 - 2 ^ (n + 1)) (y : ℂ)
    (hc : oldComb a 1 y 4 = oldComb a 1 y 2 ^ 2) :
    oldComb a 1 y 2 * y = -2 ^ (n + 1) ∧
      oldComb a 1 y 2 ^ 2 - a 2 * oldComb a 1 y 2 + 2 ^ (n + 1) = 0 := by
  rw [oldComb_four, oldComb_two, h1, h4] at hc
  rw [oldComb_two, h1]
  constructor
  · linear_combination -hc
  · linear_combination -hc

/-- **The real content**: a normalized combination `c = x f(τ) + y f(2τ)` of a level-1 eigenform (`a(1) = 1`,
`a(4) = a(2)² − 2^{n+1}`) that satisfies the level-2 relation at 2 and has `c(2)² = 2ⁿ` has `x = 1`, `y = −2 c(2)`,
`a(2) = 3 c(2)`, so `a(2)² = 9 · 2ⁿ`. -/
theorem oldCombination_sq (n : ℕ) (a : ℕ → ℂ) (h1 : a 1 = 1) (h4 : a 4 = a 2 ^ 2 - 2 ^ (n + 1)) (x y : ℂ)
    (hn1 : oldComb a x y 1 = 1) (hc : oldComb a x y 4 = oldComb a x y 2 ^ 2)
    (hsq : oldComb a x y 2 ^ 2 = 2 ^ n) :
    x = 1 ∧ y = -2 * oldComb a x y 2 ∧ a 2 = 3 * oldComb a x y 2 ∧ a 2 ^ 2 = 9 * 2 ^ n := by
  have hx : x = 1 := by rw [oldComb_one, h1, mul_one] at hn1; exact hn1
  subst hx
  obtain ⟨hy, -⟩ := old_eigen_two n a h1 h4 y hc
  set α := oldComb a 1 y 2 with hα
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hsq
    exact pow_ne_zero n (two_ne_zero (α := ℂ)) (by rw [← hsq]; ring)
  have hy' : y = -2 * α := by
    apply mul_left_cancel₀ hα0
    linear_combination hy + 2 * hsq
  have ha2 : a 2 = 3 * α := by
    have : α = a 2 + y := by rw [hα, oldComb_two, h1]; ring
    linear_combination -this - hy'
  refine ⟨rfl, hy', ha2, ?_⟩
  rw [ha2, mul_pow, hsq]
  norm_num

/-- **Deligne's bound at `2` for a level-1 eigenform of weight `n + 2`**: `|a(2)| ≤ 2 · 2^{(n+1)/2}`, squared. Not in
the tree; a named hypothesis. -/
def DeligneAtTwo (n : ℕ) (t : ℂ) : Prop := ‖t‖ ^ 2 ≤ 8 * 2 ^ n

/-- **Not old, under Deligne at 2.** If the level-1 eigen-sequence `a` satisfies Deligne's bound at 2, no normalized
combination of `f(τ)`, `f(2τ)` satisfying the level-2 relation at 2 has `c(2)² = 2ⁿ` (the size every `g_i` of
Eichler's link has, `eichler_link_atkinLehner`). -/
theorem not_old_of_deligne (n : ℕ) (a : ℕ → ℂ) (h1 : a 1 = 1) (h4 : a 4 = a 2 ^ 2 - 2 ^ (n + 1))
    (hD : DeligneAtTwo n (a 2)) (x y : ℂ) (hn1 : oldComb a x y 1 = 1)
    (hc : oldComb a x y 4 = oldComb a x y 2 ^ 2) : oldComb a x y 2 ^ 2 ≠ 2 ^ n := by
  intro hsq
  obtain ⟨-, -, -, h9⟩ := oldCombination_sq n a h1 h4 x y hn1 hc hsq
  have hn : ‖a 2‖ ^ 2 = 9 * 2 ^ n := by
    rw [← norm_pow, h9, norm_mul, norm_pow]
    norm_num
  unfold DeligneAtTwo at hD
  rw [hn] at hD
  have : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  linarith

/-- **The same for the forms of the link.** Every `g_i` of `eichler_link_atkinLehner` has `a(2)² = 2ⁿ`; so under
Deligne's bound at 2 for a level-1 eigen-sequence `a`, no `g_i` has the coefficients of a normalized combination of
`f(τ)`, `f(2τ)`. -/
theorem link_forms_not_old (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ m : ℕ, (RH.EichlerHurwitz.heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      ∀ i (a : ℕ → ℂ), a 1 = 1 → a 4 = a 2 ^ 2 - 2 ^ (n + 1) → DeligneAtTwo n (a 2) →
        ∀ x y : ℂ, ¬ ∀ m, (qExpansion 1 (g i)).coeff m = oldComb a x y m := by
  obtain ⟨g, h1, -, h3, hsq, -⟩ := eichler_link_atkinLehner n hn
  refine ⟨g, h1, h3, fun i a ha1 ha4 hD x y hco => ?_⟩
  have hf := h1 i
  have hn1 : oldComb a x y 1 = 1 := by rw [← hco 1]; exact hf.qCoeff_one
  have h4 : oldComb a x y 4 = oldComb a x y 2 ^ 2 := by
    have h2 := hf.qCoeff_prime_pow_of_dvd 2 0 Nat.prime_two dvd_rfl
    rw [show (2 : ℕ) ^ (0 + 2) = 4 by norm_num, pow_one] at h2
    rw [← hco 4, ← hco 2, sq]
    exact h2
  exact not_old_of_deligne n a ha1 ha4 hD x y hn1 h4 (by rw [← hco 2]; exact hsq i)

end RH.EichlerNew

#print axioms RH.EichlerNew.levelOne_relation_false
#print axioms RH.EichlerNew.old_eigen_two
#print axioms RH.EichlerNew.oldCombination_sq
#print axioms RH.EichlerNew.not_old_of_deligne
#print axioms RH.EichlerNew.link_forms_not_old
