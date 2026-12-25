import Vendor.Whole.Dec25.SpinCharacters.TwoAngles

/-!
# The spin characters, 5: the moments of the angles of the Hurwitz quaternions of norm `p`

At one odd prime `p` the Hurwitz quaternions of norm `p` are `24(p + 1)` points of `SU(2)` (after dividing by `√p`),
with class angles `θ_x ∈ [0, π]` (`hurwitzAngle`). `hurwitzMean p g` is the mean of `g(θ_x)` over them.

**(a) The moments are the Hecke eigenvalues** (`hurwitzMean_su2Char`, `hurwitzMean_su2Char_forms`), unconditional:
the `n`-th moment, the mean of `χ_n(θ_x)`, is `heckeTr n p / (24 (p + 1) p^{n/2})`, and by Eichler's link
`∑_i a_{g_i}(p) / ((p + 1) p^{n/2})`, the sum over the `invDim n` normalized Hecke eigenforms of weight `n + 2` on `Γ₀(2)`.

**(c) Without a hypothesis** (`hurwitzMean_eq_zero`, `abs_hurwitzMean_su2Char_le`): the moments with `n` odd or
`n ∈ {2, 4, 10}` are exactly `0` at every prime (there is no form: `invDim n = 0`; in particular every moment of spin
at most `5/2` vanishes exactly, as for Haar), and every moment is at most `n + 1` in size, the trivial bound, which gives nothing as `p → ∞`. The first
moment that is not zero is `n = 6`: at `p = 3` it is `1/9`, seven times ym_gap's letter `1/63` (which divides by the
dimension; `moment_six_three`).

**(b) Under a hypothesis of Ramanujan type** (`HurwitzRamanujanAt n`: `|heckeTr n p| ≤ C p^{(n+1)/2}` at every odd
prime), each moment with `n ≥ 1` is at most `C / (24 √p)` (`abs_hurwitzMean_le_of_ramanujan`), so tends to `0`
(`moment_tendsto_zero`); with Weyl's criterion (`WeylCriterion.lean`) the Hurwitz angles then tend to the Sato–Tate
law (`HurwitzLaw.lean`, `hurwitz_satoTate`). The
hypothesis follows from Deligne's bound for the eigenforms of level 2 (`FormsRamanujan`,
`hurwitzRamanujan_of_forms`, with `C = 48 invDim n`). Deligne's theorem for weights `≥ 3` is not in the tree, so (b) is
conditional; the hypothesis is named in the statement.

**The two laws.** The tree's `RH.PrimeLayer.SatoTateLaw lam` is about one wave: its Satake angles `θ_p`, one per prime,
averaged over the primes (weighted by `p^{−σ}`, `σ → 1⁺`). `HurwitzLaw.hurwitz_satoTate` is about one prime at a time: `24(p + 1)`
quaternion angles at `p`, the prime then sent to infinity. Both have the same limit (Haar's `(2/π) sin²θ`, the tree's
`RH.HeckeAngleLaw.haar`) and both are equivalent to their moments by the same Weierstrass argument (`poly_cos_mem`). By
the link the `n`-th moment here is a sum over the eigenforms of weight `n + 2` at one prime; there, the `k`-th moment is
one form's `a(p^k)` summed over primes. So the roles are exchanged as asked: here "the forms" (all weights) are averaged
at one prime and the moment index is the weight; there one form is averaged over the primes and the moment index is
the power of `p`. They are not the same statement; this one is Linnik's problem for the four-square sphere, read through
Eichler and Deligne.

**Used by name.** `TwoAngles.lean`: `hurwitzAngle`, `hurwitzAngle_mem`, `heckeTr_eq_angles`;
`RH.BoostRotation.abs_su2Char_le`, `su2Char_zero`; `RH.DLadder.Four.card_S_prime'` (`#S(p) = 24(p + 1)`,
`Vendor/Nov02/DLadderFour.lean`); Part A/C: `heckeTr_eq_zero`, `eichler_link_prime`, `IsNormalizedEigenformWt`,
`RH.EichlerLink.heckeTr_six_three`.

**Triviality.** `hurwitzMean_su2Char` is `heckeTr_eq_angles` divided by the count; the content is the link
(`hurwitzMean_su2Char_forms`) and the decay under the hypothesis. `HurwitzRamanujanAt n` is not vacuous at the spins
with no form (there `heckeTr n p = 0` and it holds with `C = 0`); at `n = 6, 8, 12, 14, …` it is Deligne's bound in
disguise (`hurwitzRamanujan_of_forms` is the direction proved).

The instances: as in Part C (grh-compact's `Classical.decEq` erased).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.SpinCharacters

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open RH.BoostRotation (su2Char su2Char_zero abs_su2Char_le)
open Real

/-! ## The mean over the Hurwitz quaternions of norm `p` -/

/-- The mean of `g(θ_x)` over the Hurwitz quaternions `x` of norm `p`. -/
def hurwitzMean (p : ℕ) (g : ℝ → ℝ) : ℝ := (∑ x ∈ S p, g (hurwitzAngle p x)) / (S p).card

theorem card_S_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ((S p).card : ℝ) = 24 * (p + 1) := by
  rw [card_S_prime' hp hp2]; push_cast; ring

theorem card_S_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (0 : ℝ) < (S p).card := by
  rw [card_S_odd hp hp2]; positivity

theorem hurwitzMean_add (p : ℕ) (f g : ℝ → ℝ) : hurwitzMean p (f + g) = hurwitzMean p f + hurwitzMean p g := by
  simp only [hurwitzMean, Pi.add_apply, Finset.sum_add_distrib, add_div]

theorem hurwitzMean_sub (p : ℕ) (f g : ℝ → ℝ) : hurwitzMean p (f - g) = hurwitzMean p f - hurwitzMean p g := by
  simp only [hurwitzMean, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

theorem hurwitzMean_smul (p : ℕ) (a : ℝ) (f : ℝ → ℝ) : hurwitzMean p (a • f) = a * hurwitzMean p f := by
  simp only [hurwitzMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

theorem hurwitzMean_zero (p : ℕ) : hurwitzMean p 0 = 0 := by simp [hurwitzMean]

theorem hurwitzMean_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : hurwitzMean p (su2Char 0) = 1 := by
  simp only [hurwitzMean, su2Char_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (card_S_pos hp hp2).ne'

/-- A function bounded by `B` on `[0, π]` has mean at most `B`. -/
theorem abs_hurwitzMean_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g θ| ≤ B) : |hurwitzMean p g| ≤ B := by
  have hc := card_S_pos hp hp2
  rw [hurwitzMean, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ x ∈ S p, g (hurwitzAngle p x)| ≤ ∑ x ∈ S p, |g (hurwitzAngle p x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S p, B := Finset.sum_le_sum fun x _ => hB _ (hurwitzAngle_mem p x)
    _ = B * (S p).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## (a) The moments are the Hecke eigenvalues -/

/-- **The `n`-th moment of the Hurwitz angles**: `mean χ_n(θ_x) = heckeTr n p / (24 (p + 1) p^{n/2})`. -/
theorem hurwitzMean_su2Char (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    hurwitzMean p (su2Char n) = (heckeTr n p : ℝ) / (24 * (p + 1) * Real.sqrt p ^ n) := by
  have hs : 0 < Real.sqrt (p : ℝ) ^ n := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) n
  rw [hurwitzMean, card_S_odd hp hp2, heckeTr_eq_angles n hp.pos]
  field_simp

/-- **The moments are the eigenvalues** (Eichler's link): for `n ≥ 1`, with the `invDim n` eigenforms `g_i` of weight
`n + 2` on `Γ₀(2)`, `mean χ_n(θ_x) = ∑_i a_{g_i}(p) / ((p + 1) p^{n/2})` at every odd prime. -/
theorem hurwitzMean_su2Char_forms (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 →
        (hurwitzMean p (su2Char n) : ℂ) = (∑ i, (qExpansion 1 (g i)).coeff p) / ((p + 1) * Real.sqrt p ^ n) := by
  obtain ⟨g, h1, h3⟩ := eichler_link_prime n hn
  refine ⟨g, h1, fun p hp hp2 => ?_⟩
  have hs : (0 : ℝ) < Real.sqrt (p : ℝ) ^ n := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) n
  have hs' : ((Real.sqrt (p : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp1 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
  rw [hurwitzMean_su2Char n hp hp2]
  push_cast
  rw [h3 p hp]
  push_cast at hs'
  field_simp

/-! ## (c) Without a hypothesis -/

/-- **The moments with no form vanish exactly**, at every prime: `n` odd, or `n ∈ {2, 4, 10}`. -/
theorem hurwitzMean_eq_zero {n : ℕ} (h : Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    hurwitzMean p (su2Char n) = 0 := by
  rw [hurwitzMean_su2Char n hp hp2, heckeTr_eq_zero h]; simp

/-- **The trivial bound**: every moment is at most `n + 1` (the dimension). It does not decay. -/
theorem abs_hurwitzMean_su2Char_le (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |hurwitzMean p (su2Char n)| ≤ n + 1 :=
  abs_hurwitzMean_le hp hp2 fun θ _ => abs_su2Char_le n θ

/-- **The first moment that does not vanish**: at `n = 6`, `p = 3`, the mean of `χ_6(θ_x)` is
`288 / (24 · 4 · 27) = 1/9`; divided by the dimension `7` it is ym_gap's letter `1/63` (`letter_values`, the mean of
the normalised character `χ_6/7`). -/
theorem moment_six_three : hurwitzMean 3 (su2Char 6) = 1 / 9 ∧ hurwitzMean 3 (su2Char 6) / 7 = 1 / 63 := by
  rw [hurwitzMean_su2Char 6 Nat.prime_three (by norm_num), heckeTr_six_three]
  have h2 : Real.sqrt ((3 : ℕ) : ℝ) ^ 2 = 3 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  have h3 : Real.sqrt ((3 : ℕ) : ℝ) ^ 6 = 27 := by
    calc Real.sqrt ((3 : ℕ) : ℝ) ^ 6 = (Real.sqrt ((3 : ℕ) : ℝ) ^ 2) ^ 3 := by ring
      _ = 27 := by rw [h2]; norm_num
  rw [h3]; norm_num

/-! ## (b) Under a hypothesis of Ramanujan type -/

/-- **The hypothesis at spin `n/2`**: `|heckeTr n p| ≤ C p^{(n+1)/2}` at every odd prime. -/
def HurwitzRamanujanAt (n : ℕ) : Prop :=
  ∃ C : ℝ, ∀ p : ℕ, p.Prime → p ≠ 2 → |(heckeTr n p : ℝ)| ≤ C * Real.sqrt p ^ (n + 1)

/-- **The hypothesis at every spin** (named here; it is not proved in the tree). -/
def HurwitzRamanujan : Prop := ∀ n : ℕ, 1 ≤ n → HurwitzRamanujanAt n

/-- **Deligne's bound for the eigenforms of level 2** (named here; Deligne's theorem for weight `≥ 3` is not in the
tree): every normalized Hecke eigenform of weight `n + 2` on `Γ₀(2)` has `|a(p)| ≤ 2 p^{(n+1)/2}` at the odd primes. -/
def FormsRamanujan : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ g : CuspForm (Gamma0 2) ((n : ℤ) + 2), IsNormalizedEigenformWt (n + 2) 2 g →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ‖(qExpansion 1 g).coeff p‖ ≤ 2 * Real.sqrt p ^ (n + 1)

/-- **Deligne for the forms gives the hypothesis for the quaternions**, with `C = 48 invDim n`: by the link
`|heckeTr n p| = 24 |∑_i a_i(p)| ≤ 48 invDim n · p^{(n+1)/2}`. -/
theorem hurwitzRamanujan_of_forms (h : FormsRamanujan) : HurwitzRamanujan := by
  intro n hn
  obtain ⟨g, h1, h3⟩ := eichler_link_prime n hn
  refine ⟨48 * invDim n, fun p hp hp2 => ?_⟩
  rw [← Complex.norm_intCast, h3 p hp, norm_mul]
  have hb : ‖∑ i, (qExpansion 1 (g i)).coeff p‖ ≤ invDim n * (2 * Real.sqrt p ^ (n + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => h n hn (g i) (h1 i) p hp hp2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ‖(24 : ℂ)‖ * ‖∑ i, (qExpansion 1 (g i)).coeff p‖ ≤ 24 * (invDim n * (2 * Real.sqrt p ^ (n + 1))) := by
        rw [show ‖(24 : ℂ)‖ = 24 by norm_num]
        exact mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 48 * invDim n * Real.sqrt p ^ (n + 1) := by ring

/-- **Each moment is `O(p^{−1/2})`** under the hypothesis: `|mean χ_n(θ_x)| ≤ C / (24 √p)` (`C ≥ 0`). -/
theorem abs_hurwitzMean_le_of_ramanujan {n : ℕ} {C : ℝ}
    (hC : ∀ p : ℕ, p.Prime → p ≠ 2 → |(heckeTr n p : ℝ)| ≤ C * Real.sqrt p ^ (n + 1)) (hC0 : 0 ≤ C)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |hurwitzMean p (su2Char n)| ≤ C / (24 * Real.sqrt p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set s := Real.sqrt (p : ℝ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hp0
  have hss : s ^ 2 = p := Real.sq_sqrt hp0.le
  have hsn : 0 < s ^ n := pow_pos hs n
  have hD : 0 < 24 * ((p : ℝ) + 1) * s ^ n := by positivity
  rw [hurwitzMean_su2Char n hp hp2, abs_div, abs_of_pos hD, div_le_div_iff₀ hD (by positivity)]
  have h := hC p hp hp2
  calc |(heckeTr n p : ℝ)| * (24 * s) ≤ C * s ^ (n + 1) * (24 * s) := by gcongr
    _ = C * (24 * (p : ℝ) * s ^ n) := by rw [← hss]; ring
    _ ≤ C * (24 * ((p : ℝ) + 1) * s ^ n) := by gcongr; linarith

/-- **The moments tend to `0`** as `p → ∞` through the odd primes, under the hypothesis at spin `n/2`. -/
theorem moment_tendsto_zero {n : ℕ} (hR : HurwitzRamanujanAt n) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p → |hurwitzMean p (su2Char n)| < ε := by
  obtain ⟨C, hC⟩ := hR
  set C' := max C 0
  have hC' : ∀ p : ℕ, p.Prime → p ≠ 2 → |(heckeTr n p : ℝ)| ≤ C' * Real.sqrt p ^ (n + 1) := fun p hp hp2 =>
    (hC p hp hp2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hC0 : 0 ≤ C' := le_max_right _ _
  intro ε hε
  refine ⟨⌈(C' / (24 * ε)) ^ 2⌉₊ + 1, fun p hp hp2 hP => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hp0
  have hlt : (C' / (24 * ε)) ^ 2 < p := by
    have h1 := Nat.le_ceil ((C' / (24 * ε)) ^ 2)
    have h2 : ((⌈(C' / (24 * ε)) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hP
    push_cast at h2
    linarith
  have hsq : C' / (24 * ε) < Real.sqrt p := (Real.lt_sqrt (by positivity)).2 hlt
  refine (abs_hurwitzMean_le_of_ramanujan hC' hC0 hp hp2).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hsq
  linarith

end RH.SpinCharacters

#print axioms RH.SpinCharacters.hurwitzMean_su2Char
#print axioms RH.SpinCharacters.hurwitzMean_su2Char_forms
#print axioms RH.SpinCharacters.hurwitzMean_eq_zero
#print axioms RH.SpinCharacters.abs_hurwitzMean_su2Char_le
#print axioms RH.SpinCharacters.moment_six_three
#print axioms RH.SpinCharacters.hurwitzRamanujan_of_forms
#print axioms RH.SpinCharacters.abs_hurwitzMean_le_of_ramanujan
#print axioms RH.SpinCharacters.moment_tendsto_zero
