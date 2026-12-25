import Vendor.Whole.Dec14.FreyStitch.FreyStitch
import Vendor.Whole.Dec13.AlpogeStatements.SerreUniformityQuestion
import Vendor.Whole.Dec25.InputJoins.SerreFreyCM

/-!
# E4. Serre uniformity on the Frey curve: its mod-`p` image is all of `GL₂(𝔽_p)` above `2^2^161`

**Used by name.**
* Alpöge's `Alpoge.SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161)`, the tree's restated copy in
  `Vendor/Whole/Dec13/AlpogeStatements/SerreUniformityQuestion.lean`: for a curve `W` over `ℚ` with `Δ ≠ 0` and no complex
  multiplication, and a prime `p > 2^2^161`, there is a basis `e` of `W[p]` on which every `g ∈ GL₂(𝔽_p)` is the action of
  some `σ ∈ Gal(ℚ̄/ℚ)`. Alpöge's project 07 proves it (`w041520.w765667`, recorded in
  `intake/raw/plans_2026-12-14/alpoge_verified/NOTES.md`, row 28); that project is not ported or built at our pin (its
  sources are only in `.lake/alpoge_dl/tar/Arithmetic_part*of14.tar.gz`), so here it is a hypothesis, by its own name.
* The same file's `GaloisImages.Full` (the full image) and `GaloisImages.WithoutComplexMultiplication`.
* The tree's Frey curve `RH.FreyStitch.freyAB A B : y² = x(x − A)(x + B)` with `freyAB_c₄`, `freyAB_Δ`
  (`Vendor/Whole/Dec14/FreyStitch/FreyStitch.lean`).

**New here.**
* `freyAB_full_of_withoutCM`: the join itself, on Mathlib's `WeierstrassCurve ℚ` (the type of `freyAB`, of
  `FreyPackage.freyCurve`, and of Alpöge's statement; no map between curve types is needed).
* `freyAB_j_not_int`: for coprime `A, B` with an odd prime `q ∣ AB(A + B)`, the `j`-invariant `c₄³/Δ` of the Frey curve is
  not an integer (`q` divides the denominator `(AB(A + B))²` and not `A² + AB + B²`).
* `freyAB_withoutCM`: the non-CM hypothesis of Alpöge's statement is proved for the Frey curve, with no hypothesis left, by
  `withoutCM_of_j_not_int` (`SerreFreyCM.lean` beside this file: a multiplier of the period lattice outside `ℤ` makes `j` a
  root of `Φ_N(X, X)`, from the Fermat tree's modular polynomials, so `j` is integral). `freyAB_full` is conditional on
  Alpöge's statement alone.
* The case left out is `ABC = ±2^k`, i.e. `{|A|, |B|, |C|} = {1, 1, 2}`: there the Frey curve is `y² = x³ − x` up to twist,
  `j = 1728`, which has complex multiplication by `ℤ[i]`; the hypothesis `q ∣ ABC`, `q` odd, excludes exactly these.
-/

set_option autoImplicit false

open WeierstrassCurve RH.FreyStitch Alpoge.SerreUniformityQuestion Alpoge.SerreUniformityQuestion.GaloisImages

namespace RH.InputJoins.SerreFrey

/-- The Frey curve of nonzero `A`, `B` with `A + B ≠ 0` has `Δ ≠ 0`. -/
theorem freyAB_Δ_ne_zero {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) :
    (freyAB (A : ℚ) (B : ℚ)).Δ ≠ 0 := by
  rw [freyAB_Δ]
  have hC' : (A : ℚ) + B ≠ 0 := by exact_mod_cast hC
  exact mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by exact_mod_cast hA) (by exact_mod_cast hB)) hC'))

/-- **The Frey curve's `j`-invariant is not an integer** when an odd prime `q` divides `AB(A + B)` and `A`, `B` are
coprime: `j = 2⁸(A² + AB + B²)³/(AB(A + B))²` and `q ∤ A² + AB + B²`. -/
theorem freyAB_j_not_int {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) (hcop : IsCoprime A B) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hqd : (q : ℤ) ∣ A * B * (A + B)) :
    ¬ ∃ n : ℤ, (freyAB (A : ℚ) (B : ℚ)).c₄ ^ 3 / (freyAB (A : ℚ) (B : ℚ)).Δ = n := by
  rintro ⟨n, hn⟩
  have hD := freyAB_Δ_ne_zero hA hB hC
  rw [div_eq_iff hD, freyAB_c₄, freyAB_Δ] at hn
  have hZ : (16 * (A ^ 2 + A * B + B ^ 2)) ^ 3 = n * (16 * (A * B * (A + B)) ^ 2) := by exact_mod_cast hn
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have h1 : (q : ℤ) ∣ (16 * (A ^ 2 + A * B + B ^ 2)) ^ 3 := by
    rw [hZ]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow hqd two_ne_zero) _) _
  have h2 : (q : ℤ) ∣ 16 * (A ^ 2 + A * B + B ^ 2) := hqp.dvd_of_dvd_pow h1
  have hS : (q : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := by
    rcases hqp.dvd_or_dvd h2 with h | h
    · exfalso
      have h16 : (q : ℤ) ∣ 2 ^ 4 := by norm_num; exact h
      have h2' : (q : ℤ) ∣ 2 := hqp.dvd_of_dvd_pow h16
      have : q ∣ 2 := by exact_mod_cast h2'
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
    · exact h
  have hnu : ¬ IsUnit (q : ℤ) := hqp.not_isUnit
  have hB2 : (q : ℤ) ∣ A → (q : ℤ) ∣ B := fun hqa => by
    have : (q : ℤ) ∣ B ^ 2 := by
      have e : B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by ring
      rw [e]; exact dvd_sub hS (Dvd.dvd.mul_right hqa _)
    exact hqp.dvd_of_dvd_pow this
  rcases hqp.dvd_or_dvd hqd with h | hqc
  · rcases hqp.dvd_or_dvd h with hqa | hqb
    · exact hnu (hcop.isUnit_of_dvd' hqa (hB2 hqa))
    · have : (q : ℤ) ∣ A ^ 2 := by
        have e : A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by ring
        rw [e]; exact dvd_sub hS (Dvd.dvd.mul_right hqb _)
      exact hnu (hcop.isUnit_of_dvd' (hqp.dvd_of_dvd_pow this) hqb)
  · have hqb : (q : ℤ) ∣ B := by
      have : (q : ℤ) ∣ B ^ 2 := by
        have e : B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by ring
        rw [e]; exact dvd_sub hS (Dvd.dvd.mul_left hqc _)
      exact hqp.dvd_of_dvd_pow this
    have hqa : (q : ℤ) ∣ A := by
      have e : A = (A + B) - B := by ring
      rw [e]; exact dvd_sub hqc hqb
    exact hnu (hcop.isUnit_of_dvd' hqa hqb)

/-- **The Frey curve has no complex multiplication** when `A`, `B` are coprime and an odd prime divides `AB(A + B)`. -/
theorem freyAB_withoutCM {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0)
    (hcop : IsCoprime A B) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : (q : ℤ) ∣ A * B * (A + B)) :
    WithoutComplexMultiplication (freyAB (A : ℚ) (B : ℚ)) :=
  withoutCM_of_j_not_int _ (freyAB_j_not_int hA hB hC hcop hq hq2 hqd)

/-- **The join.** Alpöge's Serre uniformity on the Frey curve: for any rational `A`, `B` with `Δ ≠ 0` and no complex
multiplication, the mod-`p` image of `E_{A,B}` is all of `GL₂(𝔽_p)` for every prime `p > 2^2^161`. -/
theorem freyAB_full_of_withoutCM (hS : SerreUniformityRatAbove (2 ^ 2 ^ 161)) {A B : ℚ} (hΔ : (freyAB A B).Δ ≠ 0)
    (hW : WithoutComplexMultiplication (freyAB A B)) {p : ℕ} (hp : p.Prime) (hlt : 2 ^ 2 ^ 161 < p) :
    Full (freyAB A B) p := by
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := hS (freyAB A B) p hΔ hW hp hlt
  exact ⟨e, h1, h2, fun g => h3 g⟩

/-- **The Frey curve's mod-`p` image is everything above `2^2^161`** for coprime nonzero `A + B = C` with an odd prime
factor of `ABC`, from Alpöge's statement, the one hypothesis left. -/
theorem freyAB_full (hS : SerreUniformityRatAbove (2 ^ 2 ^ 161)) {A B : ℤ} (hA : A ≠ 0)
    (hB : B ≠ 0) (hC : A + B ≠ 0) (hcop : IsCoprime A B) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqd : (q : ℤ) ∣ A * B * (A + B)) {p : ℕ} (hp : p.Prime) (hlt : 2 ^ 2 ^ 161 < p) :
    Full (freyAB (A : ℚ) (B : ℚ)) p :=
  freyAB_full_of_withoutCM hS (freyAB_Δ_ne_zero hA hB hC) (freyAB_withoutCM hA hB hC hcop hq hq2 hqd) hp hlt

/-- The hypotheses of `freyAB_full` are met: `1 + 2 = 3` with `q = 3` (so the statement is not vacuous). -/
theorem freyAB_full_hyps_one_two :
    (1 : ℤ) ≠ 0 ∧ (2 : ℤ) ≠ 0 ∧ (1 : ℤ) + 2 ≠ 0 ∧ IsCoprime (1 : ℤ) 2 ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧
      ((3 : ℕ) : ℤ) ∣ 1 * 2 * (1 + 2) :=
  ⟨one_ne_zero, two_ne_zero, by norm_num, isCoprime_one_left, Nat.prime_three, by norm_num, ⟨2, by norm_num⟩⟩

end RH.InputJoins.SerreFrey

#print axioms RH.InputJoins.SerreFrey.freyAB_j_not_int
#print axioms RH.InputJoins.SerreFrey.freyAB_withoutCM
#print axioms RH.InputJoins.SerreFrey.freyAB_full_of_withoutCM
#print axioms RH.InputJoins.SerreFrey.freyAB_full
#print axioms RH.InputJoins.SerreFrey.freyAB_full_hyps_one_two
#print axioms RH.FreyStitch.freyAB_Δ
#print axioms RH.FreyStitch.freyAB_c₄
