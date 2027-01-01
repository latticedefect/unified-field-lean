import Vendor.Whole.Dec24.GravityLaw.Evolution.Diagonal
import Vendor.Whole.Jan01.FrontPage.Two
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# In the warm gas of primes, the primes do not know of each other

**In plain words.** Take the gas of primes at the temperature `1/β < 1` and ask of its level, a whole number: does `m` divide it? The answer is yes with the chance `m^{−β}`. Ask it of two numbers at once. The answers are independent exactly if the two numbers have no prime in common. That is what it means
for the gas that its energies are a sum of a part for each prime.

* `divides m`: the observable that is `1` on the whole numbers that `m` divides, and `0` on the others.
* **`mean_divides`**: its warm mean is `m^{−β}`. **`divides_apart_iff`**: for `a, b ≥ 1` the mean of both is the product of the means iff `a` and `b` are coprime.

Used by name: `primes`, `primes_warm` (`FrontPage/Two.lean`), `logE`, `diag`, `repr_diag`.

**Triviality.** Both are sums of a power. This is the law of chance on the whole numbers with the weight `n^{−β}/ζ(β)`, which is classical (Golomb 1970).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Set Filter RH.ThermalFlow RH.FrontPage RH.GravityLaw.Evolution

open scoped Topology InnerProductSpace

section any

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : HilbertBasis ℕ ℂ K)

/-- **Does `m` divide the level?** The level `n` is the whole number `n + 1`. -/
def divs (m : ℕ) : K →L[ℂ] K := diag e (fun n => if m ∣ n + 1 then 1 else 0) 1 fun n => by split_ifs <;> simp

theorem repr_divs (m : ℕ) (x : K) (n : ℕ) : e.repr (divs e m x) n = (if m ∣ n + 1 then 1 else 0) * e.repr x n := repr_diag e _ x n

theorem divs_entry (m n : ℕ) : ⟪e n, divs e m (e n)⟫_ℂ = if m ∣ n + 1 then 1 else 0 := by
  rw [← e.repr_apply_apply, repr_divs, repr_basis, if_pos rfl, mul_one]

/-- To be divided by both is to be divided by the least common multiple. -/
theorem divs_mul (a b : ℕ) : divs e a * divs e b = divs e (Nat.lcm a b) := by
  ext x
  refine ext_coef e fun n => ?_
  rw [mul_apply_eq_comp, repr_divs, repr_divs, repr_divs, ← mul_assoc]
  congr 1
  by_cases h1 : a ∣ n + 1 <;> by_cases h2 : b ∣ n + 1 <;> simp [Nat.lcm_dvd_iff, h1, h2]

theorem wt_logE_rpow (β : ℝ) (n : ℕ) : wt logE β n = ((n : ℝ) + 1) ^ (-β) := by
  rw [wt, logE, Real.rpow_def_of_pos (by positivity)]; congr 1; ring

theorem therm_divs [CompleteSpace K] {β : ℝ} (hZ : Summable (wt logE β)) {m : ℕ} (hm : 1 ≤ m) : therm e logE β hZ (divs e m) = (((m : ℝ) ^ (-β) : ℝ) : ℂ) := by
  have hp : (part logE β : ℂ) ≠ 0 := by exact_mod_cast (part_pos hZ).ne'
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [therm_apply, div_eq_iff hp]
  have e1 : ∀ n : ℕ, (wt logE β n : ℂ) * ⟪e n, divs e m (e n)⟫_ℂ = ((if m ∣ n + 1 then wt logE β n else 0 : ℝ) : ℂ) := fun n => by
    rw [divs_entry]; split_ifs <;> simp
  rw [tsum_congr e1, ← Complex.ofReal_tsum, ← Complex.ofReal_mul]
  congr 1
  rw [part, ← tsum_mul_left]
  have inj : Function.Injective fun k : ℕ => m * (k + 1) - 1 := fun k l hkl => by
    have h1 : 1 ≤ m * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 1 ≤ m * (l + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : m * (k + 1) = m * (l + 1) := by simp only at hkl; omega
    have := Nat.eq_of_mul_eq_mul_left hm h3
    omega
  rw [← inj.tsum_eq (f := fun n => if m ∣ n + 1 then wt logE β n else 0)]
  · refine tsum_congr fun k => ?_
    have h1 : 1 ≤ m * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : m * (k + 1) - 1 + 1 = m * (k + 1) := Nat.sub_add_cancel h1
    rw [h2, if_pos (dvd_mul_right _ _), wt_logE_rpow, wt_logE_rpow, ← Real.mul_rpow m0.le (by positivity)]
    congr 1
    exact_mod_cast h2
  · intro n hn
    have hd : m ∣ n + 1 := by by_contra h0; exact hn (if_neg h0)
    obtain ⟨k, hk⟩ := hd
    have k0 : k ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
    refine ⟨k - 1, ?_⟩
    show m * (k - 1 + 1) - 1 = n
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 k0), ← hk]; rfl

end any

/-- **Does `m` divide the level?**, asked in the world of the primes. -/
def divides (m : ℕ) : primes.Observable := divs (K := primes.Space) primes.level m

/-- **The chance that `m` divides the level is `m^{−β}`.** -/
theorem mean_divides {β : ℝ} (h : primes.Bounded β) {m : ℕ} (hm : 1 ≤ m) : (primes.warm β h).mean (divides m) = (((m : ℝ) ^ (-β) : ℝ) : ℂ) :=
  therm_divs (K := primes.Space) primes.level h hm

/-- **Two questions of division are independent in the warm gas exactly if the numbers have no prime in common.** -/
theorem divides_apart_iff {β : ℝ} (h : primes.Bounded β) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (primes.warm β h).mean (divides a * divides b) = (primes.warm β h).mean (divides a) * (primes.warm β h).mean (divides b) ↔ Nat.Coprime a b := by
  have hβ : -β < 0 := by have := (primes_warm β).1.1 h; linarith
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hl : 1 ≤ Nat.lcm a b := Nat.one_le_iff_ne_zero.2 (Nat.lcm_ne_zero (by omega) (by omega))
  rw [show divides a * divides b = divides (Nat.lcm a b) from divs_mul (K := primes.Space) primes.level a b, mean_divides h hl, mean_divides h ha, mean_divides h hb, ← Complex.ofReal_mul, Complex.ofReal_inj, ← Real.mul_rpow a0.le b0.le,
    Real.rpow_left_inj (by positivity) (by positivity) hβ.ne]
  have : ((Nat.lcm a b : ℕ) : ℝ) = (a : ℝ) * b ↔ Nat.lcm a b = a * b := by exact_mod_cast Iff.rfl
  rw [this]
  constructor
  · intro e
    have g := Nat.gcd_mul_lcm a b
    rw [e] at g
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [g, one_mul])
  · exact fun c => c.lcm_eq_mul

end RH.TwoWorlds
