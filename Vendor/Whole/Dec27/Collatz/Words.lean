import Vendor.Whole.Dec27.Collatz.Conjecture
import Vendor.Whole.Dec27.Collatz.CycleIcosian

/-!
# Words are residues: Terras's bijection, the adding rule, and almost every number drops

Tom, 2026-12-27: "I bet you we have teh solution in the repo", "galois frobius", "the prime orbits and all the rules about
commute and adding".

**What was there.** The tree reads the closed orbits of the Gauss map through words (`RH.GravityLaw.ClassicalLimit`,
`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/PeriodicPoints.lean`): the words of length `n` are the points of period `n`
(`wordEquiv`), the multiplier is a cocycle, `mult (a + b) x = mult a x · mult b (Tᵃ x)` (`mult_add`), and the sum over all
words of length `n` carries the invariant density (`hasSum_density`); the traces of Mayer's operator are sums over words
(`TraceWords.lean`) and the primitive closed orbits are the primitive hyperbolic classes (`OrbitClasses.lean`). Today's
`RH.PrimeOrbits.steps_loop` is the same rule on the lattice: an orbit that uses no link twice weighs its length. For Collatz the
tree had the composite of `k` steps, `2^k x_k = 3^{m_k} n + S_k` (`orbit_affine`), the loop of fractions of every pattern
(`pat_loop`), Frobenius at 2 and 3 on `ℚ(ζ_{5^{n+1}})` (`frobAt`, `frob_pow_eq_iff`), and the reduction
`CollatzConjecture ↔ NoNontrivialCycle ∧ NoDivergence` (`collatz_iff`).

**The shift rule** (§1). Adding `2^k t` to the start adds `3^{m_k} t` after `k` steps and changes none of the first `k`
parities (`orbit_shift`, `orbit_shift_full`, `parity_shift`). So the first `k` letters of an orbit, odd or even, depend only on
`n mod 2^k`.

**Words are residues** (§2, Terras 1976). **`terras`**: the map from residues mod `2^k` to words of length `k`, `r ↦` the
parities of its first `k` steps, is a bijection. The proof: two residues with one word have one composite
`x ↦ (3^m x + S)/2^k`, so `2^j (x_j − x'_j) = 3^m (r − r')` at every `j < k`; the parities at `j = k − 1` agree, so `2^k`
divides `3^m (r − r')`, hence `r − r'` (`word_dvd`). This is the Gauss map's `wordEquiv` for the Collatz map: there the word
is read off the continued fraction, here off the binary digits.

**The adding rule** (§3). The multiplier of a word, `3^m/2^k`, is a product over its letters that does not see their order:
the letters commute. So the sum over words factors, **`sum_pow_odd`**: `Σ_{r < 2^k} x^{m_k(r)} = (1 + x)^k` in every
commutative semiring. At `x = 3` the multipliers average to one (`multiplier_mean`, `Σ_r 3^{m_k(r)} = 4^k`): the Collatz
map keeps the density, as the Gauss map keeps Gauss's. At `x = √3`, Markov's inequality: the residues whose word does not
contract, `2^k ≤ 3^{m_k(r)}`, number at most `2^k ρ^k`, `ρ = (1 + √3)/(2√2) < 1` (`card_bad_le`, `rho_lt_one`).

**Almost every number drops** (§4). `Drops n`: some step of the orbit is below `n`. **`collatz_iff_drops`**: the conjecture
holds exactly when every `n ≥ 2` drops (strong induction). **`least_not_drops`**: if the orbit of `n > 0` never reaches 1,
its least value is at least 2 and never drops; this is the least element of a second cycle and of an escaping orbit alike,
so both halves of `collatz_iff` fail only at numbers that never drop. **`card_not_drops_le`**: for every `k` there is `C`
with `#{n < N : ¬ Drops n} ≤ ρ^k N + C` for all `N`: in a residue class whose word contracts, every number beyond the first
`orbit r k + 1` of the class drops within `k` steps (`drops_of_class`). **`density_not_drops`**: the numbers that never
drop have density zero (Terras 1976, Everett 1977).

**Frobenius words** (§5). For every `N` prime to 6, Frobenius at `p` on `ℚ(ζ_N)` is `frobN N p` (`autEquivPow`, as `frobAt`
on the 5-tower). **`word_prod`**: in every commutative group a word with odd letter `a b⁻¹` and even letter `b⁻¹` is
`a^m (b^k)⁻¹`. With `a = σ₃`, `b = σ₂` the Frobenius word of the first `k` steps of `n` is `σ₃^m σ₂^{−k}`
(`frobWord_eq`); it fixes `ℚ(ζ_N)` exactly when `N ∣ 2^k − 3^m` (**`frobWord_eq_one_iff`**); it depends only on
`n mod 2^k` (`frobWord_mod`); and on a cycle, when it fixes `ℚ(ζ_N)`, `N` divides the cycle's `S` (`cycle_frobWord`).

**Triviality check.** The shift rule is the induction `T(x + 2y) = T x + y` or `+ 3y`; Terras's bijection is a
divisibility and a count; the adding rule is `Fintype.prod_sum`. The density theorem is classical (Terras, Everett) and the
content of this file is that the tree's word machinery gives it: the bad residues are counted by the binomial sum, the rest
by the shift rule. **Not here:** `NoNontrivialCycle`, `NoDivergence`, `CollatzConjecture`. Density zero for the numbers that
never drop does not make the set empty: a second cycle or an escaping orbit would put its least element in a set of density
zero, and nothing here excludes one such element.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Filter Topology Polynomial

/-! ## 1. The shift rule -/

/-- **The shift rule**: adding `2^(j + d) t` to the start adds `3^{m_j} 2^d t` after `j` steps and keeps the count of odd
steps. -/
theorem orbit_shift (n t : ℕ) : ∀ j d : ℕ,
    orbit (n + 2 ^ (j + d) * t) j = orbit n j + 3 ^ (oddSteps n j).card * 2 ^ d * t ∧
      (oddSteps (n + 2 ^ (j + d) * t) j).card = (oddSteps n j).card
  | 0, d => by simp [orbit_zero, oddSteps]
  | j + 1, d => by
    obtain ⟨h1, h2⟩ := orbit_shift n t j (d + 1)
    rw [show j + (d + 1) = j + 1 + d by ring] at h1 h2
    have e : 3 ^ (oddSteps n j).card * 2 ^ (d + 1) * t = 2 * (3 ^ (oddSteps n j).card * 2 ^ d * t) := by ring
    rw [e] at h1
    set Y := 3 ^ (oddSteps n j).card * 2 ^ d * t with hY
    have hpar : orbit (n + 2 ^ (j + 1 + d) * t) j % 2 = orbit n j % 2 := by rw [h1]; omega
    refine ⟨?_, ?_⟩
    · rw [orbit_succ, orbit_succ, h1, card_oddSteps_succ]
      unfold T
      by_cases h : orbit n j % 2 = 0
      · have h' : (orbit n j + 2 * Y) % 2 = 0 := by omega
        rw [if_pos h', if_pos h, if_pos h, add_zero, ← hY]
        omega
      · have h' : ¬ (orbit n j + 2 * Y) % 2 = 0 := by omega
        rw [if_neg h', if_neg h, if_neg h, pow_succ]
        have h3 : 3 ^ (oddSteps n j).card * 3 * 2 ^ d * t = 3 * Y := by rw [hY]; ring
        rw [h3]
        omega
    · rw [card_oddSteps_succ, card_oddSteps_succ, h2, hpar]

/-- After `k` steps: `orbit (n + 2^k t) k = orbit n k + 3^{m_k} t`. -/
theorem orbit_shift_full (n t k : ℕ) : orbit (n + 2 ^ k * t) k = orbit n k + 3 ^ (oddSteps n k).card * t := by
  have h := (orbit_shift n t k 0).1
  simpa using h

/-- The first `k` parities do not see `2^k t`. -/
theorem parity_shift (n t : ℕ) {i k : ℕ} (hi : i < k) : orbit (n + 2 ^ k * t) i % 2 = orbit n i % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
  rw [(orbit_shift n t i (d + 1)).1,
    show 3 ^ (oddSteps n i).card * 2 ^ (d + 1) * t = 2 * (3 ^ (oddSteps n i).card * 2 ^ d * t) by ring]
  omega

/-- The first `k` parities depend only on `n mod 2^k`. -/
theorem parity_mod (n : ℕ) {i k : ℕ} (hi : i < k) : orbit n i % 2 = orbit (n % 2 ^ k) i % 2 := by
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact parity_shift _ _ hi

/-! ## 2. Words are residues -/

/-- Two starts with the same first `j` parities have the same composite: the same `m_j` and the same `S_j`. -/
theorem affine_congr {n n' : ℕ} : ∀ j : ℕ, (∀ i < j, orbit n i % 2 = orbit n' i % 2) →
    (oddSteps n j).card = (oddSteps n' j).card ∧ gapSum n j = gapSum n' j
  | 0, _ => by simp [oddSteps, gapSum]
  | j + 1, h => by
    obtain ⟨h1, h2⟩ := affine_congr j fun i hi => h i (by omega)
    have h3 := h j (by omega)
    refine ⟨?_, ?_⟩
    · rw [card_oddSteps_succ, card_oddSteps_succ, h1, h3]
    · rw [gapSum, gapSum, h2, h3]

/-- **Two residues with one word differ by a multiple of `2^k`.** -/
theorem word_dvd {k r r' : ℕ} (h : ∀ i < k, orbit r i % 2 = orbit r' i % 2) : (2 : ℤ) ^ k ∣ (r : ℤ) - r' := by
  cases k with
  | zero => simp
  | succ j =>
    obtain ⟨hc, hS⟩ := affine_congr j fun i hi => h i (by omega)
    have hj := h j (by omega)
    have h2 : (2 : ℤ) ∣ (orbit r j : ℤ) - orbit r' j := by omega
    have a1 := orbit_affine r j
    have a2 := orbit_affine r' j
    have b1 : ((2 ^ j * orbit r j : ℕ) : ℤ) = ((3 ^ (oddSteps r j).card * r + gapSum r j : ℕ) : ℤ) := by rw [a1]
    have b2 : ((2 ^ j * orbit r' j : ℕ) : ℤ) = ((3 ^ (oddSteps r' j).card * r' + gapSum r' j : ℕ) : ℤ) := by rw [a2]
    rw [← hc, ← hS] at b2
    push_cast at b1 b2
    have e : (2 : ℤ) ^ j * ((orbit r j : ℤ) - orbit r' j) = 3 ^ (oddSteps r j).card * ((r : ℤ) - r') := by
      linear_combination b1 - b2
    have hd : (2 : ℤ) ^ (j + 1) ∣ 3 ^ (oddSteps r j).card * ((r : ℤ) - r') := by
      rw [← e, pow_succ]
      exact mul_dvd_mul_left _ h2
    have hcop : IsCoprime ((2 : ℤ) ^ (j + 1)) (3 ^ (oddSteps r j).card) :=
      IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 rfl)
    exact hcop.dvd_of_dvd_mul_left hd

/-- The word of the first `k` steps: `true` at an odd step. -/
def word (k n : ℕ) : Fin k → Bool := fun i => natPat n i

theorem word_eq_iff {k r r' : ℕ} : word k r = word k r' ↔ ∀ i < k, orbit r i % 2 = orbit r' i % 2 := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simp only [word, natPat] at this
    rcases Nat.mod_two_eq_zero_or_one (orbit r i) with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one (orbit r' i) with b | b <;> simp_all
  · intro h
    funext i
    simp only [word, natPat, h i i.isLt]

theorem word_injective (k : ℕ) : Function.Injective (fun r : Fin (2 ^ k) => word k r) := by
  intro r r' h
  have hd := word_dvd (word_eq_iff.1 h)
  have hr : ((r : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast r.isLt
  have hr' : ((r' : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast r'.isLt
  have h0 : (0 : ℤ) ≤ (r : ℕ) := Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ (r' : ℕ) := Nat.cast_nonneg _
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  exact Fin.ext (by omega)

/-- **Terras's bijection**: residues mod `2^k` and words of length `k` are in bijection, a residue going to the parities of
its first `k` steps. -/
theorem terras (k : ℕ) : Function.Bijective (fun r : Fin (2 ^ k) => word k r) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨word_injective k, by simp⟩

/-- The word of `n` is the word of its residue. -/
theorem word_mod (k n : ℕ) : word k n = word k (n % 2 ^ k) := word_eq_iff.2 fun _ hi => parity_mod n hi

/-! ## 3. The adding rule -/

/-- The odd steps are the `true` letters of the word. -/
theorem card_oddSteps_eq (k n : ℕ) : (oddSteps n k).card = (univ.filter fun i : Fin k => word k n i = true).card := by
  rw [oddSteps, card_filter, card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if ¬ orbit n i % 2 = 0 then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [word, natPat]

/-- The sum over the words of a product over the letters: `Σ_w x^{#odd w} = (1 + x)^k`. -/
theorem sum_words_pow {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    ∑ w : Fin k → Bool, x ^ (univ.filter fun i => w i = true).card = (1 + x) ^ k := by
  have h1 : ∀ w : Fin k → Bool, x ^ (univ.filter fun i => w i = true).card = ∏ i, (if w i = true then x else 1) := by
    intro w
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = true then x else 1)]
  simp [add_comm]

/-- **The adding rule**: `Σ_{r < 2^k} x^{m_k(r)} = (1 + x)^k`. The multiplier does not see the order of the letters, so the
sum over the words factors. -/
theorem sum_pow_odd {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    ∑ r ∈ range (2 ^ k), x ^ (oddSteps r k).card = (1 + x) ^ k := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => x ^ (oddSteps r k).card)]
  simp_rw [card_oddSteps_eq]
  rw [← sum_words_pow x k]
  exact (terras k).sum_comp (fun w : Fin k → Bool => x ^ (univ.filter fun i => w i = true).card)

/-- **The multipliers average to one**: `Σ_{r < 2^k} 3^{m_k(r)}/2^k = 2^k`. The Collatz map keeps the density. -/
theorem multiplier_mean (k : ℕ) : ∑ r ∈ range (2 ^ k), 3 ^ (oddSteps r k).card = 4 ^ k := by
  exact (sum_pow_odd 3 k).trans (by norm_num)

/-- The residues whose word does not contract. -/
def bad (k : ℕ) : Finset ℕ := (range (2 ^ k)).filter fun r => 2 ^ k ≤ 3 ^ (oddSteps r k).card

/-- The rate `ρ = (1 + √3)/(2√2)`. -/
def rho : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_lt_one : rho < 1 := by
  unfold rho
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [div_lt_one (by positivity)]
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h6 : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h6

/-- **Markov at `√3`**: `#bad · (√2)^k ≤ (1 + √3)^k`. -/
theorem card_bad_mul_le (k : ℕ) : ((bad k).card : ℝ) * Real.sqrt 2 ^ k ≤ (1 + Real.sqrt 3) ^ k := by
  have hsum := sum_pow_odd (Real.sqrt 3) k
  have h1 : ∀ r ∈ bad k, Real.sqrt 2 ^ k ≤ Real.sqrt 3 ^ (oddSteps r k).card := by
    intro r hr
    have hr' := (mem_filter.1 hr).2
    have h2 : ((2 : ℝ) ^ k) ≤ 3 ^ (oddSteps r k).card := by exact_mod_cast hr'
    have e2 : (Real.sqrt 2 ^ k) ^ 2 = 2 ^ k := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have e3 : (Real.sqrt 3 ^ (oddSteps r k).card) ^ 2 = 3 ^ (oddSteps r k).card := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (by rw [e2, e3]; exact h2)
  calc ((bad k).card : ℝ) * Real.sqrt 2 ^ k = ∑ r ∈ bad k, Real.sqrt 2 ^ k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ bad k, Real.sqrt 3 ^ (oddSteps r k).card := sum_le_sum h1
    _ ≤ ∑ r ∈ range (2 ^ k), Real.sqrt 3 ^ (oddSteps r k).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := hsum

/-- **Few residues do not contract**: `#bad ≤ 2^k ρ^k`. -/
theorem card_bad_le (k : ℕ) : ((bad k).card : ℝ) ≤ 2 ^ k * rho ^ k := by
  have h := card_bad_mul_le k
  have h2 : 0 < Real.sqrt 2 ^ k := by positivity
  have e : (2 : ℝ) ^ k * rho ^ k * Real.sqrt 2 ^ k = (1 + Real.sqrt 3) ^ k := by
    unfold rho
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [← e] at h
  exact le_of_mul_le_mul_right h h2

/-! ## 4. Almost every number drops -/

/-- `n` drops: some step of its orbit is below `n`. -/
def Drops (n : ℕ) : Prop := ∃ k, orbit n k < n

/-- **The conjecture is that every `n ≥ 2` drops.** -/
theorem collatz_iff_drops : CollatzConjecture ↔ ∀ n, 2 ≤ n → Drops n := by
  constructor
  · intro hC n hn
    obtain ⟨k, hk⟩ := hC n (by omega)
    exact ⟨k, by omega⟩
  · intro hD n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with h | h
      · exact ⟨0, by rw [orbit_zero]; omega⟩
      · obtain ⟨k, hk⟩ := hD n h
        obtain ⟨k', hk'⟩ := ih (orbit n k) hk (orbit_pos (by omega) k)
        exact ⟨k + k', by rw [orbit_add_steps, hk']⟩

/-- **The least value of an orbit that never reaches 1 is at least 2 and never drops.** This is the least element of a
second cycle and of an escaping orbit alike. -/
theorem least_not_drops {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ i, 2 ≤ orbit n i ∧ ¬ Drops (orbit n i) ∧ ∀ j, orbit n i ≤ orbit n j := by
  have hex : ∃ v, ∃ i, orbit n i = v := ⟨n, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  have hmin : ∀ j, Nat.find hex ≤ orbit n j := fun j => Nat.find_min' hex ⟨j, rfl⟩
  refine ⟨i, ?_, ?_, fun j => hi ▸ hmin j⟩
  · have := orbit_pos hn i
    have := h1 i
    omega
  · rintro ⟨k, hk⟩
    rw [← orbit_add_steps] at hk
    have := hmin (i + k)
    omega

/-- **In a contracting class every number past the first `orbit r k + 1` drops within `k` steps.** -/
theorem drops_of_class {k r t : ℕ} (hr : 3 ^ (oddSteps r k).card < 2 ^ k) (ht : orbit r k < t) :
    orbit (r + 2 ^ k * t) k < r + 2 ^ k * t := by
  rw [orbit_shift_full]
  have h1 : 3 ^ (oddSteps r k).card * t + t ≤ 2 ^ k * t := by
    have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hr)
    linarith
  omega

/-- The largest value at step `k` from a start below `2^k`. -/
def stepMax (k : ℕ) : ℕ := (range (2 ^ k)).sup fun r => orbit r k

/-- **The numbers that do not drop within `k` steps**: `#{n < N : n ≤ orbit n k} ≤ ρ^k N + C_k` for every `N`. -/
theorem card_not_drops_le (k : ℕ) : ∃ C : ℝ, ∀ N : ℕ,
    (((range N).filter fun n => ¬ Drops n).card : ℝ) ≤ rho ^ k * N + C := by
  refine ⟨2 ^ k + 2 ^ k * (stepMax k + 1), fun N => ?_⟩
  set A := (range N).filter fun n => ¬ Drops n
  set B := (range N).filter fun n => n % 2 ^ k ∈ bad k
  set D := range (2 ^ k * (stepMax k + 1))
  have hk : 0 < 2 ^ k := by positivity
  have hsub : A ⊆ B ∪ D := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_union]
    by_cases hb : n % 2 ^ k ∈ bad k
    · exact Or.inl (mem_filter.2 ⟨mem_range.2 hn.1, hb⟩)
    · right
      rw [mem_range]
      have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
      have hc : 3 ^ (oddSteps (n % 2 ^ k) k).card < 2 ^ k := by
        by_contra hc
        exact hb (mem_filter.2 ⟨mem_range.2 hr, by omega⟩)
      have hle : orbit (n % 2 ^ k) k ≤ stepMax k := le_sup (f := fun r => orbit r k) (mem_range.2 hr)
      by_contra hD
      have ht : orbit (n % 2 ^ k) k < n / 2 ^ k := by
        have h3 : 2 ^ k * (stepMax k + 1) ≤ n := by omega
        have h4 : 2 ^ k * (stepMax k + 1) ≤ 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := by rw [Nat.div_add_mod]; exact h3
        have h5 : stepMax k + 1 ≤ n / 2 ^ k := by
          by_contra h6
          have : 2 ^ k * (n / 2 ^ k) + n % 2 ^ k < 2 ^ k * (stepMax k + 1) := by
            have := Nat.mul_le_mul_left (2 ^ k) (show n / 2 ^ k ≤ stepMax k by omega)
            nlinarith
          omega
        omega
      have := drops_of_class hc ht
      rw [Nat.mod_add_div] at this
      exact hn.2 ⟨k, this⟩
  have hB : (B.card : ℝ) ≤ (bad k).card * (N / 2 ^ k + 1) := by
    have hinj : Set.InjOn (fun n => (n % 2 ^ k, n / 2 ^ k)) B := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      rw [← Nat.mod_add_div a (2 ^ k), ← Nat.mod_add_div b (2 ^ k), hab.1, hab.2]
    have hmaps : ∀ n ∈ B, (n % 2 ^ k, n / 2 ^ k) ∈ bad k ×ˢ range (N / 2 ^ k + 1) := by
      intro n hn
      rw [mem_filter, mem_range] at hn
      exact mem_product.2 ⟨hn.2, mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le))⟩
    have h1 := card_le_card_of_injOn _ hmaps hinj
    rw [card_product, card_range] at h1
    have h2 : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ k := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (2 ^ k)
    calc (B.card : ℝ) ≤ ((bad k).card * (N / 2 ^ k + 1) : ℕ) := by exact_mod_cast h1
      _ = (bad k).card * (((N / 2 ^ k : ℕ) : ℝ) + 1) := by push_cast; ring
      _ ≤ _ := by gcongr
  have hbad := card_bad_le k
  have hrho : rho ^ k ≤ 1 := pow_le_one₀ rho_pos.le rho_lt_one.le
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc (A.card : ℝ) ≤ ((B ∪ D).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ B.card + D.card := by exact_mod_cast card_union_le B D
    _ ≤ (bad k).card * (N / 2 ^ k + 1) + 2 ^ k * (stepMax k + 1) := by
        rw [card_range]; push_cast; linarith
    _ ≤ 2 ^ k * rho ^ k * (N / 2 ^ k + 1) + 2 ^ k * (stepMax k + 1) := by gcongr
    _ = rho ^ k * N + 2 ^ k * rho ^ k + 2 ^ k * (stepMax k + 1) := by field_simp
    _ ≤ rho ^ k * N + (2 ^ k + 2 ^ k * (stepMax k + 1)) := by nlinarith

/-- **Almost every number drops** (Terras, Everett): the numbers that never drop have density zero. -/
theorem density_not_drops :
    Tendsto (fun N : ℕ => (((range N).filter fun n => ¬ Drops n).card : ℝ) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) rho_lt_one
  obtain ⟨C, hC⟩ := card_not_drops_le k
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |C| / ε)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith [(N₀.cast_nonneg : (0 : ℝ) ≤ N₀)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have h1 := hC N
  have h2 : C < ε / 2 * N := by
    have : 2 * |C| / ε < N := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith [le_abs_self C]
  have h3 : rho ^ k * N < ε / 2 * N := mul_lt_mul_of_pos_right hk hNpos
  linarith

/-! ## 5. Frobenius words -/

instance cycN (N : ℕ) [NeZero N] : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
  CyclotomicField.isCyclotomicExtension N ℚ

/-- **Frobenius at `p` on `ℚ(ζ_N)`**, `ζ ↦ ζ^p`. -/
def frobN (N : ℕ) [NeZero N] (p : ℕ) (hp : Nat.Coprime p N) : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ :=
  (IsCyclotomicExtension.autEquivPow (CyclotomicField N ℚ) (cyclotomic.irreducible_rat (NeZero.pos N))).symm
    (ZMod.unitOfCoprime p hp)

/-- **The gap at every `N` prime to 6**: `σ₂^K = σ₃^m` on `ℚ(ζ_N)` exactly when `N ∣ 2^K − 3^m`. -/
theorem frobN_pow_eq_iff (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (K m : ℕ) :
    frobN N 2 h2 ^ K = frobN N 3 h3 ^ m ↔ (N : ℤ) ∣ 2 ^ K - 3 ^ m := by
  set e := IsCyclotomicExtension.autEquivPow (CyclotomicField N ℚ) (cyclotomic.irreducible_rat (NeZero.pos N))
  unfold frobN
  rw [← map_pow, ← map_pow, e.symm.injective.eq_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ K - 3 ^ m) N
  push_cast at h
  rw [← h, sub_eq_zero]
  push_cast
  rfl

/-- **A word in a commutative group**: odd letter `a b⁻¹`, even letter `b⁻¹`; the product is `a^m (b^k)⁻¹`, whatever the
order of the letters. -/
theorem word_prod {G : Type*} [CommGroup G] (a b : G) {k : ℕ} (w : Fin k → Bool) :
    ∏ i, (if w i = true then a * b⁻¹ else b⁻¹) = a ^ (univ.filter fun i => w i = true).card * (b ^ k)⁻¹ := by
  have h : ∀ i, (if w i = true then a * b⁻¹ else b⁻¹) = (if w i = true then a else 1) * b⁻¹ := by
    intro i; split_ifs <;> simp
  simp_rw [h]
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one, prod_const, card_univ, Fintype.card_fin, inv_pow]

/-- The word of the first `k` steps of `n` in the units mod `N`: `3 · 2⁻¹` at an odd step, `2⁻¹` at an even one. -/
def unitWord (N : ℕ) (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (k n : ℕ) : (ZMod N)ˣ :=
  ∏ i : Fin k, (if word k n i = true then ZMod.unitOfCoprime 3 h3 * (ZMod.unitOfCoprime 2 h2)⁻¹
    else (ZMod.unitOfCoprime 2 h2)⁻¹)

/-- The Frobenius word of the first `k` steps of `n` on `ℚ(ζ_N)`: `σ₃ σ₂⁻¹` at an odd step, `σ₂⁻¹` at an even one, the
product taken in the abelian group `(ℤ/N)ˣ` and carried to the Galois group by `autEquivPow`. -/
def frobWord (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (k n : ℕ) :
    CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ :=
  (IsCyclotomicExtension.autEquivPow (CyclotomicField N ℚ) (cyclotomic.irreducible_rat (NeZero.pos N))).symm
    (unitWord N h2 h3 k n)

theorem frobWord_eq (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (k n : ℕ) :
    frobWord N h2 h3 k n = frobN N 3 h3 ^ (oddSteps n k).card * (frobN N 2 h2 ^ k)⁻¹ := by
  rw [frobWord, unitWord, word_prod, card_oddSteps_eq, map_mul, map_inv, map_pow, map_pow]
  rfl

/-- **The Frobenius word fixes `ℚ(ζ_N)` exactly when `N` divides the gap.** -/
theorem frobWord_eq_one_iff (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (k n : ℕ) :
    frobWord N h2 h3 k n = 1 ↔ (N : ℤ) ∣ 2 ^ k - 3 ^ (oddSteps n k).card := by
  rw [frobWord_eq, mul_inv_eq_one, eq_comm, frobN_pow_eq_iff]

/-- The Frobenius word depends only on `n mod 2^k`. -/
theorem frobWord_mod (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (k n : ℕ) :
    frobWord N h2 h3 k n = frobWord N h2 h3 k (n % 2 ^ k) := by
  unfold frobWord unitWord; rw [word_mod]

/-- **On a cycle, a Frobenius word that fixes `ℚ(ζ_N)` makes `N` divide the cycle's `S`.** -/
theorem cycle_frobWord (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) {n K : ℕ} (hK : orbit n K = n)
    (h : frobWord N h2 h3 K n = 1) : (N : ℤ) ∣ gapSum n K := by
  obtain ⟨c, hc⟩ := (frobWord_eq_one_iff N h2 h3 K n).1 h
  have a := orbit_affine n K
  rw [hK] at a
  have b : ((2 ^ K * n : ℕ) : ℤ) = ((3 ^ (oddSteps n K).card * n + gapSum n K : ℕ) : ℤ) := by rw [a]
  push_cast at b
  exact ⟨c * n, by linear_combination -b + (n : ℤ) * hc⟩

end RH.Collatz
