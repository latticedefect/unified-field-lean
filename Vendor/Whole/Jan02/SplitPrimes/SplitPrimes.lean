import Vendor.Whole.Dec24.RankCircuitsRH.GaloisRH
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The primes that split completely in a Galois field, counted with the error of a square root

For a Galois number field `K` of degree `n` over `ℚ`, a prime `p` splits completely when it has `n` places of degree one
over it: no ramification and residue degree one (`Splits`).

* **`split_primes`**: `|n · Σ_{p ≤ x, p splits} log p − x| ≤ C √x (1 + log x)²` for every `x ≥ 1`, written with
  `x = eᵗ`. So the primes that split completely are `1/n` of all primes, counted as exactly as the primes themselves.
* `single_split`: the primes with a place of degree one over them are the ones that split, each `n` times, and finitely
  many ramified ones (`rest`, bounded by the primes of the discriminant, `rest_le`).

**Used by name.** OpenAI's bound for the prime ideals of a Galois field, `|ψ_K(t) − eᵗ| ≤ C e^{t/2}(1 + t)²`, from their
`CriticalLine` (`RH.RankCircuitsRH.psi_effective_galois`, `Vendor/Whole/Dec24/RankCircuitsRH/GaloisRH.lean`); their step
from prime powers to primes (`Zeta.higher`, `Zeta.single`), and the count `e f g = n` (`Zeta.factor_count`). From Mathlib:
a prime that does not divide the discriminant is unramified (`NumberField.not_dvd_discr_iff_forall_liesOver`).

**Beside it in the tree.** `RH.GasCharge.degree_one_primes` counts the places of degree one for every number field, and
`RH.NightQuantum.SplitPlaces.ones_galois` says that over an unramified prime there are `n` of them or none. This file
is the count of the split primes themselves. It does not import either: their files bring in about 22 GB, this one about 5.

**What it teaches.** A Galois field shows each prime all of itself or nothing, and it shows a fixed share of them,
`1/n`, with the same error as the primes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SplitPrimes

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta OAI.NumberTheory.RankCircuits.PNT
open OAI.NumberTheory.RankCircuits.DirSeries NumberField Finset

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- **`p` splits completely in `K`**: no ramification and residue degree one, so `n` places over `p`. -/
def Splits (p : Nat.Primes) : Prop := efac K p = 1 ∧ ffac K p = 1

instance (p : Nat.Primes) : Decidable (Splits K p) := by unfold Splits; infer_instance

/-- `Σ_{log p ≤ t, p splits} log p`. -/
def splitSum (t : ℝ) : ℝ := ∑ p ∈ primesLE t with Splits K p, logp p

/-- The primes with a place of degree one over them that do not split: they ramify. -/
def rest (t : ℝ) : ℝ := ∑ p ∈ primesLE t with (ffac K p = 1 ∧ efac K p ≠ 1), (gfac K p : ℝ) * logp p

theorem von_one (p : Nat.Primes) : von K (p, 1) = if ffac K p = 1 then (gfac K p : ℝ) * logp p else 0 := by
  unfold von coeff
  simp only [PP.p, PP.k, PNat.one_coe, Nat.dvd_one]
  split_ifs with h <;> simp [h]

theorem gfac_le (p : Nat.Primes) : (gfac K p : ℝ) ≤ d K := by
  have h := factor_count K p
  have he := efac_pos K p
  have hf := ffac_pos K p
  have : gfac K p ≤ Module.finrank ℚ K := by
    rw [← h]
    calc gfac K p ≤ ffac K p * gfac K p := Nat.le_mul_of_pos_left _ hf
      _ ≤ efac K p * (ffac K p * gfac K p) := Nat.le_mul_of_pos_left _ he
  unfold d
  exact_mod_cast this

theorem gfac_of_splits {p : Nat.Primes} (h : Splits K p) : (gfac K p : ℝ) = d K := by
  have k := factor_count K p
  rw [h.1, h.2, one_mul, one_mul] at k
  unfold d
  exact_mod_cast k

/-- **A prime that does not divide the discriminant is not ramified.** -/
theorem efac_eq_one {p : Nat.Primes} (h : ¬ (p.val : ℤ) ∣ discr K) : efac K p = 1 := by
  have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hU := (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hp).1 h
  obtain ⟨P, hP⟩ : ((bp p).primesOver (𝓞 K)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (gfac_pos K p).ne'
  have hPp : P.IsPrime := hP.1
  have hlies : P.LiesOver (bp p) := hP.2
  have hne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (bp_nonzero p) hP
  have hmax : P.IsMaximal := hPp.isMaximal hne
  have : Algebra.IsUnramifiedAt ℤ P := hU P hmax hlies
  rw [efac, Ideal.ramificationIdxIn_eq_ramificationIdx (bp p) P Gal(K/ℚ)]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem single_split (t : ℝ) : single K t = d K * splitSum K t + rest K t := by
  rw [single, splitSum, rest, mul_sum]
  simp_rw [von_one]
  rw [← sum_filter, ← sum_filter_add_sum_filter_not ((primesLE t).filter fun p => ffac K p = 1) (fun p => efac K p = 1),
    filter_filter, filter_filter]
  congr 1
  · refine sum_congr (Finset.ext fun p => by
      rw [mem_filter, mem_filter, Splits]
      exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨a, b, c⟩⟩) fun p hp => ?_
    rw [mem_filter] at hp
    rw [gfac_of_splits K hp.2]

/-- **The ramified ones are bounded by the primes of the discriminant.** -/
theorem rest_le (t : ℝ) : 0 ≤ rest K t ∧ rest K t ≤ ∑ p ∈ primesLE (Real.log |(discr K : ℝ)|), d K * logp p := by
  have hD : discr K ≠ 0 := discr_ne_zero K
  refine ⟨sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (logp_pos p).le, ?_⟩
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (gfac_le K p) (logp_pos p).le).trans ?_
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => mul_nonneg (d_pos K).le (logp_pos p).le
  rw [mem_filter] at hp
  have hdvd : (p.val : ℤ) ∣ discr K := by
    by_contra hn
    exact hp.2.2 (efac_eq_one K hn)
  have hle : (p.val : ℝ) ≤ |(discr K : ℝ)| := by
    have h1 : p.val ≤ (discr K).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hdvd)
    have h2 : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  rw [mem_primesLE, logp]
  exact Real.log_le_log (by exact_mod_cast p.property.pos) hle

/-- **The primes that split completely in a Galois field, counted with the error of a square root**:
`|n · Σ_{log p ≤ t, p splits} log p − eᵗ| ≤ C e^{t/2} (1 + t)²` for every `t ≥ 0`. -/
theorem split_primes : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    |d K * splitSum K t - Real.exp t| ≤ C * Real.exp (t / 2) * (1 + t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := RH.RankCircuitsRH.psi_effective_galois K
  set B := ∑ p ∈ primesLE (Real.log |(discr K : ℝ)|), d K * logp p with hBdef
  have hB : 0 ≤ B := sum_nonneg fun p _ => mul_nonneg (d_pos K).le (logp_pos p).le
  have hd := d_pos K
  refine ⟨C + d K + B, by positivity, fun t ht => ?_⟩
  obtain ⟨h1a, h1b⟩ := abs_le.mp (h t ht)
  obtain ⟨h2a, h2b⟩ := abs_le.mp (higher K ht)
  obtain ⟨h3a, h3b⟩ := rest_le K t
  have hs := single_split K t
  have e1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  have e2 : t ≤ (1 + t) ^ 2 := by nlinarith
  have e3 : 1 ≤ (1 + t) ^ 2 := by nlinarith
  have hE : 0 ≤ Real.exp (t / 2) := (Real.exp_pos _).le
  have m1 : Real.exp (t / 2) * (d K * t) ≤ d K * Real.exp (t / 2) * (1 + t) ^ 2 := by
    have := mul_le_mul_of_nonneg_left e2 (mul_nonneg hE hd.le); nlinarith
  have m2 : B ≤ B * Real.exp (t / 2) * (1 + t) ^ 2 := by
    have := mul_le_mul e1 e3 zero_le_one hE; nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **A split prime in every short window**: for `t` large there is a prime that splits completely with
`t < log p ≤ t + A (1 + t)² e^{−t/2}`, a window of length at most 1; with `x = eᵗ`, one in `(x, x + A' √x (1 + log x)²]`. -/
theorem split_window : ∃ A T : ℝ, 0 < A ∧ ∀ t ≥ T, A * (1 + t) ^ 2 * Real.exp (-(t / 2)) ≤ 1 ∧
    ∃ p : Nat.Primes, Splits K p ∧ t < logp p ∧ logp p ≤ t + A * (1 + t) ^ 2 * Real.exp (-(t / 2)) := by
  obtain ⟨C, hC, hb⟩ := split_primes K
  set A := 14 * C with hA
  have hA0 : 0 < A := by positivity
  have hlo := (isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / (4 * A) by positivity)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨A, max T₀ 1, hA0, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 ≤ t := by linarith
  set h := A * (1 + t) ^ 2 * Real.exp (-(t / 2)) with hh
  have hpos : 0 < h := by positivity
  have hsmall : h ≤ 1 := by
    have k := hT₀ t (le_trans (le_max_left _ _) ht)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (Real.exp_pos _).le] at k
    have e : Real.exp (1 / 2 * t) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, show 1 / 2 * t + -(t / 2) = 0 by ring, Real.exp_zero]
    have h4 : (1 + t) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have hA' := hA0.ne'
    calc h = A * (1 + t) ^ 2 * Real.exp (-(t / 2)) := rfl
      _ ≤ A * (4 * (1 / (4 * A) * Real.exp (1 / 2 * t))) * Real.exp (-(t / 2)) := by gcongr; linarith
      _ = Real.exp (1 / 2 * t) * Real.exp (-(t / 2)) := by field_simp
      _ = 1 := e
  refine ⟨hsmall, ?_⟩
  by_contra hno
  push_neg at hno
  have hsame : splitSum K (t + h) = splitSum K t := by
    unfold splitSum
    refine sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    rw [mem_filter, mem_filter, mem_primesLE, mem_primesLE]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra h3
      push_neg at h3
      exact absurd h1 (not_le.mpr (hno p h2 h3))
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
  obtain ⟨a1, -⟩ := abs_le.mp (hb (t + h) (by linarith))
  obtain ⟨-, b2⟩ := abs_le.mp (hb t ht0)
  rw [hsame] at a1
  have eu : Real.exp (t + h) = Real.exp t * Real.exp h := Real.exp_add t h
  have eh : Real.exp t * (1 + h) ≤ Real.exp t * Real.exp h :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp h]) (Real.exp_pos t).le
  have et : Real.exp t * Real.exp (-(t / 2)) = Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have eu2 : Real.exp ((t + h) / 2) = Real.exp (t / 2) * Real.exp (h / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have eh2 : Real.exp (h / 2) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have sq : (1 + (t + h)) ^ 2 ≤ 4 * (1 + t) ^ 2 := by nlinarith
  set X := Real.exp (t / 2) * (1 + t) ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have hth : Real.exp t * h = A * X := by rw [hh, hX, ← et]; ring
  have r1 : C * Real.exp ((t + h) / 2) * (1 + (t + h)) ^ 2 ≤ 12 * C * X := by
    rw [eu2]
    calc C * (Real.exp (t / 2) * Real.exp (h / 2)) * (1 + (t + h)) ^ 2
        ≤ C * (Real.exp (t / 2) * 3) * (4 * (1 + t) ^ 2) := by gcongr
      _ = 12 * C * X := by rw [hX]; ring
  have b2' : C * Real.exp (t / 2) * (1 + t) ^ 2 = C * X := by rw [hX]; ring
  have key : A * X ≤ 12 * C * X + C * X := by nlinarith
  rw [hA] at key
  nlinarith [mul_pos hC hX0]

end RH.SplitPrimes

#print axioms RH.SplitPrimes.efac_eq_one
#print axioms RH.SplitPrimes.single_split
#print axioms RH.SplitPrimes.split_primes
#print axioms RH.SplitPrimes.split_window
