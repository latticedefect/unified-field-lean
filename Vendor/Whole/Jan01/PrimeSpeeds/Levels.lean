import Vendor.Whole.Jan01.PrimeSpeeds.Speeds
import Vendor.Whole.Dec25.GrassmannLevels.Levels

/-!
# The primes' speeds are the even levels of the Grassmannian less the odd ones

Tom, 2027-01-02: "do we have the sthuka grassmanian and amplitudhedron", "Prove it". `Parity.lean` read the product of the primes' speeds as even less odd among the whole numbers. Here it is even less odd among the levels of the Grassmannian.

**What was there**, used by name. The tree's Grassmannian levels (`RH.GrassmannLevels`, on the amplituhedron's Plücker machinery `RH.GrassmannJoin`): the trace of the torus element `p ↦ p^{−s}` on the level `Gr(k, S)`, the `k`-th compound of `RH.Sections.primeDiag S s`, is the sum over the `k`-subsets of `S` of their products (`RH.GrassmannJoin.trace_compound_primeDiag`), and the alternating sum of the levels is the Grassmann determinant `∏_{p ∈ S} (1 − p^{−s})` (`RH.GrassmannLevels.eulerDet_eq_sum_trace_compound`).

* `lev`, `evenL`, `oddL`: the levels, the even ones and the odd ones.
* **`all_levels`**: all the levels together are `∏_{p ∈ S} (1 + p^{−s})`. **`even_sub_odd`**: even less odd is the Grassmann determinant; **`even_add_odd`**: even and odd together are `∏ (1 + p^{−s})`.
* **`speeds_levels`**: for every finite set `S` of positive integers and every real `s`, `∏_{p ∈ S} spd(p^s) = (E − O)/(E + O)`, `E` the even levels and `O` the odd. **`speeds_levels_spd`**: that is `spd(E/O)`: the product of the primes' speeds is the speed of the even levels over the odd.
* **`levels_two_fifths`**: at `s = 2`, as the finite set of primes grows, `(E − O)/(E + O)` tends to `2/5` (`prime_speeds`).

**What it teaches.** The product of the primes' speeds is one speed, the ratio of the Grassmannian's even levels to its odd ones. So the `2/5` has two readings: the whole numbers with an even number of prime factors against those with an odd number (`Parity.seven_tenths`), and the even levels of the primes' Grassmannian against the odd, where a level `Gr(k, S)` holds the products of `k` distinct primes. The first counts prime factors with repetition, the second without; their ratios agree because both are `∏ (1 − x)/(1 + x)`.

**Triviality check.** `∏ (1 + x_p) = Σ_T ∏_T x_p`, grouped by the size of `T`, and the quotient of two products. New in the tree: the join of the speeds to the Grassmannian levels.

**What it is not.** A join to the shtuka's Grassmannian as a moduli space, or to the amplituhedron's positive part: the levels here are the compounds of one diagonal torus element.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Levels

open Finset Filter Topology RH.PrimeSpeeds

/-- The trace of the torus element `p ↦ p^{−s}` on the level `Gr(k, S)` of the Grassmannian. -/
def lev (S : Finset ℕ) (s : ℂ) (k : ℕ) : ℂ := ((RH.Sections.primeDiag S s).compound k).trace

/-- The even levels. -/
def evenL (S : Finset ℕ) (s : ℂ) : ℂ := ∑ k ∈ (range (S.card + 1)).filter Even, lev S s k
/-- The odd levels. -/
def oddL (S : Finset ℕ) (s : ℂ) : ℂ := ∑ k ∈ (range (S.card + 1)).filter (fun k => ¬ Even k), lev S s k

/-- **All the levels together are `∏ (1 + p^{−s})`.** -/
theorem all_levels (S : Finset ℕ) (s : ℂ) : ∏ p ∈ S, (1 + ((p : ℕ) : ℂ) ^ (-s)) = ∑ k ∈ range (S.card + 1), lev S s k := by
  rw [prod_one_add, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (S.card + 1))
      (fun T hT => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT))))]
  refine sum_congr rfl fun k _ => ?_
  rw [lev, RH.GrassmannJoin.trace_compound_primeDiag, powersetCard_eq_filter]

/-- **Even less odd is `∏ (1 − p^{−s})`**, the tree's Grassmann determinant (`RH.GrassmannLevels.eulerDet_eq_sum_trace_compound`). -/
theorem even_sub_odd (S : Finset ℕ) (s : ℂ) : evenL S s - oddL S s = ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s)) := by
  rw [← RH.Sections.eulerDet, RH.GrassmannLevels.eulerDet_eq_sum_trace_compound, evenL, oddL,
    ← sum_filter_add_sum_filter_not (range (S.card + 1)) Even]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2.neg_one_pow, one_mul]; rfl
  · exact sum_congr rfl fun k hk => by rw [(Nat.not_even_iff_odd.1 (mem_filter.1 hk).2).neg_one_pow, neg_one_mul]; rfl

/-- **Even and odd together are `∏ (1 + p^{−s})`.** -/
theorem even_add_odd (S : Finset ℕ) (s : ℂ) : evenL S s + oddL S s = ∏ p ∈ S, (1 + ((p : ℕ) : ℂ) ^ (-s)) := by
  rw [all_levels, evenL, oddL, sum_filter_add_sum_filter_not]

theorem spd_rpow {p : ℕ} (hp : 0 < p) (s : ℝ) : spd ((p : ℝ) ^ s) = (1 - (p : ℝ) ^ (-s)) / (1 + (p : ℝ) ^ (-s)) := by
  have hy : 0 < (p : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast hp) s
  rw [spd, Real.rpow_neg (Nat.cast_nonneg _)]
  field_simp

/-- **The speeds of the primes of `S` multiply to even less odd over even and odd.** For every finite set `S` of positive integers and every real `s`: `∏_{p ∈ S} spd(p^s) = (E − O)/(E + O)`, `E` the even levels of the Grassmannian of `S` and `O` the odd ones, each the trace of `p ↦ p^{−s}`. -/
theorem speeds_levels (S : Finset ℕ) (hS : 0 ∉ S) (s : ℝ) :
    ((∏ p ∈ S, spd ((p : ℝ) ^ s) : ℝ) : ℂ) = (evenL S s - oddL S s) / (evenL S s + oddL S s) := by
  rw [even_sub_odd, even_add_odd, ← prod_div_distrib, Complex.ofReal_prod]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun h => hS (h ▸ hp)
  rw [spd_rpow hp0]
  push_cast
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast; rfl

/-- And that is the speed of `E/O`. -/
theorem speeds_levels_spd (S : Finset ℕ) (s : ℂ) (hO : oddL S s ≠ 0) :
    (evenL S s - oddL S s) / (evenL S s + oddL S s) = spd (evenL S s / oddL S s) := by
  rw [spd]; field_simp

/-- The primes of a finite set of primes, as a finite set of numbers. -/
def nums (T : Finset Nat.Primes) : Finset ℕ := T.image fun p : Nat.Primes => (p : ℕ)

/-- **Over all the primes, at `s = 2`, even less odd over all the levels is `2/5`**: as the finite set of primes grows, `(E − O)/(E + O)` tends to `2/5` (`prime_speeds`). -/
theorem levels_two_fifths : Tendsto (fun T : Finset Nat.Primes => (evenL (nums T) 2 - oddL (nums T) 2) / (evenL (nums T) 2 + oddL (nums T) 2)) atTop (𝓝 (2 / 5)) := by
  have h := prime_speeds
  rw [HasProd, SummationFilter.unconditional_filter] at h
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h
  rw [show ((2 / 5 : ℝ) : ℂ) = 2 / 5 by push_cast; ring] at h2
  refine h2.congr fun T => ?_
  have h0 : 0 ∉ nums T := by
    intro h; obtain ⟨q, _, hq⟩ := mem_image.1 h; exact q.2.ne_zero hq
  have hs := speeds_levels (nums T) h0 2
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at hs
  have key : ∏ p ∈ nums T, spd ((p : ℝ) ^ (2 : ℝ)) = ∏ p ∈ T, ((((p : ℕ) : ℝ) ^ 2 - 1) / (((p : ℕ) : ℝ) ^ 2 + 1)) := by
    exact (Finset.prod_image (f := fun n : ℕ => spd ((n : ℝ) ^ (2 : ℝ))) fun x _ y _ h => Nat.Primes.coe_nat_injective h).trans
      (prod_congr rfl fun p _ => by simp only [Real.rpow_two, spd])
  rw [← hs, key]; rfl

end RH.PrimeSpeeds.Levels
