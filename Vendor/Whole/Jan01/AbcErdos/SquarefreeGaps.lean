import Mathlib

/-!
# Erdős 145 and 208 (i): gaps between squarefree numbers, on Alpöge's explicit abc consequences

Tom, 2027-01-01: "keep mining, do 367 935 145 208". Join 271 listed 145 and 208 as needing abc for the values of a polynomial.

**Cited.** `SquarefreeGapMoments`: part 1 of `ExplicitAbcConsequences.Statement`, the standalone statement of
`Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences` (Alpöge–Anonymous–Claude release, project 05;
`further/statements/ExplicitAbcConsequences.lean`, sha256 `2d75eb08…533edf3`): for every real `A > 0` the `A`-th moment
`(1/N) Σ_{s_n ≤ N} (s_{n+1} − s_n)^A` of the gaps between squarefree numbers converges, with an explicit rate. The definitions are copied
word for word from that file (only those of part 1); project 05's source is not in the tree (join 271), its statement is a hypothesis here.

**Proved from it**, in Formal Conjectures' words (`ErdosProblems/{145, 208}.lean`, copied with the `@[category]` lines stripped):
* **`erdos_145`**: for every `α ≥ 0`, `(1/x) Σ_{s_n ≤ x} (s_{n+1} − s_n)^α` converges. Formal Conjectures marks it **open** (proved by Erdős
  for `α ≤ 2`, Hooley for `α ≤ 3`, Greaves–Harman–Huxley for `α < 11/3`).
* **`erdos_208_parts_i`**: `s_{n+1} − s_n ≪_ε s_n^ε` for every `ε > 0`.

The two proofs are Andrew Sutherland's bridge `SquarefreeGapsBridge.lean` (`math.mit.edu/~drew/alpoge-anon-claude/bridges`, Apache-2.0),
retyped here and compiled on our pin.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AbcErdos

namespace FC

namespace Nat

theorem squarefree_infinite : Set.Infinite { n : ℕ | Squarefree n } :=
  Set.Infinite.mono (fun _ hp ↦ Irreducible.squarefree (_root_.Nat.prime_iff.mp hp).irreducible)
    _root_.Nat.infinite_setOf_prime

end Nat

namespace Erdos208

open Filter Real

/-- The sequence of squarefree numbers, denoted by `s` as in Erdős problem 208. -/
noncomputable def erdos208.s : ℕ → ℕ := _root_.Nat.nth Squarefree

open erdos208

/-- Formal Conjectures' `erdos_208.parts.i`, word for word, as a `Prop`. -/
def erdos_208_parts_i_statement : Prop :=
    ∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε)

end Erdos208

namespace Erdos145

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := _root_.Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (_root_.Nat.nth_injective FC.Nat.squarefree_infinite).injOn

/-- Formal Conjectures' `erdos_145`, word for word, as a `Prop`. -/
def erdos_145_statement : Prop :=
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β)

end Erdos145

end FC

namespace ExplicitAbcConsequences

open Polynomial Filter Topology

open scoped Nat

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

noncomputable def nthSquarefree (n : ℕ) : ℕ := _root_.Nat.nth Squarefree n

noncomputable def squarefreeGap (n : ℕ) : ℕ := nthSquarefree (n + 1) - nthSquarefree n

noncomputable def squarefreeGapMoment (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (_root_.Nat.count Squarefree (N + 1)), (squarefreeGap n : ℝ) ^ A) / N

def arithmeticExplicitInequalities_4 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def factorialInProof_60 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_4 T k (_root_.Nat.factorial (k + 1)) j + 1

def arithmeticExplicitInequalities_7 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def arithmeticExplicitInequalities_22 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def arithmeticExplicitInequalities_6 (k : ℕ) : ℕ := 2 * arithmeticExplicitInequalities_22 k ^ k + 5 * (1200 * k) ^ k

def factorialInProof_82 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * _root_.Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def arithmeticExplicitInequalities_26 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * arithmeticExplicitInequalities_6 (a + 2)) * (j + 1) + 1

def squarefreeGapRate (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * arithmeticExplicitInequalities_7 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (arithmeticExplicitInequalities_26 a j + 1),
      factorialInProof_82 g (2 * (j + 1) * arithmeticExplicitInequalities_26 a j ^ (a + 1))

def SquarefreeGapMomentRate (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, squarefreeGapRate c a j ≤ N → |squarefreeGapMoment A N - L| ≤ 1 / ((j : ℝ) + 1)

end ExplicitAbcConsequences

open ExplicitAbcConsequences

/-- **Cited (project 05, part 1 of `explicitAbcConsequences`)**: the moments of the gaps between squarefree numbers converge, with an
explicit rate. -/
def SquarefreeGapMoments : Prop := SquarefreeGapMomentRate (factorialInProof_60 abcStatementTower_4)

namespace SquarefreeGapsBridge

open Filter Topology

theorem infinite_squarefree : (setOf (Squarefree : ℕ → Prop)).Infinite :=
  FC.Nat.squarefree_infinite

theorem strictMono_nth : StrictMono (_root_.Nat.nth (Squarefree : ℕ → Prop)) :=
  _root_.Nat.nth_strictMono infinite_squarefree

/-- The gap as a real number. -/
theorem gap_cast (n : ℕ) :
    (squarefreeGap n : ℝ) = (_root_.Nat.nth Squarefree (n + 1) : ℝ) - _root_.Nat.nth Squarefree n := by
  unfold squarefreeGap nthSquarefree
  rw [_root_.Nat.cast_sub (strictMono_nth (_root_.Nat.lt_succ_self n)).le]

theorem gap_pos (n : ℕ) : (0 : ℝ) < squarefreeGap n := by
  rw [gap_cast, sub_pos]
  exact_mod_cast strictMono_nth (_root_.Nat.lt_succ_self n)

/-- The index set of the moment sums: `n < count Squarefree (N + 1)` iff `s n ≤ N`. -/
theorem mem_range_count_iff (n N : ℕ) :
    n ∈ Finset.range (_root_.Nat.count Squarefree (N + 1)) ↔ _root_.Nat.nth Squarefree n ≤ N := by
  rw [Finset.mem_range, ← not_le, _root_.Nat.count_le_iff_le_nth infinite_squarefree]
  omega

theorem erdos208_of_rate (c : ℕ → ℕ → ℕ) (h : SquarefreeGapMomentRate c) :
    FC.Erdos208.erdos_208_parts_i_statement := by
  intro ε hε
  have hA0 : 0 < 1 / ε := by positivity
  obtain ⟨L, hL, -⟩ := h ⌈1 / ε⌉₊ (1 / ε) hA0 (_root_.Nat.le_ceil _)
  have hev : ∀ᶠ N in atTop, squarefreeGapMoment (1 / ε) N ≤ L + 1 :=
    hL.eventually (ge_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine Asymptotics.IsBigO.of_bound ((|L| + 1) ^ ε) ?_
  filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
  have hs : max N0 1 ≤ _root_.Nat.nth Squarefree n := le_trans hn (strictMono_nth.id_le n)
  set N := _root_.Nat.nth Squarefree n with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hs
    exact_mod_cast this
  have hmem : n ∈ Finset.range (_root_.Nat.count Squarefree (N + 1)) :=
    (mem_range_count_iff n N).2 le_rfl
  have hsingle : (squarefreeGap n : ℝ) ^ (1 / ε) ≤
      ∑ k ∈ Finset.range (_root_.Nat.count Squarefree (N + 1)), (squarefreeGap k : ℝ) ^ (1 / ε) :=
    Finset.single_le_sum (f := fun k => (squarefreeGap k : ℝ) ^ (1 / ε))
      (fun k _ => Real.rpow_nonneg (_root_.Nat.cast_nonneg _) _) hmem
  have hsum : ∑ k ∈ Finset.range (_root_.Nat.count Squarefree (N + 1)), (squarefreeGap k : ℝ) ^ (1 / ε) =
      N * squarefreeGapMoment (1 / ε) N := by
    unfold squarefreeGapMoment
    field_simp
  have hM : squarefreeGapMoment (1 / ε) N ≤ |L| + 1 :=
    le_trans (hN0 N (le_trans (le_max_left _ _) hs)) (by linarith [le_abs_self L])
  have hbound : (squarefreeGap n : ℝ) ^ (1 / ε) ≤ N * (|L| + 1) := by
    rw [hsum] at hsingle
    exact le_trans hsingle (mul_le_mul_of_nonneg_left hM hNpos.le)
  have hg0 : (0 : ℝ) ≤ squarefreeGap n := (gap_pos n).le
  have hgeq : ((squarefreeGap n : ℝ) ^ (1 / ε)) ^ ε = squarefreeGap n := by
    have := Real.rpow_rpow_inv hg0 (one_div_pos.2 hε).ne'
    rw [one_div, inv_inv] at this
    rwa [one_div]
  have hkey : (squarefreeGap n : ℝ) ≤ (|L| + 1) ^ ε * (N : ℝ) ^ ε := by
    calc (squarefreeGap n : ℝ) = ((squarefreeGap n : ℝ) ^ (1 / ε)) ^ ε := hgeq.symm
      _ ≤ ((N : ℝ) * (|L| + 1)) ^ ε :=
          Real.rpow_le_rpow (Real.rpow_nonneg hg0 _) hbound hε.le
      _ = (|L| + 1) ^ ε * (N : ℝ) ^ ε := by
          rw [Real.mul_rpow hNpos.le (by positivity), mul_comm]
  have hleft : ‖((FC.Erdos208.erdos208.s (n + 1) : ℝ) - FC.Erdos208.erdos208.s n)‖ =
      (squarefreeGap n : ℝ) := by
    rw [Real.norm_eq_abs]
    unfold FC.Erdos208.erdos208.s
    rw [← gap_cast]
    exact abs_of_nonneg hg0
  have hright : ‖(FC.Erdos208.erdos208.s n : ℝ) ^ ε‖ = (N : ℝ) ^ ε := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg (_root_.Nat.cast_nonneg _) _)
  rw [hleft, hright]
  exact hkey

/-- If the moment of order `α` converges along the integers, Erdős's normalised sum converges along the reals to the same limit. -/
theorem fc145_of_tendsto (α L : ℝ) (h : Tendsto (squarefreeGapMoment α) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ FC.Erdos145.A x,
      ((FC.Erdos145.s (n + 1) : ℝ) - FC.Erdos145.s n) ^ α) atTop (𝓝 L) := by
  have h1 : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) / x) * squarefreeGapMoment α ⌊x⌋₊) atTop
      (𝓝 (1 * L)) :=
    tendsto_nat_floor_div_atTop.mul (h.comp tendsto_nat_floor_atTop)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hN : (1 : ℕ) ≤ ⌊x⌋₊ := _root_.Nat.le_floor (by simpa using hx)
  have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < x := by linarith
  have hset : FC.Erdos145.A x = Finset.range (_root_.Nat.count Squarefree (⌊x⌋₊ + 1)) := by
    ext n
    rw [mem_range_count_iff, Finset.mem_preimage, Finset.mem_Icc]
    simp
  rw [hset]
  have hterm : ∑ n ∈ Finset.range (_root_.Nat.count Squarefree (⌊x⌋₊ + 1)),
      ((FC.Erdos145.s (n + 1) : ℝ) - FC.Erdos145.s n) ^ α =
      ∑ n ∈ Finset.range (_root_.Nat.count Squarefree (⌊x⌋₊ + 1)), (squarefreeGap n : ℝ) ^ α := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [gap_cast]
  rw [hterm]
  unfold squarefreeGapMoment
  field_simp

/-- The moment of order `0` converges: the rate is uniform in `A ∈ (0, 1]`, and for fixed `N` the moment is continuous in `A`. -/
theorem tendsto_moment_zero (c : ℕ → ℕ → ℕ) (h : SquarefreeGapMomentRate c) :
    ∃ L, Tendsto (squarefreeGapMoment 0) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨squarefreeGapRate c 1 j, fun n hn => ?_⟩
  set R := squarefreeGapRate c 1 j
  have key : ∀ A : ℝ, 0 < A → A ≤ 1 →
      |squarefreeGapMoment A n - squarefreeGapMoment A R| ≤ 2 / ((j : ℝ) + 1) := by
    intro A hA hA1
    obtain ⟨L, -, hr⟩ := h 1 A hA (by simpa using hA1)
    have h1 := hr j n hn
    have h2 := hr j R le_rfl
    calc |squarefreeGapMoment A n - squarefreeGapMoment A R|
        = |(squarefreeGapMoment A n - L) - (squarefreeGapMoment A R - L)| := by ring_nf
      _ ≤ |squarefreeGapMoment A n - L| + |squarefreeGapMoment A R - L| := abs_sub _ _
      _ ≤ 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) := add_le_add h1 h2
      _ = 2 / ((j : ℝ) + 1) := by ring
  have hcont : ∀ N : ℕ, Continuous (fun A : ℝ => squarefreeGapMoment A N) := by
    intro N
    unfold squarefreeGapMoment
    refine Continuous.div_const (continuous_finset_sum _ fun k _ => ?_) _
    exact continuous_iff_continuousAt.2 fun b => Real.continuousAt_const_rpow (gap_pos k).ne'
  have hF : Continuous (fun A : ℝ => |squarefreeGapMoment A n - squarefreeGapMoment A R|) :=
    ((hcont n).sub (hcont R)).abs
  have hlim : Tendsto (fun A : ℝ => |squarefreeGapMoment A n - squarefreeGapMoment A R|)
      (𝓝[>] 0) (𝓝 (|squarefreeGapMoment 0 n - squarefreeGapMoment 0 R|)) :=
    (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : |squarefreeGapMoment 0 n - squarefreeGapMoment 0 R| ≤ 2 / ((j : ℝ) + 1) := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with A hA
    exact key A hA.1 hA.2.le
  rw [Real.dist_eq]
  have h2 : 2 / ((j : ℝ) + 1) = 2 * (1 / ((j : ℝ) + 1)) := by ring
  linarith

theorem erdos145_of_rate (c : ℕ → ℕ → ℕ) (h : SquarefreeGapMomentRate c) :
    FC.Erdos145.erdos_145_statement := by
  intro α hα
  rcases (show (0 : ℝ) ≤ α from hα).eq_or_lt with h0 | hpos
  · subst h0
    obtain ⟨L, hL⟩ := tendsto_moment_zero c h
    exact ⟨L, fc145_of_tendsto 0 L hL⟩
  · obtain ⟨L, hL, -⟩ := h ⌈α⌉₊ α hpos (_root_.Nat.le_ceil α)
    exact ⟨L, fc145_of_tendsto α L hL⟩

end SquarefreeGapsBridge

/-- **Erdős 145**, in Formal Conjectures' words, on project 05's moments of squarefree gaps. -/
theorem erdos_145 (H : SquarefreeGapMoments) : FC.Erdos145.erdos_145_statement :=
  SquarefreeGapsBridge.erdos145_of_rate _ H

/-- **Erdős 208 (i)**, in Formal Conjectures' words, on project 05's moments of squarefree gaps. -/
theorem erdos_208_parts_i (H : SquarefreeGapMoments) : FC.Erdos208.erdos_208_parts_i_statement :=
  SquarefreeGapsBridge.erdos208_of_rate _ H

end RH.AbcErdos

#print axioms RH.AbcErdos.erdos_145
#print axioms RH.AbcErdos.erdos_208_parts_i
