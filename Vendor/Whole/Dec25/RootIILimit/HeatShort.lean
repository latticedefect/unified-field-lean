import Vendor.Whole.Dec25.RootIILimit.HeatRing
import Vendor.Whole.Dec25.RootIILimit.HeatWave
import Vendor.Whole.Dec25.RootIILimit.WindowCore

/-!
# On the linear lattice the heat is in the short waves; at the logarithmic point the floor's inequality holds and every field smeared with bounded weights is still

The modes of the linear Gowdy lattice of `n + 1` points on a circle of length `L` (`Mode`, `latFreq`, `LatModes`), each in its lowest state at the time `0`. The modes `k` and `n + 1 − k` have one
frequency (`latFreq_symm`): the wave number on the circle is `min k (n+1−k)`, and "long" and "short" below are said of it.

* `heat_dist_le`, **`heat_long`**: the modes of wave number at most `K` have heat at most `(L e^{2t}/4)(1 + log K)`, for every `n`.
* `heat_mode_ge`, **`heat_short`**, `heat_short_le`, `heat_split`: for `t > 0` the modes beyond `K` have heat at least `δ log ((n+1)/K) − K₀`, one `δ > 0` and one `K₀` for every `K`; and at most
  `(L e^{2t}/4) log (n/K)`. So the `log n` of `heat_ge_log` sits in waves shorter than any fixed wave.
* **`smeared_speed_dist`**: the mean square velocity of a field with the weights `c_k` is at most `(2π/L) ∑ min k (n+1−k) c_k²`. `smeared_speed` (`HeatLattice.lean`) is true but weighs the mode `k` by
  `k`; `weight_compare`: for the one mode `k = n`, a wave of number `1`, that weight is `n` and the present one is `1`. `smeared_spread`: the same for the variance.
* **`mode_spread`**, **`point_spread`**: the variance `a² + b²` of a mode is between `1/(4ω)` and `e^{2t}/ω`; the sum over the modes is between `(L/8π) log (n+1)` and `(L e^{2t}/2)(1 + log (n+1))`.
* **`linear_units`**, **`smear_units`**: where the factor `ħZ` comes from. With a line in the place of the table and `s = √(ħZ(n+1)/L)`, `φ = s x`, `P = y/s`, the rate times the lattice energy is
  `½∑y² + ½∑(e^{−τ} slope x)²`, with **no `ħZ`**; a smeared field of slope `C` is `C√(ħZ)` times a combination of the `x` without `ħZ`. Derived from `gRen_rate` (the
  rate is `ħZ(n+1)/(2L)` at every time), `gRen_eps` and `wgt`, not put in by hand.
* **`zLog_heat_linear`**, `zLog_point`, **`smeared_dead`**, `smeared_dead_tendsto`, and the headline **`log_point`**: at `Z = zLog`, `ħZ ×` (heat beyond `K`) stays above one `c > 0` for every `K` and all large `n`,
  `ħZ ×` (whole heat) is at most `(1 + ħ) L e^{2t}/4`, `ħZ ×` (heat up to `K`) tends to `0`; `(ħZ/L) ×` (sum of the variances) stays between two positive numbers; and for all weights with
  `∑ min k (n+1−k) c_k² ≤ B`, `ħZ ×` (mean square velocity) and `ħZ ×` (variance) tend to `0`. The last holds for every `Z ħ n → 0`, not only `zLog`.

**What it says, in plain words.** The heat of the free lattice, in the unit of `UniformEnergyUpTo` (the rate times the energy above the lowest one), has no `ħZ` in it, and is of the size `log n`. Take
`ħZ` of the size `1/log n`. Then `ħZ × heat` does not vanish, which is the inequality that `core_heat_floor` (`WindowCore.lean`) finds necessary on the table for a *bound* `ℓ` of the heat (`zLog_floor`:
it holds for `ℓ = 1 + log (n+1)`). But everything that survives the factor is in waves shorter than any fixed one, and a field smeared with weights bounded as above does not move and does not
fluctuate, while the sum over all modes, the variance at one point, stays of order one. So in this analogue the floor on the whole heat is not enough to let a smeared field move. A reading,
not a theorem: what a smeared field would need is `ħZ ×` the heat of the long waves; that quantity tends to `0` whenever `Z → 0` (`long_dead`). What is proved about the smeared field is the bound of its mean
square velocity by the frequencies, zero-point part included (`smeared_speed_dist`).

**What are theorems and what are words.** Theorems: statements about `Mode` and `LatModes` (ordinary differential equations) and about finite sums. Words, not proved here:
1. that the weights `c_k` are the real Fourier coefficients of `√(L/(n+1)) h(x_i)`, `h` the test function, so that a smooth `h` has a bound `B`, and that `∑_k (a_k² + b_k²)` is the variance at one point.
   There is no discrete Parseval identity for the ring's cosines and sines in the tree; `mode_isLinearWave` (`HeatRing.lean`) says only that mode times cosine solves the lattice equations;
2. that the quantised linear lattice is the product of its modes. For one mode `a² + b²` is the variance of a wave function (`var`, `psi_second`, `HeatWave.lean`);
3. that a line stands in the place of the table.
The constant mode `k = 0` has no lowest state and is left out, so the test function has to have mean zero. The observable is `C φ`, linear and unbounded, so it is not an `Obs`, and nothing follows for a
nonlinear observable of slope `C`. The linear lattice is not an instance of the framework: no `WaveSystem`, no `IsLatticeFlow`; `ħ`, `Z` enter only through `linear_units`, `smear_units` and as a factor.
**Nothing follows for the table.** No input of Root II is discharged, and nothing here proves or refutes `RootIISplit`. `core_heat_floor` is a necessary condition on limit fields not known to exist, and is
not contradicted.

**How thin.** `heat_dist_le`, `heat_long`, `heat_short` are `occ_dist` and the proof of `heat_ge_log` with the sum cut at `K`. `linear_units`, `smear_units` are algebra with square roots.
`smeared_dead` is a bounded quantity times one that tends to `0`; `zLog_heat_linear` is a quantity between two multiples of `log n` times `1/log n`. The content is that the same factor keeps the one and
kills the other, with the wave number that decides which. The hypotheses are met: `exists_latModes` gives the modes for every `n`, and bounded weights carried by finitely many wave numbers have a `B`.
The constants are not sharp. At `zLog` the surviving short part, with one `c` for every `K`, already follows from `heat_ge_log` less `heat_long`; what `heat_short` adds is the bound
`δ log ((n+1)/K) − K₀` with constants that do not depend on `K`.

Used by name: `Mode`, `freq`, `en`, `mode_velocity` (`SpeedFree.lean`); `heat`, `freq_pos`, `occ_nonneg`, `heat_eq_occ`, `en_le`, `heat_lower` (`HeatMode.lean`); `latFreq`, `latFreq_le`, `latFreq_ge`,
`latFreq_ge'`, `latFreq_symm`, `latFreq_pos`, `sum_dist`, `LatModes`, `occ_dist`, `heat_le_log` (`HeatLattice.lean`); `var`, `drift`, `uncertainty` (`HeatWave.lean`); `slopeAt` (`CausalWave.lean`); `wgt`
(`TimesPhase.lean`); `gRen`, `rate`, `eps` (`Root/Wave.lean`), `cCl`, `gRen_eps` (`Root/Lattice.lean`), `gRen_rate` (`Root/LatticeFlow.lean`); `zLog`, `zLog_pos`, `zLog_window`, `zLog_heat`,
`log_nonneg'`, `tendsto_log_succ` (`WindowCore.lean`). New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Filter Topology RH.GravityLaw.RootIILimit.Free Finset

open RH.GravityLaw.Root (gRen cCl rate eps gRen_rate gRen_eps)

/-! ## 1. Sums of `1/m` -/

theorem sum_inv_le (K : ℕ) : ∑ k ∈ Icc 1 K, 1 / (k : ℝ) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

theorem le_sum_inv (K : ℕ) : Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Icc 1 K, 1 / (k : ℝ) := by
  have h := log_add_one_le_harmonic K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-- The sum of `1/m` over `K < m ≤ n` is at most `log (n/K)`. -/
theorem sum_tail_le {K : ℕ} (hK : 1 ≤ K) {n : ℕ} (hn : K ≤ n) : ∑ m ∈ Finset.Ioc K n, 1 / (m : ℝ) ≤ Real.log (n / K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  induction n, hn using Nat.le_induction with
  | base => simp [div_self hK0.ne']
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hK0 (by exact_mod_cast hn)
    rw [Finset.sum_Ioc_succ_top hn]
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    have h2 : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    have h3 : Real.log (((n : ℝ) + 1) / K) = Real.log (n / K) + Real.log (((n : ℝ) + 1) / n) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    push_cast
    rw [h3]
    linarith

/-! ## 2. The heat of the long waves and of the short waves -/

section uniform

variable {L : ℝ} (hL : 0 < L) {n : ℕ} {a b p q : ℕ → ℝ → ℝ} (H : LatModes L n a b p q) {t : ℝ}
include hL H

theorem heat_nonneg {k : ℕ} (hk : k ∈ Icc 1 n) : 0 ≤ heat (latFreq L n k) (a k) (b k) (p k) (q k) t := by
  have hω := latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  rw [heat_eq_occ hω (H k hk)]
  exact mul_nonneg (freq_pos hω t).le (occ_nonneg ..)

/-- The heat of the mode `k` is at most a multiple of one over the distance of `k` from `0` and from `n + 1`. -/
theorem heat_dist_le (ht : 0 ≤ t) {k : ℕ} (hk : k ∈ Icc 1 n) :
    heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ L * Real.exp (2 * t) / 8 * (1 / ((min k (n + 1 - k) : ℕ) : ℝ)) := by
  obtain ⟨m, h1, h2, -, h3⟩ := occ_dist hL H ht hk
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
  have h4 : min k (n + 1 - k) ≤ m := by omega
  have h5 : 0 < min k (n + 1 - k) := by omega
  refine h3.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ?_ ?_) (by positivity))
  · exact_mod_cast h5
  · exact_mod_cast h4

/-- **The heat of the long waves is bounded in the number of points**: the modes at distance at most `K` from `0` or from `n + 1` have heat at most `(L e^{2t}/4)(1 + log K)`, for every `n`. -/
theorem heat_long (ht : 0 ≤ t) (K : ℕ) :
    ∑ k ∈ (Icc 1 n).filter (fun k => min k (n + 1 - k) ≤ K), heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ L * Real.exp (2 * t) / 4 * (1 + Real.log K) := by
  rw [Finset.sum_filter]
  refine (sum_dist (g := fun m => if m ≤ K then L * Real.exp (2 * t) / 8 * (1 / (m : ℝ)) else 0) (fun m => by split_ifs <;> positivity) fun k hk => ?_).trans ?_
  · obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    refine ⟨min k (n + 1 - k), by omega, by omega, ?_⟩
    split_ifs
    · exact heat_dist_le hL H ht hk
    · exact le_rfl
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h1 : ∑ m ∈ (Icc 1 n).filter (fun m => m ≤ K), 1 / (m : ℝ) ≤ ∑ m ∈ Icc 1 K, 1 / (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_Icc]; omega) fun m _ _ => by positivity
  have h0 : 0 ≤ L * Real.exp (2 * t) / 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans (sum_inv_le K)) h0]

/-- The heat of the modes beyond `K` is at most `(L e^{2t}/4) log (n/K)`. -/
theorem heat_short_le (ht : 0 ≤ t) {K : ℕ} (hK : 1 ≤ K) (hn : K ≤ n) :
    ∑ k ∈ (Icc 1 n).filter (fun k => K < min k (n + 1 - k)), heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ L * Real.exp (2 * t) / 4 * Real.log (n / K) := by
  rw [Finset.sum_filter]
  refine (sum_dist (g := fun m => if K < m then L * Real.exp (2 * t) / 8 * (1 / (m : ℝ)) else 0) (fun m => by split_ifs <;> positivity) fun k hk => ?_).trans ?_
  · obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    refine ⟨min k (n + 1 - k), by omega, by omega, ?_⟩
    split_ifs
    · exact heat_dist_le hL H ht hk
    · exact le_rfl
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h1 : (Icc 1 n).filter (fun m => K < m) = Finset.Ioc K n := by
    ext m; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h1]
  have h0 : 0 ≤ L * Real.exp (2 * t) / 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (sum_tail_le hK hn) h0]

omit hL H in
/-- The long and the short waves are all the waves. -/
theorem heat_split (K : ℕ) : ∑ k ∈ (Icc 1 n).filter (fun k => min k (n + 1 - k) ≤ K), heat (latFreq L n k) (a k) (b k) (p k) (q k) t +
    ∑ k ∈ (Icc 1 n).filter (fun k => K < min k (n + 1 - k)), heat (latFreq L n k) (a k) (b k) (p k) (q k) t =
      ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t := by
  simpa only [not_le] using Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun k => min k (n + 1 - k) ≤ K) fun k => heat (latFreq L n k) (a k) (b k) (p k) (q k) t

end uniform

/-- **The heat of one mode from below**: at every time `t > 0`, from some `k₀` on, the mode `k ≤ (n+1)/2` has heat at least `δ/k`, with one `δ` and one `k₀` for all numbers of points.
This is the inner step of `heat_ge_log` (`HeatLattice.lean`), stated on its own. -/
theorem heat_mode_ge {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) : ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q →
    ∀ k : ℕ, k₀ < k → 2 * k ≤ n + 1 → δ * (1 / (k : ℝ)) ≤ heat (latFreq L n k) (a k) (b k) (p k) (q k) t := by
  have he : 0 < Real.exp t - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 ht)
  have he' : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  set Ω := max (Real.exp t) ((1 + 3 * t * Real.exp (2 * t)) / (Real.exp t - 1)) with hΩ
  refine ⟨3 * (1 - Real.exp (-t)) ^ 2 / 256 * (L / (2 * Real.pi)) * Real.exp t, by have := Real.pi_pos; positivity, ⌈Ω * L / 4⌉₊ + 1, by omega,
    fun n a b p q H k c1 c2 => ?_⟩
  have c3 : 1 ≤ k := by omega
  have c4 : k ≤ n := by omega
  have hω := latFreq_pos hL c3 c4
  have d1 : Ω ≤ latFreq L n k := by
    refine le_trans ?_ (latFreq_ge hL c2)
    have e1 := Nat.le_ceil (Ω * L / 4)
    have e2 : (⌈Ω * L / 4⌉₊ : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈Ω * L / 4⌉₊ ≤ k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith
  have d2 : 1 ≤ freq (latFreq L n k) t := by
    have := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans d1) (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have d3 : 1 + 3 * t * Real.exp (2 * t) ≤ latFreq L n k * (Real.exp t - 1) := (div_le_iff₀ he).1 ((le_max_right _ _).trans d1)
  refine le_trans ?_ (heat_lower hω (H k (Finset.mem_Icc.2 ⟨c3, c4⟩)) ht.le d2 d3)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast c3
  have d4 : freq (latFreq L n k) t ≤ 2 * Real.pi * k / L * Real.exp (-t) := mul_le_mul_of_nonneg_right (latFreq_le hL) (Real.exp_pos _).le
  have hW := freq_pos hω t
  calc _ = 3 * (1 - Real.exp (-t)) ^ 2 / (256 * (2 * Real.pi * k / L * Real.exp (-t))) := by
        have := Real.pi_pos.ne'
        have h2 := (Real.exp_pos t).ne'
        rw [Real.exp_neg]; field_simp
    _ ≤ _ := by gcongr

/-- **The heat that grows is in the short waves**: at every time `t > 0` there are `δ > 0` and `K₀` such that for **every** `K ≥ 1` and every `n` the modes farther than `K` from `0` and from
`n + 1` carry at least `δ log ((n+1)/K) − K₀`. The numbers `δ`, `K₀` do not depend on `K`. -/
theorem heat_short {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) : ∃ δ K₀ : ℝ, 0 < δ ∧ ∀ K : ℕ, 1 ≤ K → ∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q →
    δ * Real.log (((n : ℝ) + 1) / K) - K₀ ≤ ∑ k ∈ (Icc 1 n).filter (fun k => K < min k (n + 1 - k)), heat (latFreq L n k) (a k) (b k) (p k) (q k) t := by
  obtain ⟨δ, hδ, k₀, hk₀, h⟩ := heat_mode_ge hL ht
  refine ⟨δ, δ * (1 + Real.log k₀ + Real.log 2), hδ, fun K hK n a b p q H => ?_⟩
  set m := (n + 1) / 2 with hm
  set k₁ := max k₀ K with hk₁
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have h1 : ∑ k ∈ Finset.Ioc k₁ m, δ * (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Ioc k₁ m, heat (latFreq L n k) (a k) (b k) (p k) (q k) t :=
    Finset.sum_le_sum fun k hk => by rw [Finset.mem_Ioc] at hk; exact h n a b p q H k (by omega) (by omega)
  have h2 : ∑ k ∈ Finset.Ioc k₁ m, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤
      ∑ k ∈ (Icc 1 n).filter (fun k => K < min k (n + 1 - k)), heat (latFreq L n k) (a k) (b k) (p k) (q k) t :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun k hk _ => heat_nonneg hL H (Finset.mem_filter.1 hk).1
  refine le_trans ?_ (h1.trans h2)
  rw [← Finset.mul_sum]
  have h3 : Real.log (((n : ℝ) + 1) / K) - (1 + Real.log k₀ + Real.log 2) ≤ ∑ k ∈ Finset.Ioc k₁ m, 1 / (k : ℝ) := by
    have e1 := le_sum_inv m
    have e2 := sum_inv_le k₁
    have e3 : Real.log ((n : ℝ) + 1) - Real.log 2 ≤ Real.log ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) two_ne_zero]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ two_pos]
      have : n + 1 ≤ (m + 1) * 2 := by omega
      exact_mod_cast this
    have e4 : ∑ k ∈ Icc 1 m, 1 / (k : ℝ) ≤ ∑ k ∈ Icc 1 k₁, 1 / (k : ℝ) + ∑ k ∈ Finset.Ioc k₁ m, 1 / (k : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; rw [Finset.mem_Icc] at hk; omega) fun k _ _ => by positivity
    have e5 : Real.log k₁ ≤ Real.log k₀ + Real.log K := by
      rw [← Real.log_mul hk0.ne' hK0.ne']
      have c0 : 0 < k₁ := by omega
      have c1 : k₁ ≤ k₀ * K := max_le (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
      exact Real.log_le_log (by exact_mod_cast c0) (by exact_mod_cast c1)
    rw [Real.log_div (by positivity) hK0.ne']
    linarith
  have := mul_le_mul_of_nonneg_left h3 hδ.le
  linarith

/-! ## 3. A smeared field and a single point -/

section fields

variable {L : ℝ} (hL : 0 < L) {n : ℕ} {a b p q : ℕ → ℝ → ℝ} (H : LatModes L n a b p q) {t : ℝ} (ht : 0 ≤ t)

include hL in
theorem latFreq_le_dist {k : ℕ} (hk : k ∈ Icc 1 n) : latFreq L n k ≤ 2 * Real.pi / L * ((min k (n + 1 - k) : ℕ) : ℝ) := by
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
  rcases min_choice k (n + 1 - k) with h | h
  · rw [h]; exact (latFreq_le hL).trans (le_of_eq (by ring))
  · rw [h, ← latFreq_symm (by omega : k ≤ n + 1)]
    exact (latFreq_le hL).trans (le_of_eq (by ring))

include hL H ht

/-- **The mean square velocity of a smeared field**, with the weight of the wave number on the circle, `min k (n+1−k)`, in the place of the `k` of `smeared_speed` (`HeatLattice.lean`). -/
theorem smeared_speed_dist (c : ℕ → ℝ) : ∑ k ∈ Icc 1 n, c k ^ 2 * (p k t ^ 2 + q k t ^ 2) ≤
    2 * Real.pi / L * ∑ k ∈ Icc 1 n, ((min k (n + 1 - k) : ℕ) : ℝ) * c k ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hω := latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  have h := (mode_velocity hω (H k hk) ht).trans (latFreq_le_dist hL hk)
  calc c k ^ 2 * (p k t ^ 2 + q k t ^ 2) ≤ c k ^ 2 * (2 * Real.pi / L * ((min k (n + 1 - k) : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

omit hL H ht in
/-- **The variance of a mode is of the size `1/ω` at every time**: at least `1/(4ω)`, at most `e^{2t}/ω`. -/
theorem mode_spread {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q) {t : ℝ} (ht : 0 ≤ t) :
    1 / (4 * ω) ≤ a t ^ 2 + b t ^ 2 ∧ a t ^ 2 + b t ^ 2 ≤ Real.exp (2 * t) / ω := by
  have h1 := uncertainty hω H t
  have h2 := mode_velocity hω H ht
  have h3 : (p t ^ 2 + q t ^ 2 + freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / 2 ≤ ω / 2 := en_le hω H ht
  rw [var] at h1
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (drift a b p q t), mul_le_mul_of_nonneg_left h2 (show 0 ≤ a t ^ 2 + b t ^ 2 by positivity)]
  · have h4 : freq ω t ^ 2 * (a t ^ 2 + b t ^ 2) ≤ ω := by nlinarith [sq_nonneg (p t), sq_nonneg (q t)]
    have h5 : freq ω t ^ 2 * Real.exp (2 * t) = ω ^ 2 := by
      rw [freq, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; simp
    rw [le_div_iff₀ hω]
    have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (2 * t)).le
    have h7 : ω * ((a t ^ 2 + b t ^ 2) * ω) ≤ ω * Real.exp (2 * t) := by linear_combination h6 - (a t ^ 2 + b t ^ 2) * h5
    exact le_of_mul_le_mul_left h7 hω

/-- The variance of the mode `k` is at most a multiple of one over its wave number. -/
theorem spread_dist {k : ℕ} (hk : k ∈ Icc 1 n) : ∃ m : ℕ, 1 ≤ m ∧ (m = k ∨ m = n + 1 - k) ∧ a k t ^ 2 + b k t ^ 2 ≤ L * Real.exp (2 * t) / 4 * (1 / (m : ℝ)) := by
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
  obtain ⟨m, m1, m2, m3⟩ := latFreq_ge' hL k1 k2
  have hm : (0 : ℝ) < m := by exact_mod_cast m1
  refine ⟨m, m1, m2, (mode_spread (latFreq_pos hL k1 k2) (H k hk) ht).2.trans ?_⟩
  calc Real.exp (2 * t) / latFreq L n k ≤ Real.exp (2 * t) / (4 / L * m) := by gcongr
    _ = _ := by field_simp

/-- **The sum of the variances of all modes grows like `log n`, from both sides**: the variance at a point of the circle, but for the factor `ħZ/L` and the constant mode. -/
theorem point_spread : L / (8 * Real.pi) * Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Icc 1 n, (a k t ^ 2 + b k t ^ 2) ∧
    ∑ k ∈ Icc 1 n, (a k t ^ 2 + b k t ^ 2) ≤ L * Real.exp (2 * t) / 2 * (1 + Real.log ((n : ℝ) + 1)) := by
  have hπ := Real.pi_pos
  constructor
  · refine (mul_le_mul_of_nonneg_left (le_sum_inv n) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    have hω := latFreq_pos hL k1 k2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast k1
    refine le_trans ?_ (mode_spread hω (H k hk) ht).1
    calc L / (8 * Real.pi) * (1 / (k : ℝ)) = 1 / (4 * (2 * Real.pi * k / L)) := by field_simp; norm_num
      _ ≤ _ := by have := latFreq_le hL (n := n) (k := k); gcongr
  · refine (sum_dist (g := fun m => L * Real.exp (2 * t) / 4 * (1 / (m : ℝ))) (fun m => by positivity) fun k hk => spread_dist hL H ht hk).trans ?_
    rw [← Finset.mul_sum]
    have h3 : Real.log n ≤ Real.log ((n : ℝ) + 1) := by
      rcases n.eq_zero_or_pos with h | h
      · rw [h]; simp
      · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
    have h0 : 0 ≤ L * Real.exp (2 * t) / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ((sum_inv_le n).trans (add_le_add_right h3 1)) h0]

/-- The variance of a smeared field is bounded by the same weights. -/
theorem smeared_spread (c : ℕ → ℝ) : ∑ k ∈ Icc 1 n, c k ^ 2 * (a k t ^ 2 + b k t ^ 2) ≤
    L * Real.exp (2 * t) / 4 * ∑ k ∈ Icc 1 n, ((min k (n + 1 - k) : ℕ) : ℝ) * c k ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨m, m1, -, m3⟩ := spread_dist hL H ht hk
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
  have h1 : (1 : ℝ) ≤ ((min k (n + 1 - k) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ min k (n + 1 - k))
  have h2 : 1 / (m : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast m1
    rw [div_le_one (by linarith)]; exact this
  have h0 : 0 ≤ L * Real.exp (2 * t) / 4 := by positivity
  have h3 : a k t ^ 2 + b k t ^ 2 ≤ L * Real.exp (2 * t) / 4 := m3.trans (mul_le_of_le_one_right h0 h2)
  calc c k ^ 2 * (a k t ^ 2 + b k t ^ 2) ≤ c k ^ 2 * (L * Real.exp (2 * t) / 4) := by gcongr
    _ ≤ ((min k (n + 1 - k) : ℕ) : ℝ) * (c k ^ 2 * (L * Real.exp (2 * t) / 4)) := le_mul_of_one_le_left (by positivity) h1
    _ = _ := by ring

end fields

/-- **Why the weight had to be changed**: for the one mode `k = n`, which is a wave of number `1` on the circle, the weight of `smeared_speed` is `n` and that of `smeared_speed_dist` is `1`. -/
theorem weight_compare {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ Icc 1 n, (k : ℝ) * (if k = n then (1 : ℝ) else 0) ^ 2 = n ∧
    ∑ k ∈ Icc 1 n, ((min k (n + 1 - k) : ℕ) : ℝ) * (if k = n then (1 : ℝ) else 0) ^ 2 = 1 := by
  have hm : n ∈ Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
  have h1 : min n (n + 1 - n) = 1 := by omega
  constructor
  · rw [Finset.sum_eq_single_of_mem n hm fun k _ hk => by simp [hk]]; simp
  · rw [Finset.sum_eq_single_of_mem n hm fun k _ hk => by simp [hk], h1]; simp

/-! ## 4. Where the factor `ħZ` comes from -/

/-- **The rate times the energy of the linear lattice has no `ħZ`.** Put a line in the place of the table, and `φ_j = s x_j`, `P_j = y_j/s` with `s = √(ħZ(n+1)/L)`. Then the rate of the Gowdy
lattice times `∑ P_j² + eps ∑ (φ_{j+1} − φ_j)²` is `½ ∑ y_j² + ½ ∑ (e^{−τ} slope_j x)²`. -/
theorem linear_units {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (τ : ℝ) (x y : Fin (n + 1) → ℝ) :
    rate L (gRen Z ħ) (cCl ħ) n τ * (∑ j, (y j / √(ħ * Z ħ n * ((n : ℝ) + 1) / L)) ^ 2 +
      eps (gRen Z ħ) n τ * ∑ j, (√(ħ * Z ħ n * ((n : ℝ) + 1) / L) * x (finRotate (n + 1) j) - √(ħ * Z ħ n * ((n : ℝ) + 1) / L) * x j) ^ 2) =
    (∑ j, y j ^ 2) / 2 + (∑ j, (Real.exp (-τ) * slopeAt L x j) ^ 2) / 2 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [gRen_rate n hn hL, gRen_eps n hn.le]
  generalize ħ * Z ħ n = z at hn ⊢
  have hs : √(z * ((n : ℝ) + 1) / L) ^ 2 = z * ((n : ℝ) + 1) / L := Real.sq_sqrt (by positivity)
  have he : Real.exp (-2 * τ) = Real.exp (-τ) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : ∀ j, (y j / √(z * ((n : ℝ) + 1) / L)) ^ 2 = L / (z * ((n : ℝ) + 1)) * y j ^ 2 := fun j => by
    rw [div_pow, hs]; field_simp
  have h2 : ∀ j, (√(z * ((n : ℝ) + 1) / L) * x (finRotate (n + 1) j) - √(z * ((n : ℝ) + 1) / L) * x j) ^ 2 =
      z * ((n : ℝ) + 1) / L * (x (finRotate (n + 1) j) - x j) ^ 2 := fun j => by rw [← mul_sub, mul_pow, hs]
  have h3 : ∀ j, (Real.exp (-τ) * slopeAt L x j) ^ 2 = Real.exp (-τ) ^ 2 * (((n : ℝ) + 1) / L) ^ 2 * (x (finRotate (n + 1) j) - x j) ^ 2 := fun j => by
    rw [slopeAt]; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_congr rfl fun j _ => h3 j, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, he]
  field_simp

/-- **A smeared field of slope `C` carries `√(ħZ)`**: for the values `φ_i = s x_i` of the units of `linear_units`, with the weights `wgt` of the smearing (`TimesPhase.lean`). -/
theorem smear_units {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (C : ℝ) (h : ManyPoints.Test L) (x : Fin (n + 1) → ℝ) :
    ∑ i, wgt L n h i * (C * (√(ħ * Z ħ n * ((n : ℝ) + 1) / L) * x i)) =
      C * √(ħ * Z ħ n) * ∑ i : Fin (n + 1), √(L / ((n : ℝ) + 1)) * h.1 (i * (L / (n + 1))) * x i := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : L / ((n : ℝ) + 1) * √(ħ * Z ħ n * ((n : ℝ) + 1) / L) = √(ħ * Z ħ n) * √(L / ((n : ℝ) + 1)) := by
    have e1 : ħ * Z ħ n * ((n : ℝ) + 1) / L = ħ * Z ħ n * (√(L / ((n : ℝ) + 1)))⁻¹ ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
    have h0 : 0 < √(L / ((n : ℝ) + 1)) := Real.sqrt_pos.2 (by positivity)
    rw [e1, Real.sqrt_mul hn.le, Real.sqrt_sq (by positivity)]
    nth_rewrite 1 [← Real.sq_sqrt (show 0 ≤ L / ((n : ℝ) + 1) by positivity)]
    field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wgt]
  linear_combination (h.1 (i * (L / (n + 1))) * C * x i) * h1

/-! ## 5. The logarithmic point -/

/-- At the logarithmic point the inequality of the floor holds for `ℓ n = 1 + log (n + 1)`. -/
theorem zLog_floor {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : min 1 ħ ≤ ħ * zLog ħ n * (1 + Real.log ((n : ℝ) + 1)) := by
  have hx := log_nonneg' n
  rw [zLog, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases le_total ħ 1 with h | h
  · rw [min_eq_right h]; nlinarith [mul_nonneg hħ.le hx]
  · rw [min_eq_left h]; nlinarith [mul_nonneg hħ.le hx]

/-- What a sum that grows like `log n` becomes at the logarithmic point. -/
theorem zLog_grow {ħ : ℝ} (hħ : 0 < ħ) {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℝ, δ * Real.log ((n : ℝ) + 1) - D ≤ S → δ / 2 ≤ ħ * zLog ħ n * S := by
  filter_upwards [tendsto_log_succ.eventually_ge_atTop (2 * D / δ + 1 / ħ)] with n hn S hS
  have hx := log_nonneg' n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (mul_pos hħ (zLog_pos hħ n)).le)
  set x := Real.log ((n : ℝ) + 1)
  rw [zLog, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : δ * ħ * (2 * D / δ + 1 / ħ) = 2 * D * ħ + δ := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hn (mul_pos hδ hħ).le
  rw [h1] at h2
  nlinarith

/-- What a bounded quantity becomes at a renormalisation that tends to `0`. -/
theorem factor_dead {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hZ : Tendsto (fun n => Z ħ n) atTop (𝓝 0)) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : ℝ, |S| ≤ M → |ħ * Z ħ n * S| ≤ ε := by
  have h : Tendsto (fun n => |ħ * Z ħ n| * M) atTop (𝓝 0) := by simpa using ((hZ.const_mul ħ).abs).mul_const M
  filter_upwards [h.eventually_le_const hε] with n hn S hS
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hS (abs_nonneg _)).trans hn

/-- **At the logarithmic point the heat that survives is in the short waves**: there is one `c > 0` such that for every `K ≥ 1`, for all large `n`, `ħ zLog` times the heat of the modes beyond `K` is at
least `c`; `ħ zLog` times the whole heat is at most `(1 + ħ) L e^{2t}/4` for every `n`; and `ħ zLog` times the heat of the modes up to `K` tends to `0`, uniformly in the solution. -/
theorem zLog_heat_linear {ħ L t : ℝ} (hħ : 0 < ħ) (hL : 0 < L) (ht : 0 < t) : ∃ c : ℝ, 0 < c ∧
    (∀ K : ℕ, 1 ≤ K → ∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
      c ≤ ħ * zLog ħ n * ∑ k ∈ (Icc 1 n).filter (fun k => K < min k (n + 1 - k)), heat (latFreq L n k) (a k) (b k) (p k) (q k) t) ∧
    (∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q →
      ħ * zLog ħ n * ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ (1 + ħ) * (L * Real.exp (2 * t) / 4)) ∧
    (∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
      |ħ * zLog ħ n * ∑ k ∈ (Icc 1 n).filter (fun k => min k (n + 1 - k) ≤ K), heat (latFreq L n k) (a k) (b k) (p k) (q k) t| ≤ ε) := by
  obtain ⟨δ, K₀, hδ, h⟩ := heat_short hL ht
  refine ⟨δ / 2, by positivity, fun K hK => ?_, fun n a b p q H => ?_, fun K ε hε => ?_⟩
  · filter_upwards [zLog_grow hħ hδ (δ * Real.log K + K₀)] with n hn a b p q H
    refine hn _ (le_trans (le_of_eq ?_) (h K hK n a b p q H))
    rw [Real.log_div (by positivity) (by positivity)]; ring
  · have h1 := mul_le_mul_of_nonneg_left (heat_le_log hL H ht.le) (mul_pos hħ (zLog_pos hħ n)).le
    have h2 := mul_le_mul_of_nonneg_right (zLog_heat hħ n) (show 0 ≤ L * Real.exp (2 * t) / 4 by positivity)
    linarith
  · filter_upwards [factor_dead (ħ := ħ) (zLog_window ħ hħ).1 (L * Real.exp (2 * t) / 4 * (1 + Real.log K)) hε] with n hn a b p q H
    refine hn _ ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun k hk => heat_nonneg hL H (Finset.mem_filter.1 hk).1)]
    exact heat_long hL H ht.le K

/-- **At the logarithmic point the sum of the variances of the modes, times `ħ zLog/L`, is between two positive numbers** for all large `n`. That this sum is the variance at one point is an identification made in
words (the file's header, item 1). -/
theorem zLog_point {ħ L t : ℝ} (hħ : 0 < ħ) (hL : 0 < L) (ht : 0 ≤ t) : ∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
    1 / (16 * Real.pi) ≤ ħ * zLog ħ n / L * ∑ k ∈ Icc 1 n, (a k t ^ 2 + b k t ^ 2) ∧
    ħ * zLog ħ n / L * ∑ k ∈ Icc 1 n, (a k t ^ 2 + b k t ^ 2) ≤ (1 + ħ) * Real.exp (2 * t) / 2 := by
  have hπ := Real.pi_pos
  filter_upwards [zLog_grow hħ (show 0 < L / (8 * Real.pi) by positivity) 0] with n hn a b p q H
  obtain ⟨h1, h2⟩ := point_spread hL H ht
  constructor
  · have h3 := hn _ ((sub_zero _).le.trans h1)
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    refine le_trans (le_of_eq ?_) h3
    field_simp; norm_num
  · have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hħ (zLog_pos hħ n)).le
    have h4 := mul_le_mul_of_nonneg_right (zLog_heat hħ n) (show 0 ≤ L * Real.exp (2 * t) / 2 by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    linarith

/-- **Where `Z → 0` a field smeared with bounded weights is still and sharp**: for weights with `∑ min k (n+1−k) c_k² ≤ B`, `ħZ` times the mean square velocity and `ħZ` times the variance tend to `0`, uniformly in
the weights with the one bound `B` and in the solution. -/
theorem smeared_dead {Z : ℝ → ℕ → ℝ} {ħ L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hZ : Tendsto (fun n => Z ħ n) atTop (𝓝 0)) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : ℕ → ℝ) (a b p q : ℕ → ℝ → ℝ), ∑ k ∈ Icc 1 n, ((min k (n + 1 - k) : ℕ) : ℝ) * c k ^ 2 ≤ B → LatModes L n a b p q →
      |ħ * Z ħ n * ∑ k ∈ Icc 1 n, c k ^ 2 * (p k t ^ 2 + q k t ^ 2)| ≤ ε ∧ |ħ * Z ħ n * ∑ k ∈ Icc 1 n, c k ^ 2 * (a k t ^ 2 + b k t ^ 2)| ≤ ε := by
  have hπ := Real.pi_pos
  filter_upwards [factor_dead hZ (2 * Real.pi / L * B) hε, factor_dead hZ (L * Real.exp (2 * t) / 4 * B) hε] with n h1 h2 c a b p q hc H
  refine ⟨h1 _ ?_, h2 _ ?_⟩
  · rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)]
    exact (smeared_speed_dist hL H ht c).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  · rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)]
    exact (smeared_spread hL H ht c).trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- `smeared_dead` as two limits, for a family of weights and of solutions. -/
theorem smeared_dead_tendsto {Z : ℝ → ℕ → ℝ} {ħ L t B : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hZ : Tendsto (fun n => Z ħ n) atTop (𝓝 0)) {c : ℕ → ℕ → ℝ}
    (hc : ∀ n, ∑ k ∈ Icc 1 n, ((min k (n + 1 - k) : ℕ) : ℝ) * c n k ^ 2 ≤ B) {a b p q : ℕ → ℕ → ℝ → ℝ} (H : ∀ n, LatModes L n (a n) (b n) (p n) (q n)) :
    Tendsto (fun n => ħ * Z ħ n * ∑ k ∈ Icc 1 n, c n k ^ 2 * (p n k t ^ 2 + q n k t ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => ħ * Z ħ n * ∑ k ∈ Icc 1 n, c n k ^ 2 * (a n k t ^ 2 + b n k t ^ 2)) atTop (𝓝 0) := by
  constructor <;> refine Metric.tendsto_nhds.2 fun ε hε => ?_ <;>
    filter_upwards [smeared_dead (ħ := ħ) hL ht hZ B (half_pos hε)] with n hn <;>
    obtain ⟨h1, h2⟩ := hn (c n) _ _ _ _ (hc n) (H n) <;> rw [Real.dist_eq, sub_zero] <;> linarith

/-- **The logarithmic point of the linear lattice.** For `ħ, L, t > 0` there is one `c > 0` with:
1. the inequality of the floor holds for `ℓ n = 1 + log (n+1)`, a size the whole heat does not exceed but for a constant: `c ≤ ħ zLog (1 + log (n+1))` and `ħ zLog · heat ≤ (1 + ħ) L e^{2t}/4`, for every `n`;
2. for every `K ≥ 1` and all large `n` the modes beyond `K` alone have `ħ zLog · heat ≥ c`;
3. for every `K` the modes up to `K` have `ħ zLog · heat → 0`;
4. the sum of the variances of the modes, times `ħ zLog/L`, is between `c` and `(1 + ħ) e^{2t}/2` for all large `n`;
5. for every bound `B`, all weights with `∑ min k (n+1−k) c_k² ≤ B` have `ħ zLog` times the mean square velocity, and `ħ zLog` times the variance, tending to `0`, uniformly. -/
theorem log_point {ħ L t : ℝ} (hħ : 0 < ħ) (hL : 0 < L) (ht : 0 < t) : ∃ c : ℝ, 0 < c ∧
    (∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q → c ≤ ħ * zLog ħ n * (1 + Real.log ((n : ℝ) + 1)) ∧
      ħ * zLog ħ n * ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ (1 + ħ) * (L * Real.exp (2 * t) / 4)) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
      c ≤ ħ * zLog ħ n * ∑ k ∈ (Icc 1 n).filter (fun k => K < min k (n + 1 - k)), heat (latFreq L n k) (a k) (b k) (p k) (q k) t) ∧
    (∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
      |ħ * zLog ħ n * ∑ k ∈ (Icc 1 n).filter (fun k => min k (n + 1 - k) ≤ K), heat (latFreq L n k) (a k) (b k) (p k) (q k) t| ≤ ε) ∧
    (∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
      c ≤ ħ * zLog ħ n / L * ∑ k ∈ Icc 1 n, (a k t ^ 2 + b k t ^ 2) ∧ ħ * zLog ħ n / L * ∑ k ∈ Icc 1 n, (a k t ^ 2 + b k t ^ 2) ≤ (1 + ħ) * Real.exp (2 * t) / 2) ∧
    (∀ B ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ → ℝ) (a b p q : ℕ → ℝ → ℝ), ∑ k ∈ Icc 1 n, ((min k (n + 1 - k) : ℕ) : ℝ) * w k ^ 2 ≤ B → LatModes L n a b p q →
      |ħ * zLog ħ n * ∑ k ∈ Icc 1 n, w k ^ 2 * (p k t ^ 2 + q k t ^ 2)| ≤ ε ∧ |ħ * zLog ħ n * ∑ k ∈ Icc 1 n, w k ^ 2 * (a k t ^ 2 + b k t ^ 2)| ≤ ε) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := zLog_heat_linear hħ hL ht
  have hπ := Real.pi_pos
  have l1 : min c (min (min 1 ħ) (1 / (16 * Real.pi))) ≤ c := min_le_left _ _
  have l2 : min c (min (min 1 ħ) (1 / (16 * Real.pi))) ≤ min 1 ħ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : min c (min (min 1 ħ) (1 / (16 * Real.pi))) ≤ 1 / (16 * Real.pi) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min c (min (min 1 ħ) (1 / (16 * Real.pi))), lt_min hc (lt_min (lt_min one_pos hħ) (by positivity)),
    fun n a b p q H => ⟨l2.trans (zLog_floor hħ n), h2 n a b p q H⟩, fun K hK => ?_, h3, ?_, fun B ε hε => smeared_dead hL ht.le (zLog_window ħ hħ).1 B hε⟩
  · filter_upwards [h1 K hK] with n hn a b p q H using l1.trans (hn a b p q H)
  · filter_upwards [zLog_point hħ hL ht.le] with n hn a b p q H using ⟨l3.trans (hn a b p q H).1, (hn a b p q H).2⟩

/-- **Where `Z → 0` the heat of the long waves, times `ħZ`, tends to `0`**, for every `K`. (Proved by the module's checker.) -/
theorem long_dead {Z : ℝ → ℕ → ℝ} {ħ L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hZ : Tendsto (fun n => Z ħ n) atTop (𝓝 0)) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b p q : ℕ → ℝ → ℝ, LatModes L n a b p q →
      |ħ * Z ħ n * ∑ k ∈ (Icc 1 n).filter (fun k => min k (n + 1 - k) ≤ K), heat (latFreq L n k) (a k) (b k) (p k) (q k) t| ≤ ε := by
  filter_upwards [factor_dead hZ (L * Real.exp (2 * t) / 4 * (1 + Real.log K)) hε] with n hn a b p q H
  refine hn _ ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun k hk => heat_nonneg hL H (Finset.mem_filter.1 hk).1)]
  exact heat_long hL H ht K

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.heat_dist_le
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_long
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_short_le
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_mode_ge
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_short
#print axioms RH.GravityLaw.RootIILimit.Heat.smeared_speed_dist
#print axioms RH.GravityLaw.RootIILimit.Heat.mode_spread
#print axioms RH.GravityLaw.RootIILimit.Heat.point_spread
#print axioms RH.GravityLaw.RootIILimit.Heat.smeared_spread
#print axioms RH.GravityLaw.RootIILimit.Heat.linear_units
#print axioms RH.GravityLaw.RootIILimit.Heat.smear_units
#print axioms RH.GravityLaw.RootIILimit.Heat.zLog_heat_linear
#print axioms RH.GravityLaw.RootIILimit.Heat.zLog_point
#print axioms RH.GravityLaw.RootIILimit.Heat.smeared_dead
#print axioms RH.GravityLaw.RootIILimit.Heat.smeared_dead_tendsto
#print axioms RH.GravityLaw.RootIILimit.Heat.log_point
#print axioms RH.GravityLaw.RootIILimit.Heat.long_dead
