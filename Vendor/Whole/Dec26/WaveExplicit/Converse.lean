import Vendor.Whole.Dec26.WaveExplicit.Riesz

/-!
# The prime-sum door is the zeros input: `WaveZerosOnLine ↔ WavePrimeSum` for every odd Hecke wave (2026-12-26)

The tree's door `RH.WavePrimeDoor.waveZerosOnLine_of_primeSum` (`Vendor/Whole/Dec24/WavePrimeDoor/Door.lean`) gives the zeros
input `WaveZerosOnLine` from `WavePrimeSum lam` for every wave: `Σ_{n ≤ x} Λ_ψ(n) = O(x^{½+ε})` for every `ε > 0`. Here is
the converse, wave by wave:

* **`psi1W_succ_sub`**: `ψ₁(N + 1) − ψ₁(N) = Σ_{k ≤ N} a(k)` exactly, for the Riesz mean `ψ₁(y) = Σ_{n ≤ y} a(n)(y − n)`;
* **`primeSum_bound`**: under `OnLine ψ`, `‖Σ_{k ≤ N} Λ_ψ(k)‖ ≤ C √N log² N` for `N ≥ 2` (`riesz_error_W` at `x = N`, `h = 1`);
  `primeSum_bound_real`: the same for real `x ≥ 2`;
* **`wavePrimeSum_of_zeros`**: `OnLine ψ` gives `WavePrimeSum lam`; **`onLine_iff_primeSum`**: for one wave, its zeros on the line
  and its prime sum are equivalent (the door's half is `RH.WavePrimeDoor.zeros_on_line_of_primeSum`);
* **`wavePrimeSum_of_zerosOnLine`**, **`waveZerosOnLine_iff_primeSum`**: `WaveZerosOnLine ↔ ∀ waves, WavePrimeSum lam`.

No Ramanujan hypothesis: the only bound on the Satake parameters used is `|α_p|, |β_p| ≤ √p`
(`RH.ColeyProblems.ramanujanExponent_half`, in `Lower.lean`).

Used by name: `WavePrimeSum`, `waveZerosOnLine_of_primeSum`, `zeros_on_line_of_primeSum`, `satakeVM`
(`WavePrimeDoor/`); `WaveZerosOnLine` (`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/Zeros.lean`); `riesz_error_W`, `satakeVM_bw`,
`OnLine` (this folder).

**Triviality check.** The two sides of `waveZerosOnLine_iff_primeSum` are different statements, one about the zeros of the
completed `L`-functions, one about sums over prime powers; neither is proved or refuted in the tree, and `HeckeWave` has
instances (`RH.BilliardBound.exists_hecke_wave`), so neither is vacuous. The forward direction is the explicit formula of
`Riesz.lean`, not an unfolding of definitions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveExplicit

open RH.BilliardBound RH.WavePrimeDoor RH.GravityLaw.WaveRamanujan Complex Filter Asymptotics

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The step of the Riesz mean at an integer is the partial sum**: `ψ₁(N + 1) − ψ₁(N) = Σ_{k ≤ N} a(k)`. -/
theorem psi1W_succ_sub (a : ℕ → ℂ) (N : ℕ) :
    psi1W a ((N : ℝ) + 1) - psi1W a N = ∑ k ∈ Finset.Icc 1 N, a k := by
  have hf1 : ⌊(N : ℝ) + 1⌋₊ = N + 1 := by
    rw [show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hf0 : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  unfold psi1W
  rw [hf1, hf0, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have hlast : a (N + 1) * ((((N : ℝ) + 1 : ℝ) : ℂ) - ((N + 1 : ℕ) : ℂ)) = 0 := by
    push_cast; ring
  rw [hlast, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- **The prime sum under the zeros input**: `‖Σ_{k ≤ N} Λ_ψ(k)‖ ≤ C √N log² N` for `N ≥ 2`. -/
theorem primeSum_bound (h : HeckeWave ψ s lam) (hz : OnLine ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    ‖∑ k ∈ Finset.Icc 1 N, satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) k‖ ≤
      C * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨C, hC, hR⟩ := riesz_error_W h hz
  refine ⟨20 * C, by positivity, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hb := hR N 1 hN2 one_pos (by linarith)
  rw [psi1W_succ_sub, satakeVM_bw h] at hb
  -- the four terms, each `≤ c √N log² N`
  have hlog2 : (1 : ℝ) / 3 ≤ Real.log N ^ 2 := by
    have h1 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    have h2 := Real.log_two_gt_d9
    nlinarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hsq1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by linarith)
  have hsqN : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt N := by
    rw [show (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow hN0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogN10 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hX := Real.sqrt_nonneg (N : ℝ)
  have t1 : 1 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ^ 2 ≤ 8 * (Real.sqrt N * Real.log N ^ 2) := by
    have := pow_le_pow_left₀ hlogN10 hlogN1 2
    calc 1 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ^ 2
        ≤ (2 * Real.sqrt N) * (2 * Real.log N) ^ 2 := by
          rw [one_mul]; exact mul_le_mul hsqN this (by positivity) (by positivity)
      _ = 8 * (Real.sqrt N * Real.log N ^ 2) := by ring
  have t2 : Real.sqrt 1 * ((N : ℝ) + 1) ^ (3 / 8 : ℝ) ≤ 6 * (Real.sqrt N * Real.log N ^ 2) := by
    have h1 : ((N : ℝ) + 1) ^ (3 / 8 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.sqrt_one, one_mul]
    nlinarith
  have t3 : (1 : ℝ) + 1 ≤ 6 * (Real.sqrt N * Real.log N ^ 2) := by nlinarith
  have hN1 : ((N : ℝ) + 1) = (N : ℝ) + 1 := rfl
  calc ‖∑ k ∈ Finset.Icc 1 N, satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) k‖
      ≤ C * (1 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ^ 2 +
          Real.sqrt 1 * ((N : ℝ) + 1) ^ (3 / 8 : ℝ) + 1 + 1) := hb
    _ ≤ C * (8 * (Real.sqrt N * Real.log N ^ 2) + 6 * (Real.sqrt N * Real.log N ^ 2) +
          6 * (Real.sqrt N * Real.log N ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith
    _ = 20 * C * Real.sqrt N * Real.log N ^ 2 := by ring

/-- **The same for real `x ≥ 2`**: `‖Σ_{n ≤ x} Λ_ψ(n)‖ ≤ C √x log² x`. -/
theorem primeSum_bound_real (h : HeckeWave ψ s lam) (hz : OnLine ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ‖∑ k ∈ Finset.Icc 1 ⌊x⌋₊, satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) k‖ ≤
      C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, hC, hB⟩ := primeSum_bound h hz
  refine ⟨C, hC, fun x hx => ?_⟩
  have hN : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hl0 : 0 ≤ Real.log ⌊x⌋₊ := Real.log_nonneg (by linarith)
  have hl : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log (by linarith) hNx
  refine (hB _ hN).trans ?_
  have h1 : Real.sqrt ⌊x⌋₊ ≤ Real.sqrt x := Real.sqrt_le_sqrt hNx
  have h2 : Real.log ⌊x⌋₊ ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hl0 hl 2
  calc C * Real.sqrt ⌊x⌋₊ * Real.log ⌊x⌋₊ ^ 2 = C * (Real.sqrt ⌊x⌋₊ * Real.log ⌊x⌋₊ ^ 2) := by ring
    _ ≤ C * (Real.sqrt x * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)) hC
    _ = C * Real.sqrt x * Real.log x ^ 2 := by ring

/-- **The converse of the prime-sum door, for one wave**: its zeros on the line give `WavePrimeSum lam`. -/
theorem wavePrimeSum_of_zeros (h : HeckeWave ψ s lam) (hz : OnLine ψ) : WavePrimeSum lam := by
  intro ε hε
  obtain ⟨C, hC, hB⟩ := primeSum_bound h hz
  refine IsBigO.of_bound (C * (4 / ε ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog := Real.log_le_rpow_div hn0.le (by positivity : (0 : ℝ) < ε / 2)
  have hlog2 : Real.log n ^ 2 ≤ 4 / ε ^ 2 * (n : ℝ) ^ ε := by
    have h1 := pow_le_pow_left₀ hl0 hlog 2
    have e : ((n : ℝ) ^ (ε / 2) / (ε / 2)) ^ 2 = 4 / ε ^ 2 * (n : ℝ) ^ ε := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      field_simp
      ring_nf
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  have hpow : Real.sqrt n * (n : ℝ) ^ ε = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
  calc ‖∑ k ∈ Finset.Icc 1 n, satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) k‖
      ≤ C * Real.sqrt n * Real.log n ^ 2 := hB n hn
    _ ≤ C * Real.sqrt n * (4 / ε ^ 2 * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = C * (4 / ε ^ 2) * (Real.sqrt n * (n : ℝ) ^ ε) := by ring
    _ = C * (4 / ε ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by rw [hpow]

/-- **For one wave, the zeros on the line and the prime-sum bound are equivalent.** -/
theorem onLine_iff_primeSum (h : HeckeWave ψ s lam) : OnLine ψ ↔ WavePrimeSum lam :=
  ⟨wavePrimeSum_of_zeros h, fun hP w _ _ h0 => zeros_on_line_of_primeSum h hP w h0⟩

/-- **The converse of the prime-sum door**: `WaveZerosOnLine` gives `WavePrimeSum lam` for every odd Hecke wave. -/
theorem wavePrimeSum_of_zerosOnLine :
    WaveZerosOnLine → ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → WavePrimeSum lam :=
  fun hZ ψ s lam h => wavePrimeSum_of_zeros h (hZ ψ s lam h)

/-- **The prime-sum door is the zeros input restated**: `WaveZerosOnLine ↔ ∀ waves, WavePrimeSum lam`. -/
theorem waveZerosOnLine_iff_primeSum :
    WaveZerosOnLine ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → WavePrimeSum lam :=
  ⟨wavePrimeSum_of_zerosOnLine, waveZerosOnLine_of_primeSum⟩

end RH.WaveExplicit

end

#print axioms RH.WaveExplicit.psi1W_succ_sub
#print axioms RH.WaveExplicit.primeSum_bound
#print axioms RH.WaveExplicit.primeSum_bound_real
#print axioms RH.WaveExplicit.wavePrimeSum_of_zeros
#print axioms RH.WaveExplicit.onLine_iff_primeSum
#print axioms RH.WaveExplicit.wavePrimeSum_of_zerosOnLine
#print axioms RH.WaveExplicit.waveZerosOnLine_iff_primeSum
