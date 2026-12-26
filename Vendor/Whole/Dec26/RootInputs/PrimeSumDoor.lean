import Vendor.Whole.Dec24.PrimeLayer.WaveSeam
import Vendor.Whole.Dec25.ColeyProblems.RamanujanBianchi

/-!
# The prime-sum door without Ramanujan: the squares are free, the cubes need the exponent `1/6`

Tom, 2026-12-26: "take the zeros input through the WavePrimeSum door".

The door: `RH.WavePrimeDoor.waveZerosOnLine_of_primeSum` (`Vendor/Whole/Dec24/WavePrimeDoor/Door.lean`) gives the zeros input
`WaveZerosOnLine` from `WavePrimeSum lam` for every wave: `∑_{n ≤ x} Λ_ψ(n) = O(x^{½+ε})`, with `Λ_ψ = satakeVM b` equal to
`(α_p^k + β_p^k) log p` at `p^k`. `RH.PrimeLayer.wavePrimeSum_of_firstLayer` (`Vendor/Whole/Dec24/PrimeLayer/WaveSeam.lean`) splits off
the primes, `WaveFirstLayerSum lam`: `∑_{p ≤ x} (λ_p/√p) log p = O(x^{½+ε})`, but bounds the prime powers with the wave inside the light
cone at every prime, that is with `RamanujanPetersson` for the wave.

Here the prime powers are bounded with less.
* **The squares need nothing.** At `p²` the coefficient is `tpow c 2 = c² − 2`, `c = λ_p/√p`, so the squares up to `x` weigh at most
  `log x (∑_{m ≤ √x} |b(m)|² + 2√x)`, and the Rankin–Selberg series (`HeckeWave.rankin_pole_bound`) bounds `∑_{m ≤ Y} |b(m)|²` by
  `Y^σ ∑ |b(m)|² m^{−σ}` for every `σ > 1` (`sum_sq_le_rpow`).
* **The cubes and higher need the exponent `1/6`.** With `|α_p|, |β_p| ≤ p^θ` each such term is at most `2x^θ log x`, and there are at
  most `x^{1/3} · 2 log x` of them (`card_cube_powers_le`), so they weigh at most `4x^{θ + 1/3} log² x`: `O(x^{½+ε})` when `θ ≤ 1/6`.
* **`nonprime_bound`**, **`wavePrimeSum_of_firstLayer_sixth`**: for every wave with `WaveExponent lam (1/6)`, `WaveFirstLayerSum lam`
  gives `WavePrimeSum lam`. **`waveZerosOnLine_of_firstLayer`**: `RamanujanExponent (1/6)` and the first-layer bound for every wave
  give `WaveZerosOnLine`; **`waveZerosOnLine_of_firstLayer_born`**: the same with `SymPowBorn 3`, the third rung, in the place of
  the exponent.

So the door to the zeros does not need full Ramanujan; it needs the bound on the first layer, and the exponent `1/6` at the cubes. The
tree has the exponent `½` (`RH.ColeyProblems.ramanujanExponent_half`). The first-layer bound is not proved: it is the zeros input
written with primes.

Used by name: `WavePrimeSum`, `satakeVM`, `tpow`, `waveZerosOnLine_of_primeSum` (`WavePrimeDoor/`); `WaveFirstLayerSum`,
`satakeVM_sum_split` (`PrimeLayer/WaveSeam.lean`); `HeckeWave.rankin_pole_bound` (`Dec22/HartnollAdelic/RankinPole.lean`),
`HeckeWave.lam_real`; `RamanujanExponent` (`Dec25/ColeyProblems/RamanujanBianchi.lean`); Mathlib's
`IsPrimePow.minFac_pow_factorization_eq`, `Nat.le_log_of_pow_le`, `Real.log_le_rpow_div`.

**Triviality check.** `WaveExponent lam (1/6)` is not `RamanujanPetersson` for the wave (exponent `0`); it allows Satake parameters
of size `p^{1/6}`. `WaveFirstLayerSum` is not assumed for the prime powers: those are bounded here. Neither hypothesis is proved in the
tree for a level-1 wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open RH.BilliardBound RH.WavePrimeDoor Filter Asymptotics

/-! ## 1. The coefficients at prime powers -/

/-- `tpow (α + β) k = α^k + β^k` when `α β = 1`. -/
theorem tpow_add_eq {α β : ℂ} (h : α * β = 1) : ∀ k, tpow (α + β) k = α ^ k + β ^ k
  | 0 => by norm_num [tpow]
  | 1 => by simp [tpow]
  | k + 2 => by
    rw [show tpow (α + β) (k + 2) = (α + β) * tpow (α + β) (k + 1) - tpow (α + β) k from rfl,
      tpow_add_eq h (k + 1), tpow_add_eq h k]
    linear_combination (α ^ k + β ^ k) * h

/-- At the square of a prime: `‖c² − 2‖ ≤ ‖c‖² + 2`. -/
theorem norm_tpow_two (c : ℂ) : ‖tpow c 2‖ ≤ ‖c‖ ^ 2 + 2 := by
  have e : tpow c 2 = c * c - 2 := by simp [tpow]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, ← sq]
  norm_num

/-- **The Ramanujan exponent of one wave**: every Satake pair at every prime has both parameters at most `p^θ`. -/
def WaveExponent (lam : ℕ → ℂ) (θ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ α β : ℂ, α + β = lam p / ((√(p : ℝ) : ℝ) : ℂ) → α * β = 1 → ‖α‖ ≤ (p : ℝ) ^ θ ∧ ‖β‖ ≤ (p : ℝ) ^ θ

/-- `RamanujanExponent θ` is `WaveExponent lam θ` for every wave. -/
theorem waveExponent_of {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} {θ : ℝ} (h : HeckeWave ψ s lam)
    (hθ : RH.ColeyProblems.RamanujanExponent θ) : WaveExponent lam θ := by
  intro p hp α β hs hm
  have : Fact p.Prime := ⟨hp⟩
  refine hθ ψ s lam h p α β ?_ hm
  rw [hs]
  have hreal : ((lam p).re : ℂ) = lam p := Complex.ext rfl (by simp [h.lam_real hp])
  push_cast
  rw [hreal]

/-- With the exponent `θ`, the coefficient at `p^k` is at most `2p^{kθ}`. -/
theorem norm_tpow_le_exponent {lam : ℕ → ℂ} {θ : ℝ} (hθ : WaveExponent lam θ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖tpow (lam p / ((√(p : ℝ) : ℝ) : ℂ)) k‖ ≤ 2 * (p : ℝ) ^ (θ * k) := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self ((lam p / ((√(p : ℝ) : ℝ) : ℂ)) ^ 2 - 4)
  set c := lam p / ((√(p : ℝ) : ℝ) : ℂ) with hc
  have hs : (c + d) / 2 + (c - d) / 2 = c := by ring
  have hm : (c + d) / 2 * ((c - d) / 2) = 1 := by linear_combination (1 / 4 : ℂ) * hd
  obtain ⟨ha, hb⟩ := hθ p hp _ _ hs hm
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [← hs, tpow_add_eq hm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_pow, Real.rpow_mul hp0, Real.rpow_natCast, two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha k) (pow_le_pow_left₀ (norm_nonneg _) hb k)

/-! ## 2. Counting -/

/-- The squares of the Rankin–Selberg coefficients up to `Y` are at most `Y^σ` times the series at `σ`. -/
theorem sum_sq_le_rpow {b : ℕ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) (hS : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) (Y : ℕ) :
    ∑ m ∈ Finset.Icc 1 Y, ‖b m‖ ^ 2 ≤ (Y : ℝ) ^ σ * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
  have hT : ∑ m ∈ Finset.Icc 1 Y, ‖b m‖ ^ 2 * (m : ℝ) ^ (-σ) ≤ ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) :=
    hS.sum_le_tsum _ (fun n _ => by positivity)
  calc ∑ m ∈ Finset.Icc 1 Y, ‖b m‖ ^ 2 ≤ ∑ m ∈ Finset.Icc 1 Y, (Y : ℝ) ^ σ * (‖b m‖ ^ 2 * (m : ℝ) ^ (-σ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
        have hmY : (m : ℝ) ≤ Y := by exact_mod_cast h2
        have hpow : (m : ℝ) ^ σ ≤ (Y : ℝ) ^ σ := Real.rpow_le_rpow hm0.le hmY hσ
        have e : (m : ℝ) ^ σ * (m : ℝ) ^ (-σ) = 1 := by
          rw [Real.rpow_neg hm0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm0 σ).ne']
        calc ‖b m‖ ^ 2 = (m : ℝ) ^ σ * (‖b m‖ ^ 2 * (m : ℝ) ^ (-σ)) := by
              rw [mul_left_comm, e, mul_one]
          _ ≤ (Y : ℝ) ^ σ * (‖b m‖ ^ 2 * (m : ℝ) ^ (-σ)) := by gcongr
    _ = (Y : ℝ) ^ σ * ∑ m ∈ Finset.Icc 1 Y, ‖b m‖ ^ 2 * (m : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- `Nat.log 2 N ≤ 2 log N`. -/
theorem natLog_le_two_log {N : ℕ} (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2' : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast h2
  have hl := Real.log_le_log (by positivity) h2'
  rw [Real.log_pow] at hl
  have hlog2 := Real.log_two_gt_d9
  have hL : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  nlinarith

/-- A prime power `n` is `minFac n ^ k` with `k = n.factorization n.minFac`. -/
theorem primePow_eq {n : ℕ} (hn : IsPrimePow n) : n.minFac ^ n.factorization n.minFac = n :=
  hn.minFac_pow_factorization_eq

/-- **The prime powers `p^k ≤ N` with `k ≥ 3` number at most `N^{1/3} · 2 log N`.** -/
theorem card_cube_powers_le {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter fun n => IsPrimePow n ∧ 3 ≤ n.factorization n.minFac).card : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log N) := by
  classical
  set S := (Finset.Icc 1 N).filter fun n : ℕ => IsPrimePow n ∧ 3 ≤ n.factorization n.minFac with hS
  set M := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊ with hM
  have hmaps : Set.MapsTo (fun n : ℕ => (n.minFac, n.factorization n.minFac)) S
      ((Finset.Icc 1 M ×ˢ Finset.Icc 1 (Nat.log 2 N) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro n hn
    rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨-, hnN⟩, hpp, hk⟩ := hn
    have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have heq := primePow_eq hpp
    set p := n.minFac
    set k := n.factorization p
    have hpk : p ^ k ≤ N := heq ▸ hnN
    have h3 : p ^ 3 ≤ N := (Nat.pow_le_pow_right hp.pos hk).trans hpk
    have h2k : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp.two_le k).trans hpk
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨⟨hp.one_lt.le, ?_⟩, ⟨(by norm_num : 1 ≤ 3).trans hk, Nat.le_log_of_pow_le (by norm_num) h2k⟩⟩
    apply Nat.le_floor
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h3' : ((p : ℝ) ^ 3) ≤ N := by exact_mod_cast h3
    calc (p : ℝ) = ((p : ℝ) ^ (3 : ℕ)) ^ (((3 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hp0 (by norm_num)).symm
      _ ≤ (N : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h3' (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
  have hinj : Set.InjOn (fun n : ℕ => (n.minFac, n.factorization n.minFac)) S := by
    intro n hn n' hn' he
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hn hn'
    simp only [Prod.mk.injEq] at he
    rw [← primePow_eq hn.2.1, ← primePow_eq hn'.2.1, he.2, he.1]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at hcard
  have hcard' : (S.card : ℝ) ≤ (M : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard
  have hM' : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  refine hcard'.trans ?_
  exact mul_le_mul hM' (natLog_le_two_log hN) (Nat.cast_nonneg _) (by positivity)

/-! ## 3. The prime powers -/

/-- **The prime powers that are not primes, bounded with the exponent `θ` and the Rankin–Selberg series**: the squares by the
series at `σ`, the cubes and higher by `θ`. -/
theorem nonprime_bound {lam : ℕ → ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : WaveExponent lam θ) {b : ℕ → ℂ}
    (hbp : ∀ p : ℕ, p.Prime → b p = lam p / ((√(p : ℝ) : ℝ) : ℂ)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hS : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ k ∈ Finset.Icc 1 N with ¬k.Prime, satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) k‖ ≤
      Real.log N * ((√(N : ℝ)) ^ σ * (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) + 2 * √(N : ℝ)) +
        2 * (N : ℝ) ^ θ * Real.log N * ((N : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log N)) := by
  classical
  set B : ℕ → ℂ := fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ) with hB
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hNθ : 0 ≤ (N : ℝ) ^ θ := by positivity
  set f2 : ℕ → ℝ := fun n => if IsPrimePow n ∧ n.factorization n.minFac = 2 then (‖b n.minFac‖ ^ 2 + 2) * Real.log N else 0
    with hf2
  set f3 : ℕ → ℝ := fun n => if IsPrimePow n ∧ 3 ≤ n.factorization n.minFac then 2 * (N : ℝ) ^ θ * Real.log N else 0
    with hf3
  have hf2n : ∀ n, 0 ≤ f2 n := fun n => by simp only [hf2]; split_ifs <;> positivity
  have hf3n : ∀ n, 0 ≤ f3 n := fun n => by simp only [hf3]; split_ifs <;> positivity
  -- the term at a non-prime
  have hterm : ∀ n ∈ Finset.Icc 1 N, ¬n.Prime → ‖satakeVM B n‖ ≤ f2 n + f3 n := by
    intro n hn hnp
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    by_cases hpp : IsPrimePow n
    · have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
      have heq := primePow_eq hpp
      set p := n.minFac with hpdef
      set k := n.factorization p with hkdef
      have hk0 : k ≠ 0 := fun h0 => hpp.ne_one (by rw [← heq, h0, pow_zero])
      have hk1 : k ≠ 1 := fun h1 => hnp (by rw [← heq, h1, pow_one]; exact hp)
      have hpN : p ≤ N := (Nat.minFac_le (by omega)).trans hnN
      have hlogp : Real.log p ≤ Real.log N := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpN)
      have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hsat : satakeVM B n = tpow (B p) k * (Real.log p : ℂ) := by
        rw [satakeVM, if_pos hpp]
      rw [hsat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp0]
      rcases Nat.lt_or_ge k 3 with hk | hk
      · have hk2 : k = 2 := by omega
        have h2 : f2 n = (‖b p‖ ^ 2 + 2) * Real.log N := by simp only [hf2]; rw [if_pos ⟨hpp, hk2⟩]
        rw [h2]
        have hBp : B p = b p := by rw [hbp p hp]
        rw [hk2, hBp]
        calc ‖tpow (b p) 2‖ * Real.log p ≤ (‖b p‖ ^ 2 + 2) * Real.log N :=
              mul_le_mul (norm_tpow_two _) hlogp hlogp0 (by positivity)
          _ ≤ (‖b p‖ ^ 2 + 2) * Real.log N + f3 n := le_add_of_nonneg_right (hf3n n)
      · have h3 : f3 n = 2 * (N : ℝ) ^ θ * Real.log N := by simp only [hf3]; rw [if_pos ⟨hpp, hk⟩]
        rw [h3]
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have hpow : (p : ℝ) ^ (θ * k) ≤ (N : ℝ) ^ θ := by
          rw [mul_comm, Real.rpow_mul hp0, Real.rpow_natCast]
          refine Real.rpow_le_rpow (by positivity) ?_ hθ0
          have : ((p ^ k : ℕ) : ℝ) ≤ N := by rw [heq]; exact_mod_cast hnN
          exact_mod_cast this
        calc ‖tpow (B p) k‖ * Real.log p ≤ (2 * (p : ℝ) ^ (θ * k)) * Real.log N :=
              mul_le_mul (norm_tpow_le_exponent hθ hp k) hlogp hlogp0 (by positivity)
          _ ≤ 2 * (N : ℝ) ^ θ * Real.log N := by gcongr
          _ ≤ f2 n + 2 * (N : ℝ) ^ θ * Real.log N := le_add_of_nonneg_left (hf2n n)
    · have hsat : satakeVM B n = 0 := by rw [satakeVM, if_neg hpp]
      rw [hsat, norm_zero]
      exact add_nonneg (hf2n n) (hf3n n)
  -- sum of the bounds
  have hsum1 : ‖∑ k ∈ Finset.Icc 1 N with ¬k.Prime, satakeVM B k‖ ≤ ∑ n ∈ Finset.Icc 1 N, (f2 n + f3 n) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun n hn => hterm n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => add_nonneg (hf2n n) (hf3n n)
  -- the squares
  have hsq : ∑ n ∈ Finset.Icc 1 N, f2 n ≤ Real.log N * ((√(N : ℝ)) ^ σ * (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) + 2 * √(N : ℝ)) := by
    set S2 := (Finset.Icc 1 N).filter fun n : ℕ => IsPrimePow n ∧ n.factorization n.minFac = 2 with hS2
    have e1 : ∑ n ∈ Finset.Icc 1 N, f2 n = ∑ n ∈ S2, (‖b n.minFac‖ ^ 2 + 2) * Real.log N := by
      rw [hS2, Finset.sum_filter]
    have hinj : Set.InjOn Nat.minFac S2 := by
      intro n hn n' hn' he
      rw [Finset.mem_coe, hS2, Finset.mem_filter] at hn hn'
      rw [← primePow_eq hn.2.1, ← primePow_eq hn'.2.1, hn.2.2, hn'.2.2]
      exact congrArg (· ^ 2) he
    have himg : S2.image Nat.minFac ⊆ Finset.Icc 1 (Nat.sqrt N) := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
      rw [hS2, Finset.mem_filter, Finset.mem_Icc] at hn
      have hpr : n.minFac.Prime := Nat.minFac_prime hn.2.1.ne_one
      have heq := primePow_eq hn.2.1
      rw [hn.2.2] at heq
      rw [Finset.mem_Icc]
      exact ⟨hpr.one_lt.le, Nat.le_sqrt'.2 (by rw [heq]; exact hn.1.2)⟩
    have himgP : ∀ p ∈ S2.image Nat.minFac, p.Prime := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
      rw [hS2, Finset.mem_filter] at hn
      exact Nat.minFac_prime hn.2.1.ne_one
    rw [e1, ← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hlogN
    rw [← Finset.sum_image (f := fun p => ‖b p‖ ^ 2 + 2) hinj]
    calc ∑ p ∈ S2.image Nat.minFac, (‖b p‖ ^ 2 + 2) ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), (‖b m‖ ^ 2 + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun m _ _ => by positivity
      _ = ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ‖b m‖ ^ 2 + 2 * (Nat.sqrt N : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
      _ ≤ (Nat.sqrt N : ℝ) ^ σ * (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) + 2 * √(N : ℝ) := by
          gcongr
          · exact sum_sq_le_rpow hσ hS _
          · exact Real.nat_sqrt_le_real_sqrt
      _ ≤ (√(N : ℝ)) ^ σ * (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) + 2 * √(N : ℝ) := by
          have ht : 0 ≤ ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := tsum_nonneg fun n => by positivity
          have hq : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
          gcongr
  -- the cubes and higher
  have hcube : ∑ n ∈ Finset.Icc 1 N, f3 n ≤ 2 * (N : ℝ) ^ θ * Real.log N * ((N : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log N)) := by
    have e : ∑ n ∈ Finset.Icc 1 N, f3 n =
        (((Finset.Icc 1 N).filter fun n => IsPrimePow n ∧ 3 ≤ n.factorization n.minFac).card : ℝ) *
          (2 * (N : ℝ) ^ θ * Real.log N) := by
      rw [hf3, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left (card_cube_powers_le hN) (by positivity)
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, (f2 n + f3 n) := hsum1
    _ = ∑ n ∈ Finset.Icc 1 N, f2 n + ∑ n ∈ Finset.Icc 1 N, f3 n := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hsq hcube

/-! ## 4. The door -/

/-- **The door's bound from the first layer, with the exponent `1/6`**: for a wave whose Satake parameters are at most `p^{1/6}`, the
bound on its prime sum gives the bound on its sum over all prime powers. -/
theorem wavePrimeSum_of_firstLayer_sixth {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
    (hθ : WaveExponent lam (1 / 6)) (hF : WaveFirstLayerSum lam) : WavePrimeSum lam := by
  intro ε hε
  obtain ⟨C₁, b, -, -, -, -, hbp, hsum, -⟩ := h.rankin_pole_bound
  set σ : ℝ := 1 + ε with hσ
  have hS := hsum σ (by linarith)
  set T := ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) with hT
  have hlog : ∀ δ : ℝ, 0 < δ → (fun n : ℕ => Real.log (n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ δ := fun δ hδ =>
    ((isLittleO_log_rpow_atTop hδ).isBigO).comp_tendsto tendsto_natCast_atTop_atTop
  have hadd : ∀ (a c : ℝ), 0 < a + c → ∀ n : ℕ, (n : ℝ) ^ a * (n : ℝ) ^ c = (n : ℝ) ^ (a + c) :=
    fun a c hac n => (Real.rpow_add' (Nat.cast_nonneg n) hac.ne').symm
  have ha : (fun n : ℕ => Real.log n * ((√(n : ℝ)) ^ σ * T)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have e : ∀ n : ℕ, T * (Real.log n * (n : ℝ) ^ (1 / 2 * σ)) = Real.log n * ((√(n : ℝ)) ^ σ * T) := fun n => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
      ring
    have := ((hlog (ε / 2) (by linarith)).mul (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (1 / 2 * σ)) atTop)).const_mul_left T
    refine this.congr e (fun n => ?_)
    rw [hadd _ _ (by rw [hσ]; nlinarith) n]
    congr 1
    rw [hσ]
    ring
  have hb : (fun n : ℕ => Real.log n * (2 * √(n : ℝ))) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have e : ∀ n : ℕ, 2 * (Real.log n * (n : ℝ) ^ ((1 : ℝ) / 2)) = Real.log n * (2 * √(n : ℝ)) := fun n => by
      rw [Real.sqrt_eq_rpow]
      ring
    have := ((hlog ε hε).mul (isBigO_refl (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) atTop)).const_mul_left 2
    refine this.congr e (fun n => ?_)
    rw [hadd _ _ (by linarith) n, add_comm]
  have hc : (fun n : ℕ => 2 * (n : ℝ) ^ ((1 : ℝ) / 6) * Real.log n * ((n : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log n)))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have e : ∀ n : ℕ, 4 * ((Real.log n * Real.log n) * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 3))) =
        2 * (n : ℝ) ^ ((1 : ℝ) / 6) * Real.log n * ((n : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log n)) := fun n => by ring
    have := (((hlog (ε / 2) (by linarith)).mul (hlog (ε / 2) (by linarith))).mul
      (isBigO_refl (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 3)) atTop)).const_mul_left 4
    refine this.congr e (fun n => ?_)
    rw [hadd _ _ (by linarith) n, hadd ((1 : ℝ) / 6) _ (by norm_num) n, hadd _ _ (by linarith) n]
    congr 1
    ring
  have hBd := (ha.add hb).add hc
  have hN : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n with ¬k.Prime, satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    refine IsBigO.trans ?_ hBd
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbd := nonprime_bound (by norm_num : (0 : ℝ) ≤ 1 / 6) hθ hbp (by linarith : (0 : ℝ) ≤ σ) hS hn
    rw [one_mul, Real.norm_eq_abs]
    refine hbd.trans (le_of_eq_of_le ?_ (le_abs_self _))
    ring
  refine ((hF ε hε).add hN).congr_left fun n => ?_
  rw [satakeVM_sum_split]

/-- **The zeros input through the prime-sum door**: the Ramanujan exponent `1/6` and the first-layer bound for every odd Hecke wave give
`WaveZerosOnLine`. -/
theorem waveZerosOnLine_of_firstLayer (hθ : RH.ColeyProblems.RamanujanExponent (1 / 6))
    (hF : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → WaveFirstLayerSum lam) :
    RH.GravityLaw.WaveRamanujan.WaveZerosOnLine :=
  waveZerosOnLine_of_primeSum fun ψ s lam h => wavePrimeSum_of_firstLayer_sixth h (waveExponent_of h hθ) (hF ψ s lam h)

/-- **The third rung is the Ramanujan input the door needs**: Born positivity at rung `3` (`SymPowBorn 3`, which gives the exponent
`1/(2·3)`, `RH.ColeyProblems.ramanujanExponent_of_symPowBorn`) and the first-layer bound for every wave give `WaveZerosOnLine`. -/
theorem waveZerosOnLine_of_firstLayer_born (hB : RH.ColeyProblems.SymPowBorn 3)
    (hF : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → WaveFirstLayerSum lam) :
    RH.GravityLaw.WaveRamanujan.WaveZerosOnLine := by
  have h6 : RH.ColeyProblems.RamanujanExponent (1 / 6) := by
    have h := RH.ColeyProblems.ramanujanExponent_of_symPowBorn (by norm_num : 0 < 3) hB
    norm_num at h ⊢
    exact h
  exact waveZerosOnLine_of_firstLayer h6 hF

end RH.PrimeLayer

#print axioms RH.PrimeLayer.norm_tpow_le_exponent
#print axioms RH.PrimeLayer.sum_sq_le_rpow
#print axioms RH.PrimeLayer.card_cube_powers_le
#print axioms RH.PrimeLayer.nonprime_bound
#print axioms RH.PrimeLayer.wavePrimeSum_of_firstLayer_sixth
#print axioms RH.PrimeLayer.waveZerosOnLine_of_firstLayer
#print axioms RH.PrimeLayer.waveZerosOnLine_of_firstLayer_born
