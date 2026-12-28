import Vendor.Whole.Dec27.Collatz.CycleProduct

/-!
# The 3-adic residue: every run ends at `−1 mod 3^k`, and so does every loop of fractions

Tom, 2026-12-27: "Use the 3-adic residue", "Add end ≡ −1 mod 3^k to the chain and try to cap the staircase height".

**The residue** (§1). A run of `k` odd steps from a start `b` ends at `y` with `2^k (y + 1) = 3^k (b + 1)` (`RH.Collatz.odd_run`).
Since `2^k ∣ b + 1` (`odd_run_dvd`), the two share one odd part `a`: `b + 1 = 2^k a` and `y + 1 = 3^k a` (**`odd_run_end`**), so
`y ≡ −1 mod 3^k` (`odd_run_end_dvd`). On a run of a list (`run_residues`): `b + 1 = 2^k a`, `2^l b' + 1 = 3^k a`, `a` odd, `b'` the next
start. On a cycle every run carries both residues (**`cycle_residues`**): the cycle is the chain of odd parts
`3^{kⱼ} aⱼ = 2^{lⱼ} (2^{kⱼ₊₁} aⱼ₊₁ − 1) + 1`.

**Its size** (§2). `3^k ≤ y + 1` (`run_end_ge`) is `2^k ≤ b + 1` multiplied by `(3/2)^k`: the same size, read at the other end of
the run (`run_end_size_of_start`). It caps the staircase no lower than the 2-adic residue did.

**Its congruence** (§3). Every pattern's loop of fractions has the residue too: on a run of `k` odd steps of the pattern the run
identity holds in `ℚ` (`pat_run`), the loop's elements have denominators dividing `2^i (2^K − 3^m)` (`pat_denominator`), and the
end satisfies `(y + 1) · 2^{i+k} (2^K − 3^m) = 3^k z` with `z` whole (**`pattern_end_residue`**), where `2^K − 3^m` is prime to 3
(`RH.Collatz.gap_not_three`). So `y ≡ −1 mod 3^k` at the prime 3 for every loop of fractions; `1/5 → 4/5` ends at `4/5 + 1 = 9/5`
(`fifth_end_residue`). The residues at 2 and at 3 are shared by the loops of whole numbers and of fractions; what separates them is
integrality at the primes of `2^K − 3^m` (`RH.Collatz.pattern_cycle_iff`).

**Triviality check.** `odd_run_end` is `odd_run` divided by `2^k`; `pattern_end_residue` clears denominators. The content is the
reading: the 3-adic residue adds no size, and as a congruence it is local at 3, where every loop point is integral. **Not here:** a
cap on the staircase height.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real

/-! ## 1. The residue -/

/-- **A run ends at `−1 mod 3^k`**: `y + 1 = 3^k · (b + 1)/2^k`, the start's odd part times `3^k`. -/
theorem odd_run_end {n k : ℕ} (h : ∀ i < k, orbit n i % 2 = 1) : orbit n k + 1 = 3 ^ k * ((n + 1) / 2 ^ k) := by
  have e := odd_run h
  have hd := odd_run_dvd h
  obtain ⟨a, ha⟩ := hd
  rw [ha, Nat.mul_div_cancel_left _ (by positivity)]
  rw [ha] at e
  have h2 : 0 < 2 ^ k := by positivity
  have : 2 ^ k * (orbit n k + 1) = 2 ^ k * (3 ^ k * a) := by rw [e]; ring
  exact Nat.eq_of_mul_eq_mul_left h2 this

theorem odd_run_end_dvd {n k : ℕ} (h : ∀ i < k, orbit n i % 2 = 1) : 3 ^ k ∣ orbit n k + 1 :=
  ⟨_, odd_run_end h⟩

/-- **Both residues on one run of a list**: `b + 1 = 2^k a`, `2^l b' + 1 = 3^k a`, and `a` is odd. -/
theorem run_residues {n u k l : ℕ} (hl : 0 < l) (ho : ∀ i < k, orbit n (u + i) % 2 = 1)
    (he : ∀ i < l, orbit n (u + k + i) % 2 = 0) :
    ∃ a : ℕ, a % 2 = 1 ∧ orbit n u + 1 = 2 ^ k * a ∧ 2 ^ l * orbit n (u + k + l) + 1 = 3 ^ k * a := by
  have ho' : ∀ i < k, orbit (orbit n u) i % 2 = 1 := fun i hi => by rw [← orbit_add_steps]; exact ho i hi
  have he' : ∀ i < l, orbit (orbit n (u + k)) i % 2 = 0 := fun i hi => by rw [← orbit_add_steps]; exact he i hi
  obtain ⟨a, ha⟩ := odd_run_dvd ho'
  have hend := odd_run_end ho'
  rw [ha, Nat.mul_div_cancel_left _ (by positivity), ← orbit_add_steps] at hend
  have hev := even_run he'
  rw [← orbit_add_steps] at hev
  refine ⟨a, ?_, ha, by rw [hev]; exact hend⟩
  have h0 := he 0 hl
  rw [add_zero] at h0
  have hodd : (3 ^ k * a) % 2 = 1 := by omega
  have : Odd (3 ^ k * a) := Nat.odd_iff.2 hodd
  exact Nat.odd_iff.1 (Nat.odd_mul.1 this).2

/-- **Every run of a cycle carries both residues**: read from its least element, each run with start `b`, next start `b'` and
`k` odd, `l` even steps has an odd `a` with `b + 1 = 2^k a` and `2^l b' + 1 = 3^k a`. -/
theorem cycle_residues {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ t < K, ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom (orbit n t) 0 R ∧ runLen R = K ∧
      ∀ (R₁ R₂ : List (ℕ × ℕ)) (k l : ℕ), R₁ ++ (k, l) :: R₂ = R →
        ∃ a : ℕ, a % 2 = 1 ∧ orbit (orbit n t) (runLen R₁) + 1 = 2 ^ k * a ∧
          2 ^ l * orbit (orbit n t) (runLen R₁ + k + l) + 1 = 3 ^ k * a := by
  obtain ⟨t, ht, -, -, R, hR, hruns, hlen⟩ := cycle_decompose hn hK0 hK
  refine ⟨t, ht, R, hR, hruns, hlen, fun R₁ R₂ k l hsplit => ?_⟩
  rw [← hsplit] at hruns
  have h2 := ((runsFrom_append R₁ ((k, l) :: R₂) 0).1 hruns).2
  rw [zero_add] at h2
  simp only [RunsFrom] at h2
  obtain ⟨-, hl, ho, he, -⟩ := h2
  exact run_residues hl ho he

/-! ## 2. Its size -/

/-- The end of a run of `k` odd steps is at least `3^k − 1`. -/
theorem run_end_ge {n k : ℕ} (h : ∀ i < k, orbit n i % 2 = 1) : 3 ^ k ≤ orbit n k + 1 := by
  rw [odd_run_end h]
  have hd := odd_run_dvd h
  have : 0 < (n + 1) / 2 ^ k := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by positivity)
  exact Nat.le_mul_of_pos_right _ this

/-- **The 3-adic size is the 2-adic one**: `3^k ≤ y + 1` follows from `2^k ≤ b + 1` and the run identity. -/
theorem run_end_size_of_start {b y k : ℕ} (e : 2 ^ k * (y + 1) = 3 ^ k * (b + 1)) (hb : 2 ^ k ≤ b + 1) : 3 ^ k ≤ y + 1 := by
  have h2 : 0 < 2 ^ k := by positivity
  have : 2 ^ k * 3 ^ k ≤ 2 ^ k * (y + 1) := by rw [e, mul_comm]; exact Nat.mul_le_mul_left _ hb
  exact Nat.le_of_mul_le_mul_left this h2

/-! ## 3. Its congruence: the loops of fractions have it too -/

/-- **A run of a pattern in `ℚ`**: on `k` odd steps from position `i`, `(y + 1) 2^k = 3^k (b + 1)`. -/
theorem pat_run (ε : ℕ → Bool) (x : ℚ) (i : ℕ) :
    ∀ k, (∀ j < k, ε (i + j) = true) → (patOrbit ε x (i + k) + 1) * 2 ^ k = 3 ^ k * (patOrbit ε x i + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have hk := h k (by omega)
    have ih' := ih (fun j hj => h j (by omega))
    show (patStep (ε (i + k)) (patOrbit ε x (i + k)) + 1) * 2 ^ (k + 1) = 3 ^ (k + 1) * (patOrbit ε x i + 1)
    rw [hk]
    simp only [patStep, if_true]
    rw [pow_succ, pow_succ]
    linear_combination 3 * ih'

/-- **The loop's denominators divide `2^i (2^K − 3^m)`**: `(2^K − 3^m) 2^i x_i` is whole. -/
theorem pat_denominator (ε : ℕ → Bool) (K i : ℕ) :
    ∃ z : ℤ, ((2 : ℚ) ^ K - 3 ^ patOdd ε K) * 2 ^ i *
      patOrbit ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) i = z ∨ (2 : ℚ) ^ K - 3 ^ patOdd ε K = 0 := by
  by_cases hD : (2 : ℚ) ^ K - 3 ^ patOdd ε K = 0
  · exact ⟨0, Or.inr hD⟩
  · have ha := pat_affine ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) i
    refine ⟨((2 : ℤ) ^ K - 3 ^ patOdd ε K) * patGap ε i + 3 ^ patOdd ε i * patGap ε K, Or.inl ?_⟩
    push_cast
    rw [mul_assoc, ha]
    field_simp
    ring

/-- **Every loop of fractions ends its runs at `−1 mod 3^k`**: on a run of `k` odd steps from position `i`, the end `y` of the
loop through `S/(2^K − 3^m)` has `(y + 1) · 2^{i+k} (2^K − 3^m) = 3^k z` with `z` whole; and `2^K − 3^m` is prime to 3. -/
theorem pattern_end_residue (ε : ℕ → Bool) {K : ℕ} (hK : 0 < K) (hm : 0 < patOdd ε K) (i k : ℕ)
    (hrun : ∀ j < k, ε (i + j) = true) :
    ∃ z : ℤ, (patOrbit ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) (i + k) + 1) *
        (2 ^ (i + k) * ((2 : ℚ) ^ K - 3 ^ patOdd ε K)) = 3 ^ k * z ∧
      ¬(3 : ℤ) ∣ 2 ^ K - 3 ^ patOdd ε K := by
  have hD : (2 : ℚ) ^ K - 3 ^ patOdd ε K ≠ 0 := by
    have := RH.TwoLogs.two_pow_ne_three_pow' (b₂ := patOdd ε K) hK
    exact sub_ne_zero.2 (by exact_mod_cast this)
  obtain ⟨z, hz | hz⟩ := pat_denominator ε K i
  · refine ⟨z + 2 ^ i * (2 ^ K - 3 ^ patOdd ε K), ?_, ?_⟩
    · have hr := pat_run ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) i k hrun
      set x := patGap ε K / ((2 : ℚ) ^ K - 3 ^ patOdd ε K)
      set D := (2 : ℚ) ^ K - 3 ^ patOdd ε K
      push_cast
      calc (patOrbit ε x (i + k) + 1) * (2 ^ (i + k) * D) = (patOrbit ε x (i + k) + 1) * 2 ^ k * (2 ^ i * D) := by
            rw [pow_add]; ring
        _ = 3 ^ k * (patOrbit ε x i + 1) * (2 ^ i * D) := by rw [hr]
        _ = 3 ^ k * (D * 2 ^ i * patOrbit ε x i + 2 ^ i * D) := by ring
        _ = 3 ^ k * ((z : ℚ) + 2 ^ i * D) := by rw [hz]
    · exact gap_not_three K hm
  · exact absurd hz hD

/-- `1/5 → 4/5`: the run of one odd step from `1/5` ends at `4/5`, and `4/5 + 1 = 9/5 = 3² / 5`. -/
theorem fifth_end_residue : patOrbit fifthPat (1 / 5) 1 + 1 = 3 ^ 2 / 5 := by
  norm_num [patOrbit, patStep, fifthPat]

end RH.Collatz
