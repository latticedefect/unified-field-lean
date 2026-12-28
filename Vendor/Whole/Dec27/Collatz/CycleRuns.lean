import Vendor.Whole.Dec27.Collatz.CycleTwoRuns

/-!
# Every Collatz cycle is a list of runs, and a cycle with `r` runs has at most `(8·10¹³ · 3^r (r + 1))²` steps

Tom, 2026-12-27: "Build r runs", "Run decomposition for any cycle and a bound on K for each r; no certificate".

**Runs** (§1). `RunsFrom n u R`: from position `u` of the orbit of `n`, the list `R` of pairs `(k, l)` is the orbit's steps read as
`k ≥ 1` odd steps then `l ≥ 1` even steps, run after run; `runLen R` is the number of steps, `runOdd R` the odd ones. One run from the
start `x` to the next start `x'` is the run identity of `RH.Collatz.odd_run` and `even_run` (`run_step`):
`2^k (2^l x' + 1) = 3^k (x + 1)`; so `3^k x < 2^{k+l} x' < 3^k (x + 1)`, `2^k ≤ x + 1`, and `x' + 1 ≤ (x + 1)³` (`run_facts`).

**Over a list of runs** (§2), with `P` the product of the starts and `Q` that of the starts plus one: `3^m x ≤ 2^K y`
(`runs_lower`), `2^K y P ≤ 3^m x Q` (`runs_upper`), both strict for a non-empty list (`runs_lower_lt`, `runs_upper_lt`), `x`
the first start and `y` the end; `Q n₀^r ≤ (n₀ + 1)^r P` when every element is at least `n₀` (`runs_min`); `Q ≤ 2^r P`
(`runs_double`); and the chain `2^m ≤ (x + 1)^{e(r)}`, `e(r) = (3^r − 1)/2` (`runs_chain`, `runExp`).

**Every cycle is a list of runs** (§3). `runs_exist`: a stretch of the orbit that begins with an odd step and ends with an even one is
a list of runs. **`cycle_decompose`**: on a cycle of `K ≥ 1` steps of a positive `n`, the least element `n₀` is odd and the step
before it is even (`T` halves an even number and raises an odd one), so the cycle read from `n₀` is a list of runs of total length
`K`.

**The bound** (§4). On a cycle read from its least element `n₀`, with `r` runs: `3^m < 2^K`, `Λ < r/n₀` (`runs_cycle_heat`),
`K < 2m + r`, and `2^m ≤ (n₀ + 1)^{3^r}`. The two-log floor `RH.TwoLogs.twoLog_lower` gives `n₀ < r · exp(3·10⁶ L⁴)`, so
`K < 1.2·10⁷ · 3^r L⁴ + 4·3^r r + 2r`, and with `L ≤ 50 K^{1/8}`, **`runs_cycle_bound`**: `K < (8·10¹³ · 3^r (r + 1))²`.
**`cycle_runs`**: every Collatz cycle is a list of `r` runs read from its least element, and `K < (8·10¹³ · 3^r (r + 1))²`. For each `r`
there are finitely many cycles with `r` runs. No number is checked by a computer.

**Triviality check.** `run_step` is §103's run identity; the list lemmas are its products. The content is `cycle_runs`: the
decomposition makes every cycle a list of runs, the product bounds the heat by `r` over the least element, the residues and the
chain bound the odd steps by the least element, and the clock determinants bound the least element. **Not here:** a bound
independent of `r`, which would exclude all but finitely many cycles; the bound grows like `9^r`, as each run may raise the next start by
a power.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.TwoLogs

/-! ## 1. Runs -/

/-- The number of steps of a list of runs. -/
def runLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, l) :: R => k + l + runLen R

/-- The number of odd steps of a list of runs. -/
def runOdd : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _) :: R => k + runOdd R

/-- From position `u` of the orbit of `n`, the list `R` of runs: `k ≥ 1` odd steps, then `l ≥ 1` even steps, run after run. -/
def RunsFrom (n : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | u, (k, l) :: R => 0 < k ∧ 0 < l ∧ (∀ i < k, orbit n (u + i) % 2 = 1) ∧
      (∀ i < l, orbit n (u + k + i) % 2 = 0) ∧ RunsFrom n (u + k + l) R

/-- The product of the starts of the runs. -/
def startProd (n : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 1
  | u, (k, l) :: R => orbit n u * startProd n (u + k + l) R

/-- The product of the starts of the runs, each plus one. -/
def startSuccProd (n : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 1
  | u, (k, l) :: R => (orbit n u + 1) * startSuccProd n (u + k + l) R

/-- The exponent of the chain: `e(0) = 0`, `e(r + 1) = 3 e(r) + 1`, so `e(r) = (3^r − 1)/2`. -/
def runExp : ℕ → ℕ
  | 0 => 0
  | r + 1 => 3 * runExp r + 1

theorem runExp_lt (r : ℕ) : runExp r < 3 ^ r := by
  have h : ∀ r, 2 * runExp r + 1 = 3 ^ r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [runExp, pow_succ, ← ih]; ring
  have := h r
  omega

/-- **One run, from the start `x` to the next start `x'`**: `2^k (2^l x' + 1) = 3^k (x + 1)`. -/
theorem run_step {n u k l : ℕ} (ho : ∀ i < k, orbit n (u + i) % 2 = 1) (he : ∀ i < l, orbit n (u + k + i) % 2 = 0) :
    2 ^ k * (2 ^ l * orbit n (u + k + l) + 1) = 3 ^ k * (orbit n u + 1) := by
  have ho' : ∀ i < k, orbit (orbit n u) i % 2 = 1 := fun i hi => by rw [← orbit_add_steps]; exact ho i hi
  have he' : ∀ i < l, orbit (orbit n (u + k)) i % 2 = 0 := fun i hi => by
    rw [← orbit_add_steps]; exact he i hi
  have e1 := odd_run ho'
  have e2 := even_run he'
  rw [← orbit_add_steps] at e1 e2
  rw [e2]
  exact e1

/-- **What one run gives**: `3^k x < 2^{k+l} x' < 3^k (x + 1)`, `2^k ≤ x + 1`, `x' + 1 ≤ (x + 1)³`. -/
theorem run_facts {n u k l : ℕ} (hk : 0 < k) (ho : ∀ i < k, orbit n (u + i) % 2 = 1)
    (he : ∀ i < l, orbit n (u + k + i) % 2 = 0) :
    3 ^ k * orbit n u < 2 ^ (k + l) * orbit n (u + k + l) ∧
      2 ^ (k + l) * orbit n (u + k + l) < 3 ^ k * (orbit n u + 1) ∧
      2 ^ k ≤ orbit n u + 1 ∧ orbit n (u + k + l) + 1 ≤ (orbit n u + 1) ^ 3 := by
  have e := run_step ho he
  set x := orbit n u
  set x' := orbit n (u + k + l)
  have e' : 2 ^ k * 2 ^ l * x' + 2 ^ k = 3 ^ k * x + 3 ^ k := by
    calc 2 ^ k * 2 ^ l * x' + 2 ^ k = 2 ^ k * (2 ^ l * x' + 1) := by ring
      _ = 3 ^ k * (x + 1) := e
      _ = 3 ^ k * x + 3 ^ k := by ring
  have h23 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) hk.ne'
  have h2 : 0 < 2 ^ k := by positivity
  have hd : 2 ^ k ≤ x + 1 := by
    have ho' : ∀ i < k, orbit (orbit n u) i % 2 = 1 := fun i hi => by rw [← orbit_add_steps]; exact ho i hi
    exact Nat.le_of_dvd (by omega) (odd_run_dvd ho')
  refine ⟨?_, ?_, hd, ?_⟩
  · rw [pow_add]; linarith
  · rw [pow_add]; linarith
  · have h4 : 3 ^ k ≤ (x + 1) ^ 2 := by
      calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (x + 1) ^ 2 := Nat.pow_le_pow_left hd 2
    have h1 : x' ≤ 2 ^ k * 2 ^ l * x' := Nat.le_mul_of_pos_left _ (by positivity)
    have h5 : x' < 3 ^ k * (x + 1) := by linarith
    have h6 : 3 ^ k * (x + 1) ≤ (x + 1) ^ 2 * (x + 1) := Nat.mul_le_mul_right _ h4
    have : (x + 1) ^ 2 * (x + 1) = (x + 1) ^ 3 := by ring
    omega

/-! ## 2. Over a list of runs -/

theorem startProd_pos {n : ℕ} (hn : 0 < n) (R : List (ℕ × ℕ)) : ∀ u, 0 < startProd n u R := by
  induction R with
  | nil => intro u; simp [startProd]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u
    simp only [startProd]
    exact Nat.mul_pos (orbit_pos hn u) (ih _)

theorem startSuccProd_pos (n : ℕ) (R : List (ℕ × ℕ)) : ∀ u, 0 < startSuccProd n u R := by
  induction R with
  | nil => intro u; simp [startSuccProd]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u
    simp only [startSuccProd]
    exact Nat.mul_pos (by omega) (ih _)

/-- **The lower product**: `3^m x ≤ 2^K y`, `x` the first start, `y` the end. -/
theorem runs_lower {n : ℕ} (R : List (ℕ × ℕ)) :
    ∀ u, RunsFrom n u R → 3 ^ runOdd R * orbit n u ≤ 2 ^ runLen R * orbit n (u + runLen R) := by
  induction R with
  | nil => intro u _; simp [runOdd, runLen]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u h
    simp only [RunsFrom] at h
    obtain ⟨hk, hl, ho, he, hR⟩ := h
    have hf := (run_facts hk ho he).1
    have ih' := ih _ hR
    simp only [runOdd, runLen]
    calc 3 ^ (k + runOdd R) * orbit n u = 3 ^ runOdd R * (3 ^ k * orbit n u) := by rw [pow_add]; ring
      _ ≤ 3 ^ runOdd R * (2 ^ (k + l) * orbit n (u + k + l)) := Nat.mul_le_mul_left _ hf.le
      _ = 2 ^ (k + l) * (3 ^ runOdd R * orbit n (u + k + l)) := by ring
      _ ≤ 2 ^ (k + l) * (2 ^ runLen R * orbit n (u + k + l + runLen R)) := Nat.mul_le_mul_left _ ih'
      _ = 2 ^ (k + l + runLen R) * orbit n (u + (k + l + runLen R)) := by
        rw [show u + (k + l + runLen R) = u + k + l + runLen R by ring, pow_add]; ring

/-- **The lower product is strict** for a non-empty list. -/
theorem runs_lower_lt {n : ℕ} {k l : ℕ} {R : List (ℕ × ℕ)} {u : ℕ} (h : RunsFrom n u ((k, l) :: R)) :
    3 ^ runOdd ((k, l) :: R) * orbit n u < 2 ^ runLen ((k, l) :: R) * orbit n (u + runLen ((k, l) :: R)) := by
  simp only [RunsFrom] at h
  obtain ⟨hk, hl, ho, he, hR⟩ := h
  have hf := (run_facts hk ho he).1
  have ih' := runs_lower R _ hR
  have h3 : 0 < 3 ^ runOdd R := by positivity
  simp only [runOdd, runLen]
  calc 3 ^ (k + runOdd R) * orbit n u = 3 ^ runOdd R * (3 ^ k * orbit n u) := by rw [pow_add]; ring
    _ < 3 ^ runOdd R * (2 ^ (k + l) * orbit n (u + k + l)) := Nat.mul_lt_mul_of_pos_left hf h3
    _ = 2 ^ (k + l) * (3 ^ runOdd R * orbit n (u + k + l)) := by ring
    _ ≤ 2 ^ (k + l) * (2 ^ runLen R * orbit n (u + k + l + runLen R)) := Nat.mul_le_mul_left _ ih'
    _ = 2 ^ (k + l + runLen R) * orbit n (u + (k + l + runLen R)) := by
      rw [show u + (k + l + runLen R) = u + k + l + runLen R by ring, pow_add]; ring

/-- **The upper product**: `2^K y P ≤ 3^m x Q`. -/
theorem runs_upper {n : ℕ} (R : List (ℕ × ℕ)) :
    ∀ u, RunsFrom n u R →
      2 ^ runLen R * orbit n (u + runLen R) * startProd n u R ≤ 3 ^ runOdd R * orbit n u * startSuccProd n u R := by
  induction R with
  | nil => intro u _; simp [runOdd, runLen, startProd, startSuccProd]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u h
    simp only [RunsFrom] at h
    obtain ⟨hk, hl, ho, he, hR⟩ := h
    have hf := (run_facts hk ho he).2.1
    have ih' := ih _ hR
    simp only [runOdd, runLen, startProd, startSuccProd]
    calc 2 ^ (k + l + runLen R) * orbit n (u + (k + l + runLen R)) * (orbit n u * startProd n (u + k + l) R)
        = (orbit n u * 2 ^ (k + l)) *
            (2 ^ runLen R * orbit n (u + k + l + runLen R) * startProd n (u + k + l) R) := by
          rw [show u + (k + l + runLen R) = u + k + l + runLen R by ring, pow_add]; ring
      _ ≤ (orbit n u * 2 ^ (k + l)) * (3 ^ runOdd R * orbit n (u + k + l) * startSuccProd n (u + k + l) R) :=
          Nat.mul_le_mul_left _ ih'
      _ = (orbit n u * 3 ^ runOdd R * startSuccProd n (u + k + l) R) * (2 ^ (k + l) * orbit n (u + k + l)) := by ring
      _ ≤ (orbit n u * 3 ^ runOdd R * startSuccProd n (u + k + l) R) * (3 ^ k * (orbit n u + 1)) :=
          Nat.mul_le_mul_left _ hf.le
      _ = 3 ^ (k + runOdd R) * orbit n u * ((orbit n u + 1) * startSuccProd n (u + k + l) R) := by rw [pow_add]; ring

/-- **The upper product is strict** for a non-empty list of runs of a positive `n`. -/
theorem runs_upper_lt {n : ℕ} (hn : 0 < n) {k l : ℕ} {R : List (ℕ × ℕ)} {u : ℕ} (h : RunsFrom n u ((k, l) :: R)) :
    2 ^ runLen ((k, l) :: R) * orbit n (u + runLen ((k, l) :: R)) * startProd n u ((k, l) :: R) <
      3 ^ runOdd ((k, l) :: R) * orbit n u * startSuccProd n u ((k, l) :: R) := by
  simp only [RunsFrom] at h
  obtain ⟨hk, hl, ho, he, hR⟩ := h
  have hf := (run_facts hk ho he).2.1
  have ih' := runs_upper R _ hR
  have hpos : 0 < orbit n u * 3 ^ runOdd R * startSuccProd n (u + k + l) R :=
    Nat.mul_pos (Nat.mul_pos (orbit_pos hn u) (by positivity)) (startSuccProd_pos n R _)
  simp only [runOdd, runLen, startProd, startSuccProd]
  calc 2 ^ (k + l + runLen R) * orbit n (u + (k + l + runLen R)) * (orbit n u * startProd n (u + k + l) R)
      = (orbit n u * 2 ^ (k + l)) *
          (2 ^ runLen R * orbit n (u + k + l + runLen R) * startProd n (u + k + l) R) := by
        rw [show u + (k + l + runLen R) = u + k + l + runLen R by ring, pow_add]; ring
    _ ≤ (orbit n u * 2 ^ (k + l)) * (3 ^ runOdd R * orbit n (u + k + l) * startSuccProd n (u + k + l) R) :=
        Nat.mul_le_mul_left _ ih'
    _ = (orbit n u * 3 ^ runOdd R * startSuccProd n (u + k + l) R) * (2 ^ (k + l) * orbit n (u + k + l)) := by ring
    _ < (orbit n u * 3 ^ runOdd R * startSuccProd n (u + k + l) R) * (3 ^ k * (orbit n u + 1)) :=
        Nat.mul_lt_mul_of_pos_left hf hpos
    _ = 3 ^ (k + runOdd R) * orbit n u * ((orbit n u + 1) * startSuccProd n (u + k + l) R) := by rw [pow_add]; ring

/-- **The starts against the least element**: `Q n₀^r ≤ (n₀ + 1)^r P` when every element is at least `n₀`. -/
theorem runs_min {n n₀ : ℕ} (hmin : ∀ i, n₀ ≤ orbit n i) (R : List (ℕ × ℕ)) :
    ∀ u, startSuccProd n u R * n₀ ^ R.length ≤ (n₀ + 1) ^ R.length * startProd n u R := by
  induction R with
  | nil => intro u; simp [startProd, startSuccProd]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u
    have ih' := ih (u + k + l)
    have hx := hmin u
    have h1 : (orbit n u + 1) * n₀ ≤ (n₀ + 1) * orbit n u := by nlinarith
    simp only [startProd, startSuccProd, List.length_cons]
    calc (orbit n u + 1) * startSuccProd n (u + k + l) R * n₀ ^ (R.length + 1)
        = ((orbit n u + 1) * n₀) * (startSuccProd n (u + k + l) R * n₀ ^ R.length) := by ring
      _ ≤ ((n₀ + 1) * orbit n u) * ((n₀ + 1) ^ R.length * startProd n (u + k + l) R) := Nat.mul_le_mul h1 ih'
      _ = (n₀ + 1) ^ (R.length + 1) * (orbit n u * startProd n (u + k + l) R) := by ring

/-- **`Q ≤ 2^r P`** for a positive `n`. -/
theorem runs_double {n : ℕ} (hn : 0 < n) (R : List (ℕ × ℕ)) :
    ∀ u, startSuccProd n u R ≤ 2 ^ R.length * startProd n u R := by
  induction R with
  | nil => intro u; simp [startProd, startSuccProd]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u
    have ih' := ih (u + k + l)
    have hx := orbit_pos hn u
    simp only [startProd, startSuccProd, List.length_cons]
    calc (orbit n u + 1) * startSuccProd n (u + k + l) R ≤ (2 * orbit n u) * (2 ^ R.length * startProd n (u + k + l) R) :=
          Nat.mul_le_mul (by omega) ih'
      _ = 2 ^ (R.length + 1) * (orbit n u * startProd n (u + k + l) R) := by ring

/-- **The chain**: `2^m ≤ (x + 1)^{e(r)}`, `x` the first start. -/
theorem runs_chain {n : ℕ} (R : List (ℕ × ℕ)) :
    ∀ u, RunsFrom n u R → 2 ^ runOdd R ≤ (orbit n u + 1) ^ runExp R.length := by
  induction R with
  | nil => intro u _; simp [runOdd, runExp]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u h
    simp only [RunsFrom] at h
    obtain ⟨hk, hl, ho, he, hR⟩ := h
    obtain ⟨-, -, hd, hc⟩ := run_facts hk ho he
    have ih' := ih _ hR
    simp only [runOdd, List.length_cons, runExp]
    calc 2 ^ (k + runOdd R) = 2 ^ k * 2 ^ runOdd R := pow_add _ _ _
      _ ≤ (orbit n u + 1) * (orbit n (u + k + l) + 1) ^ runExp R.length := Nat.mul_le_mul hd ih'
      _ ≤ (orbit n u + 1) * ((orbit n u + 1) ^ 3) ^ runExp R.length :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
      _ = (orbit n u + 1) ^ (3 * runExp R.length + 1) := by rw [← pow_mul, pow_succ]; ring

/-! ## 3. Every cycle is a list of runs -/

/-- **A stretch that begins odd and ends even is a list of runs.** -/
theorem runs_exist (n : ℕ) (N : ℕ) :
    ∀ u : ℕ, 0 < N → orbit n u % 2 = 1 → orbit n (u + N - 1) % 2 = 0 →
      ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom n u R ∧ runLen R = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u hN h0 hlast
  classical
  have hex : ∃ i, i < N ∧ orbit n (u + i) % 2 = 0 :=
    ⟨N - 1, by omega, by rw [show u + (N - 1) = u + N - 1 by omega]; exact hlast⟩
  set k := Nat.find hex with hkdef
  have hk := Nat.find_spec hex
  rw [← hkdef] at hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have := hk.2
      rw [h, add_zero] at this
      omega
    · exact h
  have hodd : ∀ i < k, orbit n (u + i) % 2 = 1 := by
    intro i hi
    have := Nat.find_min hex (by rw [← hkdef]; exact hi)
    push_neg at this
    have := this (by omega)
    omega
  by_cases hex2 : ∃ j, k + j < N ∧ orbit n (u + k + j) % 2 = 1
  · set l := Nat.find hex2 with hldef
    have hl := Nat.find_spec hex2
    rw [← hldef] at hl
    have hl0 : 0 < l := by
      rcases Nat.eq_zero_or_pos l with h | h
      · have := hl.2
        rw [h, add_zero] at this
        have := hk.2
        omega
      · exact h
    have heven : ∀ j < l, orbit n (u + k + j) % 2 = 0 := by
      intro j hj
      have := Nat.find_min hex2 (by rw [← hldef]; exact hj)
      push_neg at this
      have := this (by omega)
      omega
    obtain ⟨R, -, hR, hRlen⟩ := ih (N - (k + l)) (by omega) (u + k + l) (by omega) hl.2
      (by rw [show u + k + l + (N - (k + l)) - 1 = u + N - 1 by omega]; exact hlast)
    refine ⟨(k, l) :: R, by simp, ?_, ?_⟩
    · simp only [RunsFrom]
      exact ⟨hk0, hl0, hodd, heven, hR⟩
    · simp only [runLen]
      omega
  · push_neg at hex2
    refine ⟨[(k, N - k)], by simp, ?_, ?_⟩
    · simp only [RunsFrom]
      refine ⟨hk0, by omega, hodd, fun j hj => ?_, trivial⟩
      have := hex2 j (by omega)
      omega
    · simp only [runLen]
      omega

/-- On a cycle the orbit is periodic. -/
theorem orbit_mod {n K : ℕ} (hK : orbit n K = n) (i : ℕ) : orbit n i = orbit n (i % K) := by
  have hq : ∀ q, orbit n (K * q) = n := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [mul_add, mul_one, orbit_add_steps, ih, hK]
  conv_lhs => rw [← Nat.div_add_mod i K]
  rw [orbit_add_steps, hq]

/-- **Every cycle is a list of runs, read from its least element.** -/
theorem cycle_decompose {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ t < K, (∀ i, orbit n t ≤ orbit (orbit n t) i) ∧ orbit (orbit n t) K = orbit n t ∧
      ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom (orbit n t) 0 R ∧ runLen R = K := by
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image (range K) (orbit n) ⟨0, mem_range.2 hK0⟩
  rw [mem_range] at ht
  refine ⟨t, ht, ?_⟩
  have hmin : ∀ i, orbit n t ≤ orbit (orbit n t) i := by
    intro i
    have h := htmin ((t + i) % K) (mem_range.2 (Nat.mod_lt _ hK0))
    rw [← orbit_mod hK (t + i)] at h
    rw [← orbit_add_steps]
    exact h
  have hback : orbit (orbit n t) K = orbit n t := by
    rw [← orbit_add_steps, orbit_mod hK (t + K), Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  refine ⟨hmin, hback, ?_⟩
  set n₀ := orbit n t with hn₀
  have hpos : 0 < n₀ := orbit_pos hn t
  have hodd : orbit n₀ 0 % 2 = 1 := by
    rw [orbit_zero]
    by_contra h
    have h0 : n₀ % 2 = 0 := by omega
    have h1 := hmin 1
    rw [show (1 : ℕ) = 0 + 1 from rfl, orbit_succ, orbit_zero] at h1
    have h2 := two_mul_T n₀
    rw [if_pos h0] at h2
    omega
  have hlast : orbit n₀ (0 + K - 1) % 2 = 0 := by
    rw [zero_add]
    by_contra h
    have h1 : orbit n₀ (K - 1) % 2 ≠ 0 := by omega
    have h2 := two_mul_T (orbit n₀ (K - 1))
    rw [if_neg h1] at h2
    have h3 : orbit n₀ K = T (orbit n₀ (K - 1)) := by
      rw [← orbit_succ, Nat.sub_add_cancel hK0]
    have h4 := hmin (K - 1)
    rw [hback] at h3
    omega
  exact runs_exist n₀ K 0 hK0 hodd hlast

/-! ## 4. The bound -/

/-- **The heat of a cycle read from its least element is below `r/n₀`**, and positive. -/
theorem runs_cycle_heat {n₀ : ℕ} {R : List (ℕ × ℕ)} (hn : 0 < n₀) (hR : R ≠ []) (hruns : RunsFrom n₀ 0 R)
    (hback : orbit n₀ (runLen R) = n₀) (hmin : ∀ i, n₀ ≤ orbit n₀ i) :
    3 ^ runOdd R < 2 ^ runLen R ∧ 0 < logForm (runLen R) (runOdd R) ∧
      logForm (runLen R) (runOdd R) < R.length / n₀ ∧ runLen R < 2 * runOdd R + R.length := by
  obtain ⟨⟨k, l⟩, R', rfl⟩ := List.exists_cons_of_ne_nil hR
  have hlow := runs_lower_lt hruns
  have hup := runs_upper_lt hn hruns
  rw [zero_add, hback, orbit_zero] at hlow hup
  set K := runLen ((k, l) :: R')
  set m := runOdd ((k, l) :: R')
  set r := ((k, l) :: R').length
  set P := startProd n₀ 0 ((k, l) :: R')
  set Q := startSuccProd n₀ 0 ((k, l) :: R')
  have h3 : 3 ^ m < 2 ^ K := Nat.lt_of_mul_lt_mul_right hlow
  have hP := startProd_pos hn ((k, l) :: R') 0
  have hup' : 2 ^ K * P < 3 ^ m * Q := by
    have : 2 ^ K * P * n₀ < 3 ^ m * Q * n₀ := by
      calc 2 ^ K * P * n₀ = 2 ^ K * n₀ * P := by ring
        _ < 3 ^ m * n₀ * Q := hup
        _ = 3 ^ m * Q * n₀ := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hmin' := runs_min hmin ((k, l) :: R') 0
  have hdbl := runs_double hn ((k, l) :: R') 0
  have hpos : 0 < logForm K m := (logForm_pos_iff _ _).2 h3
  refine ⟨h3, hpos, ?_, ?_⟩
  · -- `e^Λ < Q/P ≤ ((n₀ + 1)/n₀)^r`
    have hnR : (0 : ℝ) < n₀ := by exact_mod_cast hn
    have hPR : (0 : ℝ) < P := by exact_mod_cast hP
    have hupR : (2 : ℝ) ^ K * P < 3 ^ m * Q := by exact_mod_cast hup'
    have hminR : (Q : ℝ) * n₀ ^ r ≤ (n₀ + 1) ^ r * P := by exact_mod_cast hmin'
    have h3R : (0 : ℝ) < 3 ^ m := by positivity
    have hE : exp (logForm K m) < ((n₀ + 1) / n₀) ^ r := by
      rw [exp_logForm, div_pow, div_lt_div_iff₀ h3R (by positivity)]
      have h1 : (2 : ℝ) ^ K * n₀ ^ r * P < 3 ^ m * Q * n₀ ^ r := by
        have := mul_lt_mul_of_pos_right hupR (by positivity : (0 : ℝ) < n₀ ^ r)
        linarith [this]
      have h2 : (3 : ℝ) ^ m * Q * n₀ ^ r ≤ 3 ^ m * ((n₀ + 1) ^ r * P) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hminR h3R.le
      have h4 : (2 : ℝ) ^ K * n₀ ^ r * P < (n₀ + 1) ^ r * 3 ^ m * P := by linarith
      have := lt_of_mul_lt_mul_right h4 hPR.le
      linarith
    have hb : (0 : ℝ) < ((n₀ + 1) / n₀) ^ r := by positivity
    have hlt : logForm K m < log (((n₀ + 1) / n₀) ^ r) := (Real.lt_log_iff_exp_lt hb).2 hE
    rw [Real.log_pow] at hlt
    have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n₀ + 1) / n₀)
    have : ((n₀ : ℝ) + 1) / n₀ - 1 = 1 / n₀ := by rw [div_sub_one hnR.ne']; ring
    rw [this] at hl
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    calc logForm K m < r * log ((n₀ + 1) / n₀) := hlt
      _ ≤ r * (1 / n₀) := mul_le_mul_of_nonneg_left hl hr0
      _ = r / n₀ := by ring
  · -- `2^K < 2^r 3^m ≤ 2^{r + 2m}`
    have h1 : 2 ^ K * P < 3 ^ m * (2 ^ r * P) :=
      lt_of_lt_of_le hup' (Nat.mul_le_mul_left _ hdbl)
    have h2 : 2 ^ K < 3 ^ m * 2 ^ r := by
      have : 2 ^ K * P < 3 ^ m * 2 ^ r * P := by rw [mul_assoc]; exact h1
      exact Nat.lt_of_mul_lt_mul_right this
    have h34 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) _
    have h5 : 2 ^ K < 2 ^ (2 * m + r) := by
      rw [pow_add, pow_mul]
      norm_num
      calc 2 ^ K < 3 ^ m * 2 ^ r := h2
        _ ≤ 4 ^ m * 2 ^ r := Nat.mul_le_mul_right _ h34
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h5

set_option maxHeartbeats 1000000 in
/-- **A cycle with `r` runs, read from its least element, has `K < (8·10¹³ · 3^r (r + 1))²` steps.** -/
theorem runs_cycle_bound {n₀ : ℕ} {R : List (ℕ × ℕ)} (hn : 0 < n₀) (hR : R ≠ []) (hruns : RunsFrom n₀ 0 R)
    (hback : orbit n₀ (runLen R) = n₀) (hmin : ∀ i, n₀ ≤ orbit n₀ i) :
    ((runLen R : ℕ) : ℝ) < (8 * 10 ^ 13 * 3 ^ R.length * (R.length + 1)) ^ 2 := by
  obtain ⟨h3, hpos, hheat, hKm⟩ := runs_cycle_heat hn hR hruns hback hmin
  set K := runLen R with hKdef
  set m := runOdd R with hmdef
  set r := R.length with hrdef
  have hr1 : 1 ≤ r := by
    have := List.length_pos_of_ne_nil hR
    omega
  have hm1 : 1 ≤ m := by
    obtain ⟨⟨k, l⟩, R', hR'⟩ := List.exists_cons_of_ne_nil hR
    have hk : 0 < k := by
      have h := hruns
      rw [hR'] at h
      simp only [RunsFrom] at h
      exact h.1
    have : runOdd R = k + runOdd R' := by rw [hR']; rfl
    omega
  have hmK : m ≤ K := by
    by_contra h
    push_neg at h
    have : 2 ^ K < 3 ^ m := by
      calc 2 ^ K < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) h
        _ ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) _
    omega
  have hK1 : 1 ≤ K := le_trans hm1 hmK
  set L := twoLogL K m with hLdef
  set X := 3000000 * (L : ℝ) ^ 4 with hXdef
  -- the floor: `n₀ < r e^X`
  have hfl := twoLog_lower K m (by omega) (by omega)
  rw [← logForm_eq_twoLog, abs_of_pos hpos] at hfl
  have hnR : (0 : ℝ) < n₀ := by exact_mod_cast hn
  have h1 : exp (-X) < r / n₀ := lt_of_le_of_lt hfl hheat
  rw [lt_div_iff₀ hnR] at h1
  have hX0 : 0 ≤ X := by positivity
  have hnX : (n₀ : ℝ) < r * exp X := by
    have he : exp (-X) * exp X = 1 := by rw [← exp_add]; simp
    calc (n₀ : ℝ) = exp (-X) * n₀ * exp X := by rw [mul_comm (exp (-X)), mul_assoc, he, mul_one]
      _ < r * exp X := mul_lt_mul_of_pos_right h1 (exp_pos X)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hn1 : (n₀ : ℝ) + 1 < exp (r + X) := by
    have hrexp : (r : ℝ) + 1 ≤ exp r := by have := add_one_le_exp (r : ℝ); linarith
    have : (n₀ : ℝ) + 1 < (r + 1) * exp X := by have := one_le_exp hX0; nlinarith
    calc (n₀ : ℝ) + 1 < (r + 1) * exp X := this
      _ ≤ exp r * exp X := mul_le_mul_of_nonneg_right hrexp (exp_pos X).le
      _ = exp (r + X) := (exp_add _ _).symm
  -- the chain: `2^m ≤ (n₀ + 1)^{3^r}`
  have hch := runs_chain R 0 hruns
  rw [orbit_zero] at hch
  have hch' : 2 ^ m ≤ (n₀ + 1) ^ (3 ^ r) :=
    le_trans hch (Nat.pow_le_pow_right (by omega) (runExp_lt r).le)
  -- `2^K < 2^r (n₀ + 1)^{2·3^r}`
  have h2K : 2 ^ K ≤ 2 ^ r * ((n₀ + 1) ^ (3 ^ r)) ^ 2 := by
    calc 2 ^ K ≤ 2 ^ (2 * m + r) := Nat.pow_le_pow_right (by norm_num) hKm.le
      _ = 2 ^ r * (2 ^ m) ^ 2 := by rw [show 2 * m + r = r + m * 2 by ring, pow_add, pow_mul]
      _ ≤ 2 ^ r * ((n₀ + 1) ^ (3 ^ r)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch' 2)
  have h2KR : (2 : ℝ) ^ K ≤ 2 ^ r * (((n₀ : ℝ) + 1) ^ (3 ^ r)) ^ 2 := by exact_mod_cast h2K
  have hpow : (((n₀ : ℝ) + 1) ^ (3 ^ r)) ^ 2 < (exp (r + X) ^ (3 ^ r)) ^ 2 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
    exact pow_lt_pow_left₀ hn1 (by positivity) (by positivity)
  have hexp2 : (exp (r + X) ^ (3 ^ r)) ^ 2 = exp (2 * 3 ^ r * (r + X)) := by
    rw [← exp_nat_mul, ← exp_nat_mul]; push_cast; ring_nf
  have h2r : (2 : ℝ) ^ r ≤ exp r := by
    have h2e : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ r ≤ exp 1 ^ r := pow_le_pow_left₀ (by norm_num) h2e r
      _ = exp r := by rw [← exp_nat_mul, mul_one]
  have hK2 : (2 : ℝ) ^ K < exp (r + 2 * 3 ^ r * (r + X)) := by
    rw [exp_add]
    calc (2 : ℝ) ^ K ≤ 2 ^ r * (((n₀ : ℝ) + 1) ^ (3 ^ r)) ^ 2 := h2KR
      _ < 2 ^ r * exp (2 * 3 ^ r * (r + X)) := by
          rw [← hexp2]; exact mul_lt_mul_of_pos_left hpow (by positivity)
      _ ≤ exp r * exp (2 * 3 ^ r * (r + X)) := mul_le_mul_of_nonneg_right h2r (exp_pos _).le
  -- `e^{K/2} ≤ 2^K`
  have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have h2 : exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hk2 : exp ((K : ℝ) / 2) ≤ 2 ^ K := by
    rw [show (K : ℝ) / 2 = K * (1 / 2) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le he2 K
  have hKX : (K : ℝ) < 2 * r + 4 * 3 ^ r * r + 4 * 3 ^ r * X := by
    have := exp_lt_exp.1 (lt_of_le_of_lt hk2 hK2)
    nlinarith
  -- `L ≤ 50 K^{1/8}`
  have hKR1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set u := (K : ℝ) ^ ((1 : ℝ) / 8) with hudef
  have hu1 : 1 ≤ u := Real.one_le_rpow hKR1 (by norm_num)
  have hu8 : u ^ 8 = (K : ℝ) := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlogK : log (K : ℝ) ≤ 8 * u := by
    have := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ K) (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← hudef] at this
    linarith [show u / (1 / 8) = 8 * u by ring]
  have hlog0 : 0 ≤ log (K : ℝ) := Real.log_nonneg hKR1
  have hmax : max K m = K := max_eq_left hmK
  have hL : (L : ℝ) ≤ 50 * u := by
    have hc : (⌈log ((max K m : ℕ) : ℝ)⌉₊ : ℝ) < log (K : ℝ) + 1 := by
      rw [hmax]; exact Nat.ceil_lt_add_one hlog0
    rw [hLdef, twoLogL, Nat.cast_max]
    apply max_le
    · push_cast; linarith
    · linarith
  have hL4 : (L : ℝ) ^ 4 ≤ 6250000 * u ^ 4 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg L) hL 4
    linarith [show (50 * u) ^ 4 = 6250000 * u ^ 4 by ring]
  -- `K = u^8 < C u^4`, so `K < C²`
  have h3r : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  set C : ℝ := 75000000000000 * 3 ^ r + 4 * 3 ^ r * r + 2 * r with hCdef
  have hu4 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu1
  have hK8 : u ^ 8 < C * u ^ 4 := by
    rw [hu8]
    rw [hXdef] at hKX
    have hrr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : 4 * 3 ^ r * (3000000 * (L : ℝ) ^ 4) ≤ 75000000000000 * 3 ^ r * u ^ 4 := by
      have : 4 * 3 ^ r * (3000000 * (L : ℝ) ^ 4) ≤ 4 * 3 ^ r * (3000000 * (6250000 * u ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      linarith [show (4 : ℝ) * 3 ^ r * (3000000 * (6250000 * u ^ 4)) = 75000000000000 * 3 ^ r * u ^ 4 by ring]
    have hB : (4 * 3 ^ r * r + 2 * r : ℝ) ≤ (4 * 3 ^ r * r + 2 * r) * u ^ 4 := by
      have h0 : (0 : ℝ) ≤ 4 * 3 ^ r * r + 2 * r := by positivity
      have := mul_le_mul_of_nonneg_left hu4 h0
      linarith
    have hCu : C * u ^ 4 = 75000000000000 * 3 ^ r * u ^ 4 + (4 * 3 ^ r * r + 2 * r) * u ^ 4 := by
      rw [hCdef]; ring
    rw [hCu]
    linarith
  have hu4C : u ^ 4 < C := by
    have : u ^ 4 * u ^ 4 < C * u ^ 4 := by rw [← pow_add]; exact hK8
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hC : C ≤ 8 * 10 ^ 13 * 3 ^ r * (r + 1) := by
    rw [hCdef]
    have hrr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hr3 : (r : ℝ) ≤ 3 ^ r * r := by
      have := mul_le_mul_of_nonneg_right h3r hrr
      linarith
    have hb0 : (0 : ℝ) ≤ 3 ^ r * r := by positivity
    have e : (8 : ℝ) * 10 ^ 13 * 3 ^ r * (r + 1) = 80000000000000 * (3 ^ r * r) + 80000000000000 * 3 ^ r := by
      norm_num; ring
    rw [e]
    linarith
  calc (K : ℝ) = (u ^ 4) ^ 2 := by rw [← pow_mul, hu8]
    _ < C ^ 2 := pow_lt_pow_left₀ hu4C (by positivity) (by norm_num)
    _ ≤ (8 * 10 ^ 13 * 3 ^ r * (r + 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hC 2

/-- **Every Collatz cycle is a list of runs, and a cycle with `r` runs has `K < (8·10¹³ · 3^r (r + 1))²` steps.** For a closed orbit
of a positive `n` with `K ≥ 1` steps: read from its least element `orbit n t`, the cycle is a list of `r ≥ 1` runs of total length `K`,
and `K < (8·10¹³ · 3^r (r + 1))²`. -/
theorem cycle_runs {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ t < K, ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom (orbit n t) 0 R ∧ runLen R = K ∧
      (K : ℝ) < (8 * 10 ^ 13 * 3 ^ R.length * (R.length + 1)) ^ 2 := by
  obtain ⟨t, ht, hmin, hback, R, hR, hruns, hlen⟩ := cycle_decompose hn hK0 hK
  refine ⟨t, ht, R, hR, hruns, hlen, ?_⟩
  have := runs_cycle_bound (orbit_pos hn t) hR hruns (by rw [hlen]; exact hback) hmin
  rw [hlen] at this
  exact this

end RH.Collatz
