import Vendor.Whole.Dec27.Collatz.CycleRuns

/-!
# The start ratios multiply to one: every start rides the naive staircase

Tom, 2026-12-27: "Use the product", "Rework the chain so the start ratios multiply to one; aim for an r-free bound".

**The product** (§1). Over a list of runs with starts `b₀, b₁, …` the run identity `RH.Collatz.run_step` multiplies to
`2^K · y · ∏ bⱼ = x · ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})` (**`runs_class`**, `factorProd`), `x` the first start and `y` the end: the general
form of `RH.Collatz.tworun_class`. On a cycle `y = x`, and the start ratios `bⱼ₊₁/bⱼ` multiply to one:
`2^K ∏ bⱼ = ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})` (**`runs_ratios_one`**).

**The staircase** (§2). Cut the runs after any `j` of them (`runsFrom_append`). The start `bⱼ` there satisfies
`3^{mⱼ} n₀ ≤ 2^{Kⱼ} bⱼ` and `2^{Kⱼ} bⱼ n₀^j ≤ 3^{mⱼ} n₀ (n₀ + 1)^j` (**`runs_staircase`**), `Kⱼ`, `mⱼ` the steps and odd steps before it:

  `n₀ · 3^{mⱼ}/2^{Kⱼ} ≤ bⱼ ≤ n₀ (1 + 1/n₀)^j · 3^{mⱼ}/2^{Kⱼ}`.

Each start is the least element carried along the naive staircase `3^{mⱼ}/2^{Kⱼ} = e^{−Λⱼ}`, `Λⱼ = Kⱼ log 2 − mⱼ log 3` the partial
heat, to within `(1 + 1/n₀)^j`. The product fixes only the last step, `Λ_r = Λ`; the intermediate `Λⱼ` are free. The `r` in
`RH.Collatz.cycle_runs` is the height of this staircase: the run of `kⱼ` odd steps needs `2^{kⱼ} ≤ bⱼ + 1`, and `bⱼ` is `n₀ e^{−Λⱼ}`.

**Repetition** (§3). `1 → 2 → 1` gone round `t` times is a cycle of `K = 2t` steps (`trivial_repeat`) read as `t` runs
(`trivial_repeat_runs`). So a bound on `K` that does not grow with `r` cannot hold for every cycle; it can hold only for the least
period.

**Triviality check.** `runs_class` is `run_step` multiplied along the list; `runs_staircase` is `runs_lower`, `runs_upper` and
`runs_min` on a prefix. What is added is where the `r` lives: in the partial heats `Λⱼ`, which the product of the ratios leaves free.
**Not here:** an `r`-free bound for the least period.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real

/-! ## 1. The start ratios multiply to one -/

/-- The product of the run factors `3^k (b + 1) − 2^k` over the runs. -/
def factorProd (n : ℕ) : ℕ → List (ℕ × ℕ) → ℤ
  | _, [] => 1
  | u, (k, l) :: R => (3 ^ k * ((orbit n u : ℤ) + 1) - 2 ^ k) * factorProd n (u + k + l) R

/-- **The product of the run identities**: `2^K y ∏ bⱼ = x ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})`. -/
theorem runs_class {n : ℕ} (R : List (ℕ × ℕ)) :
    ∀ u, RunsFrom n u R →
      (2 : ℤ) ^ runLen R * orbit n (u + runLen R) * startProd n u R = orbit n u * factorProd n u R := by
  induction R with
  | nil => intro u _; simp [runLen, startProd, factorProd]
  | cons p R ih =>
    obtain ⟨k, l⟩ := p
    intro u h
    simp only [RunsFrom] at h
    obtain ⟨hk, hl, ho, he, hR⟩ := h
    have e := run_step ho he
    have e' : (2 : ℤ) ^ (k + l) * orbit n (u + k + l) = 3 ^ k * ((orbit n u : ℤ) + 1) - 2 ^ k := by
      have : (2 : ℤ) ^ k * (2 ^ l * orbit n (u + k + l) + 1) = 3 ^ k * (orbit n u + 1) := by exact_mod_cast e
      rw [pow_add]
      linear_combination this
    have ih' := ih _ hR
    simp only [runLen, startProd, factorProd]
    push_cast
    rw [show u + (k + l + runLen R) = u + k + l + runLen R by ring, pow_add]
    calc (2 : ℤ) ^ (k + l) * 2 ^ runLen R * orbit n (u + k + l + runLen R) * (orbit n u * startProd n (u + k + l) R)
        = orbit n u * (2 ^ (k + l) * (2 ^ runLen R * orbit n (u + k + l + runLen R) * startProd n (u + k + l) R)) := by
          ring
      _ = orbit n u * (2 ^ (k + l) * (orbit n (u + k + l) * factorProd n (u + k + l) R)) := by rw [ih']
      _ = orbit n u * ((2 ^ (k + l) * orbit n (u + k + l)) * factorProd n (u + k + l) R) := by ring
      _ = orbit n u * ((3 ^ k * ((orbit n u : ℤ) + 1) - 2 ^ k) * factorProd n (u + k + l) R) := by rw [e']

/-- **On a cycle the start ratios multiply to one**: `2^K ∏ bⱼ = ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})`. -/
theorem runs_ratios_one {n₀ : ℕ} (hn : 0 < n₀) {R : List (ℕ × ℕ)} (hruns : RunsFrom n₀ 0 R)
    (hback : orbit n₀ (runLen R) = n₀) :
    (2 : ℤ) ^ runLen R * startProd n₀ 0 R = factorProd n₀ 0 R := by
  have h := runs_class R 0 hruns
  rw [zero_add, hback, orbit_zero] at h
  have hn' : (n₀ : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ hn'
  linear_combination h

/-! ## 2. Every start rides the naive staircase -/

theorem runLen_append (R₁ R₂ : List (ℕ × ℕ)) : runLen (R₁ ++ R₂) = runLen R₁ + runLen R₂ := by
  induction R₁ with
  | nil => simp [runLen]
  | cons p R₁ ih =>
    obtain ⟨k, l⟩ := p
    simp only [List.cons_append, runLen, ih]
    ring

theorem runOdd_append (R₁ R₂ : List (ℕ × ℕ)) : runOdd (R₁ ++ R₂) = runOdd R₁ + runOdd R₂ := by
  induction R₁ with
  | nil => simp [runOdd]
  | cons p R₁ ih =>
    obtain ⟨k, l⟩ := p
    simp only [List.cons_append, runOdd, ih]
    ring

/-- **Cutting the runs**: runs from `u` of `R₁ ++ R₂` are runs of `R₁` from `u` and of `R₂` from where `R₁` ends. -/
theorem runsFrom_append {n : ℕ} (R₁ R₂ : List (ℕ × ℕ)) :
    ∀ u, RunsFrom n u (R₁ ++ R₂) ↔ RunsFrom n u R₁ ∧ RunsFrom n (u + runLen R₁) R₂ := by
  induction R₁ with
  | nil => intro u; simp [RunsFrom, runLen]
  | cons p R₁ ih =>
    obtain ⟨k, l⟩ := p
    intro u
    simp only [List.cons_append, RunsFrom, runLen, ih (u + k + l)]
    rw [show u + k + l + runLen R₁ = u + (k + l + runLen R₁) by ring]
    tauto

/-- **The staircase**: after `j` runs, `3^{mⱼ} n₀ ≤ 2^{Kⱼ} bⱼ` and `2^{Kⱼ} bⱼ n₀^j ≤ 3^{mⱼ} n₀ (n₀ + 1)^j`: the start is the least element
carried along `3^{mⱼ}/2^{Kⱼ}`, to within `(1 + 1/n₀)^j`. -/
theorem runs_staircase {n₀ : ℕ} (hn : 0 < n₀) (hmin : ∀ i, n₀ ≤ orbit n₀ i) {R₁ R₂ : List (ℕ × ℕ)}
    (hruns : RunsFrom n₀ 0 (R₁ ++ R₂)) :
    3 ^ runOdd R₁ * n₀ ≤ 2 ^ runLen R₁ * orbit n₀ (runLen R₁) ∧
      2 ^ runLen R₁ * orbit n₀ (runLen R₁) * n₀ ^ R₁.length ≤ 3 ^ runOdd R₁ * n₀ * (n₀ + 1) ^ R₁.length := by
  have h1 := ((runsFrom_append R₁ R₂ 0).1 hruns).1
  have hlow := runs_lower R₁ 0 h1
  have hup := runs_upper R₁ 0 h1
  have hmn := runs_min hmin R₁ 0
  rw [zero_add, orbit_zero] at hlow hup
  refine ⟨hlow, ?_⟩
  have hP := startProd_pos hn R₁ 0
  set P := startProd n₀ 0 R₁
  set Q := startSuccProd n₀ 0 R₁
  have : 2 ^ runLen R₁ * orbit n₀ (runLen R₁) * n₀ ^ R₁.length * P ≤
      3 ^ runOdd R₁ * n₀ * (n₀ + 1) ^ R₁.length * P := by
    calc 2 ^ runLen R₁ * orbit n₀ (runLen R₁) * n₀ ^ R₁.length * P
        = 2 ^ runLen R₁ * orbit n₀ (runLen R₁) * P * n₀ ^ R₁.length := by ring
      _ ≤ 3 ^ runOdd R₁ * n₀ * Q * n₀ ^ R₁.length := Nat.mul_le_mul_right _ hup
      _ = 3 ^ runOdd R₁ * n₀ * (Q * n₀ ^ R₁.length) := by ring
      _ ≤ 3 ^ runOdd R₁ * n₀ * ((n₀ + 1) ^ R₁.length * P) := Nat.mul_le_mul_left _ hmn
      _ = 3 ^ runOdd R₁ * n₀ * (n₀ + 1) ^ R₁.length * P := by ring
  exact Nat.le_of_mul_le_mul_right this hP

/-- **The staircase on a cycle**: every start of a cycle read from its least element is that element carried along the naive
staircase. -/
theorem cycle_staircase {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ t < K, ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom (orbit n t) 0 R ∧ runLen R = K ∧
      (2 : ℤ) ^ K * startProd (orbit n t) 0 R = factorProd (orbit n t) 0 R ∧
      ∀ R₁ R₂ : List (ℕ × ℕ), R₁ ++ R₂ = R →
        3 ^ runOdd R₁ * orbit n t ≤ 2 ^ runLen R₁ * orbit (orbit n t) (runLen R₁) ∧
          2 ^ runLen R₁ * orbit (orbit n t) (runLen R₁) * orbit n t ^ R₁.length ≤
            3 ^ runOdd R₁ * orbit n t * (orbit n t + 1) ^ R₁.length := by
  obtain ⟨t, ht, hmin, hback, R, hR, hruns, hlen⟩ := cycle_decompose hn hK0 hK
  refine ⟨t, ht, R, hR, hruns, hlen, ?_, ?_⟩
  · rw [← hlen]
    exact runs_ratios_one (orbit_pos hn t) hruns (by rw [hlen]; exact hback)
  · intro R₁ R₂ hsplit
    rw [← hsplit] at hruns
    exact runs_staircase (orbit_pos hn t) hmin hruns

/-! ## 3. Repetition -/

/-- `1 → 2 → 1` gone round `t` times: `orbit 1 (2t) = 1`. -/
theorem trivial_repeat (t : ℕ) : orbit 1 (2 * t) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mul_add, mul_one, orbit_add_steps, ih, orbit_one_two]

/-- The `t` runs of `1 → 2 → 1` gone round `t` times. -/
def trivialRuns : ℕ → List (ℕ × ℕ)
  | 0 => []
  | t + 1 => (1, 1) :: trivialRuns t

theorem trivialRuns_len (t : ℕ) : runLen (trivialRuns t) = 2 * t ∧ (trivialRuns t).length = t := by
  induction t with
  | zero => simp [trivialRuns, runLen]
  | succ t ih => obtain ⟨h1, h2⟩ := ih; simp only [trivialRuns, runLen, List.length_cons]; omega

/-- **`1 → 2 → 1` gone round `t` times is a cycle of `2t` steps read as `t` runs**: a bound on `K` that does not grow with `r` can
hold only for the least period. -/
theorem trivial_repeat_runs (t : ℕ) :
    orbit 1 (2 * t) = 1 ∧ RunsFrom 1 0 (trivialRuns t) ∧ runLen (trivialRuns t) = 2 * t ∧ (trivialRuns t).length = t := by
  refine ⟨trivial_repeat t, ?_, (trivialRuns_len t).1, (trivialRuns_len t).2⟩
  have key : ∀ t u, RunsFrom 1 (2 * u) (trivialRuns t) := by
    intro t
    induction t with
    | zero => intro u; simp [trivialRuns, RunsFrom]
    | succ t ih =>
      intro u
      simp only [trivialRuns, RunsFrom]
      refine ⟨by norm_num, by norm_num, fun i hi => ?_, fun i hi => ?_, ?_⟩
      · have : i = 0 := by omega
        subst this
        rw [add_zero, trivial_repeat]
      · have : i = 0 := by omega
        subst this
        rw [add_zero, show 2 * u + 1 = 2 * u + 1 from rfl, orbit_add_steps, trivial_repeat]
        decide
      · rw [show 2 * u + 1 + 1 = 2 * (u + 1) by ring]
        exact ih (u + 1)
  have := key t 0
  simpa using this

end RH.Collatz
