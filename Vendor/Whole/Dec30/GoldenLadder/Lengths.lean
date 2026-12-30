import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive
import Vendor.Whole.Dec27.SeedShell.TenTriangles

/-!
# The golden ladder: every shell `F(2m)` of `E₈` through the golden window

Tom, 2026-12-30: "and we can use the phi idnetitifes all the way up", then "Prove it in Lean", "General length identity for every
rung, plus the counts at 19 and 29 as kernel checks".

**What the tree had**, used here by name: the floor `⌊F(2m) φ⌋ = F(2m + 1) − 1` and the odd rungs `n + ⌊nφ⌋ φ = L_m φ^(m+1)`
(`RH.SeedShell.fib_floor`, `shell_length`); the two squared lengths of a lattice vector, `n + kφ` here and `n + kψ` across
(`RH.SeedShell.two_lengths`); the window at the one shell 55 (`window_fifty_five`) and the count there (`shell_fifty_five`); the
fold of `E₈` onto the icosian ring, one to one and onto (`RH.Connect.H4Fold.foldHom_injective`, `RH.SeedShell.mem_iff`), and its
step by `φ` both ways (`phi_smul_mem`, `phi_inv_smul_mem`).

* **`ladder_length`**: for every `m`, `F(2m) + ⌊F(2m) φ⌋ φ = φ^(2m+1) − φ`. One identity for every rung.
* `ladder_length_odd` (the tree's `shell_length`): `= L_m φ^(m+1)` for odd `m`. **`ladder_length_even`**: `= √5 F_m φ^(m+1)` for
  even `m`, and `ladder_length_even'`: `= (2 + φ) F_m φ^m`.
* **`window_shell`**: for every whole number `n`, a lattice vector of norm `2n` lies in the golden window (squared length across
  less than `1/φ`) exactly when its squared length here is `n + ⌊nφ⌋ φ`. The window lets one length through at every shell, not
  only at 55: the floor picks it.
* **`window_rung`**: at the shell `n = F(2m)` that length is `φ^(2m+1) − φ`.
* **`scale_count`**: the step by `φ^k` matches the vectors of squared length `(φ^k)² c` one to one with the icosians of squared
  length `c`.
* **`rung_count_odd`**, **`rung_count_even`**: the shell `F(2m)` in the window has as many points as there are icosians of
  squared length `L_m` (odd `m`) or `(2 + φ) F_m` (even `m`).

**What it teaches.** The golden window reads every shell of `E₈` with the same rule, the floor of `nφ`, and on the Fibonacci
shells the floor is a Fibonacci number less one, so the length is a power of `φ` less `φ`. Up to a unit that length is a Lucas
number on the odd rungs and `√5` times a Fibonacci number on the even ones. Counting the shell is then counting the icosians of
one norm; at the norms `11`, `19`, `29` that count is `Counts.lean`.

**Triviality check.** `ladder_length` is Binet's formula after the floor; `window_shell` is the floor's two inequalities read off
`two_lengths`. The content is that one rule covers every shell and every rung, with no case of its own at 55.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### One identity for every rung -/

/-- **The length at the shell `F(2m)`, for every `m`**: `F(2m) + ⌊F(2m) φ⌋ φ = φ^(2m+1) − φ`. -/
theorem ladder_length (m : ℕ) :
    (Nat.fib (2 * m) : ℝ) + ⌊(Nat.fib (2 * m) : ℝ) * φ⌋ * φ = φ ^ (2 * m + 1) - φ := by
  rw [fib_floor]
  have e := fib_succ_sub_goldenConj_mul_fib (2 * m)
  have key : (Nat.fib (2 * m) : ℝ) + Nat.fib (2 * m + 1) * φ = φ ^ (2 * m + 1) := by
    rw [pow_succ, ← e]; linear_combination (Nat.fib (2 * m) : ℝ) * goldenRatio_mul_goldenConj
  push_cast
  linear_combination key

/-- On the odd rungs: `L_m φ^(m+1)` (the tree's `shell_length`). -/
theorem ladder_length_odd {m : ℕ} (hm : Odd m) :
    (Nat.fib (2 * m) : ℝ) + ⌊(Nat.fib (2 * m) : ℝ) * φ⌋ * φ = lucas m * φ ^ (m + 1) :=
  shell_length hm

/-- **On the even rungs**: `√5 F_m φ^(m+1)`. -/
theorem ladder_length_even {m : ℕ} (hm : Even m) :
    (Nat.fib (2 * m) : ℝ) + ⌊(Nat.fib (2 * m) : ℝ) * φ⌋ * φ = √5 * Nat.fib m * φ ^ (m + 1) := by
  rw [ladder_length]
  have hp : φ ^ m * ψ ^ m = 1 := by rw [← mul_pow, goldenRatio_mul_goldenConj, hm.neg_one_pow]
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hb : √5 * (Nat.fib m : ℝ) = φ ^ m - ψ ^ m := by
    rw [coe_fib_eq]; field_simp
  rw [hb, two_mul, pow_succ, pow_succ, pow_add]
  linear_combination φ * hp

/-- `√5 φ = 2 + φ`. -/
theorem sqrt_five_mul_phi : √5 * φ = 2 + φ := by
  have h5 : √5 = 2 * φ - 1 := by unfold goldenRatio; ring
  rw [h5]; linear_combination 2 * goldenRatio_sq

/-- On the even rungs, as a norm: `(2 + φ) F_m φ^m`. -/
theorem ladder_length_even' {m : ℕ} (hm : Even m) :
    (Nat.fib (2 * m) : ℝ) + ⌊(Nat.fib (2 * m) : ℝ) * φ⌋ * φ = (2 + φ) * Nat.fib m * φ ^ m := by
  rw [ladder_length_even hm, ← sqrt_five_mul_phi, pow_succ]; ring

/-! ### The window at every shell -/

/-- **The window lets one length through at every shell**: a vector of norm `2n` has squared length across less than `1/φ` exactly
when its squared length here is `n + ⌊nφ⌋ φ`. -/
theorem window_shell (v : Fin 8 → ℤ) (n : ℤ) :
    (RH.DLadder.Qi v = 2 * n ∧ across v < φ⁻¹) ↔ Quaternion.normSq (R φ (ico v)) = n + ⌊(n : ℝ) * φ⌋ * φ := by
  have hφ := goldenRatio_pos
  have hinv : φ⁻¹ = -ψ := inv_goldenRatio
  have hpq := goldenRatio_mul_goldenConj
  constructor
  · rintro ⟨hn, hw⟩
    obtain ⟨m, h1, h2⟩ := two_lengths v hn
    have h0 : 0 ≤ across v := Quaternion.normSq_nonneg
    rw [h2] at h0 hw
    rw [hinv] at hw
    have e1 : φ * ((n : ℝ) + (m : ℝ) * ψ) = n * φ - m := by linear_combination (m : ℝ) * hpq
    have e2 : φ * (-ψ) = 1 := by linear_combination (-1 : ℝ) * hpq
    have hm : ⌊(n : ℝ) * φ⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor
      · have := mul_nonneg hφ.le h0
        rw [e1] at this; linarith
      · have := mul_lt_mul_of_pos_left hw hφ
        rw [e1, e2] at this; linarith
    rw [normSq_R, h1, hm]; simp only [gold]; push_cast; ring
  · intro h
    have hr : (ico v).nrdRaw = (4 * n, 4 * ⌊(n : ℝ) * φ⌋) :=
      gold_injective (by rw [normSq_R] at h; simp only [gold] at h ⊢; push_cast; linarith)
    have hq : RH.DLadder.Qi v = 2 * n := by
      have h1 := nrd_fst_fold v
      change (ico v).nrdRaw.1 = _ at h1
      rw [hr] at h1; simp only at h1; omega
    refine ⟨hq, ?_⟩
    rw [across, R_nrd_vendored ψ goldenConj_sq, cv, hr, hinv]
    have hM := Int.lt_floor_add_one ((n : ℝ) * φ)
    set M : ℤ := ⌊(n : ℝ) * φ⌋
    have e3 : φ * ((n : ℝ) + M * ψ + ψ) = n * φ - M - 1 := by linear_combination ((M : ℝ) + 1) * hpq
    have hneg : (n : ℝ) + M * ψ + ψ < 0 := by
      by_contra hc
      have := mul_nonneg hφ.le (not_lt.1 hc)
      rw [e3] at this; linarith
    push_cast
    linarith

/-- **At the rung `m`** the window lets through the one length `φ^(2m+1) − φ`. -/
theorem window_rung (v : Fin 8 → ℤ) (m : ℕ) :
    (RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹) ↔ Quaternion.normSq (R φ (ico v)) = φ ^ (2 * m + 1) - φ := by
  rw [window_shell v (Nat.fib (2 * m)), ← ladder_length m, Int.cast_natCast]

/-! ### Counting a rung: the step by a power of `φ` -/

theorem phi_pow_smul_mem (k : ℕ) {x : Quaternion ℝ} (hx : x ∈ icosianRing) : φ ^ k • x ∈ icosianRing := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_smul]; exact phi_smul_mem ih

theorem phi_pow_inv_smul_mem (k : ℕ) {x : Quaternion ℝ} (hx : x ∈ icosianRing) : (φ ^ k)⁻¹ • x ∈ icosianRing := by
  rw [← inv_pow]
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_smul]; exact phi_inv_smul_mem ih

/-- **The step by `φ^k`**: the vectors of `E₈` whose icosian has squared length `(φ^k)² c` are as many as the icosians of squared
length `c`. -/
theorem scale_count (k : ℕ) (c : ℝ) :
    {v : Fin 8 → ℤ | Quaternion.normSq (R φ (ico v)) = (φ ^ k) ^ 2 * c}.ncard =
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = c}.ncard := by
  have hφ : φ ^ k ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  have hinj : Function.Injective fun x : Quaternion ℝ => φ ^ k • x := smul_right_injective _ hφ
  rw [← Set.ncard_image_of_injective _ foldHom_injective,
    ← Set.ncard_image_of_injective {x | x ∈ icosianRing ∧ Quaternion.normSq x = c} hinj]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : Quaternion.normSq (R φ (ico v)) = (φ ^ k) ^ 2 * c := hv
    refine ⟨(φ ^ k)⁻¹ • R φ (ico v), ⟨phi_pow_inv_smul_mem k ((mem_iff _).2 ⟨v, rfl⟩), ?_⟩, ?_⟩
    · rw [Quaternion.normSq_smul, hv']; field_simp
    · show φ ^ k • ((φ ^ k)⁻¹ • R φ (ico v)) = _
      rw [smul_smul, mul_inv_cancel₀ hφ, one_smul]; rfl
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    obtain ⟨v, hv⟩ := (mem_iff _).1 (phi_pow_smul_mem k hy)
    refine ⟨v, ?_, hv⟩
    show Quaternion.normSq (R φ (foldZ (toSRE v)).half) = _
    rw [hv, Quaternion.normSq_smul, hn]

/-- **An odd rung is a norm `L_m`**: the shell `F(2m)` in the window has as many points as there are icosians of squared length
`L_m`. -/
theorem rung_count_odd {m : ℕ} (hm : Odd m) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard =
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = lucas m}.ncard := by
  obtain ⟨j, rfl⟩ := hm
  have hL : φ ^ (2 * (2 * j + 1) + 1) - φ = (φ ^ (j + 1)) ^ 2 * lucas (2 * j + 1) := by
    rw [← ladder_length, shell_length ⟨j, rfl⟩]; ring
  rw [← scale_count (j + 1) (lucas (2 * j + 1))]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [window_rung, hL]

/-- **An even rung is a norm `(2 + φ) F_m`.** -/
theorem rung_count_even {m : ℕ} (hm : Even m) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard =
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (2 + φ) * Nat.fib m}.ncard := by
  obtain ⟨j, rfl⟩ := hm
  have hL : φ ^ (2 * (j + j) + 1) - φ = (φ ^ j) ^ 2 * ((2 + φ) * Nat.fib (j + j)) := by
    rw [← ladder_length, ladder_length_even' ⟨j, rfl⟩]; ring
  rw [← scale_count j ((2 + φ) * Nat.fib (j + j))]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [window_rung, hL]

end RH.GoldenLadder

end
