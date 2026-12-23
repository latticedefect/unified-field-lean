import Vendor.Whole.Dec22.HartnollAdelic.VeiledBilliard
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The CM epochs of the BKL map are periodic universes

`bkl` is BKL's map on the Kasner parameter `u > 1` of `RH.BilliardBound.kasner`: `u ↦ u − 1` while `u ≥ 2`, and
`u ↦ 1/(u − 1)` when `1 < u < 2`, which starts a new era.

* `bkl_kasner`: the next epoch's exponents are those of `u − 1`, permuted; this is Hartnoll–Zhiboedov's bounce
  (`hz_bounce`).
* `bkl_era`: an era of `k ≥ 1` epochs. For `k < x < k + 1`, `bkl^[k] x = 1/(x − k)`.
* `bkl_cycle`: if `x > 0` and `x² = a x + a` for a natural `a ≥ 1`, then `bkl^[a + 1] x = x`. Eras of `a` epochs and of one
  epoch alternate forever.
* `cycleMatrix`: the cycle's matrix `!![a, 1; 1, 0] * !![1, 1; 1, 0] = !![a + 1, a; 1, 1]`.
  - `cycleMatrix_det`, `cycleMatrix_trace`: determinant 1, trace `a + 2`.
  - `cycleMatrix_eigen`: the eigenvector `(x, 1)` with eigenvalue `x + 1`, a root of `μ² − (a + 2)μ + 1`.
* `jLegendre_neg_eq_iff`: for `v > 0`, `j(−v) = j₀` exactly when `256(v² + v + 1)³ = j₀ v²(v + 1)²`.
  - `legendre_neg_j`: this is Mathlib's `j` of `y² = x(x − 1)(x + v)`.
* The epochs with Legendre `j(−u) = 1728, 8000, 54000, 287496, 16581375`. These are `12³`, `20³`, `2 · 30³`, `66³`, `255³`, the
  rational `j` of discriminants `−4, −8, −12, −16, −28` (the CM is cited, not proved here). For each `j`, `u ≥ 1` is unique.
  - `schwarzschild_next`: `u = 1`. The next value is `u − 1 = 0`, the flat epoch.
  - `epoch8_periodic`: `u = 2 + 2√2`, `bkl^[5] u = u`, multiplier `u + 1 = (1 + √2)²`.
  - `epoch12_periodic`: `u = (2 + √3)²`. Its orbit enters the cycle of `u − 1`, `bkl^[13] (u − 1) = u − 1`, multiplier `u`.
  - `epoch16_periodic`: `u = 16 + 12√2`, `bkl^[33] u = u`, multiplier `u + 1 = (1 + √2)⁴`.
  - `epoch28_periodic`: `u = (8 + 3√7)²`. Its orbit enters the cycle of `u − 1`, `bkl^[253] (u − 1) = u − 1`, multiplier `u`.
* `golden_epoch`: `u = φ` is a fixed point of `bkl`, `j(−φ) = 2048`, and its exponents are `(−1/(2φ), 1/2, φ/2)`.

Why it is here: it joins the bounce map of Hartnoll–Zhiboedov's interior (`hz_bounce`, `kasner_inv`) to Legendre's `j` and
curve of `RH.CMCorners` through `kasner_cubic`; each cycle it finds has a hyperbolic matrix in `SL(2, ℤ)` (`cycleMatrix_det`,
`cycleMatrix_trace`). No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open RH.CMCorners

/-! ## 1. The map -/

/-- BKL's epoch map on the Kasner parameter: `u − 1` while `u ≥ 2`, else `1/(u − 1)`. -/
noncomputable def bkl (u : ℝ) : ℝ := if 2 ≤ u then u - 1 else (u - 1)⁻¹

theorem bkl_of_two_le {u : ℝ} (h : 2 ≤ u) : bkl u = u - 1 := if_pos h

theorem bkl_of_lt_two {u : ℝ} (h : u < 2) : bkl u = (u - 1)⁻¹ := if_neg (not_le.mpr h)

/-- **`bkl` is the bounce**: for `u > 1` the exponents of `bkl u` are those of `u − 1`, permuted. With `hz_bounce` this is
Hartnoll–Zhiboedov's map from one Kasner epoch to the next. -/
theorem bkl_kasner {u : ℝ} (hu : 1 < u) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, kasner (bkl u) i = kasner (u - 1) (σ i) := by
  rcases le_or_gt 2 u with h | h
  · exact ⟨1, fun i => by rw [bkl_of_two_le h]; rfl⟩
  · refine ⟨Equiv.swap 1 2, fun i => ?_⟩
    have h0 : u - 1 ≠ 0 := by linarith
    obtain ⟨e0, e1, e2⟩ := kasner_inv h0
    rw [bkl_of_lt_two h, inv_eq_one_div]
    fin_cases i
    · simpa [Equiv.swap_apply_of_ne_of_ne] using e0
    · simpa using e1
    · simpa using e2

/-- **An era of `k + 1` epochs**: for `k + 1 < x < k + 2`, after `k + 1` steps the map is at `1/(x − (k + 1))`. -/
theorem bkl_era_succ (k : ℕ) :
    ∀ x : ℝ, (k + 1 : ℝ) < x → x < k + 2 → bkl^[k + 1] x = (x - (k + 1))⁻¹ := by
  induction k with
  | zero =>
    intro x h1 h2
    norm_num at h1 h2 ⊢
    exact bkl_of_lt_two h2
  | succ k ih =>
    intro x h1 h2
    push_cast at h1 h2 ⊢
    rw [Function.iterate_succ_apply, bkl_of_two_le (by linarith)]
    rw [ih (x - 1) (by linarith) (by linarith)]
    ring_nf

/-- **An era of `k` epochs**: for `k ≥ 1` and `k < x < k + 1`, `bkl^[k] x = 1/(x − k)`. -/
theorem bkl_era {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (h1 : (k : ℝ) < x) (h2 : x < k + 1) : bkl^[k] x = (x - k)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  push_cast at h1 h2 ⊢
  exact bkl_era_succ m x h1 (by linarith)

/-- **The cycle**: if `x > 0` and `x² = a x + a`, `a ≥ 1`, then `a` epochs `x, x − 1, …` lead to `x/a`, and one more epoch
returns to `x`: `bkl^[a + 1] x = x`. -/
theorem bkl_cycle {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) : bkl^[a + 1] x = x := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hxa : (a : ℝ) < x := by nlinarith
  have hx1 : x < a + 1 := by nlinarith
  rw [Function.iterate_succ_apply', bkl_era ha hxa hx1]
  have hapos : (0 : ℝ) < a := by linarith
  have e : (x - a)⁻¹ = x / a := by
    have e0 : x - a = a / x := by
      rw [eq_div_iff hx.ne']
      linear_combination h
    rw [e0, inv_div]
  have hlt : x / a < 2 := by
    rw [div_lt_iff₀ hapos]
    nlinarith
  rw [e, bkl_of_lt_two hlt]
  have e2 : x / a - 1 = x⁻¹ := by
    field_simp
    linear_combination h
  rw [e2, inv_inv]

/-! ## 2. The cycle's matrix -/

/-- The cycle's matrix: the continued-fraction matrices of an era of `a` epochs and of an era of one epoch. -/
def cycleMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; 1, 0] * !![1, 1; 1, 0]

theorem cycleMatrix_eq (a : ℤ) : cycleMatrix a = !![a + 1, a; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycleMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Determinant 1**: the cycle is an element of `SL(2, ℤ)`. -/
theorem cycleMatrix_det (a : ℤ) : (cycleMatrix a).det = 1 := by
  rw [cycleMatrix_eq, Matrix.det_fin_two_of]
  ring

/-- **Trace `a + 2`**: above `2` for `a ≥ 1`, so the element is hyperbolic. -/
theorem cycleMatrix_trace (a : ℤ) : (cycleMatrix a).trace = a + 2 := by
  rw [cycleMatrix_eq, Matrix.trace_fin_two_of]
  ring

/-- **The multiplier**: for `x² = a x + a`, `(x, 1)` is an eigenvector of the cycle's matrix with eigenvalue `x + 1`, a root of
`μ² − (a + 2)μ + 1`; `x` is the fixed point of its Möbius map. -/
theorem cycleMatrix_eigen {a : ℕ} {x : ℝ} (h : x ^ 2 = a * x + a) :
    ((cycleMatrix a).map (Int.cast : ℤ → ℝ)).mulVec ![x, 1] = (x + 1) • ![x, 1] ∧
      (x + 1) ^ 2 - (a + 2) * (x + 1) + 1 = 0 := by
  refine ⟨?_, by linear_combination h⟩
  rw [cycleMatrix_eq]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -h
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## 3. Legendre's `j` of an epoch -/

/-- Legendre's `j` at `λ = −v`. -/
theorem jLegendre_neg {v : ℝ} : jLegendre (-v) = 256 * (v ^ 2 + v + 1) ^ 3 / (v ^ 2 * (v + 1) ^ 2) := by
  unfold jLegendre
  congr 1 <;> ring

/-- **The epoch's `j` equation**: for `v > 0`, `j(−v) = j₀` exactly when `256(v² + v + 1)³ − j₀ v²(v + 1)² = 0`. -/
theorem jLegendre_neg_eq_iff {v j₀ : ℝ} (hv : 0 < v) :
    jLegendre (-v) = j₀ ↔ 256 * (v ^ 2 + v + 1) ^ 3 - j₀ * (v ^ 2 * (v + 1) ^ 2) = 0 := by
  rw [jLegendre_neg, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem legendre_neg_isElliptic {v : ℝ} (hv : 0 < v) : (legendreCurve (-v)).IsElliptic :=
  legendreCurve_isElliptic two_ne_zero (neg_ne_zero.2 hv.ne') (by linarith)

/-- **The epoch's curve**: Mathlib's `j` of `y² = x(x − 1)(x + v)` is `j(−v)`. -/
theorem legendre_neg_j {v : ℝ} (hv : 0 < v) :
    letI := legendre_neg_isElliptic hv
    (legendreCurve (-v)).j = jLegendre (-v) := by
  exact @legendreCurve_j ℝ _ (-v) (legendre_neg_isElliptic hv)

/-! ## 4. The epochs -/

/-- **Schwarzschild ends the orbit**: `u = 1` is the only `u ≥ 1` with `j(−u) = 1728`, and `bkl 1 = 0`, the flat epoch
`(0, 1, 0)`. -/
theorem schwarzschild_next :
    (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 1728 ↔ v = 1)) ∧ bkl 1 = 0 ∧ kasner (bkl 1) = kasner 0 := by
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · rw [jLegendre_neg_eq_iff (by linarith)]
    constructor
    · intro hJ
      have e : 256 * ((v - 1) * (v + 1 / 2) * (v + 2)) ^ 2 = 0 := by linear_combination hJ
      have : (v - 1) * (v + 1 / 2) * (v + 2) = 0 := by
        have := (mul_eq_zero.1 e).resolve_left (by norm_num)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · linarith
      · linarith
    · rintro rfl
      norm_num
  · rw [bkl_of_lt_two (by norm_num)]
    norm_num
  · rw [bkl_of_lt_two (by norm_num)]
    norm_num

/-- The `j = 8000` epoch, `u = 2 + 2√2`. -/
noncomputable def epoch8 : ℝ := 2 + 2 * √2

/-- The `j = 54000` epoch, `u = 7 + 4√3`. -/
noncomputable def epoch12 : ℝ := 7 + 4 * √3

/-- The `j = 287496` epoch, `u = 16 + 12√2`. -/
noncomputable def epoch16 : ℝ := 16 + 12 * √2

/-- The `j = 16581375` epoch, `u = 127 + 48√7`. -/
noncomputable def epoch28 : ℝ := 127 + 48 * √7

private theorem sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem sq7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

/-- **`j = 8000`**: `u = 2 + 2√2` is the only `u ≥ 1` with `j(−u) = 8000`. Its orbit is periodic, with eras of 4 and 1
epochs: `bkl^[5] u = u`. The cycle's multiplier is `u + 1 = (1 + √2)²`. -/
theorem epoch8_periodic :
    epoch8 ^ 2 = 4 * epoch8 + 4 ∧ jLegendre (-epoch8) = 8000 ∧
      (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 8000 ↔ v = epoch8)) ∧
      bkl^[5] epoch8 = epoch8 ∧ epoch8 + 1 = (1 + √2) ^ 2 := by
  have hs := sq2
  have h0 := Real.sqrt_nonneg 2
  have hu : epoch8 ^ 2 = 4 * epoch8 + 4 := by unfold epoch8; linear_combination 4 * hs
  have upos : 0 < epoch8 := by unfold epoch8; positivity
  have u4 : 4 ≤ epoch8 := by unfold epoch8; nlinarith [hs, h0]
  have hj : ∀ v : ℝ, 0 < v → v ^ 2 = 4 * v + 4 → jLegendre (-v) = 8000 := fun v hv h => by
    rw [jLegendre_neg_eq_iff hv]
    linear_combination (256 * (v ^ 2 + v - 1 / 4) * (v ^ 2 + 6 * v + 1)) * h
  refine ⟨hu, hj _ upos hu, fun v hv => ⟨fun hJ => ?_, fun e => e ▸ hj _ upos hu⟩, ?_, ?_⟩
  · rw [jLegendre_neg_eq_iff (by linarith)] at hJ
    have e : 256 * (v ^ 2 - 4 * v - 4) * (v ^ 2 + v - 1 / 4) * (v ^ 2 + 6 * v + 1) = 0 := by linear_combination hJ
    have p1 : 0 < v ^ 2 + v - 1 / 4 := by nlinarith
    have p2 : 0 < v ^ 2 + 6 * v + 1 := by nlinarith
    have hq : v ^ 2 - 4 * v - 4 = 0 := by
      rcases mul_eq_zero.1 e with e | e
      · rcases mul_eq_zero.1 e with e | e
        · exact (mul_eq_zero.1 e).resolve_left (by norm_num)
        · exact absurd e p1.ne'
      · exact absurd e p2.ne'
    have : (v - epoch8) * (v + epoch8 - 4) = 0 := by linear_combination hq - hu
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · exact bkl_cycle (a := 4) (by norm_num) upos (by push_cast; linarith)
  · unfold epoch8; linear_combination -hs

/-- **`j = 54000`**: `u = 7 + 4√3 = (2 + √3)²` is the only `u ≥ 1` with `j(−u) = 54000`. Its next epoch is `u − 1`, whose orbit
is periodic with eras of 12 and 1 epochs: `bkl^[13] (u − 1) = u − 1`. The cycle's multiplier is `(u − 1) + 1 = u`. -/
theorem epoch12_periodic :
    epoch12 ^ 2 = 14 * epoch12 - 1 ∧ jLegendre (-epoch12) = 54000 ∧
      (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 54000 ↔ v = epoch12)) ∧
      bkl epoch12 = epoch12 - 1 ∧ bkl^[13] (epoch12 - 1) = epoch12 - 1 ∧ epoch12 = (2 + √3) ^ 2 := by
  have hs := sq3
  have h0 := Real.sqrt_nonneg 3
  have hu : epoch12 ^ 2 = 14 * epoch12 - 1 := by unfold epoch12; linear_combination 16 * hs
  have upos : 0 < epoch12 := by unfold epoch12; positivity
  have u2 : 13 < epoch12 := by unfold epoch12; nlinarith [hs, h0]
  have hj : ∀ v : ℝ, 0 < v → v ^ 2 = 14 * v - 1 → jLegendre (-v) = 54000 := fun v hv h => by
    rw [jLegendre_neg_eq_iff hv]
    linear_combination (256 * (v ^ 2 + v + 1 / 16) * (v ^ 2 + 16 * v + 16)) * h
  refine ⟨hu, hj _ upos hu, fun v hv => ⟨fun hJ => ?_, fun e => e ▸ hj _ upos hu⟩, bkl_of_two_le (by linarith), ?_, ?_⟩
  · rw [jLegendre_neg_eq_iff (by linarith)] at hJ
    have e : 256 * (v ^ 2 - 14 * v + 1) * (v ^ 2 + v + 1 / 16) * (v ^ 2 + 16 * v + 16) = 0 := by
      linear_combination hJ
    have p1 : 0 < v ^ 2 + v + 1 / 16 := by nlinarith
    have p2 : 0 < v ^ 2 + 16 * v + 16 := by nlinarith
    have hq : v ^ 2 - 14 * v + 1 = 0 := by
      rcases mul_eq_zero.1 e with e | e
      · rcases mul_eq_zero.1 e with e | e
        · exact (mul_eq_zero.1 e).resolve_left (by norm_num)
        · exact absurd e p1.ne'
      · exact absurd e p2.ne'
    have : (v - epoch12) * (v + epoch12 - 14) = 0 := by linear_combination hq - hu
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · exact bkl_cycle (a := 12) (by norm_num) (by linarith) (by push_cast; linear_combination hu)
  · unfold epoch12; linear_combination -hs

/-- **`j = 287496`**: `u = 16 + 12√2` is the only `u ≥ 1` with `j(−u) = 287496`. Its orbit is periodic, with eras of 32 and 1
epochs: `bkl^[33] u = u`. The cycle's multiplier is `u + 1 = (1 + √2)⁴`. -/
theorem epoch16_periodic :
    epoch16 ^ 2 = 32 * epoch16 + 32 ∧ jLegendre (-epoch16) = 287496 ∧
      (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 287496 ↔ v = epoch16)) ∧
      bkl^[33] epoch16 = epoch16 ∧ epoch16 + 1 = (1 + √2) ^ 4 := by
  have hs := sq2
  have h0 := Real.sqrt_nonneg 2
  have hu : epoch16 ^ 2 = 32 * epoch16 + 32 := by unfold epoch16; linear_combination 144 * hs
  have upos : 0 < epoch16 := by unfold epoch16; positivity
  have u4 : 31 < epoch16 := by unfold epoch16; nlinarith [hs, h0]
  have hj : ∀ v : ℝ, 0 < v → v ^ 2 = 32 * v + 32 → jLegendre (-v) = 287496 := fun v hv h => by
    rw [jLegendre_neg_eq_iff hv]
    linear_combination (256 * (v ^ 2 + v - 1 / 32) * (v ^ 2 + 34 * v + 1)) * h
  refine ⟨hu, hj _ upos hu, fun v hv => ⟨fun hJ => ?_, fun e => e ▸ hj _ upos hu⟩, ?_, ?_⟩
  · rw [jLegendre_neg_eq_iff (by linarith)] at hJ
    have e : 256 * (v ^ 2 - 32 * v - 32) * (v ^ 2 + v - 1 / 32) * (v ^ 2 + 34 * v + 1) = 0 := by
      linear_combination hJ
    have p1 : 0 < v ^ 2 + v - 1 / 32 := by nlinarith
    have p2 : 0 < v ^ 2 + 34 * v + 1 := by nlinarith
    have hq : v ^ 2 - 32 * v - 32 = 0 := by
      rcases mul_eq_zero.1 e with e | e
      · rcases mul_eq_zero.1 e with e | e
        · exact (mul_eq_zero.1 e).resolve_left (by norm_num)
        · exact absurd e p1.ne'
      · exact absurd e p2.ne'
    have : (v - epoch16) * (v + epoch16 - 32) = 0 := by linear_combination hq - hu
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · exact bkl_cycle (a := 32) (by norm_num) upos (by push_cast; linarith)
  · unfold epoch16; linear_combination (-(√2 ^ 2 + 4 * √2 + 8)) * hs

/-- **`j = 16581375`**: `u = 127 + 48√7 = (8 + 3√7)²` is the only `u ≥ 1` with `j(−u) = 16581375`. Its next epoch is `u − 1`,
whose orbit is periodic with eras of 252 and 1 epochs: `bkl^[253] (u − 1) = u − 1`. The cycle's multiplier is `u`. -/
theorem epoch28_periodic :
    epoch28 ^ 2 = 254 * epoch28 - 1 ∧ jLegendre (-epoch28) = 16581375 ∧
      (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 16581375 ↔ v = epoch28)) ∧
      bkl epoch28 = epoch28 - 1 ∧ bkl^[253] (epoch28 - 1) = epoch28 - 1 ∧ epoch28 = (8 + 3 * √7) ^ 2 := by
  have hs := sq7
  have h0 := Real.sqrt_nonneg 7
  have hu : epoch28 ^ 2 = 254 * epoch28 - 1 := by unfold epoch28; linear_combination 2304 * hs
  have upos : 0 < epoch28 := by unfold epoch28; positivity
  have u2 : 253 < epoch28 := by unfold epoch28; nlinarith [hs, h0]
  have hj : ∀ v : ℝ, 0 < v → v ^ 2 = 254 * v - 1 → jLegendre (-v) = 16581375 := fun v hv h => by
    rw [jLegendre_neg_eq_iff hv]
    linear_combination (256 * (v ^ 2 + v + 1 / 256) * (v ^ 2 + 256 * v + 256)) * h
  refine ⟨hu, hj _ upos hu, fun v hv => ⟨fun hJ => ?_, fun e => e ▸ hj _ upos hu⟩, bkl_of_two_le (by linarith), ?_, ?_⟩
  · rw [jLegendre_neg_eq_iff (by linarith)] at hJ
    have e : 256 * (v ^ 2 - 254 * v + 1) * (v ^ 2 + v + 1 / 256) * (v ^ 2 + 256 * v + 256) = 0 := by
      linear_combination hJ
    have p1 : 0 < v ^ 2 + v + 1 / 256 := by nlinarith
    have p2 : 0 < v ^ 2 + 256 * v + 256 := by nlinarith
    have hq : v ^ 2 - 254 * v + 1 = 0 := by
      rcases mul_eq_zero.1 e with e | e
      · rcases mul_eq_zero.1 e with e | e
        · exact (mul_eq_zero.1 e).resolve_left (by norm_num)
        · exact absurd e p1.ne'
      · exact absurd e p2.ne'
    have : (v - epoch28) * (v + epoch28 - 254) = 0 := by linear_combination hq - hu
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · exact bkl_cycle (a := 252) (by norm_num) (by linarith) (by push_cast; linear_combination hu)
  · unfold epoch28; linear_combination -9 * hs

private theorem golden_aux {g : ℝ} (hu : g ^ 2 = g + 1) (u1 : 1 < g) (u2 : g < 2) :
    jLegendre (-g) = 2048 ∧ (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 2048 ↔ v = g)) ∧ bkl g = g ∧
      kasner g 0 = -1 / (2 * g) ∧ kasner g 1 = 1 / 2 ∧ kasner g 2 = g / 2 := by
  have upos : 0 < g := by linarith
  have hj : jLegendre (-g) = 2048 := by
    rw [jLegendre_neg_eq_iff upos]
    linear_combination (256 * (g ^ 2 + g - 1) * (g ^ 2 + 3 * g + 1)) * hu
  have hden : 1 + g + g ^ 2 = 2 * g ^ 2 := by linear_combination -hu
  refine ⟨hj, fun v hv => ⟨fun hJ => ?_, fun e => e ▸ hj⟩, ?_, ?_, ?_, ?_⟩
  · rw [jLegendre_neg_eq_iff (by linarith)] at hJ
    have e : 256 * (v ^ 2 - v - 1) * (v ^ 2 + v - 1) * (v ^ 2 + 3 * v + 1) = 0 := by linear_combination hJ
    have p1 : 0 < v ^ 2 + v - 1 := by nlinarith
    have p2 : 0 < v ^ 2 + 3 * v + 1 := by nlinarith
    have hq : v ^ 2 - v - 1 = 0 := by
      rcases mul_eq_zero.1 e with e | e
      · rcases mul_eq_zero.1 e with e | e
        · exact (mul_eq_zero.1 e).resolve_left (by norm_num)
        · exact absurd e p1.ne'
      · exact absurd e p2.ne'
    have : (v - g) * (v + g - 1) = 0 := by linear_combination hq - hu
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · rw [bkl_of_lt_two u2]
    have : g - 1 = g⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination hu)
    rw [this, inv_inv]
  · simp only [kasner, Matrix.cons_val_zero]
    rw [hden, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · simp only [kasner, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hden, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2) * hu
  · simp only [kasner, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hden, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2 * g) * hu

/-- **The golden universe**: `u = φ` is the only `u ≥ 1` with `j(−u) = 2048`. It is a fixed point of `bkl`, one epoch per era,
and its exponents are `(−1/(2φ), 1/2, φ/2)`. -/
theorem golden_epoch :
    jLegendre (-Real.goldenRatio) = 2048 ∧
      (∀ v : ℝ, 1 ≤ v → (jLegendre (-v) = 2048 ↔ v = Real.goldenRatio)) ∧
      bkl Real.goldenRatio = Real.goldenRatio ∧
      kasner Real.goldenRatio 0 = -1 / (2 * Real.goldenRatio) ∧ kasner Real.goldenRatio 1 = 1 / 2 ∧
      kasner Real.goldenRatio 2 = Real.goldenRatio / 2 :=
  golden_aux Real.goldenRatio_sq Real.one_lt_goldenRatio Real.goldenRatio_lt_two

end RH.BilliardBound
