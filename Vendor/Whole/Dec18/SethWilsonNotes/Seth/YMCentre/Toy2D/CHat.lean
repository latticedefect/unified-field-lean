import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.BesselAngle

/-!
# Sign-only bounds on `cHat` (`YMCentre/Toy2D/CHat.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §2.3.

All statements hold for every `β > 0` (PATH_PLAN's `2 < β` is not needed). Inputs: the IBP
recursion (`J_rec_mul`), `J_pos`, `J_succ_le` — sign-only, no Bessel asymptotics.
* `cHat_two_lt_one` — junction damping at the angle level, `ĉ₁ < 1` (`J₁ − J₃ = (4/β) J₂ > 0`).
* `cHat_two_step` — `ĉ_{j+1} ≤ ĉ_j · β/(β+4j+4)` for ALL `j ≥ 0` (PATH_PLAN states `j ≥ 1`).
* `cHat_two_le` — `ĉ₁ ≤ β/(β+4)` (the `j = 0` case).
* `cHat_one_scaling` — `(4/β)(1 − 2/β) ≤ −log ĉ₁` (via `J₀ ≥ J₁` only).
* `N0_le` — `N₀(A) = Σ_{j≥1} ĉ_j^A ≤ ((β+8)/8) ĉ₁^A`, `A ≥ 1` (so uniform in `L_s` for `A = L_s t`).
Calibration `calib_toy2d_v3`: F (worst slack 1.6e-11), G (2.1e-8; ratio 0.9975 at β = 1000), H.
Notation: `ĉ_j := cHat β (2j)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open Real

variable {β : ℝ}

/-- Division-free recursion, all `β`: `β (J_k − J_{k+2}) = 2(k+1) J_{k+1}`. -/
lemma J_rec_mul (β : ℝ) (k : ℕ) :
    β * (J β k - J β (k + 2)) = 2 * ((k : ℝ) + 1) * J β (k + 1) := by
  linear_combination (-2 : ℝ) * J_recursion β k

/-- `J_{k+3} (β + 2(k+2)) ≤ β J_{k+1}` (recursion + `J_{k+3} ≤ J_{k+2}`). -/
lemma J_two_step (hβ : 0 < β) (k : ℕ) :
    J β (k + 3) * (β + 2 * ((k : ℝ) + 2)) ≤ J β (k + 1) * β := by
  have h := J_rec_mul β (k + 1)
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at h
  push_cast at h
  have hm := J_succ_le hβ.le (k + 2)
  have hk : (0 : ℝ) ≤ 2 * ((k : ℝ) + 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm hk]

/-- **Junction damping (angle level).** `ĉ₁ = cHat β 2 < 1`. -/
theorem cHat_two_lt_one (hβ : 0 < β) : cHat β 2 < 1 := by
  rw [cHat_eq hβ, div_lt_one (J_pos hβ 1)]
  show J β 3 < J β 1
  have h := J_rec_mul β 1
  norm_num at h
  have h2 := J_pos hβ 2
  nlinarith

/-- **Two-step bound** (PATH_PLAN T3 `cHat_two_step`, `1 ≤ j` dropped). -/
theorem cHat_two_step (hβ : 0 < β) (j : ℕ) :
    cHat β (2 * j + 2) ≤ cHat β (2 * j) * (β / (β + 4 * j + 4)) := by
  rw [cHat_eq hβ, cHat_eq hβ, show 2 * j + 2 + 1 = 2 * j + 3 from rfl]
  have h := J_two_step hβ (2 * j)
  push_cast at h
  have h1 := J_pos hβ 1
  have hd : 0 < β + 4 * (j : ℝ) + 4 := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ h1 (mul_pos h1 hd)]
  nlinarith

theorem cHat_two_le (hβ : 0 < β) : cHat β 2 ≤ β / (β + 4) := by
  simpa [cHat_zero hβ] using cHat_two_step hβ 0

/-- `ĉ₁ ≤ 1 − (4/β)(1 − 2/β)` for every `β > 0`. -/
theorem cHat_two_le_one_sub (hβ : 0 < β) : cHat β 2 ≤ 1 - 4 / β * (1 - 2 / β) := by
  have r0 := J_rec_mul β 0
  have r1 := J_rec_mul β 1
  norm_num at r0 r1
  have m0 := J_succ_le hβ.le 0
  norm_num at m0
  have h1 := J_pos hβ 1
  have e1 : β ^ 2 * J β 3 = β ^ 2 * J β 1 - 4 * (β * J β 2) := by linear_combination (-β) * r1
  have e0 : β * J β 2 = β * J β 0 - 2 * J β 1 := by linear_combination (-1 : ℝ) * r0
  have key : β ^ 2 * J β 3 ≤ β ^ 2 * J β 1 - 4 * β * J β 1 + 8 * J β 1 := by
    nlinarith [mul_le_mul_of_nonneg_left m0 hβ.le]
  have hβ2 : 0 < β ^ 2 := by positivity
  rw [cHat_eq hβ, div_le_iff₀ h1]
  have e : (1 - 4 / β * (1 - 2 / β)) * J β 1 =
      (β ^ 2 * J β 1 - 4 * β * J β 1 + 8 * J β 1) / β ^ 2 := by
    field_simp; ring
  rw [e, le_div_iff₀ hβ2]; linarith

/-- **Scaling** (PATH_PLAN T3 `cHat_one_scaling`, for every `β > 0`). -/
theorem cHat_one_scaling (hβ : 0 < β) : (4 / β) * (1 - 2 / β) ≤ -Real.log (cHat β 2) := by
  have hle := cHat_two_le_one_sub hβ
  have hlog := Real.log_le_sub_one_of_pos (cHat_pos hβ 2)
  linarith

/-- `ĉ₁^A ≤ exp(−A (4/β)(1 − 2/β))`. -/
theorem cHat_two_pow_le_exp (hβ : 0 < β) (A : ℕ) :
    cHat β 2 ^ A ≤ Real.exp (-(A * ((4 / β) * (1 - 2 / β)))) := by
  have h : cHat β 2 ≤ Real.exp (-((4 / β) * (1 - 2 / β))) :=
    (cHat_two_le_one_sub hβ).trans (by linarith [Real.add_one_le_exp (-((4 / β) * (1 - 2 / β)))])
  calc cHat β 2 ^ A ≤ Real.exp (-((4 / β) * (1 - 2 / β))) ^ A :=
        pow_le_pow_left₀ (cHat_pos hβ 2).le h A
    _ = Real.exp (-(A * ((4 / β) * (1 - 2 / β)))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Geometric decay of the centre-even coefficients: `ĉ_{j+1} ≤ (β/(β+8))^j ĉ₁`. -/
theorem cHat_even_le_geom (hβ : 0 < β) :
    ∀ j : ℕ, cHat β (2 * (j + 1)) ≤ (β / (β + 8)) ^ j * cHat β 2
  | 0 => by simp
  | j + 1 => by
    have ih := cHat_even_le_geom hβ j
    have hs := cHat_two_step hβ (j + 1)
    have hr : β / (β + 4 * ((j + 1 : ℕ) : ℝ) + 4) ≤ β / (β + 8) :=
      div_le_div_of_nonneg_left hβ.le (by positivity)
        (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have hc := (cHat_pos hβ (2 * (j + 1))).le
    rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by ring]
    calc cHat β (2 * (j + 1) + 2)
        ≤ cHat β (2 * (j + 1)) * (β / (β + 4 * ((j + 1 : ℕ) : ℝ) + 4)) := hs
      _ ≤ cHat β (2 * (j + 1)) * (β / (β + 8)) := mul_le_mul_of_nonneg_left hr hc
      _ ≤ (β / (β + 8)) ^ j * cHat β 2 * (β / (β + 8)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (β / (β + 8)) ^ (j + 1) * cHat β 2 := by ring

theorem cHat_even_le_two (hβ : 0 < β) {j : ℕ} (hj : 1 ≤ j) : cHat β (2 * j) ≤ cHat β 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hr : (β / (β + 8)) ^ i ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  calc cHat β (2 * (i + 1)) ≤ (β / (β + 8)) ^ i * cHat β 2 := cHat_even_le_geom hβ i
    _ ≤ 1 * cHat β 2 := mul_le_mul_of_nonneg_right hr (cHat_pos hβ 2).le
    _ = cHat β 2 := one_mul _

theorem cHat_even_le_one (hβ : 0 < β) (j : ℕ) : cHat β (2 * j) ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [cHat_zero hβ]
  · exact (cHat_even_le_two hβ hj).trans (cHat_two_lt_one hβ).le

/-- Centre-even nonvacuum count `N₀(A) = Σ_{j≥1} ĉ_j^A`. -/
def N0 (β : ℝ) (A : ℕ) : ℝ := ∑' j : ℕ, cHat β (2 * (j + 1)) ^ A

/-- **Count bound** `N₀(A) ≤ ((β+8)/8) ĉ₁^A` for `A ≥ 1`. -/
theorem N0_le (hβ : 0 < β) {A : ℕ} (hA : 1 ≤ A) : N0 β A ≤ (β + 8) / 8 * cHat β 2 ^ A := by
  set r := β / (β + 8) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr_def, div_lt_one (by positivity)]; linarith
  have hbound : ∀ j : ℕ, cHat β (2 * (j + 1)) ^ A ≤ cHat β 2 ^ A * r ^ j := by
    intro j
    have hc := (cHat_pos hβ (2 * (j + 1))).le
    calc cHat β (2 * (j + 1)) ^ A ≤ (r ^ j * cHat β 2) ^ A :=
          pow_le_pow_left₀ hc (cHat_even_le_geom hβ j) A
      _ = (r ^ j) ^ A * cHat β 2 ^ A := by rw [mul_pow]
      _ ≤ r ^ j * cHat β 2 ^ A := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (cHat_pos hβ 2).le A)
          exact pow_le_of_le_one (by positivity) (pow_le_one₀ hr0 hr1.le) (by omega)
      _ = cHat β 2 ^ A * r ^ j := by ring
  have hsum : Summable fun j : ℕ => cHat β 2 ^ A * r ^ j :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hs : Summable fun j : ℕ => cHat β (2 * (j + 1)) ^ A :=
    Summable.of_nonneg_of_le (fun j => pow_nonneg (cHat_pos hβ _).le A) hbound hsum
  calc N0 β A ≤ ∑' j : ℕ, cHat β 2 ^ A * r ^ j := Summable.tsum_le_tsum hbound hs hsum
    _ = cHat β 2 ^ A * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = (β + 8) / 8 * cHat β 2 ^ A := by
        have h8 : (1 - r)⁻¹ = (β + 8) / 8 := by
          rw [hr_def]; field_simp; ring
        rw [h8]; ring

/-- Uniform in the spatial extent: `A = L_s t` with `L_s, t ≥ 1`. -/
theorem N0_le_cylinder (hβ : 0 < β) {Ls t : ℕ} (hLs : 1 ≤ Ls) (ht : 1 ≤ t) :
    N0 β (Ls * t) ≤ (β + 8) / 8 * cHat β 2 ^ (Ls * t) :=
  N0_le hβ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))

end YMCentre.Toy2D
