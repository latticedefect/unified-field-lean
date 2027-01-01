import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Jan01.ThesisCh12.Moments

/-!
# Thesis chapter 12 (September text), §12.2.1a: the E₈ exponential stencil's remainder, with the Hessian terms (receipt 195)

The chapter: for the exact exponential response `E_a(σ) = e^{−λσ}H_a e^{λσ}/λ = H_aσ − λΓ_a(σ, σ) + R_a`,
`R_a = −a²{(λ²/10)[|∇σ|²Δσ + 2 Hess σ(∇σ, ∇σ)] + (λ³/20)|∇σ|⁴} + O(a⁴)`.

Here, for every quadratic field `σ(y) = g·y + ½yᵀHy` at the point `0`, on the tree's 240 roots:

* `neg_mem`, `sum_odd`: the roots are closed under `x ↦ −x`, so every odd sum vanishes.
* **`mixed_moment`**: `Σ_r (g·r)²(rᵀHr) = 12(|g|² tr H + 2gᵀHg)`, by polarising the quartic moment `36|w|⁴`.
* **`remainder_eq`**: `R_a = E_a − H_aσ + λΓ_a = −(1/(30a²λ)) Σ_r (e^{λΔ_r} − 1 − λΔ_r − λ²Δ_r²/2)`, `Δ_r = σ(ar) − σ(0)`.
* **`hessian_remainder`**: `R_a/a² → −[(λ²/10)(|g|² tr H + 2gᵀHg) + (λ³/20)|g|⁴]`: the chapter's coefficients, with
  `Δσ = tr H` and `Hess σ(∇σ, ∇σ) = gᵀHg` at the point.

So the finite higher-difference terms are controlled `O(a²)` artifacts with exactly these coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh12.Stencil

open Finset RH.GluedGenus RH.ThesisCh12.Moments

/-! ## 1. Negation -/

theorem dbl_neg_mem {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) : -x ∈ e8RootsDbl := by
  unfold e8RootsDbl InE8Dbl at *
  simp only [Finset.mem_union, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    Pi.neg_apply] at *
  have hs : ∀ y : Fin 8 → ℤ, ∑ i, -y i = -∑ i, y i := fun y => Finset.sum_neg_distrib _
  have hq : ∀ y : Fin 8 → ℤ, ∑ i, (-y i) ^ 2 = ∑ i, y i ^ 2 := fun y => by simp [neg_sq]
  rcases hx with ⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩
  · left
    refine ⟨fun i => by rcases h1 i with h | h | h <;> simp [h], ⟨fun i => by have := h2 i; omega, ?_⟩, by rw [hq]; exact h4⟩
    rw [hs]; omega
  · right
    refine ⟨fun i => by rcases h1 i with h | h <;> simp [h], ⟨fun i => by have := h2 i; omega, ?_⟩, by rw [hq]; exact h4⟩
    rw [hs]; omega

theorem neg_mem {x : Fin 8 → ℚ} (hx : x ∈ e8Roots) : -x ∈ e8Roots := by
  unfold e8Roots at *
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨-y, dbl_neg_mem hy, ?_⟩
  funext i; simp [halve, neg_div]

/-- **Odd sums vanish.** -/
theorem sum_odd (F : (Fin 8 → ℚ) → ℝ) (hF : ∀ x, F (-x) = -F x) : ∑ x ∈ e8Roots, F x = 0 := by
  have h : ∑ x ∈ e8Roots, F x = ∑ x ∈ e8Roots, F (-x) :=
    Finset.sum_nbij' (fun x => -x) (fun x => -x) (fun x hx => neg_mem hx) (fun x hx => neg_mem hx)
      (fun x _ => neg_neg x) (fun x _ => neg_neg x) (fun x _ => by rw [neg_neg])
  rw [Finset.sum_congr rfl (fun x _ => hF x), Finset.sum_neg_distrib] at h
  linarith

/-! ## 2. The mixed moment -/

/-- `x·w` in the reals. -/
def dt (x : Fin 8 → ℚ) (w : Fin 8 → ℝ) : ℝ := ∑ i, (x i : ℝ) * w i

theorem dt_add (x : Fin 8 → ℚ) (v w : Fin 8 → ℝ) : dt x (v + w) = dt x v + dt x w := by
  simp [dt, mul_add, Finset.sum_add_distrib]

theorem dt_sub (x : Fin 8 → ℚ) (v w : Fin 8 → ℝ) : dt x (v - w) = dt x v - dt x w := by
  simp [dt, mul_sub, Finset.sum_sub_distrib]

/-- `w·w`. -/
def nn (v w : Fin 8 → ℝ) : ℝ := ∑ i, v i * w i

theorem q4 (w : Fin 8 → ℝ) : ∑ x ∈ e8Roots, dt x w ^ 4 = 36 * nn w w ^ 2 := (moments_field w).2.1

theorem nn_add_add (v w : Fin 8 → ℝ) : nn (v + w) (v + w) = nn v v + 2 * nn v w + nn w w := by
  simp only [nn, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]; congr 1; funext i; ring

theorem nn_sub_sub (v w : Fin 8 → ℝ) : nn (v - w) (v - w) = nn v v - 2 * nn v w + nn w w := by
  simp only [nn, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; funext i; ring

/-- `Σ(x·g)²(x·v)² = 12(|g|²|v|² + 2(g·v)²)`. -/
theorem mixed_sq (g v : Fin 8 → ℝ) :
    ∑ x ∈ e8Roots, dt x g ^ 2 * dt x v ^ 2 = 12 * (nn g g * nn v v + 2 * nn g v ^ 2) := by
  have h1 := q4 (g + v)
  have h2 := q4 (g - v)
  have h3 := q4 g
  have h4 := q4 v
  simp only [dt_add, dt_sub] at h1 h2
  rw [nn_add_add] at h1
  rw [nn_sub_sub] at h2
  have e : ∀ x : Fin 8 → ℚ, (dt x g + dt x v) ^ 4 + (dt x g - dt x v) ^ 4 =
      2 * dt x g ^ 4 + 12 * (dt x g ^ 2 * dt x v ^ 2) + 2 * dt x v ^ 4 := fun x => by ring
  have hsum := congrArg₂ (· + ·) h1 h2
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h3, h4] at hsum
  linarith

/-- `Σ(x·g)²(x·v)(x·w) = 12(|g|² v·w + 2(g·v)(g·w))`. -/
theorem mixed_bil (g v w : Fin 8 → ℝ) :
    ∑ x ∈ e8Roots, dt x g ^ 2 * (dt x v * dt x w) = 12 * (nn g g * nn v w + 2 * nn g v * nn g w) := by
  have h1 := mixed_sq g (v + w)
  have h2 := mixed_sq g v
  have h3 := mixed_sq g w
  simp only [dt_add] at h1
  rw [nn_add_add] at h1
  have hgv : nn g (v + w) = nn g v + nn g w := by
    simp only [nn, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hgv] at h1
  have e : ∀ x : Fin 8 → ℚ, dt x g ^ 2 * (dt x v + dt x w) ^ 2 =
      dt x g ^ 2 * dt x v ^ 2 + 2 * (dt x g ^ 2 * (dt x v * dt x w)) + dt x g ^ 2 * dt x w ^ 2 := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h2, h3] at h1
  linarith

/-- `rᵀHr`. -/
def quad (x : Fin 8 → ℚ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ i, ∑ j, H i j * (x i : ℝ) * (x j : ℝ)

/-- **The mixed moment**: `Σ(g·r)²(rᵀHr) = 12(|g|² tr H + 2gᵀHg)`. -/
theorem mixed_moment (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) :
    ∑ x ∈ e8Roots, dt x g ^ 2 * quad x H =
      12 * (nn g g * H.trace + 2 * ∑ i, ∑ j, H i j * g i * g j) := by
  have hx : ∀ (x : Fin 8 → ℚ) (i : Fin 8), dt x (Pi.single i 1) = (x i : ℝ) := fun x i => by
    simp [dt, Pi.single_apply]
  have hn : ∀ i j : Fin 8, nn (Pi.single i 1) (Pi.single j 1) = if i = j then 1 else 0 := fun i j => by
    by_cases h : i = j
    · subst h; simp [nn, Pi.single_apply]
    · rw [if_neg h]; simp only [nn, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2 <;> simp_all
  have hg : ∀ i : Fin 8, nn g (Pi.single i 1) = g i := fun i => by simp [nn, Pi.single_apply]
  have hb : ∀ i j : Fin 8, ∑ x ∈ e8Roots, dt x g ^ 2 * ((x i : ℝ) * (x j : ℝ)) =
      12 * (nn g g * (if i = j then 1 else 0) + 2 * g i * g j) := fun i j => by
    have := mixed_bil g (Pi.single i 1) (Pi.single j 1)
    simp only [hx, hn, hg] at this
    linear_combination this
  calc ∑ x ∈ e8Roots, dt x g ^ 2 * quad x H
      = ∑ i, ∑ j, H i j * ∑ x ∈ e8Roots, dt x g ^ 2 * ((x i : ℝ) * (x j : ℝ)) := by
        simp only [quad, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ i, ∑ j, (12 * nn g g * (if i = j then H i j else 0) + 24 * (H i j * g i * g j)) := by
        simp only [hb]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    _ = 12 * (nn g g * H.trace + 2 * ∑ i, ∑ j, H i j * g i * g j) := by
        simp only [Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          ← Finset.mul_sum, Matrix.trace, Matrix.diag]
        ring

/-! ## 3. The remainder -/

/-- The quadratic field `σ(y) = g·y + ½yᵀHy` along the root `r` at spacing `a`: `Δ_r = σ(ar) − σ(0)`. -/
def Δr (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (a : ℝ) (x : Fin 8 → ℚ) : ℝ := a * dt x g + a ^ 2 / 2 * quad x H

/-- `E_a`, `H_aσ`, `Γ_a` at the point `0`. -/
def Ea (lam : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (a : ℝ) : ℝ :=
  1 / (30 * a ^ 2 * lam) * ∑ x ∈ e8Roots, (1 - Real.exp (lam * Δr g H a x))
def Ha (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (a : ℝ) : ℝ := 1 / (30 * a ^ 2) * ∑ x ∈ e8Roots, -Δr g H a x
def Ga (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (a : ℝ) : ℝ := 1 / (60 * a ^ 2) * ∑ x ∈ e8Roots, Δr g H a x ^ 2

/-- **The remainder** `R_a = E_a − H_aσ + λΓ_a = −(1/(30a²λ))Σ(e^{λΔ} − 1 − λΔ − λ²Δ²/2)`. -/
theorem remainder_eq {lam a : ℝ} (hl : lam ≠ 0) (ha : a ≠ 0) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) :
    Ea lam g H a - Ha g H a + lam * Ga g H a =
      -(1 / (30 * a ^ 2 * lam)) * ∑ x ∈ e8Roots,
        (Real.exp (lam * Δr g H a x) - 1 - lam * Δr g H a x - (lam * Δr g H a x) ^ 2 / 2) := by
  unfold Ea Ha Ga
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

theorem dt_neg (x : Fin 8 → ℚ) (g : Fin 8 → ℝ) : dt (-x) g = -dt x g := by
  unfold dt; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply, Rat.cast_neg]; ring

theorem quad_neg (x : Fin 8 → ℚ) (H : Matrix (Fin 8) (Fin 8) ℝ) : quad (-x) H = quad x H := by
  unfold quad; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Rat.cast_neg]; ring

/-- The sums the expansion needs, as named quantities. -/
def S3 (g : Fin 8 → ℝ) : ℝ := ∑ x ∈ e8Roots, dt x g ^ 3
def S4 (g : Fin 8 → ℝ) : ℝ := ∑ x ∈ e8Roots, dt x g ^ 4
def M1 (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ x ∈ e8Roots, dt x g ^ 2 * quad x H
def O5a (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ x ∈ e8Roots, dt x g * quad x H ^ 2
def O5b (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ x ∈ e8Roots, dt x g ^ 3 * quad x H
def O7 (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ x ∈ e8Roots, dt x g * quad x H ^ 3
def C6 (lam : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ :=
  ∑ x ∈ e8Roots, (lam ^ 3 / 48 * quad x H ^ 3 + lam ^ 4 * 3 / 48 * (dt x g ^ 2 * quad x H ^ 2))
def C8 (lam : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ x ∈ e8Roots, lam ^ 4 / 384 * quad x H ^ 4
def Kc (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ x ∈ e8Roots, (|dt x g| + |quad x H|) + 1
/-- The Taylor remainder of the exponential at order 5. -/
def Rr (lam : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (a : ℝ) (x : Fin 8 → ℚ) : ℝ :=
  Real.exp (lam * Δr g H a x) - ∑ m ∈ Finset.range 5, (lam * Δr g H a x) ^ m / m.factorial
def RS (lam : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (a : ℝ) : ℝ := ∑ x ∈ e8Roots, Rr lam g H a x

theorem S3_zero (g : Fin 8 → ℝ) : S3 g = 0 := sum_odd _ fun x => by rw [dt_neg]; ring
theorem O5a_zero (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : O5a g H = 0 :=
  sum_odd _ fun x => by rw [dt_neg, quad_neg]; ring
theorem O5b_zero (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : O5b g H = 0 :=
  sum_odd _ fun x => by rw [dt_neg, quad_neg]; ring
theorem O7_zero (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : O7 g H = 0 :=
  sum_odd _ fun x => by rw [dt_neg, quad_neg]; ring

/-- **The expansion**: `Σ(e^{λΔ} − 1 − λΔ − λ²Δ²/2) = a⁴(λ³M₁/4 + λ⁴S₄/24) + a⁶C₆ + a⁸C₈ + ΣR`. -/
theorem expand (lam a : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) :
    ∑ x ∈ e8Roots, (Real.exp (lam * Δr g H a x) - 1 - lam * Δr g H a x - (lam * Δr g H a x) ^ 2 / 2) =
      a ^ 4 * (lam ^ 3 / 4 * M1 g H + lam ^ 4 / 24 * S4 g) + a ^ 6 * C6 lam g H + a ^ 8 * C8 lam g H + RS lam g H a := by
  have e3 : ∀ x : Fin 8 → ℚ, Real.exp (lam * Δr g H a x) - 1 - lam * Δr g H a x - (lam * Δr g H a x) ^ 2 / 2 =
      a ^ 3 * (lam ^ 3 / 6) * dt x g ^ 3 +
      (a ^ 4 * (lam ^ 3 / 4) * (dt x g ^ 2 * quad x H) + a ^ 4 * (lam ^ 4 / 24) * dt x g ^ 4) +
      (a ^ 5 * (lam ^ 3 / 8) * (dt x g * quad x H ^ 2) + a ^ 5 * (lam ^ 4 / 12) * (dt x g ^ 3 * quad x H)) +
      a ^ 6 * (lam ^ 3 / 48 * quad x H ^ 3 + lam ^ 4 * 3 / 48 * (dt x g ^ 2 * quad x H ^ 2)) +
      a ^ 7 * (lam ^ 4 / 48) * (dt x g * quad x H ^ 3) + a ^ 8 * (lam ^ 4 / 384 * quad x H ^ 4) +
      Rr lam g H a x := fun x => by
    unfold Rr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Δr]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun x _ => e3 x)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 := S3_zero g
  have h5a := O5a_zero g H
  have h5b := O5b_zero g H
  have h7 := O7_zero g H
  unfold S3 O5a O5b O7 at *
  unfold M1 S4 C6 C8 RS
  rw [h3, h5a, h5b, h7]
  simp only [mul_zero, zero_add, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem Kc_pos (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) : 0 < Kc g H := by
  have : 0 ≤ ∑ x ∈ e8Roots, (|dt x g| + |quad x H|) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold Kc; linarith

theorem Kc_le (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) {x : Fin 8 → ℚ} (hx : x ∈ e8Roots) :
    |dt x g| + |quad x H| ≤ Kc g H := by
  have := Finset.single_le_sum (f := fun x => |dt x g| + |quad x H|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hx
  unfold Kc; linarith

/-- For `|a| ≤ 1`, `|λΔ_r| ≤ |a||λ|K`. -/
theorem Δ_le (lam a : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (ha1 : |a| ≤ 1) {x : Fin 8 → ℚ}
    (hx : x ∈ e8Roots) : |lam * Δr g H a x| ≤ |a| * (|lam| * Kc g H) := by
  unfold Δr
  rw [abs_mul]
  have hk := Kc_le g H hx
  have h0 : 0 ≤ |a| := abs_nonneg a
  have hq := abs_nonneg (quad x H)
  have hd := abs_nonneg (dt x g)
  have h1 : |a * dt x g + a ^ 2 / 2 * quad x H| ≤ |a| * Kc g H := by
    have t : |a * dt x g + a ^ 2 / 2 * quad x H| ≤ |a| * |dt x g| + |a| ^ 2 / 2 * |quad x H| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_two]
    have t2 : |a| ^ 2 / 2 * |quad x H| ≤ |a| * |quad x H| :=
      mul_le_mul_of_nonneg_right (by nlinarith) hq
    have t3 : |a| * (|dt x g| + |quad x H|) ≤ |a| * Kc g H := mul_le_mul_of_nonneg_left hk h0
    nlinarith
  calc |lam| * |a * dt x g + a ^ 2 / 2 * quad x H| ≤ |lam| * (|a| * Kc g H) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |a| * (|lam| * Kc g H) := by ring

/-- `|ΣR| ≤ 240(|a||λ|K)⁵` once `|a||λ|K ≤ 1`, `|a| ≤ 1`. -/
theorem RS_le (lam a : ℝ) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) (ha1 : |a| ≤ 1)
    (ha2 : |a| * (|lam| * Kc g H) ≤ 1) : |RS lam g H a| ≤ 240 * (|a| * (|lam| * Kc g H)) ^ 5 := by
  unfold RS
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ x ∈ e8Roots, |Rr lam g H a x| ≤ (|a| * (|lam| * Kc g H)) ^ 5 := fun x hx => by
    unfold Rr
    have hΔ := Δ_le lam a g H ha1 hx
    refine (Real.exp_bound (hΔ.trans ha2) (n := 5) (by norm_num)).trans ?_
    have h1 : ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ)) ≤ 1 := by norm_num [Nat.factorial]
    calc |lam * Δr g H a x| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ)))
        ≤ |lam * Δr g H a x| ^ 5 * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) 5)
      _ ≤ (|a| * (|lam| * Kc g H)) ^ 5 := by rw [mul_one]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 5
  calc ∑ x ∈ e8Roots, |Rr lam g H a x| ≤ ∑ x ∈ e8Roots, (|a| * (|lam| * Kc g H)) ^ 5 := Finset.sum_le_sum hb
    _ = 240 * (|a| * (|lam| * Kc g H)) ^ 5 := by
      rw [Finset.sum_const, e8Roots_card_vendored, nsmul_eq_mul]; norm_num

/-- **The Hessian remainder**: `R_a/a² → −[(λ²/10)(|g|² tr H + 2gᵀHg) + (λ³/20)|g|⁴]`. -/
theorem hessian_remainder {lam : ℝ} (hl : lam ≠ 0) (g : Fin 8 → ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) :
    Filter.Tendsto (fun a => (Ea lam g H a - Ha g H a + lam * Ga g H a) / a ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (-(lam ^ 2 / 10 * (nn g g * H.trace + 2 * ∑ i, ∑ j, H i j * g i * g j) +
        lam ^ 3 / 20 * nn g g ^ 2))) := by
  have e4 : S4 g = 36 * nn g g ^ 2 := q4 g
  have e21 : M1 g H = 12 * (nn g g * H.trace + 2 * ∑ i, ∑ j, H i j * g i * g j) := mixed_moment g H
  have hK := Kc_pos g H
  have hlam : 0 < |lam| := abs_pos.mpr hl
  have hLK : 0 < |lam| * Kc g H := mul_pos hlam hK
  obtain ⟨δ, hδ1, hδ2, hδp⟩ : ∃ δ : ℝ, δ ≤ 1 ∧ δ ≤ 1 / (|lam| * Kc g H) ∧ 0 < δ :=
    ⟨min 1 (1 / (|lam| * Kc g H)), min_le_left _ _, min_le_right _ _, lt_min one_pos (one_div_pos.mpr hLK)⟩
  set c6 := C6 lam g H
  set c8 := C8 lam g H
  set B := 240 * (|lam| * Kc g H) ^ 5 with hB
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by norm_num) (pow_nonneg hLK.le 5)
  have key : ∀ a : ℝ, a ≠ 0 → |a| ≤ δ →
      |(Ea lam g H a - Ha g H a + lam * Ga g H a) / a ^ 2 -
        -(lam ^ 2 / 10 * (nn g g * H.trace + 2 * ∑ i, ∑ j, H i j * g i * g j) + lam ^ 3 / 20 * nn g g ^ 2)| ≤
        (|c6| + |c8| + B) / (30 * |lam|) * |a| := by
    intro a ha hsm
    have ha1 : |a| ≤ 1 := hsm.trans hδ1
    have ha0 : 0 < |a| := abs_pos.mpr ha
    have ha2 : |a| * (|lam| * Kc g H) ≤ 1 := by
      calc |a| * (|lam| * Kc g H) ≤ 1 / (|lam| * Kc g H) * (|lam| * Kc g H) :=
            mul_le_mul_of_nonneg_right (hsm.trans hδ2) hLK.le
        _ = 1 := one_div_mul_cancel hLK.ne'
    have hR := RS_le lam a g H ha1 ha2
    have hres : (Ea lam g H a - Ha g H a + lam * Ga g H a) / a ^ 2 -
        -(lam ^ 2 / 10 * (nn g g * H.trace + 2 * ∑ i, ∑ j, H i j * g i * g j) + lam ^ 3 / 20 * nn g g ^ 2) =
        -(a ^ 2 * c6 + a ^ 4 * c8) / (30 * lam) - RS lam g H a / (30 * a ^ 4 * lam) := by
      rw [remainder_eq hl ha, expand, e4, e21]
      field_simp
      ring
    rw [hres]
    have t1 : |-(a ^ 2 * c6 + a ^ 4 * c8) / (30 * lam)| ≤ (|c6| + |c8|) / (30 * |lam|) * |a| := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 30 by norm_num),
        div_le_iff₀ (mul_pos (by norm_num) hlam)]
      have hb : |a ^ 2 * c6 + a ^ 4 * c8| ≤ |a| ^ 2 * |c6| + |a| ^ 4 * |c8| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_pow, abs_pow]
      have h2 : |a| ^ 2 ≤ |a| := by nlinarith
      have h4 : |a| ^ 4 ≤ |a| := by nlinarith
      have e : (|c6| + |c8|) / (30 * |lam|) * |a| * (30 * |lam|) = |a| * |c6| + |a| * |c8| := by
        field_simp <;> ring
      rw [e]
      nlinarith [abs_nonneg c6, abs_nonneg c8]
    have t2 : |RS lam g H a / (30 * a ^ 4 * lam)| ≤ B / (30 * |lam|) * |a| := by
      rw [abs_div, show |30 * a ^ 4 * lam| = 30 * |a| ^ 4 * |lam| by rw [abs_mul, abs_mul, abs_pow]; norm_num,
        div_le_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos ha0 4)) hlam)]
      have e : B / (30 * |lam|) * |a| * (30 * |a| ^ 4 * |lam|) = 240 * (|a| * (|lam| * Kc g H)) ^ 5 := by
        rw [hB]; field_simp <;> ring
      rw [e]; exact hR
    calc |-(a ^ 2 * c6 + a ^ 4 * c8) / (30 * lam) - RS lam g H a / (30 * a ^ 4 * lam)|
        ≤ |-(a ^ 2 * c6 + a ^ 4 * c8) / (30 * lam)| + |RS lam g H a / (30 * a ^ 4 * lam)| := abs_sub _ _
      _ ≤ (|c6| + |c8|) / (30 * |lam|) * |a| + B / (30 * |lam|) * |a| := add_le_add t1 t2
      _ = (|c6| + |c8| + B) / (30 * |lam|) * |a| := by ring
  have hlim : Filter.Tendsto (fun a : ℝ => (|c6| + |c8| + B) / (30 * |lam|) * |a|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have : Filter.Tendsto (fun a : ℝ => (|c6| + |c8| + B) / (30 * |lam|) * |a|) (nhds 0)
        (nhds ((|c6| + |c8| + B) / (30 * |lam|) * |0|)) := (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ a in nhdsWithin (0 : ℝ) {0}ᶜ, a ≠ 0 ∧ |a| ≤ δ := by
    refine Filter.Eventually.and (eventually_mem_nhdsWithin.mono fun x hx => hx) ?_
    have : ∀ᶠ a in nhds (0 : ℝ), |a| ≤ δ := by
      have h := (continuous_abs.tendsto (0 : ℝ))
      rw [abs_zero] at h
      exact h.eventually (ge_mem_nhds hδp)
    exact nhdsWithin_le_nhds this
  filter_upwards [hev] with a ha
  rw [Real.norm_eq_abs]
  exact key a ha.1 ha.2

end RH.ThesisCh12.Stencil
