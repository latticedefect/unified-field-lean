import Vendor.Whole.Dec31.BetterGauge.Centre
import Vendor.Whole.Dec31.BetterGauge.Frame
import Vendor.Whole.Dec29.TwistedTorus.Expand

/-!
# The lowest wave near the flat field

The frame of `Frame.lean` is the wave `ψ` of least energy `∑ |u_μ T_μ ψ − ψ|²` in the field `u`. Here is what it is when every link is near `1`.

* **`low_eq`**: `∑_μ (2ψ − V_μ ψ − V_μ⁻¹ ψ) = λ ψ`, `V_μ = u_μ T_μ`, `λ` the energy for each site. `low_le`: `λ ≤ 4 H²`, `H` the largest `|u_μ − 1|`.
* **`Lap_source`**: the same equation as a source for the wave operator of the flat field, `Lap ψ = α + ∑ (β_μ − T_μ β_μ)`, with `|α| ≤ 8 H² |ψ| + 4 H |∇ψ|` (`srcA_le`) and `∑ |β_μ| ≤ 4 H |ψ|` (`srcB_le`). The first order enters only by its difference, which is what the kernels of
  `Centre.lean` need.

Tom, 2026-12-25: "every site has own color frame but could compress a section to one color" (`Dec25/WeakCoupling/SharedFrame.lean`). The energy here is the total mismatch of the frames across the links, and `ψ` is the wave that makes it least.

**Triviality check.** `low_eq` is the Euler–Lagrange equation of a quadratic form on a finite lattice. The content of the chain is in `Near.lean`: the numbers in front do not depend on the box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Real StatementsV3 RH.TwistedTorus Finset
open scoped Quaternion

/-! ## The equation -/

section equation

variable {X : Type} [Fintype X] (B : Bg X)

/-- A field multiplied from the left. -/
def lm (a : QS X) : QS X →ₗ[ℝ] QS X where
  toFun f x := a x * f x
  map_add' f g := by funext x; exact mul_add (a x) (f x) (g x)
  map_smul' c f := by funext x; exact mul_smul_comm c (a x) (f x)

theorem lm_apply (a f : QS X) (x : X) : lm a f x = a x * f x := rfl

/-- The links along `μ`, as quaternions. -/
def lk (u : Lk X) (μ : Fin 4) : QS X := fun x => qu (u x μ)

/-- Their distance from `1`. -/
def lh (u : Lk X) (μ : Fin 4) : QS X := fun x => qu (u x μ) - 1

/-- The step in the field `u`, and the step back. -/
def VL (u : Lk X) (μ : Fin 4) : QS X →ₗ[ℝ] QS X := lm (lk u μ) ∘ₗ B.TL μ
def VL' (u : Lk X) (μ : Fin 4) : QS X →ₗ[ℝ] QS X := B.TL' μ ∘ₗ lm (star (lk u μ))

/-- The wave operator in the field `u`. -/
def LapU (u : Lk X) : QS X →ₗ[ℝ] QS X := ∑ μ, ((2 : ℝ) • LinearMap.id - VL B u μ - VL' B u μ)

theorem LapU_apply (u : Lk X) (f : QS X) : LapU B u f = ∑ μ, ((2 : ℝ) • f - VL B u μ f - VL' B u μ f) := by simp [LapU]

theorem ip_lm (a f g : QS X) : Bg.ip (lm a f) g = Bg.ip f (lm (star a) g) := by
  simp only [Bg.ip_apply]
  refine sum_congr rfl fun x _ => ?_
  have tr : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by rw [Quaternion.re_mul, Quaternion.re_mul]; ring
  rw [Quaternion.inner_def, Quaternion.inner_def, lm_apply, lm_apply, Pi.star_apply, star_mul, star_star, mul_assoc, tr, mul_assoc]

theorem ip_TL_left (μ : Fin 4) (f g : QS X) : Bg.ip (B.TL μ f) g = Bg.ip f (B.TL' μ g) := by rw [← B.ip_TL μ f, B.TL_TL']

theorem ip_VL_left (u : Lk X) (μ : Fin 4) (f g : QS X) : Bg.ip (VL B u μ f) g = Bg.ip f (VL' B u μ g) := by
  show Bg.ip (lm (lk u μ) (B.TL μ f)) g = Bg.ip f (B.TL' μ (lm (star (lk u μ)) g))
  rw [ip_lm, ip_TL_left]

theorem lm_star (u : Lk X) (μ : Fin 4) (f : QS X) : lm (star (lk u μ)) (lm (lk u μ) f) = f := by
  funext x
  rw [lm_apply, lm_apply, ← mul_assoc]
  show star (qu (u x μ)) * qu (u x μ) * f x = f x
  rw [Bg.star_qu_mul, one_mul]

theorem VL'_VL (u : Lk X) (μ : Fin 4) (f : QS X) : VL' B u μ (VL B u μ f) = f := by
  show B.TL' μ (lm (star (lk u μ)) (lm (lk u μ) (B.TL μ f))) = f
  rw [lm_star, B.TL'_TL]

theorem size_ip (ψ : QS X) : size ψ = Bg.ip ψ ψ := (Bg.ip_self ψ).symm

theorem waveE_ip (u : Lk X) (ψ : QS X) : waveE B u ψ = ∑ μ, Bg.ip (VL B u μ ψ - ψ) (VL B u μ ψ - ψ) := by
  unfold waveE
  rw [sum_comm]
  exact sum_congr rfl fun μ _ => (Bg.ip_self (VL B u μ ψ - ψ)).symm

/-- The energy as a form. -/
theorem form_LapU (u : Lk X) (f g : QS X) : ∑ μ, Bg.ip (VL B u μ f - f) (VL B u μ g - g) = Bg.ip (LapU B u f) g := by
  rw [LapU_apply, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun μ _ => ?_
  have h1 : Bg.ip (VL B u μ f) (VL B u μ g) = Bg.ip f g := by rw [ip_VL_left, VL'_VL]
  have h2 : Bg.ip f (VL B u μ g) = Bg.ip (VL' B u μ f) g := by rw [Bg.ip_symm, ip_VL_left, Bg.ip_symm]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, h2]; ring

variable {B}

/-- The least energy bounds every energy. -/
theorem low_form [Nonempty X] {u : Lk X} {ψ : QS X} (h : IsLow B u ψ) (χ : QS X) : waveE B u ψ / Fintype.card X * size χ ≤ waveE B u χ := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ size χ := sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ waveE B u χ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]; exact hE
  · set s := √(Fintype.card X / size χ) with hs
    have hs2 : s * s = Fintype.card X / size χ := mul_self_sqrt (by positivity)
    have h2 : size (s • χ) = Fintype.card X := by
      rw [size_ip, map_smul, map_smul, LinearMap.smul_apply, ← size_ip, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs2, div_mul_cancel₀ _ h1.ne']
    have h3 : waveE B u (s • χ) = s * s * waveE B u χ := by
      rw [waveE_ip, waveE_ip, mul_sum]
      refine sum_congr rfl fun μ _ => ?_
      rw [map_smul, ← smul_sub, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    have h4 := h.2 _ h2
    rw [h3, hs2, div_mul_eq_mul_div, le_div_iff₀ h1] at h4
    rw [div_mul_eq_mul_div, div_le_iff₀ hX]; linarith

/-- **The equation of a lowest wave.** -/
theorem low_eq [Nonempty X] {u : Lk X} {ψ : QS X} (h : IsLow B u ψ) : LapU B u ψ = (waveE B u ψ / Fintype.card X) • ψ := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  set lam := waveE B u ψ / Fintype.card X with hlam
  have hψ : waveE B u ψ = lam * Bg.ip ψ ψ := by rw [← size_ip, h.1, hlam, div_mul_cancel₀ _ hX.ne']
  have key : ∀ χ : QS X, Bg.ip (LapU B u ψ) χ = lam * Bg.ip ψ χ := fun χ => by
    have h1 : ∀ s : ℝ, 0 ≤ (waveE B u χ - lam * size χ) * (s * s) + 2 * (Bg.ip (LapU B u ψ) χ - lam * Bg.ip ψ χ) * s + 0 := fun s => by
      have h2 := low_form h (ψ + s • χ)
      have h3 : waveE B u (ψ + s • χ) = waveE B u ψ + 2 * s * Bg.ip (LapU B u ψ) χ + s * s * waveE B u χ := by
        rw [waveE_ip, waveE_ip, waveE_ip, ← form_LapU, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun μ _ => ?_
        have e : VL B u μ (ψ + s • χ) - (ψ + s • χ) = (VL B u μ ψ - ψ) + s • (VL B u μ χ - χ) := by rw [map_add, map_smul, smul_sub]; abel
        rw [e]
        set p := VL B u μ ψ - ψ
        set q := VL B u μ χ - χ
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [Bg.ip_symm q p]; ring
      have h4 : size (ψ + s • χ) = Bg.ip ψ ψ + 2 * s * Bg.ip ψ χ + s * s * size χ := by
        rw [size_ip, size_ip]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [Bg.ip_symm χ ψ]; ring
      rw [h3, h4, ← hlam, hψ] at h2
      nlinarith
    have h5 := discrim_le_zero h1
    unfold discrim at h5
    have h6 : (Bg.ip (LapU B u ψ) χ - lam * Bg.ip ψ χ) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h6]
  have h0 : LapU B u ψ - lam • ψ = 0 := by
    refine Bg.ip_eq_zero ?_
    generalize hχ : LapU B u ψ - lam • ψ = χ
    have h7 : Bg.ip χ χ = Bg.ip (LapU B u ψ) χ - lam * Bg.ip ψ χ := by
      nth_rewrite 1 [← hχ]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h7, key, sub_self]
  exact sub_eq_zero.1 h0

/-- **The least energy is of the second order in the links.** -/
theorem low_le [Nonempty X] {u : Lk X} {ψ : QS X} (h : IsLow B u ψ) {H : ℝ} (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) : waveE B u ψ / Fintype.card X ≤ 4 * H ^ 2 := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h1 := h.2 (fun _ => 1) (by simp [size])
  rw [waveE_one] at h1
  rw [div_le_iff₀ hX]
  have h2 : ∑ x, ∑ μ, ‖qu (u x μ) - 1‖ ^ 2 ≤ ∑ _x : X, ∑ _μ : Fin 4, H ^ 2 := sum_le_sum fun x _ => sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) (hH x μ) 2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2; linarith

variable (B)

/-! ## The equation as a source for the flat wave operator -/

theorem lk_lm (u : Lk X) (μ : Fin 4) (f : QS X) : lm (lk u μ) f = f + lm (lh u μ) f := by
  funext x; show qu (u x μ) * f x = f x + (qu (u x μ) - 1) * f x; noncomm_ring

theorem lk_star_lm (u : Lk X) (μ : Fin 4) (f : QS X) : lm (star (lk u μ)) f = f - lm (lh u μ) f - lm (star (lh u μ) * lh u μ) f := by
  funext x
  have h := Bg.star_qu_mul (u x μ)
  show star (qu (u x μ)) * f x = f x - (qu (u x μ) - 1) * f x - star (qu (u x μ) - 1) * (qu (u x μ) - 1) * f x
  rw [star_sub, star_one]
  have e : (star (qu (u x μ)) - 1) * (qu (u x μ) - 1) = 1 - star (qu (u x μ)) - qu (u x μ) + 1 := by
    calc _ = star (qu (u x μ)) * qu (u x μ) - star (qu (u x μ)) - qu (u x μ) + 1 := by noncomm_ring
      _ = _ := by rw [h]
  rw [e]; noncomm_ring

/-- The part of the source that is of the second order. -/
def srcA (u : Lk X) (lam : ℝ) (ψ : QS X) : QS X := lam • ψ + ∑ μ, (lm (lh u μ) (B.TL μ ψ - ψ) - B.TL' μ (lm (star (lh u μ) * lh u μ) ψ))

/-- The part of the first order: it enters by its difference. -/
def srcB (u : Lk X) (ψ : QS X) (μ : Fin 4) : QS X := -B.TL' μ (lm (lh u μ) ψ)

/-- **The equation in the field `u`, as a source for the wave operator of the flat field.** -/
theorem Lap_source {u : Lk X} {lam : ℝ} {ψ : QS X} (h : LapU B u ψ = lam • ψ) : B.Lap ψ = srcA B u lam ψ + ∑ μ, (srcB B u ψ μ - B.TL μ (srcB B u ψ μ)) := by
  unfold srcA
  rw [← h, LapU_apply, B.Lap_apply, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ => ?_
  have h1 : VL B u μ ψ = B.TL μ ψ + lm (lh u μ) (B.TL μ ψ) := lk_lm u μ _
  have h2 : VL' B u μ ψ = B.TL' μ ψ - B.TL' μ (lm (lh u μ) ψ) - B.TL' μ (lm (star (lh u μ) * lh u μ) ψ) := by
    show B.TL' μ (lm (star (lk u μ)) ψ) = _
    rw [lk_star_lm, map_sub, map_sub]
  have h3 : B.TL μ (srcB B u ψ μ) = -lm (lh u μ) ψ := by unfold srcB; rw [map_neg, B.TL_TL']
  rw [h1, h2, h3, map_sub]
  unfold srcB
  abel

/-! ## Its size -/

theorem TL_le (μ : Fin 4) (f : QS X) : ‖B.TL μ f‖ ≤ ‖f‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => by rw [TL_norm]; exact norm_le_pi_norm f _
theorem TL'_le (μ : Fin 4) (f : QS X) : ‖B.TL' μ f‖ ≤ ‖f‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => by rw [TL'_norm]; exact norm_le_pi_norm f _

theorem lm_le {a f : QS X} {A : ℝ} (hA : 0 ≤ A) (h : ∀ x, ‖a x‖ ≤ A) : ‖lm a f‖ ≤ A * ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => by rw [lm_apply, norm_mul]; exact mul_le_mul (h x) (norm_le_pi_norm f x) (norm_nonneg _) hA

theorem sum_four_le {F : Fin 4 → QS X} {M : ℝ} (h : ∀ μ, ‖F μ‖ ≤ M) : ‖∑ μ, F μ‖ ≤ 4 * M := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M fun μ _ => h μ).trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

variable {u : Lk X} {H : ℝ}

theorem lh_sq_le (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (μ : Fin 4) (x : X) : ‖(star (lh u μ) * lh u μ) x‖ ≤ H ^ 2 := by
  show ‖star (qu (u x μ) - 1) * (qu (u x μ) - 1)‖ ≤ H ^ 2
  rw [norm_mul, norm_star, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hH x μ) 2

theorem srcA_le (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ 4 * H ^ 2) {ψ : QS X} {D : ℝ} (hD : ∀ μ, ‖ψ - B.TL μ ψ‖ ≤ D) :
    ‖srcA B u lam ψ‖ ≤ 8 * H ^ 2 * ‖ψ‖ + 4 * H * D := by
  have h1 : ‖lam • ψ‖ ≤ 4 * H ^ 2 * ‖ψ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0]; exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  have h2 := sum_four_le (F := fun μ => lm (lh u μ) (B.TL μ ψ - ψ) - B.TL' μ (lm (star (lh u μ) * lh u μ) ψ)) (M := H * D + H ^ 2 * ‖ψ‖) fun μ =>
    (norm_sub_le _ _).trans (add_le_add ((lm_le h0 fun x => hH x μ).trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hD μ) h0)) ((TL'_le B μ _).trans (lm_le (sq_nonneg H) (lh_sq_le hH μ))))
  exact (norm_add_le _ _).trans (by linarith)

theorem srcB_le (h0 : 0 ≤ H) (hH : ∀ x μ, ‖qu (u x μ) - 1‖ ≤ H) (ψ : QS X) : ∑ μ, ‖srcB B u ψ μ‖ ≤ 4 * (H * ‖ψ‖) := by
  refine (sum_le_card_nsmul _ _ (H * ‖ψ‖) fun μ _ => ?_).trans (le_of_eq ?_)
  · unfold srcB; rw [norm_neg]; exact (TL'_le B μ _).trans (lm_le h0 fun x => hH x μ)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end equation

end RH.BetterGauge

end

#print axioms RH.BetterGauge.low_eq
#print axioms RH.BetterGauge.Lap_source
#print axioms RH.BetterGauge.srcA_le
