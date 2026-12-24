import Vendor.Whole.Dec24.GravityLaw.Friedmann.Equation

/-!
# Boyle and Turok's three maps on solutions

`a ↦ −a` does not change the metric. `η ↦ −η` is an isometry onto the metric of the reversed scale factor, so the sheet swap
`a(η) ↦ −a(−η)` takes solutions to solutions with the same `Λ`, `K` and radiation. `a ↦ 1/a` takes solutions with
cosmological constant `Λ` and radiation constant `r = κ ρ₀` to solutions with the two exchanged; it keeps the parameters only
when `Λ = r` or `a⁴ = 1`.

On the proof path: these are the maps of `RH.SheetSwap` as maps of metrics that solve Einstein's equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Friedmann

open scoped BigOperators Topology Matrix
open Filter Set RH.GravityLaw.Calculus

variable {a : ℝ → ℝ} {I : Set ℝ} {K Λ : ℝ}

/-! ## `a ↦ −a` -/

/-- **The sign of the scale factor does not enter the metric.** -/
theorem flrw_neg (a : ℝ → ℝ) (K : ℝ) : flrw (fun t => -a t) K = flrw a K := by
  funext p
  simp only [flrw, neg_sq]

theorem radiation_neg (a : ℝ → ℝ) (K ρ₀ : ℝ) : radiation (fun t => -a t) K ρ₀ = radiation a K ρ₀ := by
  have hn : normal (fun t => -a t) = normal a := by
    funext p i
    simp [normal]
  have h4 : ∀ x : ℝ, (-x) ^ 4 = x ^ 4 := fun x => by ring
  simp only [radiation, flrw_neg, hn, h4]

/-- `−a` solves Einstein's equations with radiation exactly when `a` does. -/
theorem einstein_neg_iff (a : ℝ → ℝ) (K Λ κ ρ₀ : ℝ) (U : Set (Coord 4)) :
    EinsteinEquation (flrw (fun t => -a t) K) Λ κ (radiation (fun t => -a t) K ρ₀) U ↔
      EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) U := by
  rw [flrw_neg, radiation_neg]

/-! ## `η ↦ −η` -/

/-- The reversal of conformal time. -/
def reversal (p : Coord 4) : Coord 4 := fun i => if i = 0 then -p 0 else p i

theorem reversal_reversal (p : Coord 4) : reversal (reversal p) = p := by
  funext i
  by_cases h : i = 0 <;> simp [reversal, h]

theorem jacobian_reversal (p : Coord 4) : jacobian reversal p = Matrix.diagonal sgn := by
  ext i j
  simp only [jacobian, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : i = 0
  · subst h
    simp only [reversal, if_true]
    rw [coordPartial_neg, coordPartial_coord]
    by_cases hj : j = 0
    · simp [hj, sgn]
    · simp [hj, Ne.symm hj]
  · simp only [reversal, h, if_false, coordPartial_coord]
    by_cases hj : j = i
    · simp [hj, sgn, h]
    · simp [hj, Ne.symm hj]

/-- **Reversing conformal time pulls the metric of `a(η)` back to the metric of `a(−η)`.** -/
theorem pullback_reversal (a : ℝ → ℝ) (K : ℝ) : pullback reversal (flrw a K) = flrw (fun t => a (-t)) K := by
  funext p
  have hc : chart K (reversal p) = chart K p := by simp [chart, reversal]
  have h0 : reversal p 0 = -p 0 := by simp [reversal]
  rw [pullback, jacobian_reversal, flrw, flrw, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, hc, h0]
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [h, sgn]

/-- **An odd scale factor gives a metric that reversal maps to itself**: the reflection through the bang is an isometry. -/
theorem pullback_reversal_of_odd (h : ∀ t, a (-t) = -a t) (K : ℝ) : pullback reversal (flrw a K) = flrw a K := by
  rw [pullback_reversal, ← flrw_neg a K]
  simp only [h]

theorem deriv_reverse (a : ℝ → ℝ) : deriv (fun t => a (-t)) = fun t => -deriv a (-t) :=
  funext fun t => deriv_comp_neg a t

theorem deriv_deriv_reverse (a : ℝ → ℝ) : deriv (deriv fun t => a (-t)) = fun t => deriv (deriv a) (-t) := by
  rw [deriv_reverse]
  funext t
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

theorem IsScale.reverse (h : IsScale a I) : IsScale (fun t => a (-t)) {t | -t ∈ I} where
  isOpen := h.isOpen.preimage continuous_neg
  contDiff := h.contDiff.comp contDiff_neg.contDiffOn fun _ ht => ht
  ne_zero t ht := h.ne_zero (-t) ht

theorem IsScale.neg (h : IsScale a I) : IsScale (fun t => -a t) I where
  isOpen := h.isOpen
  contDiff := h.contDiff.neg
  ne_zero t ht := neg_ne_zero.2 (h.ne_zero t ht)

theorem constraint_reverse_iff (r t : ℝ) :
    Constraint Λ K r (fun s => a (-s)) t ↔ Constraint Λ K r a (-t) := by
  simp only [Constraint, deriv_reverse, neg_sq]

theorem secondOrder_reverse_iff (t : ℝ) :
    SecondOrder Λ K (fun s => a (-s)) t ↔ SecondOrder Λ K a (-t) := by
  simp only [SecondOrder, deriv_deriv_reverse]

/-- `a(−η)` solves Einstein's equations with radiation on the reversed times exactly when `a(η)` does on the given ones. -/
theorem einstein_reverse_iff (h : IsScale a I) (K Λ κ ρ₀ : ℝ) :
    EinsteinEquation (flrw (fun t => a (-t)) K) Λ κ (radiation (fun t => a (-t)) K ρ₀) (slab {t | -t ∈ I} K) ↔
      EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K) := by
  rw [einstein_iff h, einstein_iff h.reverse]
  simp only [constraint_reverse_iff, secondOrder_reverse_iff]
  exact ⟨fun H t ht => by simpa using H (-t) (by simpa using ht), fun H t ht => H (-t) ht⟩

/-- **The sheet swap `a(η) ↦ −a(−η)` takes solutions to solutions**, with the same cosmological constant, curvature and
radiation. -/
theorem einstein_sheetSwap_iff (h : IsScale a I) (K Λ κ ρ₀ : ℝ) :
    EinsteinEquation (flrw (fun t => -a (-t)) K) Λ κ (radiation (fun t => -a (-t)) K ρ₀) (slab {t | -t ∈ I} K) ↔
      EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K) :=
  (einstein_neg_iff (fun t => a (-t)) K Λ κ ρ₀ _).trans (einstein_reverse_iff h K Λ κ ρ₀)

/-! ## `a ↦ 1/a` -/

theorem IsScale.inv (h : IsScale a I) : IsScale (fun t => 1 / a t) I where
  isOpen := h.isOpen
  contDiff := contDiffOn_const.div h.contDiff h.ne_zero
  ne_zero t ht := one_div_ne_zero (h.ne_zero t ht)

theorem hasDerivAt_inv_scale (h : IsScale a I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => 1 / a s) (-deriv a t / a t ^ 2) t := by
  have h1 := (((h.at ht).differentiableAt (by norm_num)).hasDerivAt).fun_inv (h.ne_zero t ht)
  simpa only [one_div] using h1

theorem deriv_deriv_inv_scale (h : IsScale a I) {t : ℝ} (ht : t ∈ I) :
    deriv (deriv fun s => 1 / a s) t = -deriv (deriv a) t / a t ^ 2 + 2 * deriv a t ^ 2 / a t ^ 3 := by
  have ha := h.ne_zero t ht
  have hev : deriv (fun s => 1 / a s) =ᶠ[𝓝 t] fun s => -deriv a s / a s ^ 2 :=
    eventually_of_mem (h.isOpen.mem_nhds ht) fun s hs => (hasDerivAt_inv_scale h hs).deriv
  have h1 := ((h.at ht).differentiableAt (by norm_num)).hasDerivAt
  have h2 := ((contDiffAt_deriv (h.at ht)).differentiableAt (by norm_num)).hasDerivAt
  rw [hev.deriv_eq, (h2.fun_neg.fun_div (h1.fun_pow 2) (pow_ne_zero 2 ha)).deriv]
  push_cast
  field_simp
  ring

theorem friedmann_inv {r : ℝ} (h : IsScale a I) {t : ℝ} (ht : t ∈ I)
    (hF : Constraint Λ K r a t ∧ SecondOrder Λ K a t) :
    Constraint r K Λ (fun s => 1 / a s) t ∧ SecondOrder r K (fun s => 1 / a s) t := by
  have ha := h.ne_zero t ht
  obtain ⟨h1, h2⟩ := hF
  unfold Constraint SecondOrder at *
  rw [(hasDerivAt_inv_scale h ht).deriv, deriv_deriv_inv_scale h ht, h2]
  constructor
  · rw [div_pow, neg_sq, h1]
    field_simp
    ring
  · rw [h1]
    field_simp
    ring

/-- **`a ↦ 1/a` exchanges the cosmological constant and the radiation.** With `r = κ ρ₀` the radiation constant, `a` solves
Einstein's equations with cosmological constant `Λ` and radiation `r` iff `1/a` solves them with cosmological constant `r`
and radiation `Λ`, at the same `K`. -/
theorem einstein_inversion_iff (h : IsScale a I) (K Λ r : ℝ) :
    EinsteinEquation (flrw (fun t => 1 / a t) K) r 1 (radiation (fun t => 1 / a t) K Λ) (slab I K) ↔
      EinsteinEquation (flrw a K) Λ 1 (radiation a K r) (slab I K) := by
  rw [einstein_iff h, einstein_iff h.inv]
  simp only [one_mul]
  refine ⟨fun H t ht => ?_, fun H t ht => friedmann_inv h ht (H t ht)⟩
  have h1 := friedmann_inv h.inv ht (H t ht)
  simpa only [one_div_one_div] using h1

/-- The same at Newton's constant `G ≠ 0`: the densities `ρ₀` and `ρ₀'` with `8πGρ₀ = r` and `8πGρ₀' = Λ`. -/
theorem einstein_inversion_newton_iff (h : IsScale a I) (K Λ ρ₀ : ℝ) {G : ℝ} (hG : G ≠ 0) :
    EinsteinEquation (flrw (fun t => 1 / a t) K) (8 * Real.pi * G * ρ₀) (8 * Real.pi * G)
        (radiation (fun t => 1 / a t) K (Λ / (8 * Real.pi * G))) (slab I K) ↔
      EinsteinEquation (flrw a K) Λ (8 * Real.pi * G) (radiation a K ρ₀) (slab I K) := by
  have hk : 8 * Real.pi * G ≠ 0 := by positivity
  have h1 := einstein_inversion_iff h K Λ (8 * Real.pi * G * ρ₀)
  rw [einstein_iff h, einstein_iff h.inv] at h1 ⊢
  rw [mul_div_cancel₀ _ hk]
  simpa only [one_mul] using h1

/-- **When `a ↦ 1/a` keeps the parameters**: for a solution `a`, the inverse solves the same equations iff at every time
`Λ = κ ρ₀` or `a⁴ = 1`. -/
theorem einstein_inversion_same_iff {κ ρ₀ : ℝ} (h : IsScale a I)
    (hE : EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K)) :
    EinsteinEquation (flrw (fun t => 1 / a t) K) Λ κ (radiation (fun t => 1 / a t) K ρ₀) (slab I K) ↔
      Λ = κ * ρ₀ ∨ ∀ t ∈ I, a t ^ 4 = 1 := by
  rw [einstein_iff h] at hE
  rw [einstein_iff h.inv]
  constructor
  · intro H
    by_cases hL : Λ = κ * ρ₀
    · exact Or.inl hL
    · refine Or.inr fun t ht => ?_
      have ha := h.ne_zero t ht
      have h1 := (friedmann_inv h ht (hE t ht)).1
      have h2 := (H t ht).1
      unfold Constraint at h1 h2
      rw [h1] at h2
      field_simp at h2
      have h3 : (Λ - κ * ρ₀) * (a t ^ 4 - 1) = 0 := by linear_combination h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hL))
  · rintro (hL | h4) t ht
    · have h1 := friedmann_inv h ht (hE t ht)
      rwa [← hL] at h1 ⊢
    · have hev : (fun s => 1 / a s) =ᶠ[𝓝 t] a := by
        refine eventually_of_mem (h.isOpen.mem_nhds ht) fun s hs => ?_
        have h2 : (a s ^ 2 - 1) * (a s ^ 2 + 1) = 0 := by linear_combination h4 s hs
        have h3 : a s ^ 2 - 1 = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
        have ha := h.ne_zero s hs
        change 1 / a s = a s
        field_simp
        linear_combination -h3
      have h0 : 1 / a t = a t := hev.eq_of_nhds
      unfold Constraint SecondOrder
      rw [hev.deriv.deriv_eq, hev.deriv_eq]
      beta_reduce
      rw [h0]
      exact hE t ht

end RH.GravityLaw.Friedmann
