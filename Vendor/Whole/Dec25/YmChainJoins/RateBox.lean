import Vendor.Whole.Dec25.YmChainJoins.RateLoop

/-!
# How fast the box must grow, and the same constraint for `SU(N)`

`FixedBox.fixed_box_fails` says that for `SU(2)` each fixed box misses the one-box criterion at all large `β`. Here the threshold
in `β` is explicit, so the side has an explicit lower bound, and the group is `SU(N)`.

`SU(2)`:
* **`fluxFrac_two_ge_explicit`**: `1/8 - ε ≤ fluxFrac` for `β ≥ β₀(L₀, ε) = B (2 log B + 29)`, `B = 32 L₀⁴/ε` (`betaZero`).
* **`fixed_box_fails_explicit`**: `1/80 < boxDefect 2 β L₀` for `β ≥ 80 L₀⁴ (2 log β + 58)`.
* **`side_ge_two`**: at every `β ≥ 1`, a box with defect below `1/80` has `L₀ > (β / (80 (2 log β + 58)))^{1/4}`.
* `box_two_fails`: the box `L₀ = 2` fails at every `β ≥ 110000`.

`SU(N)`, by the `Z_N` twist:
* **`chargedFrac_ge_explicit`**: the charged weight is at least `(N-1)/N · (1/N² - 2ε)` above an explicit coupling.
* **`boxDefect_ge_explicit`**, **`boxDefect_ge_eventually`**: with `q = (N-1)/N³`, the defect of a fixed box is at least
  `2q(1 - q) - ε` at large `β`, for every `N ≥ 2`.
* **`fixed_box_fails_N`**, **`side_ge_N`**: this exceeds `1/80` exactly for `2 ≤ N ≤ 12` (`limit_gt`, `limit_lt`), and there the side is
  more than `(β / (200 N⁶ (2 log β + 58)))^{1/4}` at every `β ≥ 1`. For `N ≥ 13` the bound is true and does not reach `1/80`.
  (The charged weight alone, `(N-1)/N³`, exceeds `1/80` for `N ≤ 8`; the `Z₂` flux of `fluxFrac_ge`, `1/(4N²)`, for even `N ≤ 4`.)

**How far this is from physics.** The proved rate is the power `β^{1/4}` up to a logarithm. Asymptotic freedom puts the scale at
`exp(c β)`. The power comes from comparing the classical action of the twist, `∼ β` on every box, with the entropy bound
`|X| log β` of `siteZ_ge_explicit`, `|X| = 8L₀⁴`; the running of the coupling is not in it.

Used by name: `twAt_loop_le`, `siteZ_ge_explicit`, `defect_ge_of_neutral`, `fluxFrac_le_boxDefect`, `boxTwistN`, `neutralZ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox RH.CentreFlux

/-! ## The error against the partition function -/

theorem error_le {N : ℕ} {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ} (hv : Unit' v) {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ}
    (hL₀ : 0 < L₀) {w ε : ℝ} (hε : 0 < ε)
    (h : Fintype.card ι * (8 * (L₀ : ℝ) ^ 4) * (2 * Real.log β + 57) + Real.log (1 / ε) ≤ β * w * ε) :
    Real.exp (-(β / (2 * ((2 * L₀ : ℕ) : ℝ)) * (w * ((2 * L₀ * (2 * L₀) : ℕ) : ℝ)) * ε / L₀)) ≤
      ε * boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
  have hZ := siteZ_ge_explicit (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) hv hβ
  have hc : (Fintype.card (Fin L₀ × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) : ℝ) = 8 * (L₀ : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hc] at hZ
  have e : β / (2 * ((2 * L₀ : ℕ) : ℝ)) * (w * ((2 * L₀ * (2 * L₀) : ℕ) : ℝ)) * ε / L₀ = β * w * ε := by
    push_cast; field_simp
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ hε.le)
  rw [one_div, Real.log_inv] at h
  calc Real.exp (-(β * w * ε)) ≤
        Real.exp (Real.log ε + -(Fintype.card ι * (8 * (L₀ : ℝ) ^ 4) * (2 * Real.log β + 57))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hε]

/-- The twisted partition function of the box `L₀ × (2L₀)³`, for a central `z` with `ctr (z g) = ω ctr g`. -/
theorem twAt_box_le {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ} (hv : Unit' v) {β : ℝ} (hβ : 1 ≤ β)
    {z : SUN N} {ω : ℂ} (hω : ∀ g, ctr (z * g) = ω * ctr g) {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    (hinv : ∀ x y, iter (linkHaar N (Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)))
      (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β) (L₀ - 1)
        (twistLinks (RH.OneBox.flip z (2 * L₀) (2 * L₀) (2 * L₀)) x, twistLinks (RH.OneBox.flip z (2 * L₀) (2 * L₀) (2 * L₀)) y) =
        iter (linkHaar N _) (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β) (L₀ - 1) (x, y))
    {ε : ℝ} (hε : 0 < ε)
    (h : Fintype.card ι * (8 * (L₀ : ℝ) ^ 4) * (2 * Real.log β + 57) + Real.log (1 / ε) ≤ β * ‖1 - ω‖ ^ 2 * ε) :
    twAt (linkHaar N (Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β)
        (twistLinks (RH.OneBox.flip z (2 * L₀) (2 * L₀) (2 * L₀))) L₀ ≤
      (1 - 1 / (N : ℝ) ^ 2 + 2 * ε) * boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  have h1 := error_le hv hβ (by omega : 0 < L₀) hε h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL₀
  have e : (k + 1) + (k + 1) + 2 = 2 * (k + 2) := by ring
  have key := twAt_loop_le (b := 2 * (k + 2)) (c := 2 * (k + 2)) (by linarith : 0 ≤ β) hω k (k + 1) (by omega) (by omega)
  rw [e] at key
  have h2 := key hinv hε
  have e2 : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [e2] at h2
  linarith

/-! ## Solving for `β` -/

/-- `β ≥ B (2 log B + 29)` solves `β ≥ (B/4)(2 log β + 57) + E`. -/
theorem solve_log {B β E : ℝ} (hB : 1 ≤ B) (hβ : B * (2 * Real.log B + 29) ≤ β) (hE : E ≤ B / 2 * Real.log B) :
    1 ≤ β ∧ B / 4 * (2 * Real.log β + 57) + E ≤ β := by
  have hB0 : 0 < B := by linarith
  have hl : 0 ≤ Real.log B := Real.log_nonneg hB
  have h1 : 1 ≤ β := by nlinarith [mul_nonneg hB0.le hl]
  refine ⟨h1, ?_⟩
  have h2 : Real.log β ≤ Real.log B + β / B - 1 := by
    have h3 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < β) hB0)
    rw [Real.log_div (by linarith) hB0.ne'] at h3
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ B / 2)
  have e : B / 2 * (Real.log B + β / B - 1) = B / 2 * Real.log B + β / 2 - B / 2 := by field_simp
  rw [e] at h4
  nlinarith

/-- The lower bound of the side: `(β / (C (2 log β + 58)))^{1/4}`. -/
def sideRate (C β : ℝ) : ℝ := (β / (C * (2 * Real.log β + 58))) ^ (1 / 4 : ℝ)

theorem sideRate_lt {C β : ℝ} (hC : 0 < C) (hβ : 1 ≤ β) {L₀ : ℕ} (h : β < C * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 58)) :
    sideRate C β < L₀ := by
  have hl := Real.log_nonneg hβ
  have hD : 0 < C * (2 * Real.log β + 58) := by positivity
  have h1 : β / (C * (2 * Real.log β + 58)) < (L₀ : ℝ) ^ 4 := by
    rw [div_lt_iff₀ hD]; linarith
  have h2 := Real.rpow_lt_rpow (div_nonneg (by linarith) hD.le) h1 (by norm_num : (0 : ℝ) < 1 / 4)
  have e : ((L₀ : ℝ) ^ 4) ^ (1 / 4 : ℝ) = L₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  rwa [e] at h2

/-- The lower bound increases with `β`. -/
theorem sideRate_strictMono {C : ℝ} (hC : 0 < C) : StrictMonoOn (sideRate C) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := hy
  have hlx := Real.log_nonneg hx1
  have hly := Real.log_nonneg hy1
  refine Real.rpow_lt_rpow (div_nonneg hx0.le (by positivity)) ?_ (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : x * (Real.log y - Real.log x) ≤ y - x := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) hx0)
    rw [Real.log_div (by linarith) hx0.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hx0.le
    have e : x * (y / x - 1) = y - x := by field_simp
    linarith
  have h4 : 0 ≤ (y - x) * Real.log x := mul_nonneg (by linarith) hlx
  have h5 : x * (2 * Real.log y + 58) < y * (2 * Real.log x + 58) := by nlinarith
  have := mul_lt_mul_of_pos_left h5 hC
  linarith

/-- The lower bound tends to infinity. -/
theorem sideRate_tendsto {C : ℝ} (hC : 0 < C) : Tendsto (sideRate C) atTop atTop := by
  have h1 : Tendsto (fun β : ℝ => (√β / (62 * C)) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Real.tendsto_sqrt_atTop.atTop_div_const (by positivity))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 1] with β hβ
  have hs : 1 ≤ √β := Real.one_le_sqrt.2 hβ
  have hsq : √β * √β = β := Real.mul_self_sqrt (by linarith)
  have hl := Real.log_nonneg hβ
  have h2 : Real.log β ≤ 2 * √β := by
    have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < √β)
    rw [Real.log_sqrt (by linarith)] at h3
    linarith
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : √β * (2 * Real.log β + 58) ≤ 62 * β := by nlinarith
  have := mul_le_mul_of_nonneg_left h4 hC.le
  linarith

/-! ## `SU(2)` -/

theorem ctr_negOne (g : SUN 2) : ctr (negOne * g) = (-1 : ℂ) * ctr g := by
  have h : ((negOne * g : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -(g : Matrix (Fin 2) (Fin 2) ℂ) := by
    show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * g = _
    rw [neg_one_mul]
  unfold ctr
  rw [h, Matrix.trace_neg]; ring

/-- The flux weight of `SU(2)` under the condition that the proof uses. -/
theorem fluxFrac_two_ge_of {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : 1 ≤ β)
    (h : 8 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) / 4 ≤ β * ε) :
    1 / 8 - ε ≤ fluxFrac 2 negOne_central negOne_sq β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have hw : ‖(1 : ℂ) - -1‖ ^ 2 = 4 := by norm_num
  have hZ0 : 0 < boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have h1 := twAt_box_le unit_quat hβ ctr_negOne hL₀
    (fun x y => (boxTwist 2 negOne_central negOne_sq β (2 * L₀) (2 * L₀) (2 * L₀)).iter_κ (L₀ - 1) x y) hε (by
      rw [hw, Fintype.card_fin]; push_cast; linarith)
  have h2 := (boxTwist 2 negOne_central negOne_sq β (2 * L₀) (2 * L₀) (2 * L₀)).sec_eq (s := -1) (by norm_num) L₀
  rw [← boxZ_eq_trZ] at h2
  have h3 : (boxTwist 2 negOne_central negOne_sq β (2 * L₀) (2 * L₀) (2 * L₀)).tw L₀ ≤
      (1 - 1 / ((2 : ℕ) : ℝ) ^ 2 + 2 * ε) * boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := h1
  unfold fluxFrac fluxZ
  rw [h2, le_div_iff₀ hZ0]
  push_cast at h3
  linarith

/-- The explicit coupling of `SU(2)`: `B (2 log B + 29)` with `B = 32 L₀⁴/ε`. -/
def betaZero (L₀ : ℕ) (ε : ℝ) : ℝ := 32 * (L₀ : ℝ) ^ 4 / ε * (2 * Real.log (32 * (L₀ : ℝ) ^ 4 / ε) + 29)

/-- **`SU(2)`: the electric flux of a fixed box, with the coupling explicit.** -/
theorem fluxFrac_two_ge_explicit {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β : ℝ}
    (hβ : betaZero L₀ ε ≤ β) : 1 / 8 - ε ≤ fluxFrac 2 negOne_central negOne_sq β L₀ := by
  have hL : (2 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have hL4 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  set B : ℝ := 32 * (L₀ : ℝ) ^ 4 / ε with hB
  have h1ε : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hBε : 1 / ε ≤ B := by rw [hB]; exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hB1 : 1 ≤ B := h1ε.trans hBε
  have hl1 : Real.log (1 / ε) ≤ Real.log B := Real.log_le_log (by positivity) hBε
  have hl0 := Real.log_nonneg h1ε
  obtain ⟨h1, h2⟩ := solve_log (E := Real.log (1 / ε) / 4 * (1 / ε)) hB1 hβ (by nlinarith [Real.log_nonneg hB1])
  refine fluxFrac_two_ge_of hL₀ hε h1 ?_
  have h3 := mul_le_mul_of_nonneg_right h2 hε.le
  have e : (B / 4 * (2 * Real.log β + 57) + Real.log (1 / ε) / 4 * (1 / ε)) * ε =
      8 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) / 4 := by
    rw [hB]; field_simp; ring
  rwa [e] at h3

theorem boxDefect_two_ge_explicit {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : betaZero L₀ ε ≤ β) : 1 / 8 - ε ≤ boxDefect 2 β L₀ :=
  (fluxFrac_two_ge_explicit hL₀ hε hε1 hβ).trans (fluxFrac_le_boxDefect hβ0 hL₀)

/-- **No box of side `L₀` meets the one-box criterion of `SU(2)` once `β ≥ 80 L₀⁴ (2 log β + 58)`.** -/
theorem fixed_box_fails_explicit {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {β : ℝ} (hβ : 1 ≤ β)
    (h : 80 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 58) ≤ β) : 1 / 80 < boxDefect 2 β L₀ := by
  have hL : (2 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have hL4 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hl : Real.log (1 / (1 / 10)) ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 10)); norm_num at this ⊢; linarith
  have h1 := fluxFrac_two_ge_of hL₀ (ε := 1 / 10) (by norm_num) hβ (by linarith)
  have h2 := fluxFrac_le_boxDefect (hz := negOne_central) (hz2 := negOne_sq) (by linarith : 0 ≤ β) hL₀
  linarith

/-- **The rate for `SU(2)`**: at every `β ≥ 1` a box that meets the one-box criterion has
`L₀ > (β / (80 (2 log β + 58)))^{1/4}`. -/
theorem side_ge_two {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect 2 β L₀ < 1 / 80) :
    sideRate 80 β < L₀ := by
  refine sideRate_lt (by norm_num) hβ ?_
  by_contra hcon
  exact absurd (fixed_box_fails_explicit hL₀ hβ (not_lt.1 hcon)) (not_lt.2 h.le)

/-- **The smallest box fails at every `β ≥ 110000`** (`SU(2)`, `L₀ = 2`). -/
theorem box_two_fails {β : ℝ} (hβ : 110000 ≤ β) : 1 / 80 < boxDefect 2 β 2 := by
  refine fixed_box_fails_explicit le_rfl (by linarith) ?_
  have h1 : Real.log β ≤ 17 * Real.log 2 + β / 131072 - 1 := by
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < β / 131072)
    rw [Real.log_div (by linarith) (by norm_num), show (131072 : ℝ) = 2 ^ 17 by norm_num, Real.log_pow] at h2
    norm_num at h2 ⊢
    linarith
  have h3 := Real.log_two_lt_d9
  push_cast
  linarith

/-! ## `SU(N)` -/

section general

variable (N : ℕ) [NeZero N]

/-- The powers of `e^{2πi/N}` other than `1` are at least `4/N` away from `1`. -/
theorem root_far {j : ℕ} (hj : 0 < j) (hjN : j < N) : 16 / (N : ℝ) ^ 2 ≤ ‖1 - RH.ColourGlue.root N ^ j‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hpi := Real.pi_pos
  set x : ℝ := Real.pi * j / N with hx
  have e : RH.ColourGlue.root N ^ j = Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)) := by
    unfold RH.ColourGlue.root
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hx]; push_cast; field_simp
  have h2 : 2 / (N : ℝ) ≤ Real.sin x := by
    rcases le_total x (Real.pi / 2) with h | h
    · refine le_trans ?_ (Real.mul_le_sin (by positivity) h)
      have : 2 / Real.pi * x = 2 / N * j := by rw [hx]; field_simp
      rw [this]
      exact le_mul_of_one_le_right (by positivity) hj'
    · rw [← Real.sin_pi_sub]
      have hle : x ≤ Real.pi := by
        rw [hx, div_le_iff₀ hN]; nlinarith
      refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
      have : 2 / Real.pi * (Real.pi - x) = 2 / N * (N - j) := by rw [hx]; field_simp
      rw [this]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
  rw [norm_sub_rev, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs,
    show 2 * x / 2 = x by ring]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have e3 : 16 / (N : ℝ) ^ 2 = 4 * (2 / (N : ℝ)) ^ 2 := by ring
  rw [e3, mul_pow]
  linarith

theorem centreFlip_iterate (j a b c : ℕ) :
    (⇑(boxTwistN N 0 a b c).κ)^[j] = twistLinks (RH.OneBox.flip (RH.ColourGlue.centre N ^ j) a b c) := by
  funext U
  show (twistLinks (centreFlip N a b c))^[j] U = _
  rw [twistLinks_iterate]
  funext q k
  show centreFlip N a b c q k ^ j * U q k = RH.OneBox.flip (RH.ColourGlue.centre N ^ j) a b c q k * U q k
  congr 1
  unfold centreFlip RH.OneBox.flip
  split_ifs
  · rfl
  · exact one_pow j

/-- **The charged weight of `SU(N)`** under the condition that the proof uses. -/
theorem neutralZ_le_of {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : 1 ≤ β)
    (h : 16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) ≤ 16 * β * ε / (N : ℝ) ^ 2) :
    neutralZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤
      (1 - ((N : ℝ) - 1) / N * (1 / (N : ℝ) ^ 2 - 2 * ε)) * boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  have : NeZero L₀ := ⟨by omega⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set Z := boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) with hZ
  have hZ0 : 0 < Z := siteZ_pos _ β
  set τ := boxTwistN N β (2 * L₀) (2 * L₀) (2 * L₀) with hτ
  have hit : ∀ j, (⇑τ.κ)^[j] = twistLinks (RH.OneBox.flip (RH.ColourGlue.centre N ^ j) (2 * L₀) (2 * L₀) (2 * L₀)) :=
    fun j => centreFlip_iterate N j _ _ _
  have hj : ∀ j : ℕ, 0 < j → j < N → twAt (linkHaar N _) (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β)
      (⇑τ.κ)^[j] L₀ ≤ (1 - 1 / (N : ℝ) ^ 2 + 2 * ε) * Z := fun j h0 hjN => by
    rw [hit]
    refine twAt_box_le unit_cvec hβ (ctr_centre j) hL₀ (fun x y => ?_) hε ?_
    · rw [← hit]; exact iter_iterate τ (L₀ - 1) j x y
    · rw [card_cvec]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left (root_far N h0 hjN) (by positivity : 0 ≤ β * ε)
      have e : β * ε * (16 / (N : ℝ) ^ 2) = 16 * β * ε / (N : ℝ) ^ 2 := by ring
      rw [e] at h1
      linarith
  have h0 : twAt (linkHaar N _) (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β) (⇑τ.κ)^[0] L₀ = Z := by
    rw [hZ, boxZ_eq_trZ]; rfl
  show τ.neutral L₀ ≤ _
  rw [neutral_eq, Fin.sum_univ_eq_sum_range (fun j => twAt (linkHaar N _)
    (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β) (⇑τ.κ)^[j] L₀) N]
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  have hs : ∑ j ∈ Finset.range N, twAt (linkHaar N _) (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β)
      (⇑τ.κ)^[j] L₀ ≤ Z + ((N : ℝ) - 1) * ((1 - 1 / (N : ℝ) ^ 2 + 2 * ε) * Z) := by
    have e1 : ∀ F : ℕ → ℝ, (∀ j, 0 < j → j < N → F j ≤ (1 - 1 / (N : ℝ) ^ 2 + 2 * ε) * Z) → F 0 = Z →
        ∑ j ∈ Finset.range N, F j ≤ Z + ((N : ℝ) - 1) * ((1 - 1 / (N : ℝ) ^ 2 + 2 * ε) * Z) := fun F hF hF0 => by
      have hr : Finset.range N = Finset.range (M + 1) := by rw [hM]
      have hc : (N : ℝ) - 1 = M := by
        have : (N : ℝ) = ((M + 1 : ℕ) : ℝ) := congrArg _ hM
        rw [this]; push_cast; ring
      rw [hr, Finset.sum_range_succ', hF0, hc, add_comm]
      refine add_le_add_right ((Finset.sum_le_sum fun j hj => hF (j + 1) (Nat.succ_pos j) (by
        rw [Finset.mem_range] at hj; omega)).trans (le_of_eq ?_)) _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact e1 _ hj h0
  rw [inv_mul_le_iff₀ hN]
  refine hs.trans (le_of_eq ?_)
  field_simp
  ring

/-- The explicit coupling of `SU(N)`: `B (2 log B + 29)` with `B = 4 N⁴ L₀⁴/ε`. -/
def betaZeroN (N L₀ : ℕ) (ε : ℝ) : ℝ :=
  4 * (N : ℝ) ^ 4 * (L₀ : ℝ) ^ 4 / ε * (2 * Real.log (4 * (N : ℝ) ^ 4 * (L₀ : ℝ) ^ 4 / ε) + 29)

theorem cond_of_betaZeroN {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β : ℝ}
    (hβ : betaZeroN N L₀ ε ≤ β) : 1 ≤ β ∧
      16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) ≤ 16 * β * ε / (N : ℝ) ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hL : (2 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN
  have hL4 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hNL : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 * (L₀ : ℝ) ^ 4 := by
    have h1 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN (by norm_num)
    nlinarith
  set B : ℝ := 4 * (N : ℝ) ^ 4 * (L₀ : ℝ) ^ 4 / ε with hB
  have h1ε : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hBε : (N : ℝ) ^ 2 * (1 / ε) ≤ B := by
    rw [hB, mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hBε' : 1 / ε ≤ B := le_trans (le_mul_of_one_le_left (by positivity) hN2) hBε
  have hB1 : 1 ≤ B := h1ε.trans hBε'
  have hl1 : Real.log (1 / ε) ≤ Real.log B := Real.log_le_log (by positivity) hBε'
  have hl0 := Real.log_nonneg h1ε
  obtain ⟨h1, h2⟩ := solve_log (E := Real.log (1 / ε) * ((N : ℝ) ^ 2 * (1 / ε)) / 16) hB1 hβ (by
    have := mul_le_mul hl1 hBε (by positivity) (hl0.trans hl1)
    nlinarith [mul_nonneg (hl0.trans hl1) (by linarith : 0 ≤ B)])
  refine ⟨h1, ?_⟩
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 16 * ε / (N : ℝ) ^ 2)
  have e : (B / 4 * (2 * Real.log β + 57) + Real.log (1 / ε) * ((N : ℝ) ^ 2 * (1 / ε)) / 16) * (16 * ε / (N : ℝ) ^ 2) =
      16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) := by
    rw [hB]; field_simp
  have e2 : β * (16 * ε / (N : ℝ) ^ 2) = 16 * β * ε / (N : ℝ) ^ 2 := by ring
  rwa [e, e2] at h3

/-- **The charged electric flux of a fixed box keeps the weight `(N-1)/N³` at weak coupling**, for every `SU(N)`, odd `N`
included, with the coupling explicit. -/
theorem chargedFrac_ge_explicit {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β : ℝ}
    (hβ : betaZeroN N L₀ ε ≤ β) :
    ((N : ℝ) - 1) / N * (1 / (N : ℝ) ^ 2 - 2 * ε) ≤
      1 - neutralZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  obtain ⟨h1, h2⟩ := cond_of_betaZeroN N hL₀ hε hε1 hβ
  have h3 := (div_le_iff₀ (siteZ_pos (N := N) (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) β)).2 (neutralZ_le_of N hL₀ hε h1 h2)
  have h4 : neutralZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤ _ := h3
  linarith

/-- The charge `q` of the bound is at most `1/2`. -/
theorem q_le_half {ε : ℝ} (hε : 0 < ε) : ((N : ℝ) - 1) / N * (1 / (N : ℝ) ^ 2 - 2 * ε) ≤ 1 / 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  rcases Nat.eq_or_lt_of_le (NeZero.pos N : 1 ≤ N) with h | h
  · rw [← h]; norm_num
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast h
    have h1 : ((N : ℝ) - 1) / N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) (by linarith)
    have h2 : 1 / (N : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h3 : ((N : ℝ) - 1) / N * (1 / (N : ℝ) ^ 2 - 2 * ε) ≤ ((N : ℝ) - 1) / N * (1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    linarith

/-- The defect of `SU(N)` under the condition that the proof uses. -/
theorem boxDefect_ge_of {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : 1 ≤ β)
    (h : 16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) ≤ 16 * β * ε / (N : ℝ) ^ 2) {q : ℝ}
    (hq : q = ((N : ℝ) - 1) / N * (1 / (N : ℝ) ^ 2 - 2 * ε)) : 2 * q * (1 - q) ≤ boxDefect N β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero (2 * L₀) := ⟨by omega⟩
  have hβ0 : 0 ≤ β := by linarith
  have h1 := neutralZ_le_of N hL₀ hε hβ h
  rw [← hq] at h1
  have hZ0 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold boxDefect
  rw [boxZ_eq_trZ] at h1 hZ0
  rw [boxZ_eq_trZ, boxZ_eq_trZ]
  exact defect_ge_of_neutral (boxTwistN N β (2 * L₀) (2 * L₀) (2 * L₀)) (NeZero.pos N) (siteKernel_symm _ β)
    (siteKernel_nonneg _ hβ0) (siteKernel_pos β) hL₀ hZ0 (hq ▸ q_le_half N hε) h1

/-- **The defect of a fixed box for `SU(N)`, with the coupling explicit.** -/
theorem boxDefect_ge_explicit {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β : ℝ}
    (hβ : betaZeroN N L₀ ε ≤ β) {q : ℝ} (hq : q = ((N : ℝ) - 1) / N * (1 / (N : ℝ) ^ 2 - 2 * ε)) :
    2 * q * (1 - q) ≤ boxDefect N β L₀ :=
  boxDefect_ge_of N hL₀ hε (cond_of_betaZeroN N hL₀ hε hε1 hβ).1 (cond_of_betaZeroN N hL₀ hε hε1 hβ).2 hq

/-- **What the method gives for every `N`**: with `q = (N-1)/N³`, a fixed box has defect at least `2q(1 - q) - ε` for all
large `β`. -/
theorem boxDefect_ge_eventually {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop,
      2 * (((N : ℝ) - 1) / (N : ℝ) ^ 3) * (1 - ((N : ℝ) - 1) / (N : ℝ) ^ 3) - ε ≤ boxDefect N β L₀ := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  set δ := min (ε / 12) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ ε / 12 := min_le_left _ _
  have hδ2 : δ ≤ 1 := min_le_right _ _
  filter_upwards [eventually_ge_atTop (betaZeroN N L₀ δ)] with β hβ
  refine le_trans ?_ (boxDefect_ge_explicit N hL₀ hδ0 (min_le_right _ _) hβ rfl)
  set a := ((N : ℝ) - 1) / N with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have e : ((N : ℝ) - 1) / (N : ℝ) ^ 3 = a * (1 / (N : ℝ) ^ 2) := by rw [ha]; field_simp
  rw [e]
  have hp0 : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
  have h2 : a * (1 / (N : ℝ) ^ 2) ≤ 1 := by
    have : 1 / (N : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hN
    exact mul_le_one₀ ha1 hp0 this
  have h4 : 0 ≤ a * (1 / (N : ℝ) ^ 2) := mul_nonneg ha0 hp0
  have h3 : a * (2 * δ) ≤ ε / 6 := by nlinarith
  have h6 : a * (2 * δ) ≤ 2 := by nlinarith
  have h5 : 0 ≤ a * (2 * δ) := by positivity
  set p := a * (1 / (N : ℝ) ^ 2)
  have e2 : a * (1 / (N : ℝ) ^ 2 - 2 * δ) = p - a * (2 * δ) := by ring
  rw [e2]
  set t := a * (2 * δ)
  nlinarith [mul_nonneg h5 h4, mul_nonneg h5 (sub_nonneg.2 h6)]

end general

/-- The value of the method exceeds `1/80` for `2 ≤ N ≤ 12`. -/
theorem limit_gt {N : ℕ} (h2 : 2 ≤ N) (h12 : N ≤ 12) :
    (1 : ℝ) / 80 < 2 * (((N : ℝ) - 1) / (N : ℝ) ^ 3) * (1 - ((N : ℝ) - 1) / (N : ℝ) ^ 3) := by
  interval_cases N <;> norm_num

/-- The value of the method is below `1/80` for `N ≥ 13`. -/
theorem limit_lt {N : ℕ} (h13 : 13 ≤ N) :
    2 * (((N : ℝ) - 1) / (N : ℝ) ^ 3) * (1 - ((N : ℝ) - 1) / (N : ℝ) ^ 3) < 1 / 80 := by
  have hN : (13 : ℝ) ≤ N := by exact_mod_cast h13
  have h0 : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) ^ 3 := div_nonneg (by linarith) (by positivity)
  have h1 : ((N : ℝ) - 1) / (N : ℝ) ^ 3 < 1 / 160 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg (N : ℝ)), pow_le_pow_left₀ (by norm_num) hN 2]
  nlinarith [mul_nonneg h0 h0]

/-- **No box of side `L₀` meets the one-box criterion of `SU(N)`, `2 ≤ N ≤ 12`, once `β ≥ 200 N⁶ L₀⁴ (2 log β + 58)`.** -/
theorem fixed_box_fails_N {N : ℕ} (h2 : 2 ≤ N) (h12 : N ≤ 12) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {β : ℝ} (hβ : 1 ≤ β)
    (h : 200 * (N : ℝ) ^ 6 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 58) ≤ β) : 1 / 80 < boxDefect N β L₀ := by
  have : NeZero N := ⟨by omega⟩
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast h2
  have hN12 : (N : ℝ) ≤ 12 := by exact_mod_cast h12
  have hL : (2 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have hL4 : (2 : ℝ) ^ 4 ≤ (L₀ : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  have hN2 : (2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hN 2
  have hN2' : (N : ℝ) ^ 2 ≤ 12 ^ 2 := pow_le_pow_left₀ (by linarith) hN12 2
  set ε : ℝ := 1 / (200 * (N : ℝ) ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hlog : Real.log (1 / ε) ≤ 16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 := by
    have e : 1 / ε = 200 * (N : ℝ) ^ 2 := by rw [hε, one_div_one_div]
    have h1 : 1 / ε ≤ 2 ^ 15 := by rw [e]; norm_num at hN2' ⊢; linarith
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    have := Real.log_two_lt_d9
    push_cast at h3
    nlinarith
  have hc : 16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 57) + Real.log (1 / ε) ≤ 16 * β * ε / (N : ℝ) ^ 2 := by
    have h1 : 16 * (200 * (N : ℝ) ^ 6 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 58)) * ε / (N : ℝ) ^ 2 ≤
        16 * β * ε / (N : ℝ) ^ 2 := by gcongr
    have e : 16 * (200 * (N : ℝ) ^ 6 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 58)) * ε / (N : ℝ) ^ 2 =
        16 * (N : ℝ) ^ 2 * (L₀ : ℝ) ^ 4 * (2 * Real.log β + 58) := by rw [hε]; field_simp
    rw [e] at h1
    linarith
  have h1 := boxDefect_ge_of N hL₀ hε0 hβ hc rfl
  refine lt_of_lt_of_le ?_ h1
  rw [hε]
  clear h hc h1 hlog hε0 hε hN hN12 hN2 hN2'
  interval_cases N <;> norm_num

/-- **The rate for `SU(N)`, `2 ≤ N ≤ 12`**: at every `β ≥ 1` a box that meets the one-box criterion has
`L₀ > (β / (200 N⁶ (2 log β + 58)))^{1/4}`. -/
theorem side_ge_N {N : ℕ} (h2 : 2 ≤ N) (h12 : N ≤ 12) {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    (h : boxDefect N β L₀ < 1 / 80) : sideRate (200 * (N : ℝ) ^ 6) β < L₀ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine sideRate_lt (by positivity) hβ ?_
  by_contra hcon
  exact absurd (fixed_box_fails_N h2 h12 hL₀ hβ (not_lt.1 hcon)) (not_lt.2 h.le)

end RH.YmChainJoins

#print axioms RH.YmChainJoins.fluxFrac_two_ge_explicit
#print axioms RH.YmChainJoins.fixed_box_fails_explicit
#print axioms RH.YmChainJoins.side_ge_two
#print axioms RH.YmChainJoins.box_two_fails
#print axioms RH.YmChainJoins.sideRate_strictMono
#print axioms RH.YmChainJoins.sideRate_tendsto
#print axioms RH.YmChainJoins.chargedFrac_ge_explicit
#print axioms RH.YmChainJoins.boxDefect_ge_explicit
#print axioms RH.YmChainJoins.boxDefect_ge_eventually
#print axioms RH.YmChainJoins.limit_gt
#print axioms RH.YmChainJoins.limit_lt
#print axioms RH.YmChainJoins.fixed_box_fails_N
#print axioms RH.YmChainJoins.side_ge_N
