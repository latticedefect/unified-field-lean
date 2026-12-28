import Vendor.Whole.Dec27.ColourClimb.SeamShare
import Vendor.Whole.Dec27.ColourClimb.StringThick

/-!
# The string on every slice, for every `N` at once

Tom, 2026-12-27: "Go for one β₀ for all N on every thickness; weak coupling stays open".

`T` the full step with every plaquette in on the slice `a × b × c`, `E = quarkCost N β` the cost of a quark on one link.

* `wt_low`, `wt_high`: a face weighs between `e^{-2β}` and `e^{2β}`, for every `N`. `sigZ_gas`: the partition function with a seam as the gas of `FaceGas.lean`.
* **`charged_all`**: the charged weight of `m + 2` steps is at most `2 (33 e^{2β}/32)^{b c} (120 u)^{a m}` of the box. `u` is any letter of one link.
* **`string_every_slice`**: so a charged state on `a × b × c` has at most `(120 u)^a` of the vacuum's eigenvalue, for `β ≤ 1/250`, every `N ≥ 1`, every `a, b, c ≥ 1`. The thickness is gone: it was paid once, and the number of steps goes to infinity.
* **`string_two_sides`**, `N ≥ 3`: `E - log 120 ≤ mass / a ≤ E + 10 β` with the same constants for every `N`, every length and every thickness.
* **`tension_all_N`**: for every `ε > 0` one `β₀` for all `N ≥ 3` and all slices at once, between `(1 - ε) E a` and `(1 + ε) E a`.
* `string_any_N`: at most `(240 β)^a` for every `N ≥ 1`, so also for `SU(2)`. The two-sided statements need `N ≥ 3`, where the letter of a quark link and the bound from above are proved.

**Triviality check.** The bound uses the letter `u` of one link where `StringThick.lean` used the sup norm `1 - e^{-2β}` of a face, and `u` is smaller by `1/N²`. The count of sheets by deletion there does not see it. Here the terms have signs, and the `L²` norm along the time steps is what brings `u` in (`gasT_le`).

**What is not here.** `β` is the coefficient of `1 - Re tr/N` on a face. So `β ≤ 1/250` for all `N` is deep in strong coupling at large `N`: 't Hooft's coupling is `2 N²/β`. Nothing is said at fixed 't Hooft coupling, nor at weak coupling. The constant `120` counts the shapes a sheet can take and is not sharp.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open Real MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.CentreFlux RH.ColourOrbits
open RH.PrimeOrbits (One)
open RH.ColourGlue (centre)
open RH.CubeGlue (Pair)
open RH.ToricCode (sigAct sigZ sigZ_one)

variable {N : ℕ} [NeZero N] {β : ℝ}

/-! ### One face -/

theorem ew_low (hβ : 0 ≤ β) (g : SUN N) : exp (-β) ≤ ew N β g := by
  have h1 := exp_plaq β g
  have h2 : exp (-(β * 2)) ≤ exp (-(β * plaq N g)) := exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (RH.OneBox.plaq_le_two N g) hβ))
  have h3 : exp (-(β * 2)) = exp (-β) * exp (-β) := by rw [← exp_add]; congr 1; ring
  rw [h1, h3] at h2
  exact le_of_mul_le_mul_left h2 (exp_pos _)

theorem ew_high (hβ : 0 ≤ β) (g : SUN N) : ew N β g ≤ exp β := by
  have h1 := exp_plaq β g
  have h2 : exp (-(β * plaq N g)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (plaq_nonneg N g)))
  have h3 : exp (-β) * exp β = 1 := by rw [← exp_add]; simp
  rw [h1, ← h3] at h2
  exact le_of_mul_le_mul_left h2 (exp_pos _)

theorem Zq_low (hβ : 0 ≤ β) : exp (-β) ≤ Zq N β := by
  have h := integral_mono (μ := sunHaar N) (integrable_const (exp (-β))) ((ew N β).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g => ew_low hβ g
  unfold Zq
  simpa using h

theorem Zq_high (hβ : 0 ≤ β) : Zq N β ≤ exp β := by
  have h := integral_mono (μ := sunHaar N) ((ew N β).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const (exp β)) fun g => ew_high hβ g
  unfold Zq
  simpa using h

theorem wt_low (hβ : 0 ≤ β) (g : SUN N) : exp (-(2 * β)) ≤ RH.ColourOrbits.wt N β g := by
  show _ ≤ ew N β g / Zq N β
  rw [le_div_iff₀ (Zq_pos N β)]
  calc exp (-(2 * β)) * Zq N β ≤ exp (-(2 * β)) * exp β := mul_le_mul_of_nonneg_left (Zq_high hβ) (exp_pos _).le
    _ = exp (-β) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := ew_low hβ g

theorem wt_high (hβ : 0 ≤ β) (g : SUN N) : RH.ColourOrbits.wt N β g ≤ exp (2 * β) := by
  show ew N β g / Zq N β ≤ _
  rw [div_le_iff₀ (Zq_pos N β)]
  calc ew N β g ≤ exp β := ew_high hβ g
    _ = exp (2 * β) * exp (-β) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Zq_low hβ) (exp_pos _).le

theorem wt_near (hβ : 0 ≤ β) (g : SUN N) : |RH.ColourOrbits.wt N β g - 1| ≤ exp (2 * β) - 1 := by
  have h1 := wt_low hβ g
  have h2 := wt_high hβ g
  have h3 : 2 ≤ exp (2 * β) + exp (-(2 * β)) := by linarith [add_one_le_exp (2 * β), add_one_le_exp (-(2 * β))]
  rw [abs_le]; constructor <;> linarith

/-! ### The partition function as a gas -/

/-- **The partition function with factors on the faces**, in normalised weights. -/
theorem sigZ_gas {X : Type} [Fintype X] [DecidableEq X] (sh : Fin 4 → X → X) (s : X → Fin 4 → Fin 4 → SUN N) (β : ℝ) :
    sigZ sh s β = (exp (-β) * Zq N β) ^ Fintype.card (X × Pair) * gasW sh (RH.ColourOrbits.wt N β) (fun p => s p.1 p.2.1.1 p.2.1.2) Finset.univ := by
  unfold sigZ gasW
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have h1 : sigAct sh s U = ∑ p : X × Pair, plaq N (s p.1 p.2.1.1 p.2.1.2 * hol4 sh U p) := by
    rw [Fintype.sum_prod_type]
    unfold sigAct
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) (p := fun p => p.1 < p.2) (by simp) fun p => plaq N (s x p.1 p.2 * plaq4 sh U x p.1 p.2)
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    simp only [Finset.sum_filter]
  have h3 : ∀ g : SUN N, exp (-(β * plaq N g)) = exp (-β) * Zq N β * RH.ColourOrbits.wt N β g := fun g => by
    rw [exp_plaq]
    show _ = _ * (ew N β g / Zq N β)
    have := (Zq_pos N β).ne'
    field_simp
  simp only
  rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  simp only [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem boxZ_gas (β : ℝ) (m a b c : ℕ) : boxZ N β (m + 2) (a + 1) b c = (exp (-β) * Zq N β) ^ Fintype.card (Bx (m + 2) a b c × Pair) * gasW (bsh (m + 2) a b c) (RH.ColourOrbits.wt N β) (fun _ => 1) Finset.univ := by
  rw [boxZ_time, ← sigZ_one, sigZ_gas]

theorem twZ_gas {z : SUN N} (hz : ∀ g, z * g = g * z) (β : ℝ) (m a b c : ℕ) :
    twZ N β z (m + 2) (a + 1) b c = (exp (-β) * Zq N β) ^ Fintype.card (Bx (m + 2) a b c × Pair) * gasW (bsh (m + 2) a b c) (RH.ColourOrbits.wt N β) (seamF z 0 0) Finset.univ := by
  refine (twZ_eq_seam hz β (m + 1) a b c 0 0).trans ((sigZ_gas _ _ β).trans ?_)
  congr 2
  funext p
  obtain ⟨x, q⟩ := p
  unfold seamTurn seamF
  by_cases h : x.1 = 0 ∧ x.2.1 = 0
  · rcases pair_cases q with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h, tp, sp]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

/-! ### The numbers -/

/-- `e^{66 β} ≤ 1.33` for `β ≤ 1/250`. -/
theorem exp_small (hβ : 0 ≤ β) (hb : β ≤ 1 / 250) : exp (2 * β) ^ 33 ≤ 133 / 100 := by
  have h1 : exp (2 * β) ^ 33 = exp (33 * β) ^ 2 := by rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring
  have h2 : exp (33 * β) ≤ 1 / (1 - 33 * β) := exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
  have h3 : 1 / (1 - 33 * β) ≤ 1 / (1 - 33 / 250) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [h1]
  calc exp (33 * β) ^ 2 ≤ (1 / (1 - 33 / 250)) ^ 2 := pow_le_pow_left₀ (exp_pos _).le (h2.trans h3) 2
    _ ≤ _ := by norm_num

theorem delta_small (hβ : 0 ≤ β) (hb : β ≤ 1 / 250) : exp (2 * β) - 1 ≤ 1 / 123 := by
  have h2 : exp (2 * β) ≤ 1 / (1 - 2 * β) := exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
  have h3 : 1 / (1 - 2 * β) ≤ 1 / (1 - 2 / 250) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 : (1 : ℝ) / (1 - 2 / 250) = 1 + 1 / 124 := by norm_num
  have h5 : (1 : ℝ) / 124 ≤ 1 / 123 := by norm_num
  linarith

theorem κ₀_ge : 133 / 100 * (1 / 120) ≤ κ₀ := by unfold κ₀; norm_num

/-! ### The charged states -/

/-- **The charged weight of the box**: the thickness is paid once, a quark link for each layer and each step. -/
theorem charged_all {u : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 1 / 250) (h1u : One (sunHaar N) (RH.ColourOrbits.wt N β) u) (hu : 0 ≤ u) (hu1 : 120 * u ≤ 1) (m a b c : ℕ) :
    chargedZ N β (m + 2) (a + 1) b c ≤ 2 * (33 / 32 * exp (2 * β)) ^ (b * c) * (120 * u) ^ ((a + 1) * m) * boxZ N β (m + 2) (a + 1) b c := by
  have hE := exp_small hβ hb
  have hE0 : 0 ≤ exp (2 * β) ^ 33 := pow_nonneg (exp_pos _).le _
  have hκ := κ₀_ge
  have hM : 1 ≤ exp (2 * β) := one_le_exp (by linarith)
  have hC : 0 ≤ (exp (-β) * Zq N β) ^ Fintype.card (Bx (m + 2) a b c × Pair) := pow_nonneg (mul_pos (exp_pos _) (Zq_pos N β)).le _
  have h2 : exp (2 * β) ^ 33 * (exp (2 * β) - 1) ≤ κ₀ := by
    calc _ ≤ 133 / 100 * (1 / 123) := mul_le_mul hE (delta_small hβ hb) (by linarith) (by norm_num)
      _ ≤ 133 / 100 * (1 / 120) := by norm_num
      _ ≤ _ := hκ
  have h3 : exp (2 * β) ^ 33 * u ≤ κ₀ * (120 * u) := by
    calc _ ≤ 133 / 100 * u := mul_le_mul_of_nonneg_right hE hu
      _ = 133 / 100 * (1 / 120) * (120 * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ (by linarith)
  have key : ∀ j : ℕ, boxZ N β (m + 2) (a + 1) b c - twZ N β (centre N ^ j) (m + 2) (a + 1) b c ≤ 2 * (33 / 32 * exp (2 * β)) ^ (b * c) * (120 * u) ^ ((a + 1) * m) * boxZ N β (m + 2) (a + 1) b c := fun j => by
    have h := seam_share (N := N) (m := m) (a := a) (b := b) (c := c) (w := RH.ColourOrbits.wt N β) (z := centre N ^ j) integral_wt h1u hu (wt_near hβ) hM (fun g => (exp_pos _).le.trans (wt_low hβ g))
      (fun g => by
        have h4 : exp (2 * β) * exp (-(2 * β)) = 1 := by rw [← exp_add]; simp
        rw [← h4]; exact mul_le_mul_of_nonneg_left (wt_low hβ g) (exp_pos _).le) (by linarith) hu1 h2 h3 (centre_pow_comm j)
    rw [boxZ_gas, twZ_gas (centre_pow_comm j), ← mul_sub]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h hC
      _ = _ := by ring
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold chargedZ
  rw [neutralZ_eq]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) => key j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  exact hsum

/-- A number whose powers stay below those of `y`, up to a constant, is at most `y`. -/
theorem le_of_pow_bound {l y K : ℝ} (hy : 0 ≤ y) (h : ∀ m : ℕ, l ^ (m + 2) ≤ K * y ^ m) : l ≤ y := by
  by_contra hlt
  have hl : 0 < l := hy.trans_lt (not_le.1 hlt)
  have h1 : ∀ m : ℕ, l ^ 2 ≤ K * (y / l) ^ m := fun m => by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hl m), ← pow_add, add_comm 2 m]; exact h m
  have h2 : Tendsto (fun m : ℕ => K * (y / l) ^ m) atTop (nhds (K * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hy hl.le) ((div_lt_one hl).2 (not_le.1 hlt))).const_mul K
  have h3 := ge_of_tendsto' h2 h1
  rw [mul_zero] at h3
  exact absurd h3 (not_le.2 (pow_pos hl 2))

/-- **The string on every slice.** A charged state on `a × b × c` has at most `(120 u)^a` of the vacuum's eigenvalue, for `β ≤ 1/250`: every `N`, every length, every thickness. -/
theorem string_every_slice {u : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 1 / 250) (h1u : One (sunHaar N) (RH.ColourOrbits.wt N β) u) (hu : 0 ≤ u) (hu1 : 120 * u ≤ 1) {a b c : ℕ} (ha : 1 ≤ a) {f : L2 (linkHaar N (Fin a × Fin b × Fin c))}
    (hf0 : f ≠ 0) (hp : (boxTwistN N β a b c).proj f = 0) {l : ℝ} (hf : stepOp N β a b c f = l • f) : l ≤ (120 * u) ^ a * ‖stepOp N β a b c‖ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  set T := stepOp N β (a + 1) b c
  set C := 2 * (33 / 32 * exp (2 * β)) ^ (b * c) with hC
  have hC0 : 0 ≤ C := by positivity
  have hx : 0 ≤ 120 * u := by linarith
  refine le_of_pow_bound (K := C * boxZ N β 2 (a + 1) b c) (mul_nonneg (pow_nonneg hx _) (norm_nonneg _)) fun m => ?_
  have h1 : l ^ (m + 2) ≤ chargedZ N β (m + 2) (a + 1) b c := by
    have h := pow_le_charged (boxTwistN N β (a + 1) b c) (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) hf0 hp hf (m := m + 2) (by omega)
    rw [← boxZ_eq_trZ] at h; exact h
  have h2 := boxZ_add_le_norm (N := N) hβ (le_refl 2) m (a + 1) b c
  rw [add_comm 2 m] at h2
  have hP : 0 ≤ (120 * u) ^ ((a + 1) * m) := pow_nonneg hx _
  calc l ^ (m + 2) ≤ C * (120 * u) ^ ((a + 1) * m) * boxZ N β (m + 2) (a + 1) b c := h1.trans (charged_all hβ hb h1u hu hu1 m a b c)
    _ ≤ C * (120 * u) ^ ((a + 1) * m) * (‖T‖ ^ m * boxZ N β 2 (a + 1) b c) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hP)
    _ = _ := by rw [mul_pow ((120 * u) ^ (a + 1)), ← pow_mul]; ring

/-- Every `N ≥ 1`, with the sup norm of a face as the letter: at most `(240 β)^a`. -/
theorem string_any_N (hβ : 0 ≤ β) (hb : β ≤ 1 / 250) {a b c : ℕ} (ha : 1 ≤ a) {f : L2 (linkHaar N (Fin a × Fin b × Fin c))} (hf0 : f ≠ 0) (hp : (boxTwistN N β a b c).proj f = 0) {l : ℝ} (hf : stepOp N β a b c f = l • f) :
    l ≤ (240 * β) ^ a * ‖stepOp N β a b c‖ := by
  have h1 : 1 - exp (-(2 * β)) ≤ 2 * β := by linarith [add_one_le_exp (-(2 * β))]
  have h0 : 0 ≤ 1 - exp (-(2 * β)) := sub_nonneg.2 (exp_le_one_iff.2 (by linarith))
  refine (string_every_slice hβ hb (one_floor hβ) h0 (by linarith) ha hf0 hp hf).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (norm_nonneg _))

/-! ### In quark links, from both sides -/

/-- **The string between `E - log 120` and `E + 10 β` for each unit of length**, the same constants for every `N ≥ 3`, every length `a` and every thickness `b × c`, for `0 < β ≤ 1/250`. -/
theorem string_two_sides (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 250) {a b c : ℕ} (ha : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) :
    (∃ f : L2 (linkHaar N (Fin a × Fin b × Fin c)), f ≠ 0 ∧ (boxTwistN N β a b c).proj f = 0 ∧ ∃ l, exp (-((quarkCost N β + 10 * β) * a)) * ‖stepOp N β a b c‖ ≤ l ∧ stepOp N β a b c f = l • f) ∧
    ∀ f : L2 (linkHaar N (Fin a × Fin b × Fin c)), f ≠ 0 → (boxTwistN N β a b c).proj f = 0 → ∀ l : ℝ, stepOp N β a b c f = l • f → l ≤ exp (-((quarkCost N β - log 120) * a)) * ‖stepOp N β a b c‖ := by
  have hb2 : β ≤ 1 / 2 := by linarith
  have hu := quarkLink_pos hN hβ hb2
  have hs := quarkLink_small hN hβ.le hb2
  refine ⟨string_above hN hβ hb2 ha hb1 hc1, fun f hf0 hp l hf => ?_⟩
  refine (string_every_slice hβ.le hb (one_quark hN hβ.le hb2) hu.le (by linarith) ha hf0 hp hf).trans (le_of_eq ?_)
  congr 1
  have h1 : 120 * quarkLink N β = exp (-(quarkCost N β - log 120)) := by
    rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (by norm_num), exp_quarkCost hN hβ hb2]
  rw [h1, ← exp_nat_mul]; congr 1; ring

/-- A constant is small against a quark link, **with one `β₀` for every `N`**. -/
theorem const_le_cost_all {ε K : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 / 250 ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → K ≤ ε * quarkCost N β ∧ 10 * β ≤ ε * quarkCost N β := by
  refine ⟨min (1 / 250) (min (ε / 10) (exp (-(K / ε)))), by positivity, min_le_left _ _, fun N _ hN β hβ hb => ?_⟩
  have b1 : β ≤ 1 / 250 := hb.trans (min_le_left _ _)
  have b2 : β ≤ ε / 10 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ exp (-(K / ε)) := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := log_le_cost hN hβ (by linarith)
  have h2 : log β ≤ -(K / ε) := by rw [← log_exp (-(K / ε))]; exact log_le_log hβ b3
  have h3 := one_le_cost hN hβ (by linarith)
  constructor
  · have h4 : K / ε ≤ quarkCost N β := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at h4
  · nlinarith

/-- **One `β₀` for every `N ≥ 3` and every slice.** For every `ε > 0`: below `β₀` the lightest charged state on `a × b × c` weighs between `(1 - ε) E a` and `(1 + ε) E a`, `E` the cost of one quark link, for all `N ≥ 3` and all `a, b, c ≥ 1` at once. -/
theorem tension_all_N {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
    (∃ f : L2 (linkHaar N (Fin a × Fin b × Fin c)), f ≠ 0 ∧ (boxTwistN N β a b c).proj f = 0 ∧ ∃ l, exp (-((1 + ε) * quarkCost N β * a)) * ‖stepOp N β a b c‖ ≤ l ∧ stepOp N β a b c f = l • f) ∧
    ∀ f : L2 (linkHaar N (Fin a × Fin b × Fin c)), f ≠ 0 → (boxTwistN N β a b c).proj f = 0 → ∀ l : ℝ, stepOp N β a b c f = l • f → l ≤ exp (-((1 - ε) * quarkCost N β * a)) * ‖stepOp N β a b c‖ := by
  obtain ⟨β₀, h0, hb0, h⟩ := const_le_cost_all (K := log 120) hε
  refine ⟨β₀, h0, fun N _ hN β hβ hb a b c ha hb1 hc1 => ?_⟩
  obtain ⟨hK, hT⟩ := h N hN β hβ hb
  obtain ⟨⟨f, f0, hp, l, hl, hf⟩, hall⟩ := string_two_sides hN hβ (hb.trans hb0) ha hb1 hc1
  refine ⟨⟨f, f0, hp, l, le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))) (norm_nonneg _)) hl, hf⟩, fun f f0 hp l hf => ?_⟩
  exact (hall f f0 hp l hf).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))) (norm_nonneg _))

end RH.ColourClimb

end
