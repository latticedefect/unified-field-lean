import Vendor.Whole.Dec27.DefectClimb.SlowCost
import Vendor.Whole.Dec27.DefectClimb.SlowFlip
import Vendor.Whole.Dec27.DefectClimb.TurnedPlane

/-!
# The exponent comes down: `β^{3/4}` in place of `β`

Tom, 2026-12-27: "now use typical configurations to get the exponent down".

`WeakExcess.lean`: on the box `t × a × b × c` the angle of the flux has passed 1 for `t ≥ 2 e^{2β b c}`, at every coupling, by paying for the whole flip in one step at the worst configurations. Here, for `SU(2)` and a fixed cross-section, the exponent
grows only like `β^{3/4} (1 + log β)`.

**The argument.**
1. A state with an eigenvalue above `ε` sees only the pairs of slices with `K(x, y) ≥ ε` (`slow_flip`). The top eigenvalue is at least a power of `β` (`kernel_mean`), so such slices have an action of order `log β / β`: they are the typical ones, nearly flat.
2. On the plane of a nearly flat slice there is a field of axes that the links keep (`plane_axis`). Turn the links across the plane about these axes by `π/m` in each of `m` steps. The turns cost `β (π/m)²` a step, the misfit of the axes `√β log β`, the room of a
   ball at each link `log β` (`flip_path`).
3. With `m` of order `β^{1/4}` the whole costs `β^{3/4} (1 + log β)` (`flip_cost`).

* **`flux_typical`**: `fluxZ ≤ exp (C E − t e^{−C E}) · boxZ` with `E = (1 + log β) w³`, `w = β^{1/4}`, `C = 130000 (abc)⁴`, for `β ≥ 1`, `t ≥ 2`, `a, b, c ≥ 1`.
* **`typical_box_passes`**: the angle has passed 1 for `t ≥ e^{2 C E + 3}`.
* **`exponent_down`**: for every `δ > 0`, at every large `β` it has passed 1 for `t ≥ e^{δ β}`: on a fixed cross-section the exponent is less than any multiple of `β`.

**What is not here.** The cube has its own bound by nearly flat fields, in `TypicalFlat.lean`. The bound on the cube at the side that grows with `β`: the constant is a power of the volume, `(abc)⁴`, and with `L` in the place of `a, b, c` it is worse than `2β L²` once `L` is large. So this does not give link 5, and the bound `¼` of
`flux_passes_of_heat` is **not proved**. The step at which `β^{3/4}` is lost is the axis: two holonomies with a commutator of size `δ` share an axis only up to `√δ` (`common_axis`). From the literature, as I recall and not checked here, the flux energy in a small box is
expected to be of order `e^{−c√β}` (Lüscher; van Baal and Koller), so that the exponent at a fixed box cannot come below `√β`.

**Triviality check.** The result is an inequality with explicit constants at each `β`; for `a = b = c = 1` it is better than `2 e^{2β}` only from an astronomically large `β` on. Its content is the power.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open MeasureTheory Filter StatementsV3 RH.TransferOperator RH.OneBox RH.FixedBox RH.SlicePath RH.ToricCode
open Real

/-! ### 1. The room of a ball and the mean of the kernel -/

/-- The scale: `w = β^{1/4}`. -/
def qr (β : ℝ) : ℝ := √√β

theorem qr_pow {β : ℝ} (hβ : 0 ≤ β) : qr β ^ 2 = √β ∧ qr β ^ 4 = β := by
  have h1 : qr β ^ 2 = √β := Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨h1, ?_⟩
  rw [show qr β ^ 4 = (qr β ^ 2) ^ 2 by ring, h1, Real.sq_sqrt hβ]

theorem one_le_qr {β : ℝ} (hβ : 1 ≤ β) : 1 ≤ qr β := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hβ)

/-- **The ball of radius `1/√β`** has a volume of at least `e^{−6} β^{−3/2}`: `SU(2)` has three dimensions, and each costs `½ log β`. -/
theorem ball_vol {β : ℝ} (hβ : 1 ≤ β) : exp (-(6 + 3 / 2 * Real.log β)) ≤ (sunHaar 2).real (ball (1 / qr β ^ 2)) := by
  have hw := one_le_qr hβ
  have hw0 : 0 < qr β := by linarith
  have hr1 : 1 / qr β ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hw
  refine le_trans ?_ (ball_ge (by positivity) hr1)
  have hlog : Real.log β = 4 * Real.log (qr β) := by rw [← Real.log_rpow hw0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, (qr_pow (by linarith)).2]
  have h1 : (1 / qr β ^ 2) ^ 3 = exp (-(6 * Real.log (qr β))) := by
    rw [exp_neg, show 6 * Real.log (qr β) = ((6 : ℕ) : ℝ) * Real.log (qr β) by norm_num, exp_nat_mul, exp_log hw0, div_pow, one_pow, ← pow_mul, one_div]
  have h2 : exp (-6) ≤ 1 / (6 * π ^ 3) := by
    have hp := pi_lt_d2
    have hp0 := pi_pos
    have h3 : π ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ hp0.le hp.le 3
    have h4 : (2.7182818283 : ℝ) ^ 6 ≤ exp 6 := by
      have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6
      rwa [← exp_nat_mul, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at this
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    norm_num at h3 h4; linarith
  rw [h1]
  calc exp (-(6 + 3 / 2 * Real.log β)) = exp (-6) * exp (-(6 * Real.log (qr β))) := by rw [← exp_add, hlog]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (exp_pos _).le

theorem ball_room {β : ℝ} (hβ : 1 ≤ β) : exp (-(8 * (1 + Real.log β))) ≤ (sunHaar 2).real (ball (1 / qr β ^ 2)) :=
  (exp_le_exp.2 (by linarith [Real.log_nonneg hβ])).trans (ball_vol hβ)

section Slice

variable {a b c : ℕ}

theorem kernel_le (β : ℝ) (hβ : 0 ≤ β) (x y : Links 2 (Fin a × Fin b × Fin c)) :
    siteKernel 2 (sliceSh a b c) β (x, y) ≤ exp (-(β / 2 * sAct (sliceSh a b c) x)) ∧ siteKernel 2 (sliceSh a b c) β (x, y) ≤ 1 := by
  have h1 : stepKernel (sliceSh a b c) β x y ≤ 1 := by
    have := integral_mono (integrable_step (sliceSh a b c) β x y) (integrable_const (1 : ℝ)) fun W => exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (tAct_nonneg (sliceSh a b c) x W y)))
    simpa [stepKernel] using this
  have h0 := (stepKernel_pos (sh := sliceSh a b c) β x y).le
  have h2 : exp (-(β / 2 * sAct (sliceSh a b c) y)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg _ y)))
  have h3 : exp (-(β / 2 * sAct (sliceSh a b c) x)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg _ x)))
  have p1 := exp_pos (-(β / 2 * sAct (sliceSh a b c) x))
  have p2 := exp_pos (-(β / 2 * sAct (sliceSh a b c) y))
  have key : siteKernel 2 (sliceSh a b c) β (x, y) ≤ exp (-(β / 2 * sAct (sliceSh a b c) x)) := by
    rw [siteKernel_apply]
    calc _ ≤ exp (-(β / 2 * sAct (sliceSh a b c) x)) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 p1.le) h2 p2.le (by positivity)
      _ = _ := by ring
  exact ⟨key, key.trans h3⟩

/-- **The mean of the kernel is at least a power of `β`.** -/
theorem kernel_mean (hn : 0 < Fintype.card (Fin a × Fin b × Fin c)) {β : ℝ} (hβ : 1 ≤ β) :
    exp (-(152 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)))) ≤
      ∫ p, siteKernel 2 (sliceSh a b c) β p ∂((linkHaar 2 (Fin a × Fin b × Fin c)).prod (linkHaar 2 (Fin a × Fin b × Fin c))) := by
  set n := Fintype.card (Fin a × Fin b × Fin c) with hnd
  have hw0 : 0 < qr β := by linarith [one_le_qr hβ]
  have hβ0 : 0 ≤ β := by linarith
  set r := 1 / qr β ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hbr : β * r ^ 2 = 1 := by rw [hr, div_pow, one_pow, ← pow_mul, (qr_pow hβ0).2]; field_simp
  set v := (sunHaar 2).real (ball r) with hv
  have hv1 := ball_room hβ
  rw [← hr, ← hv] at hv1
  let o : Links 2 (Fin a × Fin b × Fin c) := fun _ _ => 1
  have ho : sAct (sliceSh a b c) o = 0 := by
    unfold sAct
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    show plaq 2 (1 * 1 * (1 : SUN 2)⁻¹ * (1 : SUN 2)⁻¹) = 0
    rw [plaq_eq, show (1 : SUN 2) * 1 * (1 : SUN 2)⁻¹ * (1 : SUN 2)⁻¹ = 1 by group, sz_one]; norm_num
  have hd : dist2 o o = 0 := by
    unfold dist2
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => ?_
    rw [mul_inv_cancel, sz_one]; norm_num
  set B := {u : Links 2 (Fin a × Fin b × Fin c) | Near r o u} with hB
  obtain ⟨hBm, hBv⟩ := near_volume r o
  set k₀ := v ^ n * exp (-(β * (sAct (sliceSh a b c) o + sAct (sliceSh a b c) o + dist2 o o + 96 * n * r ^ 2))) with hk
  have hpt : ∀ p ∈ B ×ˢ B, k₀ ≤ siteKernel 2 (sliceSh a b c) β p := fun p hp => kernel_near (sliceSh a b c) hβ0 hr0 hp.1 hp.2
  have hi : Integrable (fun p => siteKernel 2 (sliceSh a b c) β p) ((linkHaar 2 (Fin a × Fin b × Fin c)).prod (linkHaar 2 (Fin a × Fin b × Fin c))) :=
    (siteKernel 2 (sliceSh a b c) β).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : k₀ = v ^ n * exp (-(96 * n)) := by
    rw [hk, ho, hd]; congr 2; linear_combination (96 * (n : ℝ)) * -hbr
  have hl := Real.log_nonneg hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc exp (-(152 * (n * (1 + Real.log β)))) ≤ exp (-(8 * (1 + Real.log β))) ^ (7 * n) * exp (-(96 * n)) := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]; push_cast; nlinarith
    _ ≤ v ^ (7 * n) * exp (-(96 * n)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hv1 _) (exp_pos _).le
    _ = v ^ (3 * n) * v ^ (3 * n) * k₀ := by rw [e1]; ring
    _ = ∫ _p in B ×ˢ B, k₀ ∂((linkHaar 2 (Fin a × Fin b × Fin c)).prod (linkHaar 2 (Fin a × Fin b × Fin c))) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_prod_prod, hBv]
    _ ≤ ∫ p in B ×ˢ B, siteKernel 2 (sliceSh a b c) β p ∂((linkHaar 2 (Fin a × Fin b × Fin c)).prod (linkHaar 2 (Fin a × Fin b × Fin c))) :=
        setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn (hBm.prod hBm) hpt
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun p => (siteKernel_pos β p).le)

/-! ### 2. The cost of the slow flip -/

/-- **The slow flip on a typical slice.** In `⌈β^{1/4}⌉ + 1` steps the kernel reaches the flipped slice with at least `e^{−65000 n⁴ (1 + log β) β^{3/4}}` of what it has above the threshold. -/
theorem flip_cost (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {β : ℝ} (hβ : 1 ≤ β) (x y : Links 2 (Fin a × Fin b × Fin c)) :
    exp (-(65000 * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3)))) *
        (siteKernel 2 (sliceSh a b c) β (x, y) - exp (-(152 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)))) / 4) ≤
      iter (linkHaar 2 (Fin a × Fin b × Fin c)) (siteKernel 2 (sliceSh a b c) β) ⌈qr β⌉₊ (x, twistLinks (RH.OneBox.flip negOne a b c) y) := by
  have hβ0 : 0 ≤ β := by linarith
  have hcard : Fintype.card (Fin a × Fin b × Fin c) = a * (b * c) := by simp [Fintype.card_prod]
  have hN : 1 ≤ Fintype.card (Fin a × Fin b × Fin c) := by rw [hcard]; exact Nat.mul_pos ha (Nat.mul_pos hb hc)
  have hBn : (b : ℝ) * c ≤ Fintype.card (Fin a × Fin b × Fin c) := by
    rw [hcard]; exact_mod_cast Nat.le_mul_of_pos_left _ ha
  have hw := one_le_qr hβ
  have hw0 : 0 < qr β := by linarith
  have hℓ : 1 ≤ 1 + Real.log β := by linarith [Real.log_nonneg hβ]
  have hw4 := (qr_pow hβ0).2
  have hm1 : qr β ≤ ⌈qr β⌉₊ := Nat.le_ceil _
  have hm2 : (⌈qr β⌉₊ : ℝ) ≤ 2 * qr β := by linarith [(Nat.ceil_lt_add_one hw0.le)]
  have hm0 : 0 < ⌈qr β⌉₊ := Nat.ceil_pos.2 hw0
  have hi := (iter_pos (μ := linkHaar 2 (Fin a × Fin b × Fin c)) (siteKernel_pos (sh := sliceSh a b c) β) ⌈qr β⌉₊ (x, twistLinks (RH.OneBox.flip negOne a b c) y)).le
  obtain ⟨hk1, hk2⟩ := kernel_le (a := a) (b := b) (c := c) β hβ0 x y
  rcases le_or_gt (siteKernel 2 (sliceSh a b c) β (x, y)) (exp (-(152 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)))) / 4) with hsmall | hbig
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)).trans hi
  have hn1 : (1 : ℝ) ≤ Fintype.card (Fin a × Fin b × Fin c) := by exact_mod_cast hN
  have hnl := one_le_mul_of_one_le_of_one_le hn1 hℓ
  -- the threshold, and the action it leaves
  have hk : exp (-(154 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)))) ≤ siteKernel 2 (sliceSh a b c) β (x, y) := by
    refine le_trans ?_ hbig.le
    have h4 : exp (-2) ≤ 1 / 4 := by
      have e1 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      have e2 := exp_one_gt_d9
      rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by rw [e1]; nlinarith)
    calc _ ≤ exp (-(152 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)))) * exp (-2) := by rw [← exp_add, exp_le_exp]; linarith
      _ ≤ exp (-(152 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)))) * (1 / 4) := mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ = _ := by ring
  have hs : sAct (sliceSh a b c) x ≤ 308 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β)) / qr β ^ 4 := by
    have h := exp_le_exp.1 (hk.trans hk1)
    rw [hw4, le_div_iff₀ (by linarith)]; linarith
  have hpath := flip_path ha hb hc hβ0 (r := 1 / qr β ^ 2) (by positivity) hm0 x y hs
  have hcost := step_cost (m := (⌈qr β⌉₊ : ℝ)) hn1 (by positivity : (0 : ℝ) ≤ b * c) hBn hw hℓ hm1 rfl
  have hr : β * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) * (1 / qr β ^ 2) ^ 2) = Fintype.card (Fin a × Fin b × Fin c) := by
    rw [div_pow, one_pow, ← pow_mul, hw4]; field_simp
  rw [hr] at hpath
  conv_lhs at hcost => arg 1; rw [hw4]
  have hE := flip_exponent hN hw hℓ hm2 (ball_room hβ) hcost hk
  have hfin := hE.trans hpath
  refine le_trans ?_ hfin
  have h152 := exp_pos (-(152 * (Fintype.card (Fin a × Fin b × Fin c) * (1 + Real.log β))))
  calc _ ≤ exp (-(65000 * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3)))) * 1 := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = _ := mul_one _

/-! ### 3. The flux -/

/-- The exponent: `130000 (abc)⁴ (1 + log β) β^{3/4}`. -/
def typExp (a b c : ℕ) (β : ℝ) : ℝ := 130000 * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3))

/-- **The flux at weak coupling, by the typical configurations.** `SU(2)`, every `β ≥ 1`, every box `t × a × b × c` with `t ≥ 2`: `fluxZ ≤ exp (D − t e^{−D}) · boxZ`, with `D = 130000 (abc)⁴ (1 + log β) β^{3/4}`. -/
theorem flux_typical (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {β : ℝ} (hβ : 1 ≤ β) {t : ℕ} (ht : 2 ≤ t) :
    fluxZ 2 negOne_central negOne_sq β t a b c ≤ exp (typExp a b c β - t * exp (-typExp a b c β)) * boxZ 2 β t a b c := by
  have : NeZero t := ⟨by omega⟩
  have hβ0 : 0 ≤ β := by linarith
  have hcard : Fintype.card (Fin a × Fin b × Fin c) = a * (b * c) := by simp [Fintype.card_prod]
  have hN : 1 ≤ Fintype.card (Fin a × Fin b × Fin c) := by rw [hcard]; exact Nat.mul_pos ha (Nat.mul_pos hb hc)
  have hn1 : (1 : ℝ) ≤ Fintype.card (Fin a × Fin b × Fin c) := by exact_mod_cast hN
  have hw := one_le_qr hβ
  have hw0 : 0 < qr β := by linarith
  have hℓ : 1 ≤ 1 + Real.log β := by linarith [Real.log_nonneg hβ]
  have hm2 : (⌈qr β⌉₊ : ℝ) ≤ 2 * qr β := by linarith [(Nat.ceil_lt_add_one hw0.le)]
  have hflip := flip_cost ha hb hc hβ
  have hmean := kernel_mean (a := a) (b := b) (c := c) hN hβ
  have e : typExp a b c β = 2 * (65000 * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3))) := by unfold typExp; ring
  have n2 : (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ≤ (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have w3 : qr β ≤ qr β ^ 3 := le_self_pow₀ hw (by norm_num)
  have b1 : (Fintype.card (Fin a × Fin b × Fin c) : ℝ) * (1 + Real.log β) ≤ (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3) :=
    mul_le_mul n2 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hw)) (by linarith) (by positivity)
  have b2 : 1 * (1 * qr β) ≤ (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3) :=
    mul_le_mul (hn1.trans n2) (mul_le_mul hℓ w3 hw0.le (by linarith)) (by positivity) (by positivity)
  set A := 65000 * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * qr β ^ 3)) with hA
  set C := 152 * ((Fintype.card (Fin a × Fin b × Fin c) : ℝ) * (1 + Real.log β)) with hC
  have hA0 : 0 ≤ A := by linarith
  have hdiv : (⌈qr β⌉₊ + 1) * ((t - 2) / (⌈qr β⌉₊ + 1)) ≤ t - 2 := Nat.mul_div_le _ _
  have h := trace_slow (boxTwist 2 negOne_central negOne_sq β a b c) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ0) (siteKernel_pos β) (fun p => (kernel_le β hβ0 p.1 p.2).2)
    (exp_pos (-A)).le (exp_le_one_iff.2 (neg_nonpos.2 hA0)) (exp_pos (-C)) hmean hflip hdiv
  rw [show t - 2 + 2 = t by omega, ← boxZ_eq_trZ] at h
  have hZ : 0 ≤ boxZ 2 β t a b c := by
    rw [boxZ_eq_sec 2 negOne_central negOne_sq]
    linarith [fluxZ_nonneg (hz := negOne_central) (hz2 := negOne_sq) hβ0 ht a b c, noFluxZ_pos' 2 negOne_central negOne_sq hβ0 ht a b c]
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_right (rate_exponent ht hw hm2 (by linarith) (by linarith)) hZ)

/-- **The flux is confined past the length `e^{2D + 3}`**, `D` of the order `β^{3/4} (1 + log β)`: the sector with flux is at most `e^{−2}` of the other, so its angle has passed 1. -/
theorem typical_box_passes (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {β : ℝ} (hβ : 1 ≤ β) {t : ℕ} (ht : exp (2 * typExp a b c β + 3) ≤ t) :
    fluxZ 2 negOne_central negOne_sq β t a b c ≤ exp (-2) * noFluxZ 2 negOne_central negOne_sq β t a b c := by
  have hβ0 : 0 ≤ β := by linarith
  have hD : 0 ≤ typExp a b c β := by
    have h1 := Real.log_nonneg hβ
    have h2 : 0 ≤ qr β := Real.sqrt_nonneg _
    unfold typExp; positivity
  have ht2 : 2 ≤ t := by
    have := add_one_le_exp (2 * typExp a b c β + 3)
    exact_mod_cast (by linarith : (2 : ℝ) ≤ t)
  have : NeZero t := ⟨by omega⟩
  have h := flux_typical ha hb hc hβ ht2
  rw [boxZ_eq_sec 2 negOne_central negOne_sq, add_comm] at h
  refine share_of_rest (noFluxZ_pos' 2 negOne_central negOne_sq hβ0 ht2 a b c).le h (fluxZ_nonneg hβ0 ht2 a b c) (exp_le_exp.2 ?_)
  have h1 := mul_le_mul_of_nonneg_right ht (exp_pos (-typExp a b c β)).le
  rw [← exp_add, show 2 * typExp a b c β + 3 + -typExp a b c β = typExp a b c β + 3 by ring] at h1
  have h2 : typExp a b c β + 4 ≤ exp (typExp a b c β + 3) := by linarith [add_one_le_exp (typExp a b c β + 3)]
  linarith

/-- **The exponent comes down.** On a fixed cross-section, for every `δ > 0` and every large `β`, the angle of the flux has passed 1 on every box of length `t ≥ e^{δ β}`. (`long_box_passes` has `δ = 2 b c`, up to the factor 2.) -/
theorem exponent_down (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ t : ℕ, exp (δ * β) ≤ t → fluxZ 2 negOne_central negOne_sq β t a b c ≤ exp (-2) * noFluxZ 2 negOne_central negOne_sq β t a b c := by
  have hcard : Fintype.card (Fin a × Fin b × Fin c) = a * (b * c) := by simp [Fintype.card_prod]
  have hN : 0 < Fintype.card (Fin a × Fin b × Fin c) := by rw [hcard]; exact Nat.mul_pos ha (Nat.mul_pos hb hc)
  have hn : (0 : ℝ) < Fintype.card (Fin a × Fin b × Fin c) := by exact_mod_cast hN
  have hC : 0 < 520000 * (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 := by positivity
  filter_upwards [log_small (div_pos hδ hC), eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (6 / δ)] with β h1 h2 h3 t ht
  refine typical_box_passes ha hb hc h2 (le_trans (exp_le_exp.2 ?_) ht)
  rw [div_le_iff₀ hδ] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hC.le
  have h5 : 520000 * (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * (δ / (520000 * (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4) * β) = δ * β := by field_simp
  rw [h5] at h4
  have h6 : 4 * typExp a b c β = 520000 * (Fintype.card (Fin a × Fin b × Fin c) : ℝ) ^ 4 * ((1 + Real.log β) * (√√β) ^ 3) := by unfold typExp qr; ring
  linarith

end Slice

end RH.DefectClimb

end
