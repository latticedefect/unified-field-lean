import Vendor.Whole.Dec27.ColourClimb.ChargedSector
import Vendor.Whole.Dec27.DefectClimb.CodeWords

/-!
# The twist of `SU(3)` climbs: both sides of its plane doubled, its weight goes to the fourth power

Tom, 2026-12-27: "it climbs it twists and grows and make the SU3 know and keep going".

`DefectClimb/CodeWords.lean` has the climb for a twist `z` with `z² = 1`. For an odd number of colours that twist is trivial and its sector is empty (`RH.CentreFlux.fluxZ_odd`), so for `SU(3)` it said nothing. Here it is for the charged sector `chargedZ`, for every `N`.

* `charged_double`, `charged_plane`: doubling one side squares the share of the charged states, doubling both raises it to the fourth power, but for the purity of the box.
* **`charged_slab`**, `charged_climbs`: from one box whose defect is at most `1/16`, `k` doublings of both sides leave at most `(1/15)^(4^k)`.
* **`climbs_everywhere`**: for every `SU(N)` this holds where `SmallBox N β` does, and with no hypothesis for `β ≤ 1/14`.
* `charged_angle`: the pair of weights as a hole with the horizons `boxZ - chargedZ` and `chargedZ`: its angle (`RH.DefectClimb.fluxOff`) goes with the area.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourClimb

open Real StatementsV3 RH.OneBox RH.DefectClimb

variable {N : ℕ} [NeZero N] {β : ℝ}

/-- The share of the charged states. -/
def share (N : ℕ) [NeZero N] (β : ℝ) (t a b c : ℕ) : ℝ := chargedZ N β t a b c / boxZ N β t a b c

theorem boxZ_pos' (t a b c : ℕ) : 0 < boxZ N β t a b c := siteZ_pos _ β

theorem share_nonneg (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : 0 ≤ share N β t a b c := div_nonneg (chargedZ_nonneg hβ ht a b c) (boxZ_pos' t a b c).le

theorem share_swap {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (b c : ℕ) : share N β t a b c = share N β a t b c := by
  unfold share; rw [chargedZ_swap ht ha, RH.ToricCode.boxZ_swap]

theorem share_le (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hp : 1 - v ≤ boxZ N β (2 * t) a b c / boxZ N β t a b c ^ 2) : share N β t a b c ≤ v := by
  unfold share; rw [div_le_iff₀ (boxZ_pos' t a b c)]; exact charged_le_defect hβ ht a b c hp

/-- **Doubling the period squares the share.** -/
theorem charged_double (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hv : v < 1) (hp : 1 - v ≤ boxZ N β (2 * t) a b c / boxZ N β t a b c ^ 2) :
    share N β (2 * t) a b c ≤ share N β t a b c ^ 2 / (1 - v) := by
  have hZ := boxZ_pos' (N := N) (β := β) t a b c
  have hZ2 := boxZ_pos' (N := N) (β := β) (2 * t) a b c
  have hF := chargedZ_sq_le (N := N) hβ ht a b c
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  rw [le_div_iff₀ (by positivity)] at hp
  unfold share
  rw [div_pow, div_div, div_le_div_iff₀ hZ2 (mul_pos (pow_pos hZ 2) hv1)]
  calc chargedZ N β (2 * t) a b c * (boxZ N β t a b c ^ 2 * (1 - v)) ≤ chargedZ N β t a b c ^ 2 * (boxZ N β t a b c ^ 2 * (1 - v)) :=
        mul_le_mul_of_nonneg_right hF (mul_nonneg (sq_nonneg _) hv1.le)
    _ = chargedZ N β t a b c ^ 2 * ((1 - v) * boxZ N β t a b c ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg _)

/-- **Both sides doubled**: the fourth power, and the new box is again pure to `1 - v`. -/
theorem charged_plane (hβ : 0 ≤ β) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16) (hp : 1 - v ≤ boxZ N β (2 * M) (2 * M) b c / boxZ N β M (2 * M) b c ^ 2) :
    share N β (2 * M) (2 * (2 * M)) b c ≤ share N β M (2 * M) b c ^ 4 / (1 - v) ^ 3 ∧ 1 - v ≤ boxZ N β (2 * (2 * M)) (2 * (2 * M)) b c / boxZ N β (2 * M) (2 * (2 * M)) b c ^ 2 := by
  have hb := box_boxZ N hβ
  have d0 := (hb.spec (2 * M) b c).double hM (hb.pos _ _ _ _) (hb.pos _ _ _ _) (by linarith) hp
  have s1 := hb.side hM hv0 (by linarith) hp
  have d1 := (hb.spec (2 * (2 * M)) b c).double hM (hb.pos _ _ _ _) (hb.pos _ _ _ _) (by linarith) s1
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  refine ⟨?_, by nlinarith⟩
  have f1 := charged_double hβ hM (2 * M) b c (by linarith : v < 1) hp
  have p2 : 1 - v ≤ boxZ N β (2 * (2 * M)) (2 * M) b c / boxZ N β (2 * M) (2 * M) b c ^ 2 := by nlinarith
  have f2 := charged_double hβ (t := 2 * M) (by omega) (2 * M) b c (by linarith : v < 1) p2
  rw [share_swap (t := 2 * (2 * M)) (a := 2 * M) (by omega) (by omega)] at f2
  have h0 := share_nonneg (N := N) hβ (t := 2 * M) (by omega) (2 * M) b c
  calc share N β (2 * M) (2 * (2 * M)) b c ≤ share N β (2 * M) (2 * M) b c ^ 2 / (1 - v) := f2
    _ ≤ (share N β M (2 * M) b c ^ 2 / (1 - v)) ^ 2 / (1 - v) := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 f1 2) hv1.le
    _ = share N β M (2 * M) b c ^ 4 / (1 - v) ^ 3 := by field_simp

/-- **The slab**: after `k` doublings of both sides the share is at most `(1 - v) (x/(1 - v))^(4^k)`, `x` the share of the first box. -/
theorem charged_slab (hβ : 0 ≤ β) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16) (hp : 1 - v ≤ boxZ N β (2 * M) (2 * M) b c / boxZ N β M (2 * M) b c ^ 2) (k : ℕ) :
    share N β (2 ^ k * M) (2 * (2 ^ k * M)) b c ≤ (1 - v) * (share N β M (2 * M) b c / (1 - v)) ^ (4 ^ k) ∧
      1 - v ≤ boxZ N β (2 * (2 ^ k * M)) (2 * (2 ^ k * M)) b c / boxZ N β (2 ^ k * M) (2 * (2 ^ k * M)) b c ^ 2 := by
  have hv1 : (0 : ℝ) < 1 - v := by linarith
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    exact ⟨by rw [mul_div_cancel₀ _ hv1.ne'], hp⟩
  | succ k ih =>
    obtain ⟨ihf, ihp⟩ := ih
    have hN : 2 ≤ 2 ^ k * M := le_trans hM (Nat.le_mul_of_pos_left M (Nat.two_pow_pos k))
    obtain ⟨sf, sp⟩ := charged_plane hβ hN hv0 hv ihp
    rw [show 2 ^ (k + 1) * M = 2 * (2 ^ k * M) by ring]
    refine ⟨?_, sp⟩
    have h0 := share_nonneg (N := N) hβ hN (2 * (2 ^ k * M)) b c
    calc share N β (2 * (2 ^ k * M)) (2 * (2 * (2 ^ k * M))) b c ≤ share N β (2 ^ k * M) (2 * (2 ^ k * M)) b c ^ 4 / (1 - v) ^ 3 := sf
      _ ≤ ((1 - v) * (share N β M (2 * M) b c / (1 - v)) ^ (4 ^ k)) ^ 4 / (1 - v) ^ 3 := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 ihf 4) (by positivity)
      _ = (1 - v) * (share N β M (2 * M) b c / (1 - v)) ^ (4 ^ (k + 1)) := by
          rw [mul_pow, ← pow_mul, pow_succ 4 k]
          field_simp

/-- The purity of a box from its defect. -/
theorem purity_of_defect {L₀ : ℕ} : 1 - boxDefect N β L₀ ≤ boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 := by unfold boxDefect; linarith

/-- **The twist climbs**: from one box with defect at most `1/16`, for every `SU(N)`. -/
theorem charged_climbs (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hd : boxDefect N β L₀ ≤ 1 / 16) (k : ℕ) : share N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ (1 / 15) ^ 4 ^ k := by
  have hv0 := RH.ToricCode.boxDefect_nonneg' N hβ hL₀
  have h := (charged_slab hβ hL₀ hv0 hd purity_of_defect k).1
  have hs := share_le hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀) (purity_of_defect (N := N) (β := β))
  have hs0 := share_nonneg (N := N) hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have hv1 : (0 : ℝ) < 1 - boxDefect N β L₀ := by linarith
  have hx : share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀) ≤ 1 / 15 := by rw [div_le_iff₀ hv1]; linarith
  have hx0 := div_nonneg hs0 hv1.le
  calc _ ≤ _ := h
    _ ≤ 1 * (share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀)) ^ 4 ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ hx0 hx _

/-- **Where one box is small the twist climbs**, for every `SU(N)`, and with no hypothesis for `β ≤ 1/14`. -/
theorem climbs_everywhere (hβ : 0 ≤ β) (h : SmallBox N β ∨ β ≤ 1 / 14) : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ k : ℕ, share N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ (1 / 15) ^ 4 ^ k := by
  obtain ⟨L₀, hL₀, hd⟩ := h.elim id (RH.SpectralWeight.smallBox_fourteenth N hβ)
  exact ⟨L₀, hL₀, charged_climbs hβ hL₀ (by linarith)⟩

/-- **The twist as a hole**: a share of at most `e^{-x}`, `x ≥ log 2`, is an angle of at least `(x - log 2)/2`. -/
theorem charged_angle {t a b c : ℕ} (h0 : 0 < chargedZ N β t a b c) {x : ℝ} (hx : log 2 ≤ x) (h : share N β t a b c ≤ exp (-x)) :
    (x - log 2) / 2 ≤ fluxOff (boxZ N β t a b c) (chargedZ N β t a b c) := by
  have hZ := boxZ_pos' (N := N) (β := β) t a b c
  unfold share at h
  rw [div_le_iff₀ hZ] at h
  have h2 : exp (-x) ≤ 1 / 2 := by
    calc exp (-x) ≤ exp (-log 2) := exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [exp_neg, exp_log two_pos, one_div]
  have h3 : 2 * chargedZ N β t a b c ≤ boxZ N β t a b c := by nlinarith
  obtain ⟨e, -, -⟩ := fluxOff_eq h0 h3
  generalize fluxOff _ _ = y at *
  generalize chargedZ N β t a b c = f at *
  generalize boxZ N β t a b c = w at *
  have h4 : exp (-(2 * y)) ≤ 2 * exp (-x) := by
    rw [e, div_le_iff₀ (by linarith)]
    have := exp_pos (-x)
    nlinarith
  have h5 : 2 * exp (-x) = exp (log 2 - x) := by rw [exp_sub, exp_log two_pos, exp_neg]; ring
  rw [h5, exp_le_exp] at h4
  linarith

end RH.ColourClimb

end
