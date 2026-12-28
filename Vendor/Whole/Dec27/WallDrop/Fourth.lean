import Vendor.Whole.Dec27.WallDrop.OneTwist
import Vendor.Whole.Dec27.WallDrop.Plaquette

/-!
# The fourth doubling, in numbers, and how far it goes

Tom, 2026-12-27: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open".

OpenAI's family arrives at a coupling above `650000`. The first doubling is `k = 0`, so the fourth is `k = 3`, from the spacing 8 to 16. `NextSpacing.fixed_drop` ends at the third there (`256 · 16ᵏ ≤ β`).

* **`wall_fourth`**: for `β ≥ 650000` the wall twist of Wilson's action loses at least `5` for each block of side 16 of the wall, on every `L` that 16 divides. Light loses this too.
* **`slip_fourth`**: one twist, `lineSlip`, loses at least `1/5` at the fourth doubling, and light nothing.
* **`slip_every`**, `wall_every`: at every doubling with `4ᵏ⁺¹ (12 + log β) ≤ β/2` the drops are at least `1/19` and `1/108` a block. **`slip_first_six`**, `wall_first_seven`: so for `β ≥ 650000` at each of the first six, with one twist for all six, and at each of the first seven.

**What is not here.** The number of doublings this reaches is of the size `½ log₂ (β/log β)`. Weak coupling asks for of the size `β` of them (`4β` by the Migdal–Kadanoff count, not in Lean). Expected, not in Lean: a thin line of length `n` has lost its direction at `n ≈ β`, so
with thin lines the big plaquette's mean, and with it both bounds, end near `log₂ β` doublings whatever the estimate, and past that the coarse links have to be averages of many lines. Also open: that the drops of a twist make the box pure. No gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory StatementsV3 RH.ScaleSplit RH.SharedLink

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {L : ℕ} [NeZero L] {β : ℝ} {d τ ρ σ ω : Fin 4}

/-- The big plaquette's mean, squared, from the rate. -/
lemma bigMean_sq (hβ : 1 ≤ β) {k : ℕ} (hk : 2 ^ (k + 1) ∣ L) {t : ℝ} (ht : 4 ^ k * ((12 + Real.log β) / β) ≤ t) (ht1 : t ≤ 1) : (1 - t) ^ 2 ≤ bigMean L β (2 ^ k) ^ 2 := by
  have hle : 2 ^ k ≤ L := (Nat.pow_le_pow_right two_pos k.le_succ).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hk)
  have h := big_sharp (L := L) hβ hk 0 (show (0 : Fin 4) ≠ 1 by decide)
  rw [mean_bigB hle 0 (show (0 : Fin 4) ≠ 1 by decide)] at h
  rw [← sq_abs (bigMean L β (2 ^ k))]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **The wall twist at the fourth doubling**: at least `5` for each block of side 16 of the wall, for `β ≥ 650000`. -/
theorem wall_fourth (hβ : 650000 ≤ β) (hL : 16 ∣ L) (hτ : d ≠ τ) (a κ : Fin 3) :
    5 * ((L / 16 : ℕ) : ℝ) ^ 3 ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * flux a τ d κ 0 U) 3 := by
  have hr := rate_small hβ
  have h := wall_drop (β := β) (k := 3) (L := L) (by simpa using hL) hτ a κ
  have hm := bigMean_sq (L := L) (β := β) (k := 3) (by linarith) (by simpa using hL) (t := 64 / 25000) (by norm_num; linarith) (by norm_num)
  have e : (2 : ℕ) ^ (3 + 1) = 16 := by norm_num
  rw [e] at h
  set V := drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * flux a τ d κ 0 U) 3 with hV
  have V0 : 0 ≤ V := by have := wilsonLaw_prob (L := L) β; exact drop_nonneg _ _
  set M := bigMean L β (2 ^ 3)
  set N : ℝ := ((L / 16 : ℕ) : ℝ) ^ 3
  have N0 : 0 ≤ N := by positivity
  have h1 : N * (99488 / 100000) ≤ N * M ^ 2 := mul_le_mul_of_nonneg_left (le_trans (by norm_num) hm) N0
  have hm' : (99488 / 100000 : ℝ) ≤ M ^ 2 := le_trans (by norm_num) hm
  have h2 : 36 * (1 - M ^ 2) * V ≤ 36 * (512 / 100000) * V := mul_le_mul_of_nonneg_right (by linarith) V0
  linarith

/-- **One twist at the fourth doubling, without light's part**: at least `1/5`, for `β ≥ 650000` and `n ≥ 4` doublings. -/
theorem slip_fourth (hβ : 650000 ≤ β) {n : ℕ} (hn : 3 < n) (hL : 2 ^ (n + 1) ∣ L) (hσ : σ ≠ ρ) (hω : ω ≠ ρ) {x : LatticeSite L} (hx : Coarse (2 ^ n) x) (a : Fin 3) :
    1 / 5 ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (lineSlip β a x ρ σ ω n) 3 := by
  have hr := rate_small hβ
  have h0 : 0 < β := by linarith
  have hlt : 2 ^ n < L := lt_of_lt_of_le (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL)
  have h := one_twist (β := β) h0 ((pow_dvd_pow 2 n.le_succ).trans hL) hlt hσ hω hx a hn
  have hm := bigMean_sq (L := L) (β := β) (k := 3 + 1) (by linarith) ((pow_dvd_pow 2 (by omega)).trans hL) (t := 256 / 25000) (by norm_num; linarith) (by norm_num)
  refine le_trans ?_ h
  have hq : 6 / β ≤ 1 / 100000 := by rw [div_le_iff₀ h0]; linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : (97962 / 100000 : ℝ) ≤ bigMean L β (2 ^ (3 + 1)) ^ 2 := le_trans (by norm_num) hm
  linarith

/-- **Every doubling with `4ᵏ⁺¹ (12 + log β) ≤ β/2`**: one twist loses at least `1/19`, light nothing. -/
theorem slip_every (hβ : 1 ≤ β) {n k : ℕ} (hk : k < n) (hr : 4 ^ (k + 1) * ((12 + Real.log β) / β) ≤ 1 / 2) (hL : 2 ^ (n + 1) ∣ L) (hσ : σ ≠ ρ) (hω : ω ≠ ρ) {x : LatticeSite L} (hx : Coarse (2 ^ n) x) (a : Fin 3) :
    1 / 19 ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (lineSlip β a x ρ σ ω n) k := by
  have h0 : 0 < β := by linarith
  have hlt : 2 ^ n < L := lt_of_lt_of_le (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL)
  have h := one_twist (β := β) h0 ((pow_dvd_pow 2 n.le_succ).trans hL) hlt hσ hω hx a hk
  have hm := bigMean_sq (L := L) (β := β) (k := k + 1) hβ ((pow_dvd_pow 2 (by omega)).trans hL) hr (by norm_num)
  refine le_trans ?_ h
  have hlog := Real.log_nonneg hβ
  have h4 : (4 : ℝ) ≤ 4 ^ (k + 1) := by rw [pow_succ]; linarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := k)]
  have hq : 6 / β ≤ 1 / 4 := by
    have h5 : 4 * (12 / β) ≤ 1 / 2 := by
      calc 4 * (12 / β) ≤ 4 ^ (k + 1) * ((12 + Real.log β) / β) := mul_le_mul h4 (div_le_div_of_nonneg_right (by linarith) h0.le) (by positivity) (by positivity)
        _ ≤ _ := hr
    have h6 : 6 / β = 12 / β / 2 := by ring
    linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  norm_num at hm
  linarith

/-- **Every doubling with `4ᵏ (12 + log β) ≤ β/2`**: the wall twist loses at least `1/108` for each block of the wall. -/
theorem wall_every (hβ : 1 ≤ β) {k : ℕ} (hr : 4 ^ k * ((12 + Real.log β) / β) ≤ 1 / 2) (hL : 2 ^ (k + 1) ∣ L) (hτ : d ≠ τ) (a κ : Fin 3) :
    ((L / 2 ^ (k + 1) : ℕ) : ℝ) ^ 3 / 108 ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * flux a τ d κ 0 U) k := by
  have h := wall_drop (β := β) (k := k) (L := L) hL hτ a κ
  have hm := bigMean_sq (L := L) (β := β) (k := k) hβ hL hr (by norm_num)
  set V := drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * flux a τ d κ 0 U) k with hV
  have V0 : 0 ≤ V := by have := wilsonLaw_prob (L := L) β; exact drop_nonneg _ _
  set M := bigMean L β (2 ^ k)
  set N : ℝ := ((L / 2 ^ (k + 1) : ℕ) : ℝ) ^ 3
  have N0 : 0 ≤ N := by positivity
  norm_num at hm
  have h1 : N * (1 / 4) ≤ N * M ^ 2 := mul_le_mul_of_nonneg_left hm N0
  have h2 : 36 * (1 - M ^ 2) * V ≤ 27 * V := mul_le_mul_of_nonneg_right (by linarith) V0
  linarith

/-- **For `β ≥ 650000`, one twist and each of the first six doublings**: at least `1/19`, light nothing. -/
theorem slip_first_six (hβ : 650000 ≤ β) (hL : 2 ^ 7 ∣ L) (hσ : σ ≠ ρ) (hω : ω ≠ ρ) {x : LatticeSite L} (hx : Coarse (2 ^ 6) x) (a : Fin 3) {k : ℕ} (hk : k < 6) :
    1 / 19 ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (lineSlip β a x ρ σ ω 6) k := by
  refine slip_every (by linarith) hk ?_ hL hσ hω hx a
  have h4 : (4 : ℝ) ^ (k + 1) ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr := rate_small hβ
  have h0 : 0 ≤ (12 + Real.log β) / β := div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ β by linarith)]) (by linarith)
  calc _ ≤ (4 : ℝ) ^ 6 * (1 / 25000) := mul_le_mul h4 hr h0 (by norm_num)
    _ ≤ _ := by norm_num

/-- **For `β ≥ 650000`, the wall twist and each of the first seven doublings**: at least `1/108` for each block of the wall. -/
theorem wall_first_seven (hβ : 650000 ≤ β) {k : ℕ} (hk : k < 7) (hL : 2 ^ (k + 1) ∣ L) (hτ : d ≠ τ) (a κ : Fin 3) :
    ((L / 2 ^ (k + 1) : ℕ) : ℝ) ^ 3 / 108 ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * flux a τ d κ 0 U) k := by
  refine wall_every (by linarith) ?_ hL hτ a κ
  have h4 : (4 : ℝ) ^ k ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr := rate_small hβ
  have h0 : 0 ≤ (12 + Real.log β) / β := div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ β by linarith)]) (by linarith)
  calc _ ≤ (4 : ℝ) ^ 6 * (1 / 25000) := mul_le_mul h4 hr h0 (by norm_num)
    _ ≤ _ := by norm_num

end RH.WallDrop

end
