import Vendor.Whole.Dec30.WaysJoins.Round
import Vendor.Whole.Dec29.DimensionVelocity.Shells
import Vendor.Whole.Dec29.DimensionVelocity.LehmerDesigns
import Vendor.Whole.Dec30.LeechDesigns.Design

/-!
# Einstein's weak equation on every shell of `E₈` and on the 196560 of Leech

Tom, 2026-12-30: "please eserach rigoursly for things to join onto , everywhr and broadly".

**Used by name.** `einstein_on_round` (`Round.lean`); `RH.DimensionVelocity.classVal4_closed` and its machinery (every shell sum of `E₈` in degrees 2, 4, 6); `RH.LeechDesigns.minQ_isDesign` (Bannai and Sloane); `e8Shell_isDesign_iff`.

* **`e8Shell_isDesign_seven`**: every shell of `E₈` is a spherical 7-design, with no condition on `τ(n)`. At 8 the condition begins (`e8Shell_isDesign_iff`: exactly if `τ(n) = 0`).
* **`einstein_on_e8`**: Einstein's weak equation in eight dimensions on any one shell of `E₈`, with `⅕` and `⅒`. **`einstein_on_leech`**: in twenty-four on the 196560, with `1/13` and `1/26`.
* `e8_number`: `⅕ = typ 8 ²`, and the rapidity of `typ 8` is `log φ`.

**What it teaches.** Why the shells of `E₈` are round is number theory. A departure in the fourth power would be a coefficient of a cusp form of weight `4 + 4 = 8`, and there is none; the first that can be has weight 12, it is `Δ`, and it comes in the eighth power. For Leech a departure in the fourth power would give a form of weight 16 that is `Δ` times one of weight 4; Leech has no vector of length² 2, so that one is a cusp form as well, and there is none of weight 4 (`RH.LeechDesigns.leech_harmonic_eq_zero`; the theorem used here comes by another way, from the bound that Leech attains).

**What it is not.** The equation here is one between numbers along the vectors, with `Ric` any symmetric matrix. That a lattice itself has a curvature is shown for the 24 ways (`wayCurv`). For the 240 it is computed: with `2` for the way, `−1/14` for the 112 ways that make a triangle with it and `1/126` for the 756 opposite to it, a rule that no move of the sites changes, equal to `5/21` of `Ric(v,v) − ⅕ R g(v,v)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Finset Matrix RH.DimensionVelocity RH.GluedGenus RH.E8Anisotropy RH.LisiTriality
attribute [-instance] Classical.decEq Classical.propDecidable

/-- **Every monomial sum of degree at most 7 on every shell of `E₈` is the round sphere's**: no condition on `τ(n)`. -/
theorem msum_round_seven (n : ℕ) {k : ℕ} (hk : k ≤ 7) (α : Fin 8 → ℕ) (hdeg : ∑ i, α i = k) :
    (RH.LisiTriality.msum n α : ℚ) = lam k * (RH.E8Anisotropy.e8ShellDbl n).card * n ^ (k / 2) * ∏ i, gq (α i) := by
  have hodd : ∀ k' : ℕ, k' % 2 = 1 → ∑ i, α i = k' → (msum n α : ℚ) = lam k' * (e8ShellDbl n).card * n ^ (k' / 2) * ∏ i, gq (α i) := by
    intro k' hk' hd
    obtain ⟨i, j, hi, hj⟩ := mixed_of_odd α hd hk'
    rw [msum_mixed n hi hj, Finset.prod_eq_zero (Finset.mem_univ i) (gq_odd hi)]; simp
  interval_cases k
  · have hα : α = 0 := funext fun i => (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ i)
    subst hα; simp [msum, mono, lam, gq]
  · exact hodd 1 rfl hdeg
  · rw [msum_eq_classVal2 n α hdeg, classVal2_closed, ← prodg_eq2 α hdeg]; simp only [κ2, lam]; norm_num; ring
  · exact hodd 3 rfl hdeg
  · rw [msum_eq_classVal4 n α hdeg, classVal4_closed, ← prodg_eq4 α hdeg]; simp only [κ4, lam]; norm_num; ring
  · exact hodd 5 rfl hdeg
  · rw [msum_eq_classVal6 n α hdeg, classVal6_closed, ← prodg_eq6 α hdeg]; simp only [κ6, lam]; norm_num; ring
  · exact hodd 7 rfl hdeg

/-- **Every shell of `E₈` is a spherical 7-design.** (Of strength 8 exactly if `τ(n) = 0`: `e8Shell_isDesign_iff`.) -/
theorem e8Shell_isDesign_seven (n : ℕ) : IsDesign 7 (2 * n) (e8Shell n) := by
  intro k hk u
  have p : ∑ v ∈ e8Shell n, (v ⬝ᵥ u) ^ k = lam k / 2 ^ k * (e8ShellDbl n).card * n ^ (k / 2) * gq k * (u ⬝ᵥ u) ^ (k / 2) := by
    rw [e8Shell, Finset.sum_image fun a _ b _ h => halve_injective_vendored h]
    have hd : ∀ y : Fin 8 → ℤ, (halve y ⬝ᵥ u) ^ k = (∑ i, (y i : ℚ) * u i) ^ k / 2 ^ k := fun y => by
      rw [← div_pow]; congr 1; simp only [dotProduct, halve, Finset.sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun y _ => hd y, ← Finset.sum_div, shell_dot_pow]
    have hw : ∀ f : Fin k → Fin 8, (∏ j, u (f j)) * (msum n (cnt f) : ℚ) = lam k * (e8ShellDbl n).card * n ^ (k / 2) * ((∏ j, u (f j)) * Bsum 8 (fun x => ∏ i, x i ^ cnt f i)) := fun f => by
      rw [msum_round_seven n hk (cnt f) (cnt_deg f), Bsum_mono (cnt f) fun i => (cnt_le f i).trans (hk.trans (by norm_num))]; ring
    rw [Finset.sum_congr rfl fun f _ => hw f, ← Finset.mul_sum, ← Bsum_dot_pow, Bsum_pow 8 k (hk.trans (by norm_num)) u]
    have hu : ∑ i, u i ^ 2 = u ⬝ᵥ u := by simp only [dotProduct, sq]
    rw [hu]; ring
  rw [p, e8Shell_card, sphereMoment_eq (hk.trans (by norm_num)), mul_pow]; field_simp

theorem e8Shell_round (m : ℕ) : Round4 (e8Shell m) (fun y a => ((y a : ℚ) : ℝ)) (2 * m) := by
  have := Round4.of_isDesign (X := e8Shell m) (ρ := 2 * m) (fun v hv => ((mem_e8Shell m v).1 hv).2) fun k hk u => e8Shell_isDesign_seven m k (by omega) u
  exact_mod_cast this

/-- The 196560 nearest neighbours of the Leech lattice are round. -/
theorem leech_round : Round4 RH.LeechDesigns.minQ (fun y a => ((y a : ℚ) : ℝ)) 32 := by
  have := Round4.of_isDesign (X := RH.LeechDesigns.minQ) (ρ := 32) RH.LeechDesigns.minQ_norm fun k hk u => RH.LeechDesigns.minQ_isDesign k (by omega) u
  exact_mod_cast this

/-- **Einstein's weak equation on every shell of `E₈`**, in eight dimensions: `Ric(y,y) − ⅕ R y² = κ (T(y,y) − ⅒ tr T y²)` on the vectors of length² `2m`, any one shell that is not empty, exactly if `Ric − ½ R = κ T`. The first shell is the 240 roots. -/
theorem einstein_on_e8 {m : ℕ} (hm : 0 < m) (hS : (e8Shell m).Nonempty) {Ric T : Matrix (Fin 8) (Fin 8) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ y ∈ e8Shell m, (fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (Ric *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 5 * (2 * m) * Ric.trace = κ * ((fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (T *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 10 * (2 * m) * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin 8) (Fin 8) ℝ) = κ • T := by
  have := einstein_on_round (e8Shell_round m) hS (by positivity) hR hT κ
  norm_num at this ⊢; exact this

/-- **And on the 196560 of the Leech lattice**, in twenty-four dimensions, with `1/13` and `1/26`. -/
theorem einstein_on_leech {Ric T : Matrix (Fin 24) (Fin 24) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ y ∈ RH.LeechDesigns.minQ, (fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (Ric *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 13 * 32 * Ric.trace = κ * ((fun a => ((y a : ℚ) : ℝ)) ⬝ᵥ (T *ᵥ fun a => ((y a : ℚ) : ℝ)) - 1 / 26 * 32 * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin 24) (Fin 24) ℝ) = κ • T := by
  have := einstein_on_round leech_round (card_pos.1 (by rw [RH.LeechDesigns.minQ_card]; norm_num)) (by norm_num) hR hT κ
  norm_num at this ⊢; exact this

/-- In eight dimensions the number is `typ 8 ² = ⅕`, and the rapidity of `typ 8` is `log φ`. -/
theorem e8_number : 2 / ((8 : ℝ) + 2) = typ 8 ^ 2 ∧ RH.BoostRotation.rapidity (doppler (typ 8)) = Real.log Real.goldenRatio := ⟨(typ_sq (by norm_num)).symm, rapidity_eight⟩

end RH.WaysJoins
