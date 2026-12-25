import Vendor.Whole.Dec25.NumberFieldAbc.ArchNF
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Effective.Bounds

/-!
# Probe dimensions for `frameForm`

Step 7 of the number-field form of OpenAI's `build` (`NOTES.md`): OpenAI's `Probes.fits`
(`Rational/ProbesDimensions.lean`) for the axes of `frameForm` (two digit strings per factor, `k + 2` digits), with
OpenAI's `Param` (`eps`, `s`, `k`).

* `fcard_axis_le`: `card (FAxis E k) ≤ k²`.
* `frame_K_rough`: `K + 3 ≤ k²`.
* `frame_fits`: rows and columns at most `T^{k⁵}`, and `log rows ≤ k⁵ + log columns`.
* `params_log_dimension_bound`: OpenAI's `Case.log_dimension_bound` for `Effective.Params`.

The private lemmas of `ProbesDimensions` and `Estimates` used are copied under new names.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open Fintype (card)

namespace RH.NumberFieldAbc

variable (P : Param)

theorem four_le_s : 4 ≤ P.s := by
  have := P.s_lower
  have : (4 : ℝ) ≤ P.s := by linarith
  exact_mod_cast this

/-- `card (FAxis E k) ≤ k²`. -/
theorem fcard_axis_le : card (FAxis P.E P.k) ≤ P.k ^ 2 := by
  simp only [FAxis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  refine le_trans ?_ (rough_product P)
  have hE := P.E_le
  have hs := four_le_s P
  have h1 : P.E * (2 * (P.k + 2)) ≤ P.s * (2 * (P.k + 2)) := Nat.mul_le_mul_right _ hE
  have h2 : P.s * (2 * (P.k + 2)) ≤ P.s ^ 2 * (P.k + 1) := by
    have : 2 * (P.k + 2) ≤ P.s * (P.k + 1) := by nlinarith
    calc P.s * (2 * (P.k + 2)) ≤ P.s * (P.s * (P.k + 1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  omega

variable {P}

/-- `K + 3 ≤ k²` for `frameForm`. -/
theorem frame_K_rough {F : Type} [Field F] [NumberField F] (fr : Frame F) (c : FCode P.E P.k) :
    (frameForm fr c).skel.K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ℓ => ∑ x, powIdx x * flen c ℓ x)
  have hK : (frameForm fr c).skel.K = ∑ x, powIdx x * flen c ℓ x := h
  rw [hK]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc ∑ x, powIdx x * flen c ℓ x ≤ ∑ x : Fin P.E, powIdx x * (P.k + 2) :=
        Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (flen_le c ℓ x))
    _ = (∑ x : Fin P.E, powIdx x) * (P.k + 2) := by rw [Finset.sum_mul]
    _ ≤ P.s ^ 2 * (P.k + 2) := Nat.mul_le_mul_right _ (sum_powIdx P)
    _ ≤ 3 * (P.s ^ 2 * (P.k + 1)) := by nlinarith

/-- Copied from OAI `Rational/ProbesDimensions.lean` (`J_lo`, private). -/
theorem J_lo' (T : ℕ) : T ≤ P.k * (P.J T + 1) := by
  have h := (Nat.lt_floor_add_one (P.rho * T)).le
  change 1 / (P.s : ℝ) ^ 3 * T ≤ (P.J T : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (s_cube_le P) (by positivity))

/-- Copied from OAI `Rational/ProbesDimensions.lean` (`J_hi`, private). -/
theorem J_hi' (T : ℕ) : P.J T ≤ T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [P.rho_le, P.ele]

/-- Copied from OAI `Rational/ProbesDimensions.lean` (`L_hi`, private), for `frameForm`. -/
theorem frame_L_hi {F : Type} [Field F] [NumberField F] (fr : Frame F) (c : FCode P.E P.k) {T : ℕ}
    (hT : P.k ^ 2 ≤ T) (ℓ : Fin 3) :
    (frameForm fr c).skel.L P.eps T (P.J T) ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := P.J T) (frameForm fr c).skel P.epos.le (T_pos P hT) ℓ
  calc _ ≤ ((frameForm fr c).skel.mu P.eps ℓ + 3) * T := by
        linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
          Nat.cast_nonneg (α := ℝ) ((frameForm fr c).skel.degH P.eps T (P.J T) ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le (frameForm fr c).skel (eps_le_half P) ℓ) _).trans
        (by exact_mod_cast frame_K_rough fr c)

/-- Copied from OAI `Rational/ProbesDimensions.lean` (`ratio`, private), for `frameForm`. -/
theorem frame_ratio {F : Type} [Field F] [NumberField F] (fr : Frame F) (c : FCode P.E P.k) {T : ℕ}
    (hT : P.k ^ 2 ≤ T) :
    card ((frameForm fr c).Row P.eps T (P.J T)) ≤
      P.k ^ (1 + 3 * card (FAxis P.E P.k)) * card (Mon (FAxis P.E P.k) (P.J T)) := by
  change card ((frameForm fr c).skel.Row P.eps T (P.J T)) ≤ _
  rw [Fintype.card_sigma]
  have hk : 10 ≤ P.k := by exact_mod_cast ten_le_k P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card (FAxis P.E P.k)) * card (Mon (FAxis P.E P.k) (P.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (frame_L_hi fr c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo' T))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega

/-- **Dimensions of the probes of `frameForm`** (OpenAI's `Probes.fits`). -/
theorem frame_fits {F : Type} [Field F] [NumberField F] (fr : Frame F) (c : FCode P.E P.k) {T : ℕ}
    (hT : P.k ^ 2 ≤ T) :
    card ((frameForm fr c).Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5) ∧
      card (Mon (FAxis P.E P.k) (P.J T)) ≤ T ^ (P.k ^ 5) ∧
      Real.log (card ((frameForm fr c).Row P.eps T (P.J T))) ≤
        (P.k : ℝ) ^ 5 + Real.log (card (Mon (FAxis P.E P.k) (P.J T))) := by
  have hk : 10 ≤ P.k := by exact_mod_cast ten_le_k P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hax := fcard_axis_le P
  have hd : 1 + 3 * card (FAxis P.E P.k) + 2 * card (FAxis P.E P.k) ≤ P.k ^ 3 := by
    rw [pow_succ]
    have sq : 1 ≤ P.k ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [sq, hax, Nat.mul_le_mul_left (P.k ^ 2) hk]
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon (FAxis P.E P.k) (P.J T)) ≤ T ^ (2 * card (FAxis P.E P.k)) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, J_hi' (P := P) T]
  have rat := frame_ratio fr c hT
  refine ⟨?_, ?_, ?_⟩
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card (FAxis P.E P.k)) * T ^ (2 * card (FAxis P.E P.k)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), Real.log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card (FAxis P.E P.k) : ℕ) * (P.k : ℝ) := by
        gcongr; exact Real.log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))

/-- Copied from OAI `Effective/Rational/Estimates.lean` (`Case.log_dimension_bound`), for `Params`. -/
theorem params_log_dimension_bound (Q : OAI.NumberTheory.ABC.Effective.Params) {n : ℕ} (hn : 0 < n)
    (h : n ≤ Q.T ^ (Q.k ^ 5)) : Real.log n ≤ Q.X ^ 5 := by
  have hX : (101 : ℝ) ≤ Q.X :=
    ((by norm_num : (101 : ℝ) ≤ 10 ^ 10).trans Q.s_lo).trans (Q.s_le_k.trans Q.k_le_X)
  have power : ∀ {j : ℕ}, j ≤ 10000 → (Q.k : ℝ) ^ j ≤ Q.X := fun hj =>
    (pow_le_pow_right₀ Q.one_le_k hj).trans Q.k_pow_le
  have est : Real.log Q.T ≤ Q.X ^ 2 := by
    refine (Real.log_le_log Q.T_pos Q.T_hi).trans ?_
    rw [Real.log_pow, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg (by linarith only [hX]) Q.log_H (by norm_num) Q.X_pos.le
  refine (Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_right₀ Q.one_le_X (by decide : 3 ≤ 5))
  rw [pow_succ' Q.X 2]
  exact mul_le_mul_of_nonneg (power (by decide)) est (by positivity) (sq_nonneg _)

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.frame_fits
#print axioms RH.NumberFieldAbc.params_log_dimension_bound
