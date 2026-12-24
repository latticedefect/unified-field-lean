import Mathlib
import Vendor.Dec12.Congruence691
import Vendor.Dec12.Rank16Count
import Vendor.Whole.Dec13.Rank16Holonomy.Rank16MassGap

/-!
# The rank-16 gap from the neighbour counts alone

Tom, 2026-12-24: "the YM mass gap depending on getting to 16, 24, 32? … I think we left the d16 but we should do it now".

`RH.Rank16Holonomy.massGap_rank16_lattice` gives the gap of the rank-16 gluing walk `H_p = N16 p − T_p` from the
Chenevier–Lannes spectrum `CLSpectrum`. This file proves the gap from the two gluing hypotheses at `p` alone: every class
has `d16Neighbours p` neighbours (Kneser's count) and the gluing is reciprocal. No `τ`, no `CountCL`, no Deligne.

* `ham16_entries_of_rows`: with Kneser's count at `p`, `H_p = [[a, −a], [−b, b]]`, with `a` the `p`-neighbours of
  `E8 ⊕ E8` that are `D16⁺` and `b` the reverse.
* `ham16_vacuum_of_rows`, `ham16_spectrum_of_rows`, `ham16_kernel_of_rows`: the constants are the vacuum, the spectrum
  is `{0, a + b}`, and the vacuum is unique once `a + b ≠ 0`.
* `offdiag_of_balanced`: reciprocity gives `b = 286 a / 405`, so the gap is `a + b = 691 a / 405 = 691 t(p)` with
  `t(p) = a / 405` a natural number (`RH.GluedGenus.cuspT`).
* **`massGap16_of_ward`**: at every prime, with Kneser's count and reciprocity there: unique vacuum, spectrum
  `{0, 691 t(p)}`, `691 t(p) > 0` exactly when `E8 ⊕ E8` has a `p`-neighbour in the class of `D16⁺`.
* **`countCL_iff_gap`**: under `WardBalanced16`, `CountCL` is exactly the statement that this gap equals
  `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))` at every odd prime. So `CountCL` fixes the value of the gap; whether there
  is a gap is the count `a > 0`.
* **`clSpectrum_iff_countCL`**: under `WardBalanced16`, the Chenevier–Lannes spectrum and `CountCL` are equivalent
  (`RH.GluedGenus.clSpectrum_of_count` is one direction).
* `tau_of_count`: under the two hypotheses and `CountCL` at an odd `p`, `τ(p) = 1 + p¹¹ − 691 t(p)/(1 + p + p² + p³)`:
  Ramanujan's `τ` read from one count of lattices.
-/

set_option autoImplicit false

namespace RH.D16Rung

open RH.GluedGenus RH.Rank16Holonomy

/-- `N16 p` is Kneser's count `d16Neighbours p`. -/
theorem N16_eq (p : ℕ) : N16 p = (d16Neighbours p : ℚ) := by
  simp [N16, d16Neighbours]

/-- **The Hamiltonian from the row sums.** If every class has `d16Neighbours p` neighbours at `p`, then
`H_p = [[a, −a], [−b, b]]`, with `a = nbr p 0 1` and `b = nbr p 1 0`. -/
theorem ham16_entries_of_rows (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ)
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p) :
    ham16 nbrOdd p 0 0 = ((rank16 nbrOdd).nbr p 0 1 : ℚ) ∧ ham16 nbrOdd p 0 1 = -((rank16 nbrOdd).nbr p 0 1 : ℚ) ∧
    ham16 nbrOdd p 1 0 = -((rank16 nbrOdd).nbr p 1 0 : ℚ) ∧ ham16 nbrOdd p 1 1 = ((rank16 nbrOdd).nbr p 1 0 : ℚ) := by
  have h0 : ((rank16 nbrOdd).nbr p 0 0 : ℚ) + (rank16 nbrOdd).nbr p 0 1 = d16Neighbours p := by
    exact_mod_cast (by simpa [Fin.sum_univ_two] using hw 0)
  have h1 : ((rank16 nbrOdd).nbr p 1 0 : ℚ) + (rank16 nbrOdd).nbr p 1 1 = d16Neighbours p := by
    exact_mod_cast (by simpa [Fin.sum_univ_two] using hw 1)
  simp only [ham16, heckeAt, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, N16_eq, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- The vacuum: `H_p (1, 1) = 0` from the row sums. -/
theorem ham16_vacuum_of_rows (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ)
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := ham16_entries_of_rows nbrOdd p hw
  funext i
  fin_cases i <;> simp [mulVec_fin2, h00, h01, h10, h11]

/-- **The spectrum is `{0, a + b}`** from the row sums. -/
theorem ham16_spectrum_of_rows (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ)
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p)
    (w : Fin 2 → ℚ) (hne : w ≠ 0) (E : ℚ) (hE : (ham16 nbrOdd p).mulVec w = E • w) :
    E = 0 ∨ E = ((rank16 nbrOdd).nbr p 0 1 : ℚ) + (rank16 nbrOdd).nbr p 1 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := ham16_entries_of_rows nbrOdd p hw
  set a : ℚ := ((rank16 nbrOdd).nbr p 0 1 : ℚ)
  set b : ℚ := ((rank16 nbrOdd).nbr p 1 0 : ℚ)
  have e0 := congrFun hE 0
  have e1 := congrFun hE 1
  rw [mulVec_fin2, Pi.smul_apply, smul_eq_mul, h00, h01] at e0
  rw [mulVec_fin2, Pi.smul_apply, smul_eq_mul, h10, h11] at e1
  by_cases hd : w 0 = w 1
  · left
    have h0 : w 0 ≠ 0 := by
      intro h0
      apply hne
      funext i
      fin_cases i
      · simpa using h0
      · simpa [← hd] using h0
    have : E * w 0 = 0 := by rw [← hd] at e0; linarith
    exact (mul_eq_zero.mp this).resolve_right h0
  · right
    have : (E - (a + b)) * (w 0 - w 1) = 0 := by linear_combination -e0 + e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hd))

/-- **The vacuum is unique** once `a + b ≠ 0`. -/
theorem ham16_kernel_of_rows (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ)
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p)
    (hgap : ((rank16 nbrOdd).nbr p 0 1 : ℚ) + (rank16 nbrOdd).nbr p 1 0 ≠ 0) (w : Fin 2 → ℚ) :
    (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1] := by
  constructor
  · intro hH
    obtain ⟨h00, h01, h10, h11⟩ := ham16_entries_of_rows nbrOdd p hw
    have e0 := congrFun hH 0
    have e1 := congrFun hH 1
    rw [mulVec_fin2, Pi.zero_apply, h00, h01] at e0
    rw [mulVec_fin2, Pi.zero_apply, h10, h11] at e1
    have : (((rank16 nbrOdd).nbr p 0 1 : ℚ) + (rank16 nbrOdd).nbr p 1 0) * (w 0 - w 1) = 0 := by
      linear_combination e0 - e1
    have hd : w 0 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hgap)
    refine ⟨w 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp [hd]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, ham16_vacuum_of_rows nbrOdd p hw, smul_zero]

/-- The automorphism orders: `|Aut (E8 ⊕ E8)| = 405 K`, `|Aut D16⁺| = 286 K`, `K = 2397195730944000`. -/
theorem aut_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (rank16 nbrOdd).aut 0 = 405 * 2397195730944000 ∧ (rank16 nbrOdd).aut 1 = 286 * 2397195730944000 := by
  refine ⟨by simp, by simp; decide⟩

/-- **Reciprocity fixes the reverse count**: `286 a = 405 b`. -/
theorem offdiag_of_balanced (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) (hb : BalancedAt (rank16 nbrOdd) p) :
    (rank16 nbrOdd).nbr p 0 1 * 286 = (rank16 nbrOdd).nbr p 1 0 * 405 := by
  have h := hb 0 1
  obtain ⟨hK0, hK1⟩ := aut_rank16 nbrOdd
  rw [hK0, hK1] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2397195730944000 by norm_num)
  calc (rank16 nbrOdd).nbr p 0 1 * 286 * 2397195730944000
      = (rank16 nbrOdd).nbr p 0 1 * (286 * 2397195730944000) := by ring
    _ = (rank16 nbrOdd).nbr p 1 0 * (405 * 2397195730944000) := h
    _ = (rank16 nbrOdd).nbr p 1 0 * 405 * 2397195730944000 := by ring

/-- **The gap is `691 t(p)`**: with reciprocity, `a + b = 691 a / 405 = 691 t(p)`, `405 ∣ a`. -/
theorem gap_eq_691 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) (hb : BalancedAt (rank16 nbrOdd) p) :
    405 ∣ (rank16 nbrOdd).nbr p 0 1 ∧
    ((rank16 nbrOdd).nbr p 0 1 : ℚ) + (rank16 nbrOdd).nbr p 1 0 = 691 * (cuspT nbrOdd p : ℚ) ∧
    ((rank16 nbrOdd).nbr p 0 1 : ℚ) = 405 * (cuspT nbrOdd p : ℚ) := by
  have hr := offdiag_of_balanced nbrOdd p hb
  have h405 : 405 ∣ (rank16 nbrOdd).nbr p 0 1 := by
    have : 405 ∣ (rank16 nbrOdd).nbr p 0 1 * 286 := ⟨_, hr.trans (mul_comm _ _)⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right (by norm_num) this)
  obtain ⟨t, ht⟩ := h405
  have hT : cuspT nbrOdd p = t := by
    show (rank16 nbrOdd).nbr p 0 1 / 405 = t
    rw [ht, Nat.mul_div_cancel_left t (by norm_num)]
  have hbt : (rank16 nbrOdd).nbr p 1 0 = 286 * t := by
    rw [ht] at hr
    omega
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · rw [ht, hbt, hT]; push_cast; ring
  · rw [ht, hT]; push_cast; ring

/-- **The mass gap of the rank-16 walk from Kneser's count and reciprocity at `p`.** The constants are the vacuum; the
spectrum of `H_p` is `{0, 691 t(p)}`; `691 t(p) > 0` exactly when `E8 ⊕ E8` has a `p`-neighbour in the class of `D16⁺`,
and then the vacuum is unique. No `CLSpectrum`, `CountCL`, `τ` or Deligne. -/
theorem massGap16_of_ward (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ)
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p) (hb : BalancedAt (rank16 nbrOdd) p) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = 691 * (cuspT nbrOdd p : ℚ)) ∧
    (ham16 nbrOdd p).mulVec ![405, -286] = (691 * (cuspT nbrOdd p : ℚ)) • ![405, -286] ∧
    (0 < 691 * (cuspT nbrOdd p : ℚ) ↔ 0 < (rank16 nbrOdd).nbr p 0 1) ∧
    (0 < (rank16 nbrOdd).nbr p 0 1 → ∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) := by
  obtain ⟨-, hsum, ha⟩ := gap_eq_691 nbrOdd p hb
  obtain ⟨h00, h01, h10, h11⟩ := ham16_entries_of_rows nbrOdd p hw
  have hr := offdiag_of_balanced nbrOdd p hb
  have hrQ : ((rank16 nbrOdd).nbr p 0 1 : ℚ) * 286 = (rank16 nbrOdd).nbr p 1 0 * 405 := by exact_mod_cast hr
  refine ⟨ham16_vacuum_of_rows nbrOdd p hw, fun w hne E hE => ?_, ?_, ?_, fun hpos w => ?_⟩
  · rw [← hsum]
    exact ham16_spectrum_of_rows nbrOdd p hw w hne E hE
  · funext i
    fin_cases i
    · simp [mulVec_fin2, h00, h01]; linarith
    · simp [mulVec_fin2, h10, h11]; linarith
  · constructor
    · intro h
      have : (0 : ℚ) < (rank16 nbrOdd).nbr p 0 1 := by rw [ha]; linarith
      exact_mod_cast this
    · intro h
      have h' : (0 : ℚ) < (rank16 nbrOdd).nbr p 0 1 := by exact_mod_cast h
      rw [ha] at h'
      linarith
  · refine ham16_kernel_of_rows nbrOdd p hw ?_ w
    have : (0 : ℚ) < (rank16 nbrOdd).nbr p 0 1 := by exact_mod_cast hpos
    positivity

/-- **`CountCL` is the value of the gap.** Under `WardBalanced16`, the genus-side input `CountCL` holds exactly when the
gap `691 t(p)` of the walk equals `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))` at every odd prime. -/
theorem countCL_iff_gap (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) :
    CountCL nbrOdd ↔ ∀ p, p.Prime → p ≠ 2 → 691 * (cuspT nbrOdd p : ℚ) = gap16 p := by
  refine forall_congr' fun p => imp_congr_right fun hp => imp_congr_right fun _ => ?_
  obtain ⟨-, -, ha⟩ := gap_eq_691 nbrOdd p (hW p hp).2
  rw [ha, gap16, N16_sub_mu16]
  constructor
  · intro h
    linarith
  · intro h
    rw [← h]
    ring

/-- **The Chenevier–Lannes spectrum is `CountCL`** under `WardBalanced16`. -/
theorem clSpectrum_iff_countCL (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) :
    CLSpectrum nbrOdd ↔ CountCL nbrOdd := by
  refine ⟨fun hCL => ?_, clSpectrum_of_count_vendored nbrOdd hW⟩
  rw [countCL_iff_gap nbrOdd hW]
  intro p hp hp2
  obtain ⟨-, hsum, -⟩ := gap_eq_691 nbrOdd p (hW p hp).2
  rw [← hsum, ← gap16_eq_offdiag nbrOdd hCL p hp]

/-- **`τ(p)` from one count of lattices.** Under Kneser's count, reciprocity and `CountCL` at an odd prime,
`τ(p) = 1 + p¹¹ − 691 t(p) / (1 + p + p² + p³)`. -/
theorem tau_of_count (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (tau p : ℚ) = 1 + (p : ℚ) ^ 11 - 691 * (cuspT nbrOdd p : ℚ) / (1 + p + p ^ 2 + p ^ 3) := by
  have h := (countCL_iff_gap nbrOdd hW).1 hC p hp hp2
  rw [gap16, N16_sub_mu16] at h
  have hf : (1 + (p : ℚ) + p ^ 2 + p ^ 3) ≠ 0 := by positivity
  rw [h]
  field_simp
  ring

/-- At `p = 2` the table gives `t(2) = 45`: gap `691 · 45 = 31095`, unconditionally. -/
theorem gap_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : 691 * (cuspT nbrOdd 2 : ℚ) = 31095 := by
  rw [(cuspT_two_vendored nbrOdd).1]
  norm_num

end RH.D16Rung

#print axioms RH.D16Rung.N16_eq
#print axioms RH.D16Rung.ham16_entries_of_rows
#print axioms RH.D16Rung.ham16_vacuum_of_rows
#print axioms RH.D16Rung.ham16_spectrum_of_rows
#print axioms RH.D16Rung.ham16_kernel_of_rows
#print axioms RH.D16Rung.aut_rank16
#print axioms RH.D16Rung.offdiag_of_balanced
#print axioms RH.D16Rung.gap_eq_691
#print axioms RH.D16Rung.massGap16_of_ward
#print axioms RH.D16Rung.countCL_iff_gap
#print axioms RH.D16Rung.clSpectrum_iff_countCL
#print axioms RH.D16Rung.tau_of_count
#print axioms RH.D16Rung.gap_two
