import Vendor.Whole.Jan01.ZerosBalance.JZero

/-!
# The left order of `I`: a basis, and its six units

Tom, 2027-01-02: "close the open items" (item 4a of `dag/plans/2027-01-02_balance_open_items_todo.md`).

`JZero.lean` proved that every curve with `j = 0` in characteristic `11` has endomorphism ring `O_L(I) = {z : z I ⊆ I}`. Here
`O_L(I)` is made explicit:

* **`leftOrder_eq_span`**: `O_L(I) = ⟨−½ + ¼i − ¼k, −1, −½ + i + ½j, 2i⟩` (`vL`, a reduced basis found with Sage): the basis lies in it
  (`vL_mem`, integer certificates), and every `z` with `z I ⊆ I` is an integer combination of it, read off `z · vI₁` and `z · vI₃`
  (`leftOrder_le_span`).
* **`nrd_vL`**: on that basis the norm is `c₀² + c₀c₁ + c₁² + c₀c₂ + c₁c₂ + c₀c₃ + 4c₂² + 4c₂c₃ + 4c₃²`, with
  `12 · nrd = 3(2c₀ + c₁ + c₂ + c₃)² + (3c₁ + c₂ − c₃)² + 11(2c₂ + c₃)² + 33c₃²`.
* **`units_iff`**, **`unitCount_leftOrder`**: its units are exactly the six `±1, ±½(1 ± ½(i − k))`, the sixth roots of unity
  of the curve `j = 0`: `|O_L(I)^×| = 6`, against `|O^×| = 4` for `j = 1728`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

noncomputable section

namespace RH.ZerosBalance.Deuring

open RH.ZerosBalance.Eleven RH.CdBalance RH.Thesis.Ricci.CMOrders QuaternionAlgebra
open scoped Quaternion

/-- A reduced basis of the left order of `I`. -/
def vL : Fin 4 → B := ![⟨-1 / 2, 1 / 4, 0, -1 / 4⟩, ⟨-1, 0, 0, 0⟩, ⟨-1 / 2, 1, 1 / 2, 0⟩, ⟨0, 2, 0, 0⟩]

/-- The coefficients of `vL a · vI m` in `I`. -/
def inLCert : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![5, 3, -3, -5], ![8, 5, -5, -8], ![0, 11, -6, -8], ![11, 0, -3, -6]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]],
    ![![-6, 12, -5, -6], ![-12, 16, -6, -6], ![-22, 0, 5, 12], ![0, 22, -12, -17]],
    ![![0, 2, -2, -1], ![-2, 0, -1, 2], ![0, 0, 0, 2], ![0, 0, -2, 0]]]

theorem vL_mul_vI (a m : Fin 4) : vL a * vI m ∈ Iset := by
  refine mem_of_certN (inLCert a m) ?_
  fin_cases a <;> fin_cases m <;> ext <;> simp [Fin.sum_univ_four, vL, vI, inLCert] <;> norm_num

theorem vL_mem (a : Fin 4) : vL a ∈ leftOrder := fun y hy => by
  have h := mul_mem_span (vL a) hy
  exact (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact vL_mul_vI a m)) h

theorem span_le_leftOrder : Submodule.span ℤ (Set.range vL) ≤ leftOrder := by
  rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact vL_mem a

/-- The integers that recover the coordinates of `z` on `vL` from those of `z · vI₁` and `z · vI₃`. Found with Sage. -/
def MT1 : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, 0], ![0, 1, 1, -2], ![6, -102, -66, 101], ![0, 15, 25, -40]]
def MT3 : Fin 4 → Fin 4 → ℤ := ![![2, -19, 3, -6], ![0, 10, 19, -30], ![-3, 66, 58, -91], ![0, -2, -1, 2]]

/-- **Every `z` with `z I ⊆ I` is an integer combination of `vL`.** -/
theorem leftOrder_le_span : leftOrder ≤ Submodule.span ℤ (Set.range vL) := by
  intro z hz
  obtain ⟨c1, h1⟩ := coords_of_mem (hz (vI 1) (Submodule.subset_span ⟨1, rfl⟩))
  obtain ⟨c3, h3⟩ := coords_of_mem (hz (vI 3) (Submodule.subset_span ⟨3, rfl⟩))
  refine mem_of_certN (fun a => ∑ n, (MT1 n a * c1 n + MT3 n a * c3 n)) ?_
  have a1 := congrArg QuaternionAlgebra.re h1
  have b1 := congrArg QuaternionAlgebra.imI h1
  have d1 := congrArg QuaternionAlgebra.imJ h1
  have e1 := congrArg QuaternionAlgebra.imK h1
  have a3 := congrArg QuaternionAlgebra.re h3
  have b3 := congrArg QuaternionAlgebra.imI h3
  have d3 := congrArg QuaternionAlgebra.imJ h3
  have e3 := congrArg QuaternionAlgebra.imK h3
  simp [Fin.sum_univ_four, vI] at a1 b1 d1 e1 a3 b3 d3 e3
  ext <;> simp [Fin.sum_univ_four, vL, MT1, MT3] <;> linarith

/-- **The left order of `I` has the basis `vL`.** -/
theorem leftOrder_eq_span : leftOrder = Submodule.span ℤ (Set.range vL) :=
  le_antisymm leftOrder_le_span span_le_leftOrder

/-! ## The six units -/

theorem nrd_vL (c : Fin 4 → ℤ) :
    nrd (∑ m, (c m : ℚ) • vL m) = ((c 0 ^ 2 + c 0 * c 1 + c 1 ^ 2 + c 0 * c 2 + c 1 * c 2 + c 0 * c 3 + 4 * c 2 ^ 2 +
      4 * c 2 * c 3 + 4 * c 3 ^ 2 : ℤ) : ℚ) := by
  rw [nrd_eq_def]; simp [Fin.sum_univ_four, vL]; ring

/-- The six units. -/
def six : Fin 6 → B := ![⟨1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨-1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩,
  ⟨1 / 2, 1 / 4, 0, -1 / 4⟩, ⟨-1 / 2, 1 / 4, 0, -1 / 4⟩]

theorem six_injective : Function.Injective six := by
  intro p q h; fin_cases p <;> fin_cases q <;> simp_all [six, QuaternionAlgebra.ext_iff] <;> norm_num at h

/-- **The units of the left order of `I` are the six `six`.** -/
theorem units_iff (u : B) : (u ∈ leftOrder ∧ nrd u = 1) ↔ u ∈ Set.range six := by
  rw [leftOrder_eq_span]
  constructor
  · rintro ⟨hu, h1⟩
    obtain ⟨c, rfl⟩ := coords_of_mem hu
    rw [nrd_vL] at h1
    have hF : c 0 ^ 2 + c 0 * c 1 + c 1 ^ 2 + c 0 * c 2 + c 1 * c 2 + c 0 * c 3 + 4 * c 2 ^ 2 + 4 * c 2 * c 3 +
        4 * c 3 ^ 2 = 1 := by exact_mod_cast h1
    have h12 : 3 * (2 * c 0 + c 1 + c 2 + c 3) ^ 2 + (3 * c 1 + c 2 - c 3) ^ 2 + 11 * (2 * c 2 + c 3) ^ 2 +
        33 * c 3 ^ 2 = 12 := by linear_combination 12 * hF
    have hd2 : c 3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * c 0 + c 1 + c 2 + c 3), sq_nonneg (3 * c 1 + c 2 - c 3), sq_nonneg (2 * c 2 + c 3),
        sq_nonneg (c 3)]
    have hd : c 3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hd2
    rw [hd] at h12 hF
    have hc2 : c 2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * c 0 + c 1 + c 2), sq_nonneg (3 * c 1 + c 2), sq_nonneg (c 2)]
    have hc : c 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hc2
    rw [hc] at hF
    have b0 : c 0 ≤ 1 := by nlinarith [sq_nonneg (c 0 + 2 * c 1), sq_nonneg (c 1)]
    have b0' : -1 ≤ c 0 := by nlinarith [sq_nonneg (c 0 + 2 * c 1), sq_nonneg (c 1)]
    have b1 : c 1 ≤ 1 := by nlinarith [sq_nonneg (2 * c 0 + c 1), sq_nonneg (c 0)]
    have b1' : -1 ≤ c 1 := by nlinarith [sq_nonneg (2 * c 0 + c 1), sq_nonneg (c 0)]
    have hcv : c = ![c 0, c 1, c 2, c 3] := by ext m; fin_cases m <;> rfl
    rw [hcv, hc, hd]
    interval_cases (c 0) <;> interval_cases (c 1) <;> simp at hF <;>
      first
      | (refine ⟨0, ?_⟩; ext <;> simp [six, vL, Fin.sum_univ_four] <;> norm_num; done)
      | (refine ⟨1, ?_⟩; ext <;> simp [six, vL, Fin.sum_univ_four] <;> norm_num; done)
      | (refine ⟨2, ?_⟩; ext <;> simp [six, vL, Fin.sum_univ_four] <;> norm_num; done)
      | (refine ⟨3, ?_⟩; ext <;> simp [six, vL, Fin.sum_univ_four] <;> norm_num; done)
      | (refine ⟨4, ?_⟩; ext <;> simp [six, vL, Fin.sum_univ_four] <;> norm_num; done)
      | (refine ⟨5, ?_⟩; ext <;> simp [six, vL, Fin.sum_univ_four] <;> norm_num; done)
  · rintro ⟨p, rfl⟩
    have hmem : ∀ c0 c1 : ℤ, (c0 : ℚ) • vL 0 + (c1 : ℚ) • vL 1 ∈ Submodule.span ℤ (Set.range vL) := fun c0 c1 =>
      mem_of_certN ![c0, c1, 0, 0] (by simp [Fin.sum_univ_four])
    fin_cases p
    · exact ⟨by convert hmem (-1) 0 using 1; ext <;> simp [six, vL] <;> norm_num, by simp [six, nrd_eq_def]; norm_num⟩
    · exact ⟨by convert hmem (-1) 1 using 1; ext <;> simp [six, vL] <;> norm_num, by simp [six, nrd_eq_def]; norm_num⟩
    · exact ⟨by convert hmem 0 (-1) using 1; ext <;> simp [six, vL] <;> norm_num, by simp [six, nrd_eq_def]⟩
    · exact ⟨by convert hmem 0 1 using 1; ext <;> simp [six, vL] <;> norm_num, by simp [six, nrd_eq_def]⟩
    · exact ⟨by convert hmem 1 (-1) using 1; ext <;> simp [six, vL] <;> norm_num, by simp [six, nrd_eq_def]; norm_num⟩
    · exact ⟨by convert hmem 1 0 using 1; ext <;> simp [six, vL] <;> norm_num, by simp [six, nrd_eq_def]; norm_num⟩

/-- **`|O_L(I)^×| = 6`.** -/
theorem unitCount_leftOrder : RH.EichlerTrace.unitCount leftOrder = 6 := by
  unfold RH.EichlerTrace.unitCount
  rw [Nat.card_congr (Equiv.subtypeEquivRight (RH.EichlerTrace.PartB.isUnitOf_iff ha hb leftOrder_isOrder)),
    Nat.card_congr (Equiv.subtypeEquivRight units_iff), Nat.card_congr (Equiv.ofInjective six six_injective).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **`|O^×| = 4`**, for the curve `j = 1728`. -/
theorem unitCount_O : RH.EichlerTrace.unitCount (Lam1 2) = 4 := by
  unfold RH.EichlerTrace.unitCount
  rw [Nat.card_congr (Equiv.subtypeEquivRight (RH.EichlerTrace.PartB.isUnitOf_iff ha hb isOrder))]
  exact card_of_range one4_injective normOne_iff

end RH.ZerosBalance.Deuring
