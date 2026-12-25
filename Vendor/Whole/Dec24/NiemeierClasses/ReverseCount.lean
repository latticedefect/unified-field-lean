import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.ReverseRow
import Vendor.Whole.Dec24.NiemeierClasses.Good24

/-!
# `4096 = nbr24Two 22 23`: the neighbours `ε_s(Λ)` of `N(A₁²⁴)`, counted

Tom, 2026-12-25 (the Niemeier job). `nbrS s = nbrS s'` exactly when `s − s'` is a Golay codeword (`nbrS_eq_iff`), so the
2-neighbours of `N(A₁²⁴)` isometric to `Λ` (`isoNbrs = Set.range nbrS`, `ReverseRow.lean`) number `2²⁴/2¹² = 4096`
(**`isoNbrs_ncard`**), the reverse entry `nbr24Two 22 23` of the table counted from the lattice.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

attribute [-instance] Classical.decEq Classical.propDecidable

open Matrix RH.AbsoluteShtuka RH.PlaneJoins RH.OpenAIERH.Tensor RH.CodeLadder
open RH.D16Rung (toQ toQ_apply toQ_dot latA mem_latA IsIsom)
open RH.LeechLattice (golayLeech leechM)

theorem z2c : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Per coordinate: `ε_s v₀ − ε_{s'} v₀ = 2 w` with `w` odd exactly where `s ≠ s'`. -/
theorem epsV_diff (s s' : Fin 24 → ZMod 2) (i : Fin 24) :
    ∃ wi : ℤ, epsV s i = epsV s' i + 2 * wi ∧ ((wi : ℤ) : ZMod 2) = s i - s' i := by
  refine ⟨if s i = s' i then 0 else epsV s i, ?_, ?_⟩ <;>
    rcases z2c (s i) with h1 | h1 <;> rcases z2c (s' i) with h2 | h2 <;> rcases v0_odd i with hv | hv <;>
    simp only [epsV, signZ, sgn, h1, h2, hv, zero_ne_one, one_ne_zero, if_false, if_true] <;> norm_num <;> decide

theorem dualG : ∀ q : Fin 24 → ℚ, (∀ x ∈ latA golayLeech, ∃ z : ℤ, halfDot 24 x q = z) → q ∈ latA golayLeech := by
  intro q hq
  refine (goodLatN_latA typeII_golay).dual q fun y hy => ?_
  obtain ⟨z, hz⟩ := hq y hy
  exact ⟨z, by rw [halfDot_apply] at hz; rw [dotProduct_comm]; linarith⟩

theorem rowCode_of_redN {w : Fin 24 → ℤ} (hw : toQ 24 w ∈ latA golayLeech) : redN 24 w ∈ rowCode golayLeech := by
  obtain ⟨w', hw', he⟩ := mem_latA.1 hw
  have : w' = w := RH.D16Rung.toQ_injective he
  rw [← this]; exact hw'

/-- **`nbrS s = nbrS s'` exactly when `s − s'` is a Golay codeword.** -/
theorem nbrS_eq_iff (s s' : Fin 24 → ZMod 2) : nbrS s = nbrS s' ↔ s - s' ∈ rowCode golayLeech := by
  choose w hw1 hw2 using epsV_diff s s'
  have he : epsV s = epsV s' + (2 : ℤ) • w := funext fun i => by simp [hw1 i]
  have hred : redN 24 w = s - s' := funext fun i => by rw [redN_apply, hw2 i]; rfl
  constructor
  · intro h
    obtain ⟨u, hu, huv⟩ := two_class_of_L'_eq (K₀ := latA golayLeech) dualG (stepS s') (stepS s) rfl rfl rfl rfl
      (by rw [stepS_L', stepS_L', h])
    obtain ⟨w', hw', rfl⟩ := mem_latA.1 hu
    have hint : epsV s = epsV s' + (2 : ℤ) • w' := by
      apply RH.D16Rung.toQ_injective
      have : toQ 24 (epsV s) = toQ 24 (epsV s') + (2 : ℚ) • toQ 24 w' := huv
      rw [this, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; norm_num
    have hww : w' = w := by
      funext i
      have h1 := congrFun hint i
      have h2 := congrFun he i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      omega
    rw [← hred, ← hww]
    exact hw'
  · intro h
    have hw : toQ 24 w ∈ latA golayLeech := mem_latA.2 ⟨w, by show redN 24 w ∈ rowCode golayLeech; rw [hred]; exact h, rfl⟩
    show kneserL' (halfDot 24) (latA golayLeech) 2 (toQ 24 (epsV s)) =
      kneserL' (halfDot 24) (latA golayLeech) 2 (toQ 24 (epsV s'))
    have e : toQ 24 (epsV s) = toQ 24 (epsV s') + (2 : ℚ) • toQ 24 w := by
      rw [he, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; norm_num
    rw [e]
    refine kneserL'_two_eq (halfDot_symm 24) intG evenG (stepS s').hv hw (z := 2) (z' := 2) ?_ ?_
    · show halfDot 24 (toQ 24 (epsV s')) (toQ 24 (epsV s')) = 8 * 2
      rw [epsV_halfDot]; norm_num
    · rw [← e, epsV_halfDot]; norm_num

/-- The Golay code as an additive subgroup. -/
abbrev golayH : AddSubgroup (Fin 24 → ZMod 2) := (rowCode golayLeech).toAddSubgroup

theorem card_golayH : Nat.card golayH = 4096 := by
  have h : ((golayH : Set (Fin 24 → ZMod 2))) = Set.range (Matrix.vecMulLinear golayLeech) := by
    ext w; simp [golayH, rowCode]
  rw [← SetLike.coe_sort_coe, h, Nat.card_range_of_injective (f := ⇑(Matrix.vecMulLinear golayLeech)) typeII_golay.inj, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- The neighbours `ε_s(Λ)` as a function on `F₂²⁴/Golay`. -/
noncomputable def nbrQ : (Fin 24 → ZMod 2) ⧸ golayH → AddSubgroup (Fin 24 → ℚ) :=
  Quotient.lift nbrS fun a b hab => by
    have h : -a + b ∈ golayH := QuotientAddGroup.leftRel_apply.1 hab
    refine (nbrS_eq_iff a b).2 ?_
    have : a - b = -(-a + b) := by abel
    rw [this]
    exact golayH.neg_mem h

theorem nbrQ_mk (a : Fin 24 → ZMod 2) : nbrQ (a : (Fin 24 → ZMod 2) ⧸ golayH) = nbrS a := rfl

theorem nbrQ_injective : Function.Injective nbrQ := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H a => ?_
  induction y using QuotientAddGroup.induction_on with | H b => ?_
  rw [nbrQ_mk, nbrQ_mk] at hxy
  have h := (nbrS_eq_iff a b).1 hxy
  refine QuotientAddGroup.eq.2 ?_
  have : -a + b = -(a - b) := by abel
  rw [this]
  exact golayH.neg_mem h

theorem range_nbrQ : Set.range nbrQ = Set.range nbrS := by
  ext A
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with | H a => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩

/-- **The reverse entry: 4096 neighbours of `N(A₁²⁴)` isometric to `Λ`**, `nbr24Two 22 23`. -/
theorem isoNbrs_ncard : isoNbrs.ncard = 4096 ∧ isoNbrs.ncard = RH.ShtukaThree.nbr24Two 22 23 := by
  have hL := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup golayH
  rw [card_golayH, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 24), Fintype.card_fin] at hL
  have hq : Nat.card ((Fin 24 → ZMod 2) ⧸ golayH) = 4096 := by
    have h24 : (2 : ℕ) ^ 24 = 4096 * 4096 := by norm_num
    rw [h24] at hL
    exact (Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4096) hL).symm
  have hn : isoNbrs.ncard = 4096 := by
    rw [isoNbrs_eq_range, ← range_nbrQ, Set.ncard_range_of_injective nbrQ_injective, hq]
  exact ⟨hn, by rw [hn, RH.ShtukaThree.a1_to_leech]⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.epsV_diff
#print axioms RH.NiemeierClasses.nbrS_eq_iff
#print axioms RH.NiemeierClasses.card_golayH
#print axioms RH.NiemeierClasses.nbrQ_injective
#print axioms RH.NiemeierClasses.isoNbrs_ncard
