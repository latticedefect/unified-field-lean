import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LemmaThreeTail

/-!
# Prop. 2 (c): the local averages `⟨u_P⟩`

Lichtman, p. 6: "For each `P ∣ A` the complete local sum has absolute value at most one. A single quadratic character sums to
zero. Deleting a second point changes its sum by at most one. For `a ≠ b` the change `y = (x − a)/(x − b)` gives
`Σ_{x ∈ k_P} η_P((x − a)(x − b)) = −1`. Hence `|⟨u_P⟩| ≤ |P|⁻¹` at `P ∣ A` and `|⟨u_P⟩| ≤ 1` elsewhere."

* **`resEquiv`**: the residues of degree `< deg C` are the classes of `F[X]/(C)` (`AdjoinRoot C`), for `C` monic.
* **`quadChar_eq_quadraticChar`**: `quadChar P x` is the quadratic character of the field `F[X]/(P)` at the class of `x`.
* **`sum_quadraticChar_sub`**, **`sum_quadraticChar_sub_mul`**: over a finite field of odd characteristic,
  `Σ_y χ(y − α) = 0` and `Σ_y χ(y − α) χ(y − β) = −1` for `α ≠ β` (here by `y ↦ y⁻¹` and `w ↦ 1 − (β − α) w`).
* **`abs_avgLocal_le_one`**: `|⟨u_P⟩| ≤ 1`; **`abs_avgLocal_le`**: `|⟨u_P⟩| ≤ |P|⁻¹` when `u_P` carries a character
  (`S_P ≠ ∅`) and has at most two punctures.
* **`quadChar_congr`**, **`quadChar_mul`**: `quadChar P` depends on `x mod P` and is multiplicative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

section Field

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `Σ_y χ(y − α) = 0`. -/
theorem sum_quadraticChar_sub (hK : ringChar K ≠ 2) (α : K) :
    ∑ y : K, (quadraticChar K (y - α) : ℝ) = 0 := by
  have h : ∑ y : K, quadraticChar K (y - α) = 0 := by
    rw [Fintype.sum_equiv (Equiv.subRight α) (fun y => quadraticChar K (y - α)) (fun y => quadraticChar K y)
      (fun _ => rfl)]
    exact quadraticChar_sum_zero hK
  exact_mod_cast h

/-- `Σ_y χ(y − α) χ(y − β) = −1` for `α ≠ β`. -/
theorem sum_quadraticChar_sub_mul (hK : ringChar K ≠ 2) {α β : K} (hne : α ≠ β) :
    ∑ y : K, (quadraticChar K (y - α) : ℝ) * quadraticChar K (y - β) = -1 := by
  have hγ : β - α ≠ 0 := sub_ne_zero.2 hne.symm
  have key : ∑ y : K, quadraticChar K (y - α) * quadraticChar K (y - β) = -1 := by
    have e1 : ∑ y : K, quadraticChar K (y - α) * quadraticChar K (y - β) =
        ∑ z : K, quadraticChar K (z * (z - (β - α))) :=
      Fintype.sum_equiv (Equiv.subRight α) _ _ (fun y => by
        rw [← map_mul]; congr 1; simp only [Equiv.subRight_apply]; ring)
    have e2 : ∑ z : K, quadraticChar K (z * (z - (β - α))) =
        ∑ w : K, quadraticChar K (w⁻¹ * (w⁻¹ - (β - α))) :=
      (Fintype.sum_equiv (Equiv.inv K) _ _ (fun _ => rfl)).symm
    have e3 : ∀ w : K, quadraticChar K (w⁻¹ * (w⁻¹ - (β - α))) =
        quadraticChar K (1 - (β - α) * w) - if w = 0 then 1 else 0 := by
      intro w
      by_cases hw : w = 0
      · subst hw; simp
      · rw [if_neg hw, sub_zero]
        have h1 : w⁻¹ * (w⁻¹ - (β - α)) = w⁻¹ ^ 2 * (1 - (β - α) * w) := by
          field_simp
        rw [h1, map_mul, quadraticChar_sq_one' (inv_ne_zero hw), one_mul]
    have e4 : ∑ w : K, quadraticChar K (1 - (β - α) * w) = 0 := by
      have hbij : Function.Bijective (fun w : K => 1 - (β - α) * w) := by
        rw [← Finite.injective_iff_bijective]
        intro w w' h
        have h' : (β - α) * w = (β - α) * w' := by
          have := congrArg (fun v => 1 - v) h
          simpa using this
        exact mul_left_cancel₀ hγ h'
      rw [hbij.sum_comp (fun v => quadraticChar K v)]
      exact quadraticChar_sum_zero hK
    rw [e1, e2, Finset.sum_congr rfl (fun w _ => e3 w), Finset.sum_sub_distrib, e4]
    simp
  exact_mod_cast key

end Field

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The residues are the classes**: `c ↦ [Σ cᵢ Xⁱ]` from `F^{deg C}` to `F[X]/(C)`, for `C` monic. -/
def resEquiv {C : F[X]} (hC : C.Monic) : (Fin C.natDegree → F) ≃ AdjoinRoot C :=
  Equiv.ofBijective (fun c => AdjoinRoot.mk C (lowPoly C.natDegree c)) (by
    have hdegC : C.degree = (C.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hC.ne_zero
    constructor
    · intro c c' h
      have h' : C ∣ lowPoly C.natDegree c - lowPoly C.natDegree c' := AdjoinRoot.mk_eq_mk.1 h
      have hlt : (lowPoly C.natDegree c - lowPoly C.natDegree c').degree < C.degree := by
        rw [hdegC]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_lowPoly_lt c) (degree_lowPoly_lt c'))
      exact lowPoly_injective _ (sub_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_degree_lt h' hlt))
    · intro y
      obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
      have hr : (x %ₘ C).degree < C.natDegree := by
        rw [← hdegC]; exact Polynomial.degree_modByMonic_lt x hC
      refine ⟨fun i => (x %ₘ C).coeff i, ?_⟩
      show AdjoinRoot.mk C (lowPoly C.natDegree fun i => (x %ₘ C).coeff i) = AdjoinRoot.mk C x
      rw [lowPoly_coeff_of_degree_lt hr, AdjoinRoot.mk_eq_mk]
      exact ⟨-(x /ₘ C), by linear_combination Polynomial.modByMonic_add_div x C⟩)

/-- `F[X]/(C)` is finite, through `resEquiv`. -/
def resFintype {C : F[X]} (hC : C.Monic) : Fintype (AdjoinRoot C) := Fintype.ofEquiv _ (resEquiv hC)

theorem sum_res {C : F[X]} (hC : C.Monic) [Fintype (AdjoinRoot C)] (φ : AdjoinRoot C → ℝ) :
    ∑ c : Fin C.natDegree → F, φ (AdjoinRoot.mk C (lowPoly C.natDegree c)) = ∑ y : AdjoinRoot C, φ y :=
  (resEquiv hC).sum_comp φ

theorem ringChar_adjoinRoot {P : F[X]} (hP : Irreducible P) :
    haveI := Fact.mk hP
    ringChar (AdjoinRoot P) = ringChar F := by
  haveI := Fact.mk hP
  have hinj : Function.Injective (algebraMap F (AdjoinRoot P)) := (algebraMap F (AdjoinRoot P)).injective
  haveI := charP_of_injective_algebraMap hinj (ringChar F)
  exact ringChar.eq (AdjoinRoot P) (ringChar F)

/-- **`quadChar P` is the quadratic character of `F[X]/(P)`**. -/
theorem quadChar_eq_quadraticChar {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] (x : F[X]) :
    quadChar P x = (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P x) : ℝ) := by
  unfold quadChar
  rw [quadraticChar_apply, quadraticCharFun]
  have h0 : P ∣ x ↔ AdjoinRoot.mk P x = 0 := AdjoinRoot.mk_eq_zero.symm
  have hsq : (∃ y : F[X], P ∣ y ^ 2 - x) ↔ IsSquare (AdjoinRoot.mk P x) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨AdjoinRoot.mk P y, ?_⟩
      have := AdjoinRoot.mk_eq_mk.2 hy
      rw [map_pow, sq] at this
      exact this.symm
    · rintro ⟨r, hr⟩
      obtain ⟨y, rfl⟩ := AdjoinRoot.mk_surjective r
      refine ⟨y, AdjoinRoot.mk_eq_mk.1 ?_⟩
      rw [map_pow, sq, hr]
  by_cases h1 : P ∣ x
  · rw [if_pos h1, if_pos (h0.1 h1)]; simp
  · rw [if_neg h1, if_neg (fun h => h1 (h0.2 h))]
    by_cases h2 : ∃ y : F[X], P ∣ y ^ 2 - x
    · rw [if_pos h2, if_pos (hsq.1 h2)]; simp
    · rw [if_neg h2, if_neg (fun h => h2 (hsq.2 h))]; simp

/-- `quadChar P` depends only on the class modulo `P`. -/
theorem quadChar_congr {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) {x y : F[X]} (hxy : P ∣ x - y) :
    quadChar P x = quadChar P y := by
  classical
  haveI := Fact.mk hP
  letI := resFintype hPm
  rw [quadChar_eq_quadraticChar, quadChar_eq_quadraticChar, AdjoinRoot.mk_eq_mk.2 hxy]

/-- `quadChar P` is multiplicative. -/
theorem quadChar_mul {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (x y : F[X]) :
    quadChar P (x * y) = quadChar P x * quadChar P y := by
  classical
  haveI := Fact.mk hP
  letI := resFintype hPm
  rw [quadChar_eq_quadraticChar, quadChar_eq_quadraticChar, quadChar_eq_quadraticChar, map_mul, map_mul]
  push_cast; rfl

theorem abs_quadChar_le {P x : F[X]} : |quadChar P x| ≤ 1 := by
  unfold quadChar
  split_ifs <;> simp

theorem abs_uLocal_le {P : F[X]} {Cp Sp : Finset F[X]} (x : F[X]) : |uLocal P Cp Sp x| ≤ 1 := by
  unfold uLocal
  split_ifs
  · simp
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_quadChar_le)

theorem card_res_eq (P : F[X]) :
    ((Finset.univ : Finset (Fin P.natDegree → F)).card : ℝ) = polyNorm P := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, polyNorm]; push_cast; rfl

/-- `|⟨u_P⟩| ≤ 1`. -/
theorem abs_avgLocal_le_one (P : F[X]) (Cp Sp : Finset F[X]) : |avgLocal F P Cp Sp| ≤ 1 := by
  unfold avgLocal
  have hN : 0 < polyNorm P := by unfold polyNorm; exact pow_pos (by exact_mod_cast Fintype.card_pos) _
  rw [abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_le_iff₀ hN, mul_one]
  calc _ ≤ ∑ c : Fin P.natDegree → F, |uLocal P Cp Sp (lowPoly P.natDegree c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin P.natDegree → F, (1 : ℝ) := sum_le_sum fun c _ => abs_uLocal_le _
    _ = polyNorm P := by rw [sum_const, nsmul_eq_mul, mul_one, card_res_eq]

theorem mk_ne_mk {P a b : F[X]} (hPm : P.Monic) (ha : a.natDegree < P.natDegree)
    (hb : b.natDegree < P.natDegree) (hab : a ≠ b) : AdjoinRoot.mk P a ≠ AdjoinRoot.mk P b := by
  intro h
  have hd := AdjoinRoot.mk_eq_mk.1 h
  have hlt : (a - b).degree < P.degree := by
    rw [degree_eq_natDegree hPm.ne_zero]
    refine (degree_sub_le a b).trans_lt (max_lt ?_ ?_)
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast ha)
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast hb)
  exact hab (sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hd hlt))

/-- **A local factor with a character**: if `∅ ≠ S_P ⊆ C_P` and `|C_P| ≤ 2` (punctures of degree `< deg P`), the complete
sum of `u_P` is at most `1` in absolute value. -/
theorem abs_sum_uLocal_le (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P)
    {Cp Sp : Finset F[X]} (hS : Sp ⊆ Cp) (hC2 : Cp.card ≤ 2) (hSne : Sp.Nonempty)
    (hdeg : ∀ a ∈ Cp, a.natDegree < P.natDegree) :
    |∑ c : Fin P.natDegree → F, uLocal P Cp Sp (lowPoly P.natDegree c)| ≤ 1 := by
  classical
  haveI := Fact.mk hP
  letI : Fintype (AdjoinRoot P) := resFintype hPm
  have hK : ringChar (AdjoinRoot P) ≠ 2 := by rw [ringChar_adjoinRoot hP]; exact hF
  set χ : AdjoinRoot P → ℝ := fun y => (quadraticChar (AdjoinRoot P) y : ℝ) with hχ
  -- `u_P` on classes
  set U : AdjoinRoot P → ℝ := fun y => (∏ a ∈ Sp, χ (y - AdjoinRoot.mk P a)) *
    ∏ b ∈ Cp \ Sp, (if y = AdjoinRoot.mk P b then 0 else 1) with hU
  have hχ0 : χ 0 = 0 := by simp [hχ]
  have hu : ∀ x : F[X], uLocal P Cp Sp x = U (AdjoinRoot.mk P x) := by
    intro x
    unfold uLocal
    simp only [hU]
    split_ifs with h
    · obtain ⟨a, ha, hxa⟩ := h
      have hmk : AdjoinRoot.mk P x = AdjoinRoot.mk P a := AdjoinRoot.mk_eq_mk.2 hxa
      by_cases haS : a ∈ Sp
      · rw [Finset.prod_eq_zero haS (by rw [hmk, sub_self, hχ0]), zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨ha, haS⟩) (by rw [if_pos hmk]), mul_zero]
    · push_neg at h
      have h1 : ∏ b ∈ Cp \ Sp, (if AdjoinRoot.mk P x = AdjoinRoot.mk P b then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun b hb => by
          rw [if_neg (fun e => h b (Finset.mem_sdiff.1 hb).1 (AdjoinRoot.mk_eq_mk.1 e))]
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [quadChar_eq_quadraticChar, map_sub]
  have hsum : ∑ c : Fin P.natDegree → F, uLocal P Cp Sp (lowPoly P.natDegree c) = ∑ y, U y := by
    rw [← sum_res hPm U]
    exact Finset.sum_congr rfl fun c _ => hu _
  rw [hsum]
  have hSle : Sp.card ≤ 2 := (Finset.card_le_card hS).trans hC2
  have hS1 : 1 ≤ Sp.card := Finset.card_pos.2 hSne
  have hsd : (Cp \ Sp).card = Cp.card - Sp.card := Finset.card_sdiff_of_subset hS
  rcases (show Sp.card = 1 ∨ Sp.card = 2 by omega) with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    have hsd1 : (Cp \ {a}).card ≤ 1 := by rw [hsd]; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hsd1 with h0 | h1'
    · simp only [hU, Finset.card_eq_zero.1 h0, Finset.prod_singleton, Finset.prod_empty, mul_one]
      rw [show ∑ y : AdjoinRoot P, χ (y - AdjoinRoot.mk P a) = 0 from sum_quadraticChar_sub hK _]
      simp
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1'
      have hbC : b ∈ Cp \ {a} := by rw [hb]; exact Finset.mem_singleton_self b
      have hba : b ≠ a := fun e => (Finset.mem_sdiff.1 hbC).2 (Finset.mem_singleton.2 e)
      simp only [hU, hb, Finset.prod_singleton]
      have e : ∀ y : AdjoinRoot P, χ (y - AdjoinRoot.mk P a) * (if y = AdjoinRoot.mk P b then 0 else 1) =
          χ (y - AdjoinRoot.mk P a) - if y = AdjoinRoot.mk P b then χ (AdjoinRoot.mk P b - AdjoinRoot.mk P a)
            else 0 := by
        intro y; split_ifs with hy
        · rw [hy]; ring
        · ring
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_sub_distrib,
        show ∑ y : AdjoinRoot P, χ (y - AdjoinRoot.mk P a) = 0 from sum_quadraticChar_sub hK _,
        Finset.sum_ite_eq' Finset.univ (AdjoinRoot.mk P b), if_pos (Finset.mem_univ _), zero_sub, abs_neg]
      simp only [hχ]
      rcases eq_or_ne (AdjoinRoot.mk P b - AdjoinRoot.mk P a) 0 with hz | hz
      · rw [hz, quadraticChar_zero]; simp
      · rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> simp
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    have hCp : Cp = {a, b} := (Finset.eq_of_subset_of_card_le hS (by rw [h2]; exact hC2)).symm
    subst hCp
    have hne : AdjoinRoot.mk P a ≠ AdjoinRoot.mk P b :=
      mk_ne_mk hPm (hdeg a (by simp)) (hdeg b (by simp)) hab
    simp only [hU, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_pair hab]
    rw [show ∑ y : AdjoinRoot P, χ (y - AdjoinRoot.mk P a) * χ (y - AdjoinRoot.mk P b) = -1 from
      sum_quadraticChar_sub_mul hK hne]
    simp

/-- **`|⟨u_P⟩| ≤ |P|⁻¹`** when `u_P` carries a character and has at most two punctures. -/
theorem abs_avgLocal_le (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P)
    {Cp Sp : Finset F[X]} (hS : Sp ⊆ Cp) (hC2 : Cp.card ≤ 2) (hSne : Sp.Nonempty)
    (hdeg : ∀ a ∈ Cp, a.natDegree < P.natDegree) :
    |avgLocal F P Cp Sp| ≤ (polyNorm P)⁻¹ := by
  unfold avgLocal
  have hN : 0 < polyNorm P := by unfold polyNorm; exact pow_pos (by exact_mod_cast Fintype.card_pos) _
  rw [abs_mul, abs_of_pos (inv_pos.2 hN)]
  calc _ ≤ (polyNorm P)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (abs_sum_uLocal_le hF hPm hP hS hC2 hSne hdeg) (inv_pos.2 hN).le
    _ = _ := mul_one _

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_quadraticChar_sub_mul
#print axioms RH.TwinEveryDegree.quadChar_congr
#print axioms RH.TwinEveryDegree.quadChar_mul
#print axioms RH.TwinEveryDegree.abs_avgLocal_le_one
#print axioms RH.TwinEveryDegree.abs_avgLocal_le
