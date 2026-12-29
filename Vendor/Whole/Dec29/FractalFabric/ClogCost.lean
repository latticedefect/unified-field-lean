import Vendor.Whole.Dec29.FractalFabric.Clog
import Vendor.Whole.Dec25.TwinObjects.ExchangeFails
import Vendor.Whole.Dec28.CellDefect.Cell

/-!
# The clog costs less than `π²` on every block, and what that is worth at one doubling

The other side of `Clog.lean`. Tom, 2026-12-29: "Cross two glugs / Put units in two crossed sheets, where they can't drain, and find what the clog costs".

* `both`: the steady flux in the two crossed sheets, every face of both turning by `π/L²`. **`both_price`**: it costs `2 L⁴ (1 − cos (π/L²))`. **`clog_ceiling`**: that is less than `π²`, for every `L`.
* **`clog_between`**: so on every block the least cost of the clog lies between `2` and `π²`: it neither falls away nor grows with the size.
* **`clog_weight`**: at the coupling `β` the clog's partition function is between `m e^{−π² β}` and `e^{−2β}`, the upper bound with no constant and the same for every `L`; a single unit has none of this (`RH.TwinObjects.le_twistedZ_soft`). **`clog_rare`**: against no flux.
* **`doubling`**: with the price `π² β` and the known fall of `β` at a doubling, `11 log 2/(3π²)`, the weight of a clog grows by `2^{11/3}`, that is `2⁴` over `2^{1/3}`: the four is the number of directions it can be moved in, and the `1/3` is the tree's screening of the cell (`RH.CellDefect.glue_parts`).

**Not here**: that the least cost tends to `π²`. Computed, it is `7.841`, `9.661`, `9.799` at the sides `2`, `3`, `4` (`compute/crossed_flux.py`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.Clog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.GlugRest

variable {L : ℕ} [NeZero L]

/-! ## The steady crossed flux -/

/-- The angle of the closing links of one sheet. -/
def seamA (u v : ZMod L) : ℝ := if u = 0 then -(π / L * pos v) else 0

/-- The angle that grows along the sheet. -/
def runA (u : ZMod L) : ℝ := π / (L : ℝ) ^ 2 * pos u

/-- The angles of the two crossed fluxes. -/
def angle (x : LatticeSite L) (μ : Fin 4) : ℝ := ![seamA (x 0) (x 1), runA (x 0), seamA (x 2) (x 3), runA (x 2)] μ

/-- The steady flux in both sheets. -/
def both (L : ℕ) [NeZero L] : LatticeConfig 2 L := fun x μ => R (angle x μ)

lemma hol_both (x : LatticeSite L) (μ ν : Fin 4) : plaquetteHolonomy (both L) x μ ν = R (angle x μ + angle (latticeShift x μ) ν - angle (latticeShift x ν) μ - angle x ν) := by
  unfold plaquetteHolonomy both
  rw [R_inv, R_inv, ← R_add, ← R_add, ← R_add]; rfl

/-- Round one face of a sheet. -/
lemma sheet_turn (u v : ZMod L) : R (seamA u v + runA (u + 1) - seamA u (v + 1) - runA u) = cs (if u = 0 ∧ v = 0 then 1 else 0) * R (π / (L : ℝ) ^ 2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  unfold seamA runA
  by_cases hu : u = 0
  · subst hu
    simp only [if_true, true_and, zero_add, pos_first, pos_wall, mul_zero, add_zero]
    by_cases hv : v = 0
    · subst hv
      simp only [if_true, zero_add, pos_first, pos_wall, mul_zero, neg_zero, sub_zero]
      have h1 : cs 1 = R π := by have := cs_cast 1; simpa using this
      have h2 : R (-(2 * π)) = 1 := by
        refine sun2_ext ?_ ?_ ?_ ?_ <;> simp [R, c0_rot, c1_rot, c2_rot, c3_rot, c_one.1, c_one.2.1, c_one.2.2.1, c_one.2.2.2]
      rw [h1, ← one_mul (R π * R _), ← h2, ← R_add, ← R_add]
      congr 1; field_simp; ring
    · simp only [hv, if_false, cs_zero, one_mul, pos_next hv]
      congr 1; field_simp; ring
  · simp only [hu, if_false, false_and, cs_zero, one_mul, pos_next hu]
    congr 1; ring

lemma cost_sign (s : ZMod 2) (P : SUN 2) : cost s (cs s * P) = 1 - c0 P := by
  unfold cost
  rw [rtr_cs_mul, mul_div_assoc, rtr_c0, ← mul_assoc, ← pow_add]
  rcases zmod2_cases s with e | e <;> rw [e]
  · rw [ZMod.val_zero]; norm_num
  · rw [val_one_two]; norm_num

/-- **What the steady crossed flux costs.** -/
theorem both_price : twistedAction crossed (both L) = 2 * (L : ℝ) ^ 4 * (1 - cos (π / (L : ℝ) ^ 2)) := by
  have sh : ∀ (x : LatticeSite L) (μ ν : Fin 4), latticeShift x μ ν = if ν = μ then x ν + 1 else x ν := fun x μ ν => by
    by_cases h : ν = μ
    · subst h; simp [latticeShift]
    · simp [latticeShift, h]
  have key : ∀ (x : LatticeSite L) (μ ν : Fin 4), μ < ν → cost (twBit crossed x μ ν) (plaquetteHolonomy (both L) x μ ν) = if (μ = 0 ∧ ν = 1) ∨ (μ = 2 ∧ ν = 3) then 1 - cos (π / (L : ℝ) ^ 2) else 0 := fun x μ ν h => by
    have a : ∀ (u v : ZMod L), cost (if u = 0 ∧ v = 0 then 1 else 0) (R (seamA u v + runA (u + 1) - seamA u (v + 1) - runA u)) = 1 - cos (π / (L : ℝ) ^ 2) := fun u v => by
      rw [sheet_turn, cost_sign]; simp [R, c0_rot]
    have z : cost 0 (R 0) = 0 := by
      have := cost_sign 0 (R 0)
      rw [cs_zero, one_mul] at this
      rw [this]; simp [R, c0_rot]
    have b0 : ∀ i j : Fin 4, crossed (plane i j) = 0 → twBit crossed x i j = 0 := fun i j hij => by unfold twBit; rw [hij]; simp
    rw [hol_both]
    have cases : (μ = 0 ∧ ν = 1) ∨ (μ = 2 ∧ ν = 3) ∨ (μ = 0 ∧ ν = 2) ∨ (μ = 0 ∧ ν = 3) ∨ (μ = 1 ∧ ν = 2) ∨ (μ = 1 ∧ ν = 3) := by revert μ ν; decide
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos (by decide)]
      have t : twBit crossed x 0 1 = if x 0 = 0 ∧ x 1 = 0 then 1 else 0 := rfl
      rw [t, ← a (x 0) (x 1)]
      simp [angle, sh]
    · rw [if_pos (by decide)]
      have t : twBit crossed x 2 3 = if x 2 = 0 ∧ x 3 = 0 then 1 else 0 := rfl
      rw [t, ← a (x 2) (x 3)]
      simp [angle, sh]
    all_goals
      rw [if_neg (by decide), b0 _ _ (by decide), ← z]
      congr 2
      simp [angle, sh]
  have h : ∀ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (twBit crossed x μ ν) (plaquetteHolonomy (both L) x μ ν) = 2 * (1 - cos (π / (L : ℝ) ^ 2)) := fun x => by
    rw [sum_congr rfl fun μ _ => sum_congr rfl fun ν hν => key x μ ν (mem_filter.1 hν).2, Fin.sum_univ_four]
    have f0 : univ.filter (fun ν : Fin 4 => 0 < ν) = {1, 2, 3} := by decide
    have f1 : univ.filter (fun ν : Fin 4 => 1 < ν) = {2, 3} := by decide
    have f2 : univ.filter (fun ν : Fin 4 => 2 < ν) = {3} := by decide
    have f3 : univ.filter (fun ν : Fin 4 => 3 < ν) = ∅ := by decide
    rw [f0, f1, f2, f3, sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton, sum_singleton, sum_empty]
    simp; ring
  refine (sum_congr rfl fun x _ => h x).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast; ring

/-- **Less than `π²` on every block.** -/
theorem clog_ceiling : twistedAction crossed (both L) < π ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h := one_sub_sq_div_two_lt_cos (x := π / (L : ℝ) ^ 2) (by positivity)
  rw [both_price]
  have e : π ^ 2 = 2 * (L : ℝ) ^ 4 * ((π / (L : ℝ) ^ 2) ^ 2 / 2) := by field_simp
  rw [e]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- **The clog costs between `2` and `π²`, whatever the size of the block.** -/
theorem clog_between : (∀ U : LatticeConfig 2 L, 2 ≤ twistedAction crossed U) ∧ ∃ U : LatticeConfig 2 L, twistedAction crossed U < π ^ 2 := ⟨clog_floor, both L, clog_ceiling⟩

/-! ## At a coupling -/

open MeasureTheory in
/-- A field that costs less than `a` keeps the partition function above `m e^{−aβ}`. -/
theorem weight_ge {n : Tw} {a : ℝ} {U₀ : LatticeConfig 2 L} (h : twistedAction n U₀ < a) : ∃ m : ℝ, 0 < m ∧ ∀ β : ℝ, 0 ≤ β → m * exp (-(a * β)) ≤ twistedZ L β n := by
  set V : Set (LatticeConfig 2 L) := {U | twistedAction n U < a} with hV
  have hVo : IsOpen V := isOpen_lt (continuous_twistedAction (L := L) n) continuous_const
  have hpos : 0 < (latticeHaar 2 L).real V := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hVo.measure_pos _ ⟨U₀, h⟩).ne' (measure_ne_top _ _)
  refine ⟨_, hpos, fun β hβ => ?_⟩
  calc (latticeHaar 2 L).real V * exp (-(a * β)) = ∫ _ in V, exp (-(a * β)) ∂(latticeHaar 2 L) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in V, exp (-(β * twistedAction n U)) ∂(latticeHaar 2 L) := by
        refine setIntegral_mono_on (integrable_const _).integrableOn (integrable_weight L β n).integrableOn hVo.measurableSet fun U hU => exp_le_exp.2 ?_
        have : twistedAction n U < a := hU
        nlinarith [mul_le_mul_of_nonneg_left this.le hβ]
    _ ≤ twistedZ L β n := setIntegral_le_integral (integrable_weight L β n) (Filter.Eventually.of_forall fun _ => (exp_pos _).le)

variable (L) in
/-- **The weight of the clog at the coupling `β`.** -/
theorem clog_weight : (∀ β : ℝ, 0 ≤ β → twistedZ L β crossed ≤ exp (-(2 * β))) ∧ ∃ m : ℝ, 0 < m ∧ ∀ β : ℝ, 0 ≤ β → m * exp (-(π ^ 2 * β)) ≤ twistedZ L β crossed :=
  ⟨fun _ hβ => twistedZ_le L clog_floor hβ, weight_ge clog_ceiling⟩

variable (L) in
/-- **Against no flux**: for every `ε > 0` the clog is rarer than `C e^{−(2 − ε)β}` and not rarer than `m e^{−π² β}`. -/
theorem clog_rare {ε : ℝ} (hε : 0 < ε) : ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ β : ℝ, 0 ≤ β →
    m * exp (-(π ^ 2 * β)) ≤ twistedZ L β crossed / twistedZ L β 0 ∧ twistedZ L β crossed / twistedZ L β 0 ≤ C * exp (-((2 - ε) * β)) := by
  obtain ⟨h1, m, hm, h2⟩ := clog_weight L
  obtain ⟨a, ha, h3⟩ := le_twistedZ_soft L (n := 0) (by decide) hε
  refine ⟨m, a⁻¹, hm, inv_pos.2 ha, fun β hβ => ?_⟩
  have hZ := twistedZ_pos L β 0
  constructor
  · rw [le_div_iff₀ hZ]
    exact (mul_le_of_le_one_right (by positivity) (twistedZ_le_one L hβ 0)).trans (h2 β hβ)
  · rw [div_le_iff₀ hZ]
    calc twistedZ L β crossed ≤ exp (-(2 * β)) := h1 β hβ
      _ = a⁻¹ * exp (-((2 - ε) * β)) * (a * exp (-(ε * β))) := by
          rw [show -(2 * β) = -((2 - ε) * β) + -(ε * β) by ring, exp_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3 β hβ) (by positivity)

/-! ## At a doubling -/

/-- **One doubling**: with the price `π²` for each unit of `β`, and `β` falling by `11 log 2/(3π²)`, the weight of a clog grows by `2⁴` over two to the screening of the cell. -/
theorem doubling : exp (π ^ 2 * (11 * log 2 / (3 * π ^ 2))) = 2 ^ (4 : ℝ) / 2 ^ (∫ x in (0 : ℝ)..1, 2 * (x * (1 - x))) := by
  rw [RH.CellDefect.glue_parts.2.2, ← rpow_sub two_pos, rpow_def_of_pos two_pos]
  congr 1
  have : π ^ 2 ≠ 0 := by positivity
  field_simp; norm_num

end RH.Clog

end

#print axioms RH.Clog.both_price
#print axioms RH.Clog.clog_ceiling
#print axioms RH.Clog.clog_between
#print axioms RH.Clog.clog_weight
#print axioms RH.Clog.clog_rare
#print axioms RH.Clog.doubling
