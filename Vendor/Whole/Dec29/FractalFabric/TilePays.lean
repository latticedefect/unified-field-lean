import Vendor.Whole.Dec29.FractalFabric.TileTrial

/-!
# A tile at rest can hold a clog, for less than 461 at every thickness

* `trial`: the thick clog of `TileTrial.lean`, on a tile of `5l` places each way. **`trial_cost`**: its action, with one clog, is less than `461`, whatever `l`. Computed, it is near `102`, and the cheapest field of this kind costs less than `π²` and comes near it (`compute/thick_clog.py`).
* **`pays_of`**, **`tile_pays`**: so a tile at rest can be given either sign of the clog for less than `461`: it is a gauge transform of the standard tile (`tile_rigid`), whose inside is put in the place of its own.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString RH.GlugRest

variable {l : ℕ} [NeZero l]

/-! ## The field -/

/-- The distance of a place from the middle, one way. -/
def dd (l t : ℕ) : ℕ := (2 * l - t) + (t - 3 * l)

/-- The distance of a place from the middle. -/
def ds (l i j : ℕ) : ℕ := max (dd l i) (dd l j)

/-- The angles along `2`. -/
def al2 (l i j : ℕ) : ℝ := if i + 1 = 3 * l ∧ 2 * l ≤ j ∧ j ≤ 3 * l then -(((j - 2 * l : ℕ) : ℝ) * (π / l)) else 0

/-- The angles along `3`. -/
def al3 (l i j : ℕ) : ℝ := if 2 * l ≤ i ∧ i < 3 * l ∧ 2 * l ≤ j ∧ j < 3 * l then ((i - 2 * l : ℕ) : ℝ) * (π / (l : ℝ) ^ 2) else 0

/-- The place of the clog. -/
def spot (l : ℕ) : ℕ × ℕ := (3 * l - 1, 3 * l)

/-- The short sheet at the distance `s`. -/
def E (l : ℕ) [NeZero l] (s : ℕ) (μ : Fin 4) (x : Sh l) : G := sheetE (tau l s) (kap l s) μ x

/-- **The thick clog.** -/
def trial (l : ℕ) [NeZero l] : Fld l := fun x i j μ => if μ = 2 then R (al2 l i j) else if μ = 3 then R (al3 l i j) else E l (ds l i j) μ x

lemma E_zero (μ : Fin 4) (x : Sh l) : ∃ a : ℝ, E l 0 μ x = R a := by
  have t0 : tau l 0 = 0 := by unfold tau; simp
  have s0 : ∀ y : Sh l, spr (0 : ℝ) y = 1 := fun y => by unfold spr; rw [zero_mul, zero_div, neg_zero, T_zero, mul_one, ← R_add, neg_add_cancel, R_zero]
  unfold E sheetE
  rw [t0, s0, s0, one_mul, inv_one, mul_one]
  unfold bs
  split_ifs
  · exact ⟨_, by rw [T_zero, mul_one]⟩
  · exact ⟨0, R_zero.symm⟩
  · exact ⟨_, rfl⟩

lemma R_comm (a b : ℝ) : R a * R b = R b * R a := by rw [← R_add, ← R_add, add_comm]

/-- What each kind of face may cost, times `l⁴`. -/
def cap (q : Fin 4 × Fin 4) : ℝ := if q.2 = 1 ∨ q.1 = 2 then π ^ 2 / 2 else if q.1 = 0 then π ^ 2 / 8 else π ^ 4 / 32

lemma side_cost {μ : Fin 4} (hμ : μ = 0 ∨ μ = 1) {s s' : ℕ} (h : near1 s s') {a : ℝ} (ha : a = 0 ∨ (s = 0 ∧ s' = 0)) (x : Sh l) :
    1 - c0 (E l s μ x * R a * (E l s' μ x)⁻¹ * (R a)⁻¹) ≤ (if μ = 0 then π ^ 2 / 8 else π ^ 4 / 32) / (l : ℝ) ^ 4 := by
  rcases ha with rfl | ⟨rfl, rfl⟩
  · rw [R_zero, mul_one, inv_one, mul_one]
    rcases hμ with rfl | rfl
    · rw [if_pos rfl]; exact step_zero h x
    · rw [if_neg (by decide)]; exact step_one h x
  · obtain ⟨c, hc⟩ := E_zero (l := l) μ x
    have : E l 0 μ x * R a * (E l 0 μ x)⁻¹ * (R a)⁻¹ = 1 := by rw [hc, R_comm]; group
    rw [this, c_one.1, sub_self]
    split_ifs <;> positivity

lemma long_cost {i j : ℕ} : 1 - sg (if (i, j) = spot l then 1 else 0) * cos (al2 l i j + al3 l (i + 1) j - al2 l i (j + 1) - al3 l i j) ≤ (π / (l : ℝ) ^ 2) ^ 2 / 2 := by
  have hl0 : 0 < l := NeZero.pos l
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl0.ne'
  have triv : (0 : ℝ) ≤ (π / (l : ℝ) ^ 2) ^ 2 / 2 := by positivity
  have sp : ((i, j) = spot l) ↔ (i + 1 = 3 * l ∧ j = 3 * l) := by unfold spot; rw [Prod.mk.injEq]; omega
  by_cases hA : 2 * l ≤ i ∧ i < 3 * l ∧ 2 * l ≤ j ∧ j < 3 * l
  · obtain ⟨a1, a2, a3, a4⟩ := hA
    have hb : ¬((i, j) = spot l) := by rw [sp]; omega
    have hθ : al2 l i j + al3 l (i + 1) j - al2 l i (j + 1) - al3 l i j = π / (l : ℝ) ^ 2 := by
      by_cases hi : i + 1 = 3 * l
      · have e1 : al2 l i j = -(((j - 2 * l : ℕ) : ℝ) * (π / l)) := if_pos ⟨hi, a3, a4.le⟩
        have e2 : al2 l i (j + 1) = -(((j + 1 - 2 * l : ℕ) : ℝ) * (π / l)) := if_pos ⟨hi, by omega, by omega⟩
        have e3 : al3 l (i + 1) j = 0 := if_neg (by omega)
        have e4 : al3 l i j = ((i - 2 * l : ℕ) : ℝ) * (π / (l : ℝ) ^ 2) := if_pos ⟨a1, a2, a3, a4⟩
        rw [e1, e2, e3, e4, show j + 1 - 2 * l = (j - 2 * l) + 1 by omega, show i - 2 * l = l - 1 by omega, Nat.cast_sub hl0]
        push_cast; field_simp; ring
      · have e1 : al2 l i j = 0 := if_neg fun h => hi h.1
        have e2 : al2 l i (j + 1) = 0 := if_neg fun h => hi h.1
        have e3 : al3 l (i + 1) j = ((i + 1 - 2 * l : ℕ) : ℝ) * (π / (l : ℝ) ^ 2) := if_pos ⟨by omega, by omega, a3, a4⟩
        have e4 : al3 l i j = ((i - 2 * l : ℕ) : ℝ) * (π / (l : ℝ) ^ 2) := if_pos ⟨a1, a2, a3, a4⟩
        rw [e1, e2, e3, e4, show i + 1 - 2 * l = (i - 2 * l) + 1 by omega]
        push_cast; ring
    rw [if_neg hb, sg_zero, one_mul, hθ]
    linarith [one_sub_sq_div_two_le_cos (x := π / (l : ℝ) ^ 2)]
  · by_cases hB : i + 1 = 3 * l ∧ j = 3 * l
    · obtain ⟨b1, b2⟩ := hB
      have e1 : al2 l i j = -(((j - 2 * l : ℕ) : ℝ) * (π / l)) := if_pos ⟨b1, by omega, by omega⟩
      have e2 : al2 l i (j + 1) = 0 := if_neg (by omega)
      have e3 : al3 l (i + 1) j = 0 := if_neg (by omega)
      have e4 : al3 l i j = 0 := if_neg (by omega)
      have hθ : al2 l i j + al3 l (i + 1) j - al2 l i (j + 1) - al3 l i j = -π := by
        rw [e1, e2, e3, e4, show j - 2 * l = l by omega]; field_simp; ring
      rw [if_pos (sp.2 ⟨b1, b2⟩), hθ, cos_neg, cos_pi, sg_one]; linarith
    · have hb : ¬((i, j) = spot l) := by rw [sp]; exact hB
      have e1 : al2 l i j = 0 := if_neg (by omega)
      have e2 : al2 l i (j + 1) = 0 := by
        unfold al2
        split_ifs with h
        · rw [show j + 1 - 2 * l = 0 by omega]; simp
        · rfl
      have e3 : al3 l (i + 1) j = 0 := by
        unfold al3
        split_ifs with h
        · rw [show i + 1 - 2 * l = 0 by omega]; simp
        · rfl
      have e4 : al3 l i j = 0 := if_neg hA
      rw [if_neg hb, sg_zero, one_mul, e1, e2, e3, e4]
      simp; positivity

lemma ds_near2 (l i j : ℕ) : near1 (ds l i j) (ds l (i + 1) j) := by unfold near1 ds dd; omega
lemma ds_near3 (l i j : ℕ) : near1 (ds l i j) (ds l i (j + 1)) := by unfold near1 ds dd; omega

/-- **No face costs more than its share.** -/
theorem trial_face (x : Sh l) {i j : ℕ} (hi : i < 5 * l) (hj : j < 5 * l) {μ ν : Fin 4} (h : μ < ν) : fc (spot l) 1 (trial l) x i j μ ν ≤ cap (μ, ν) / (l : ℝ) ^ 4 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have side : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 → ∀ (i j : ℕ) (y : Sh l), trial l y i j μ = E l (ds l i j) μ y := fun μ hμ i j y => by
    unfold trial; rcases hμ with rfl | rfl <;> simp
  have cap4 : (π / (l : ℝ) ^ 2) ^ 2 / 2 = π ^ 2 / 2 / (l : ℝ) ^ 4 := by field_simp
  have cs : (μ = 0 ∧ ν = 1) ∨ ((μ = 0 ∨ μ = 1) ∧ ν = 2) ∨ ((μ = 0 ∨ μ = 1) ∧ ν = 3) ∨ (μ = 2 ∧ ν = 3) := by revert μ ν; decide
  rcases cs with ⟨rfl, rfl⟩ | ⟨hμ, rfl⟩ | ⟨hμ, rfl⟩ | ⟨rfl, rfl⟩
  · -- the short sheet
    have hd : ds l i j ≤ 2 * l := by unfold ds dd; omega
    have hk := kap_mem (l := l) hd
    have e : rnd (trial l) x i j 0 1 = spr (tau l (ds l i j)) x * (cs (if x = (0, 0) then 1 else 0) * R (kap l (ds l i j))) * (spr (tau l (ds l i j)) x)⁻¹ := by
      rw [← sheetE_face (way_ok (l := l) (ds l i j)) x]
      unfold rnd
      rw [side 0 (Or.inl rfl), side 1 (Or.inr rfl), side 0 (Or.inl rfl), side 1 (Or.inr rfl)]
      rfl
    have c : c0 (rnd (trial l) x i j 0 1) = sg (if x = (0, 0) then 1 else 0) * cos (kap l (ds l i j)) := by
      rw [e, c0_cyc, ← mul_assoc, inv_mul_cancel, one_mul, c0_cs]; rfl
    have b : bit (spot l) 1 x i j 0 1 = if x = (0, 0) then 1 else 0 := by unfold bit; simp
    unfold fc
    rw [b, c, ← mul_assoc, sg_sq, one_mul]
    have hc : cap (0, 1) = π ^ 2 / 2 := by unfold cap; simp
    rw [hc, ← cap4]
    have := one_sub_sq_div_two_le_cos (x := kap l (ds l i j))
    have h2 : kap l (ds l i j) ^ 2 ≤ (π / (l : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hk.1 hk.2 2
    linarith
  · -- a step along `2`
    have b : bit (spot l) 1 x i j μ 2 = 0 := by unfold bit; simp
    have hμ2 : μ ≠ 2 := by rcases hμ with rfl | rfl <;> decide
    have hμ3 : μ ≠ 3 := by rcases hμ with rfl | rfl <;> decide
    have e : rnd (trial l) x i j μ 2 = E l (ds l i j) μ x * R (al2 l i j) * (E l (ds l (i + 1) j) μ x)⁻¹ * (R (al2 l i j))⁻¹ := by
      unfold rnd
      rw [side μ hμ, side μ hμ]
      have t : ∀ y a b, trial l y a b 2 = R (al2 l a b) := fun y a b => by unfold trial; simp
      rw [t, t]
      simp [si, sj, sx, hμ2, hμ3]
    unfold fc
    rw [b, sg_zero, one_mul, e]
    refine (side_cost hμ (ds_near2 l i j) ?_ x).trans (le_of_eq ?_)
    · by_cases h2 : i + 1 = 3 * l ∧ 2 * l ≤ j ∧ j ≤ 3 * l
      · right; have := NeZero.pos l; unfold ds dd; omega
      · left; exact if_neg h2
    · unfold cap; rcases hμ with rfl | rfl <;> simp
  · -- a step along `3`
    have b : bit (spot l) 1 x i j μ 3 = 0 := by unfold bit; rcases hμ with rfl | rfl <;> simp
    have hμ2 : μ ≠ 2 := by rcases hμ with rfl | rfl <;> decide
    have hμ3 : μ ≠ 3 := by rcases hμ with rfl | rfl <;> decide
    have e : rnd (trial l) x i j μ 3 = E l (ds l i j) μ x * R (al3 l i j) * (E l (ds l i (j + 1)) μ x)⁻¹ * (R (al3 l i j))⁻¹ := by
      unfold rnd
      rw [side μ hμ, side μ hμ]
      have t : ∀ y a b, trial l y a b 3 = R (al3 l a b) := fun y a b => by unfold trial; simp
      rw [t, t]
      simp [si, sj, sx, hμ2, hμ3]
    unfold fc
    rw [b, sg_zero, one_mul, e]
    refine (side_cost hμ (ds_near3 l i j) ?_ x).trans (le_of_eq ?_)
    · by_cases h2 : 2 * l ≤ i ∧ i < 3 * l ∧ 2 * l ≤ j ∧ j < 3 * l
      · right; unfold ds dd; omega
      · left; exact if_neg h2
    · unfold cap; rcases hμ with rfl | rfl <;> simp
  · -- the long sheet
    have b : bit (spot l) 1 x i j 2 3 = if (i, j) = spot l then 1 else 0 := by unfold bit; simp
    have e : rnd (trial l) x i j 2 3 = R (al2 l i j + al3 l (i + 1) j - al2 l i (j + 1) - al3 l i j) := by
      unfold rnd
      have t2 : ∀ y a b, trial l y a b 2 = R (al2 l a b) := fun y a b => by unfold trial; simp
      have t3 : ∀ y a b, trial l y a b 3 = R (al3 l a b) := fun y a b => by unfold trial; simp
      rw [t2, t3, t2, t3, R_inv, R_inv, ← R_add, ← R_add, ← R_add]
      simp only [si, sj, if_true, show (3 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 3 by decide, if_false]
      rfl
    unfold fc
    rw [b, e]
    have hc : cap (2, 3) = π ^ 2 / 2 := by unfold cap; simp
    rw [hc, ← cap4]
    exact long_cost

/-- **The thick clog costs less than `461` at every thickness.** -/
theorem trial_cost : act (5 * l) (spot l) 1 (trial l) < 461 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hcap : ∀ q, 0 ≤ cap q := fun q => by unfold cap; split_ifs <;> positivity
  have hsum : ∑ q ∈ pl, cap q = 5 * π ^ 2 / 4 + π ^ 4 / 16 := by
    have : pl = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [this, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    unfold cap; simp; ring
  calc act (5 * l) (spot l) 1 (trial l) ≤ ∑ _x : Sh l, ∑ _i ∈ range (5 * l), ∑ _j ∈ range (5 * l), ∑ q ∈ pl, cap q / (l : ℝ) ^ 4 := by
        refine sum_le_sum fun x _ => sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        refine (sum_le_sum fun q hq => trial_face x (mem_range.1 hi) (mem_range.1 hj) (mem_filter.1 (mem_filter.1 hq).1).2).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => div_nonneg (hcap _) (by positivity)
    _ = 25 * (5 * π ^ 2 / 4 + π ^ 4 / 16) := by
        rw [← sum_div, hsum]
        simp only [sum_const, card_univ, card_range, nsmul_eq_mul]
        rw [Fintype.card_prod, ZMod.card]; push_cast; field_simp; ring
    _ < 461 := by
        have h1 := pi_lt_d4
        have h0 := pi_pos
        have h2 : π ^ 2 < 9.87 := by nlinarith
        have h4 : π ^ 4 < 97.42 := by nlinarith [sq_nonneg π]
        linarith

/-! ## A tile as finitely many links -/

/-- The links of a tile. -/
abbrev Lk (b l : ℕ) : Type := {a : Sh l × Fin (b + 1) × Fin (b + 1) × Fin 4 // (a.2.2.2 = 2 → (a.2.1 : ℕ) < b) ∧ (a.2.2.2 = 3 → (a.2.2.1 : ℕ) < b)}

/-- Those inside. -/
def isIn {b l : ℕ} (a : Lk b l) : Prop := inn b a.1.2.1 a.1.2.2.1 a.1.2.2.2

instance {b l : ℕ} : DecidablePred (isIn (b := b) (l := l)) := fun a => by unfold isIn; infer_instance

/-- The field that they make. -/
def emb {b l : ℕ} (V : Lk b l → G) : Fld l := fun x i j μ =>
  if h : (i < b + 1 ∧ j < b + 1) ∧ (μ = 2 → i < b) ∧ (μ = 3 → j < b) then V ⟨(x, ⟨i, h.1.1⟩, ⟨j, h.1.2⟩, μ), h.2⟩ else 1

lemma emb_val {b l : ℕ} (V : Lk b l → G) (a : Lk b l) : emb V a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 = V a := by
  unfold emb
  rw [dif_pos ⟨⟨a.1.2.1.2, a.1.2.2.1.2⟩, a.2⟩]

lemma emb_used {b l : ℕ} (V : Lk b l → G) {F : Fld l} (h : ∀ a : Lk b l, used b a.1.2.1 a.1.2.2.1 a.1.2.2.2 → V a = F a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2) (x : Sh l) (i j : ℕ) (μ : Fin 4) (hu : used b i j μ) : emb V x i j μ = F x i j μ := by
  have hv : (i < b + 1 ∧ j < b + 1) ∧ (μ = 2 → i < b) ∧ (μ = 3 → j < b) := ⟨⟨by have := hu.1; omega, by have := hu.2.1; omega⟩, hu.2.2.1, hu.2.2.2.1⟩
  unfold emb
  rw [dif_pos hv]
  exact h ⟨(x, ⟨i, hv.1.1⟩, ⟨j, hv.1.2⟩, μ), hv.2⟩ hu

/-- The action of a tile, as a function of its links. -/
def sT (b l : ℕ) [NeZero l] (p : ℕ × ℕ) (σ : ZMod 2) (V : Lk b l → G) : ℝ := act b p σ (emb V)

lemma continuous_emb {b l : ℕ} (x : Sh l) (i j : ℕ) (μ : Fin 4) : Continuous fun V : Lk b l → G => emb V x i j μ := by
  unfold emb
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

lemma continuous_sT (b : ℕ) (p : ℕ × ℕ) (σ : ZMod 2) : Continuous (sT b l p σ) := by
  unfold sT act fc rnd
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun q _ =>
    continuous_const.sub (continuous_const.mul (continuous_c0.comp ((((continuous_emb _ _ _ _).mul (continuous_emb _ _ _ _)).mul (continuous_emb _ _ _ _).inv).mul (continuous_emb _ _ _ _).inv)))

/-- A field that differs from that of the tile only inside can be put in. -/
lemma put_in {b : ℕ} (p : ℕ × ℕ) (σ : ZMod 2) (V : Lk b l → G) (F : Fld l) (h : ∀ x i j μ, used b i j μ → ¬inn b i j μ → F x i j μ = emb V x i j μ) :
    ∃ c, sT b l p σ (redo isIn V c) = act b p σ F := by
  refine ⟨fun a => F a.1.1.1 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2, act_congr p σ (emb_used _ fun a hu => ?_)⟩
  unfold redo
  by_cases ha : isIn a
  · exact RH.WeakCoupling.ovr_in (ι := fun a : Inn (isIn (b := b) (l := l)) => a.1) Subtype.val_injective V _ ⟨a, ha⟩
  · rw [RH.WeakCoupling.ovr_out _ _ fun (c : Inn isIn) hc => ha (by rw [← hc]; exact c.2), h _ _ _ _ hu ha, emb_val]

/-! ## The walls of the clog are at rest -/

/-- The standard sheet at rest. -/
def E0 (l : ℕ) [NeZero l] (x : Sh l) : G := E l (2 * l) 0 x
/-- And its other links. -/
def E1 (l : ℕ) [NeZero l] (x : Sh l) : G := E l (2 * l) 1 x

lemma flat_end : Flat (E0 l) (E1 l) := fun x => by
  have h := sheetE_face (way_ok (l := l) (2 * l)) x
  rw [kap_end, R_zero, mul_one] at h
  unfold E0 E1 E
  rw [kap_end, h, ← cs_comm, mul_assoc, mul_inv_cancel, mul_one]

lemma trial_wall (x : Sh l) {i j : ℕ} {μ : Fin 4} (hu : used (5 * l) i j μ) (hn : ¬inn (5 * l) i j μ) : trial l x i j μ = std (E0 l) (E1 l) x i j μ := by
  have hl := NeZero.pos l
  obtain ⟨u1, u2, u3, u4, u5⟩ := hu
  unfold inn at hn
  rcases four μ with rfl | rfl | rfl | rfl
  · have hd : ds l i j = 2 * l := by simp at hn u5; unfold ds dd; omega
    unfold trial std E0; rw [hd]; simp
  · have hd : ds l i j = 2 * l := by simp at hn u5; unfold ds dd; omega
    unfold trial std E1; rw [hd]; simp
  · have : al2 l i j = 0 := if_neg (by simp at hn u3; omega)
    unfold trial std; rw [this]; simp [R_zero]
  · have : al3 l i j = 0 := if_neg (by simp at hn u4; omega)
    unfold trial std; rw [this]; simp [R_zero]

/-- **If one clog fits between the walls of the standard tile, it fits in every tile at rest**, with either sign. -/
theorem pays_of {P : ℝ} {F : Fld l} (hw : ∀ x i j μ, used (5 * l) i j μ → ¬inn (5 * l) i j μ → F x i j μ = std (E0 l) (E1 l) x i j μ) (hF : act (5 * l) (spot l) 1 F < P) :
    Pays (isIn (b := 5 * l) (l := l)) (sT (5 * l) l (spot l)) P := by
  have hP : 0 < P := (act_nonneg _ _ _ _).trans_lt hF
  have hb : 2 ≤ 5 * l := by have := NeZero.pos l; omega
  have two : ∀ σ : ZMod 2, σ = 0 ∨ σ = 1 := by decide
  have own : ∀ (V : Lk (5 * l) l → G) (σ : ZMod 2), sT (5 * l) l (spot l) σ V = 0 → ∃ c, sT (5 * l) l (spot l) σ (redo isIn V c) < P := fun V σ h => by
    obtain ⟨c, hc⟩ := put_in (spot l) σ V (emb V) fun _ _ _ _ _ _ => rfl
    exact ⟨c, by rw [hc]; show sT (5 * l) l (spot l) σ V < P; rw [h]; exact hP⟩
  rintro V ⟨σ₀, h⟩ σ
  rcases two σ₀ with rfl | rfl
  · rcases two σ with rfl | rfl
    · exact own V 0 h
    · obtain ⟨g, hg⟩ := tile_rigid hb (spot l) h (flat_end (l := l))
      obtain ⟨c, hc⟩ := put_in (spot l) 1 V (ga g F) fun x i j μ hu hn => by
        rw [hg x i j μ hu]; unfold ga; rw [hw x i j μ hu hn]
      exact ⟨c, by rw [hc, act_gauge]; exact hF⟩
  · rcases two σ with rfl | rfl
    · have h' : act (5 * l) (spot l) 0 (flip (spot l) (emb V)) = 0 := by rw [act_flip, zero_add]; exact h
      obtain ⟨g, hg⟩ := tile_rigid hb (spot l) h' (flat_end (l := l))
      obtain ⟨c, hc⟩ := put_in (spot l) 0 V (flip (spot l) (ga g F)) fun x i j μ hu hn => by
        have e : ga g F x i j μ = flip (spot l) (emb V) x i j μ := by rw [hg x i j μ hu]; unfold ga; rw [hw x i j μ hu hn]
        have e2 := congrFun (congrFun (congrFun (congrFun (flip_flip (spot l) (emb V)) x) i) j) μ
        rw [← e2]
        show cs _ * ga g F x i j μ = cs _ * flip (spot l) (emb V) x i j μ
        rw [e]
      exact ⟨c, by rw [hc, act_flip, zero_add, act_gauge]; exact hF⟩
    · exact own V 1 h

/-- **A tile at rest can be given either sign of the clog for less than `461`**, at every thickness. -/
theorem tile_pays : Pays (isIn (b := 5 * l) (l := l)) (sT (5 * l) l (spot l)) 461 := pays_of (fun x _ _ _ hu hn => trial_wall x hu hn) trial_cost

end RH.ThickClog

end

#print axioms RH.ThickClog.trial_face
#print axioms RH.ThickClog.trial_cost
#print axioms RH.ThickClog.tile_pays
