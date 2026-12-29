import Vendor.Whole.Dec29.FractalFabric.TileRest

/-!
# A thick clog between walls at rest, for less than 461 at every thickness

The tile has `5l` places each way. In the middle, `2l … 3l`, stands the steady flux in both sheets (`RH.Clog.both`). Round it lies a shell of width `l` where the closing link of the short sheet turns until it reverses the axis of the flux, and round that one where the flux drains (`RH.GlugRest.field`). At the walls the short sheet is flat. The turn of the closing link is spread over the `l` links along the first side, and that is why the price does not grow with `l`.

* `sheetE`: the short sheet on the way. **`sheetE_face`**: each face turns by `k`, up to the sign of the unit.
* `step_zero`, `step_one`: one step on the way moves each link by at most the order of `1/l²`.

The field itself, its cost and what follows for a tile at rest are in `TilePays.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString RH.GlugRest

variable {l : ℕ} [NeZero l]

/-- The turn that reverses the axis, part of the way. -/
def T (s : ℝ) : G := rot ax2 s

lemma T_add (s t : ℝ) : T (s + t) = T s * T t := rot_add ax2 s t
lemma T_zero : T 0 = 1 := rot_zero ax2
lemma T_inv (s : ℝ) : (T s)⁻¹ = T (-s) := inv_eq_of_mul_eq_one_right (by rw [← T_add, add_neg_cancel, T_zero])

lemma R_cost (a a' : ℝ) : 1 - c0 (R a * (R a')⁻¹) ≤ (a - a') ^ 2 / 2 := by
  rw [R_inv, ← R_add]
  have : c0 (R (a + -a')) = cos (a - a') := by rw [← sub_eq_add_neg]; rfl
  rw [this]; linarith [one_sub_sq_div_two_le_cos (x := a - a')]

lemma T_cost (a a' : ℝ) : 1 - c0 (T a * (T a')⁻¹) ≤ (a - a') ^ 2 / 2 := by
  rw [T_inv, ← T_add]
  have : c0 (T (a + -a')) = cos (a - a') := by rw [← sub_eq_add_neg]; rfl
  rw [this]; linarith [one_sub_sq_div_two_le_cos (x := a - a')]

/-- A small turn seen from a turned axis. -/
def cj (s a : ℝ) : G := T (-s) * R a * T s

lemma c0_cyc (X Y : G) : c0 (X * Y) = c0 (Y * X) := half_comm X Y

lemma cj_cost_axis (s s' a : ℝ) : 1 - c0 (cj s a * (cj s' a)⁻¹) ≤ 2 * ((s' - s) * a) ^ 2 := by
  have e : c0 (cj s a * (cj s' a)⁻¹) = c0 (T (s' - s) * R a * (T (s' - s))⁻¹ * (R a)⁻¹) := by
    have h1 : cj s a * (cj s' a)⁻¹ = (T (-s) * R a * T s * T (-s') * R (-a)) * T s' := by
      unfold cj; rw [mul_inv_rev, mul_inv_rev, T_inv, T_inv, R_inv, neg_neg]; simp only [mul_assoc]
    rw [h1, c0_cyc]
    congr 1
    rw [T_inv, R_inv, sub_eq_add_neg, T_add, neg_add, neg_neg, add_comm (-s') s, T_add]
    simp only [mul_assoc]
  rw [e, RH.Clog.comm_span]
  have hs : RH.Clog.span (T (s' - s)) (R a) = (sin (s' - s) * sin a) ^ 2 := by
    unfold RH.Clog.span T R; simp [c1_rot, c2_rot, c3_rot, ax1, ax2]
  rw [hs]
  have h1 : (sin (s' - s) * sin a) ^ 2 ≤ ((s' - s) * a) ^ 2 := by
    rw [mul_pow, mul_pow]
    have a1 : sin (s' - s) ^ 2 ≤ (s' - s) ^ 2 := sq_le_sq.2 abs_sin_le_abs
    have a2 : sin a ^ 2 ≤ a ^ 2 := sq_le_sq.2 abs_sin_le_abs
    exact mul_le_mul a1 a2 (sq_nonneg _) (sq_nonneg _)
  linarith

lemma cj_cost_turn (s a a' : ℝ) : 1 - c0 (cj s a * (cj s a')⁻¹) ≤ (a - a') ^ 2 / 2 := by
  have e : c0 (cj s a * (cj s a')⁻¹) = c0 (R a * (R a')⁻¹) := by
    have h1 : cj s a * (cj s a')⁻¹ = (T (-s) * (R a * (R a')⁻¹)) * T s := by
      unfold cj; rw [mul_inv_rev, mul_inv_rev, T_inv (-s), neg_neg, ← T_inv s]; group
    rw [h1, c0_cyc, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  rw [e]; exact R_cost a a'

/-! ## The short sheet on the way -/

/-- The angle that the closing link carries. -/
def ang (x : Sh l) : ℝ := π / l * pos x.2

/-- What spreads the turn of the closing link over the first side. -/
def spr (τ : ℝ) (x : Sh l) : G := R (-ang x) * T (-(τ * pos x.1 / l)) * R (ang x)

/-- The sheet on the way, before spreading. -/
def bs (τ k : ℝ) (μ : Fin 4) (x : Sh l) : G := if μ = 0 then (if x.1 = 0 then R (-ang x) * T τ else 1) else R (k * pos x.1 + (π / l - k * l) / 2)

/-- The sheet on the way. -/
def sheetE (τ k : ℝ) (μ : Fin 4) (x : Sh l) : G := spr τ x * bs τ k μ x * (spr τ (sx μ x))⁻¹

lemma bs_face {τ k : ℝ} (hW : T τ * R ((π / l - k * l) / 2) * (T τ)⁻¹ = R (-((π / l - k * l) / 2))) (x : Sh l) :
    bs τ k 0 x * bs τ k 1 (x.1 + 1, x.2) * (bs τ k 0 (x.1, x.2 + 1))⁻¹ * (bs τ k 1 x)⁻¹ = cs (if x = (0, 0) then 1 else 0) * R k := by
  set y : LatticeSite l := fun i => if i = 0 then x.1 else if i = 1 then x.2 else 0 with hy
  have h := face_turn (L := l) 1 (k := k) (c := (π / l - k * l) / 2) (W := T τ) (by push_cast; ring) hW y
  have e : twBit (tw 1) y 0 1 = if x = (0, 0) then 1 else 0 := by
    show (if y 0 = 0 ∧ y 1 = 0 then ((1 : ℕ) : ZMod 2) else 0) = _
    have : (x = (0, 0)) ↔ (x.1 = 0 ∧ x.2 = 0) := Prod.ext_iff
    simp only [this, Nat.cast_one]; rfl
  rw [e] at h
  rw [← h]
  unfold plaquetteHolonomy field bs ang
  simp [latticeShift, hy]

/-- **Each face of the short sheet turns by `k`**, up to the sign of the unit. -/
theorem sheetE_face {τ k : ℝ} (hW : T τ * R ((π / l - k * l) / 2) * (T τ)⁻¹ = R (-((π / l - k * l) / 2))) (x : Sh l) :
    sheetE τ k 0 x * sheetE τ k 1 (x.1 + 1, x.2) * (sheetE τ k 0 (x.1, x.2 + 1))⁻¹ * (sheetE τ k 1 x)⁻¹ = spr τ x * (cs (if x = (0, 0) then 1 else 0) * R k) * (spr τ x)⁻¹ := by
  rw [← bs_face hW x]
  unfold sheetE sx
  simp; group

lemma pos_nonneg (a : ZMod l) : 0 ≤ pos a := Nat.cast_nonneg _
lemma pos_le (a : ZMod l) : pos a ≤ l - 1 := by
  unfold pos
  have h := ZMod.val_lt (a - 1)
  have : ((a - 1).val : ℝ) + 1 ≤ l := by exact_mod_cast h
  linarith

lemma sheetE_zero (τ k : ℝ) (x : Sh l) : sheetE τ k 0 x = R (-ang x) * T (τ / l) * (if x.1 = 0 then 1 else R (ang x)) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  unfold sheetE spr bs sx
  simp only [if_true]
  have ha : ang ((x.1 + 1, x.2) : Sh l) = ang x := rfl
  rw [ha]
  by_cases h : x.1 = 0
  · simp only [h, if_true, zero_add, pos_first, pos_wall, mul_zero, zero_div, neg_zero, T_zero, mul_one]
    rw [← R_add, neg_add_cancel, R_zero, inv_one, mul_one, show R (-ang x) * T (-(τ * (l - 1) / l)) * R (ang x) * (R (-ang x) * T τ) = R (-ang x) * (T (-(τ * (l - 1) / l)) * (R (ang x) * R (-ang x)) * T τ) by group, ← R_add,
      add_neg_cancel, R_zero, mul_one, ← T_add]
    congr 2; field_simp; ring
  · simp only [h, if_false, mul_one, pos_next h]
    rw [mul_inv_rev, mul_inv_rev, T_inv, R_inv, R_inv, neg_neg, neg_neg, show R (-ang x) * T (-(τ * pos x.1 / l)) * R (ang x) * (R (-ang x) * (T (τ * (pos x.1 + 1) / l) * R (ang x))) =
      R (-ang x) * (T (-(τ * pos x.1 / l)) * (R (ang x) * R (-ang x)) * T (τ * (pos x.1 + 1) / l)) * R (ang x) by group, ← R_add, add_neg_cancel, R_zero, mul_one, ← T_add]
    congr 3; field_simp; ring

/-- The turn of a link along the second side, less that of the frame. -/
def tilt (k : ℝ) (x : Sh l) : ℝ := k * pos x.1 + (π / l - k * l) / 2 - π / l

lemma sheetE_one (τ k : ℝ) (x : Sh l) : sheetE τ k 1 x = R (-ang x) * cj (τ * pos x.1 / l) (tilt k x) * (if x.2 = 0 then negOne else R (ang x + π / l)) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have hπ : negOne = R π := by have := cs_cast 1; rwa [Nat.cast_one, cs_one, Nat.cast_one, one_mul] at this
  unfold sheetE spr bs sx cj
  simp only [show (1 : Fin 4) ≠ 0 by decide, if_false, if_true]
  set s := τ * pos x.1 / l
  by_cases h : x.2 = 0
  · have a1 : ang ((x.1, x.2 + 1) : Sh l) = 0 := by unfold ang; rw [h, zero_add, pos_first, mul_zero]
    have a2 : ang x = π - π / l := by unfold ang; rw [h, pos_wall]; field_simp
    rw [a1, neg_zero, R_zero, one_mul, mul_one, T_inv, neg_neg, if_pos h]
    have e : R (ang x) * R (k * pos x.1 + (π / l - k * l) / 2) = R (tilt k x) * negOne := by
      rw [hπ, ← R_add, ← R_add, a2]; congr 1; unfold tilt; ring
    calc R (-ang x) * T (-s) * R (ang x) * R (k * pos x.1 + (π / l - k * l) / 2) * T s = R (-ang x) * T (-s) * (R (ang x) * R (k * pos x.1 + (π / l - k * l) / 2)) * T s := by group
      _ = R (-ang x) * T (-s) * R (tilt k x) * (negOne * T s) := by rw [e]; group
      _ = _ := by rw [negOne_comm]; group
  · have a1 : ang ((x.1, x.2 + 1) : Sh l) = ang x + π / l := by unfold ang; rw [pos_next h]; ring
    rw [a1, mul_inv_rev, mul_inv_rev, T_inv, R_inv, R_inv, neg_neg, neg_neg, if_neg h]
    have e : R (ang x) * R (k * pos x.1 + (π / l - k * l) / 2) * R (-(ang x + π / l)) = R (tilt k x) := by
      rw [← R_add, ← R_add]; congr 1; unfold tilt; ring
    rw [← e]; group

/-- The cost between two links that share what stands to the left and to the right. -/
lemma share_cost (A X Y B : G) : c0 (A * X * B * (A * Y * B)⁻¹) = c0 (X * Y⁻¹) := by
  rw [show A * X * B * (A * Y * B)⁻¹ = A * (X * Y⁻¹ * A⁻¹) by group, c0_cyc, show X * Y⁻¹ * A⁻¹ * A = X * Y⁻¹ by group]

/-! ## The way as a function of the distance -/

/-- How far the closing link has turned at the distance `s` from the middle. -/
def tau (l s : ℕ) : ℝ := π / 2 * ((min s l : ℕ) : ℝ) / l

/-- How much flux is left there. -/
def kap (l s : ℕ) : ℝ := π / (l : ℝ) ^ 2 * (1 - ((s - l : ℕ) : ℝ) / l)

lemma way_ok (s : ℕ) : T (tau l s) * R ((π / l - kap l s * l) / 2) * (T (tau l s))⁻¹ = R (-((π / l - kap l s * l) / 2)) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  rcases le_total s l with h | h
  · have e : (π / l - kap l s * l) / 2 = 0 := by unfold kap; rw [Nat.sub_eq_zero_of_le h]; field_simp; simp
    rw [e, neg_zero, R_zero, mul_one, mul_inv_cancel]
  · have e : T (tau l s) = GlugRest.J := by unfold tau T GlugRest.J; rw [min_eq_right h]; congr 1; field_simp
    rw [e]; exact J_rev _

lemma kap_mem {s : ℕ} (h : s ≤ 2 * l) : 0 ≤ kap l s ∧ kap l s ≤ π / (l : ℝ) ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have h1 : ((s - l : ℕ) : ℝ) ≤ l := by exact_mod_cast (by omega : s - l ≤ l)
  have h2 : ((s - l : ℕ) : ℝ) / l ≤ 1 := by rwa [div_le_one hl]
  have h3 : 0 ≤ ((s - l : ℕ) : ℝ) / l := by positivity
  have hp : 0 ≤ π / (l : ℝ) ^ 2 := by positivity
  unfold kap
  exact ⟨mul_nonneg hp (by linarith), mul_le_of_le_one_right hp (by linarith)⟩

lemma kap_end : kap l (2 * l) = 0 := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  unfold kap; rw [show 2 * l - l = l by omega, div_self hl]; ring

/-- Two distances that differ by at most one. -/
def near1 (s s' : ℕ) : Prop := s ≤ s' + 1 ∧ s' ≤ s + 1

lemma near_cases {s s' : ℕ} (h : near1 s s') : (s ≤ l ∧ s' ≤ l) ∨ (l ≤ s ∧ l ≤ s') := by obtain ⟨h1, h2⟩ := h; omega

/-- **A step moves the links along the first side little.** -/
theorem step_zero {s s' : ℕ} (h : near1 s s') (x : Sh l) :
    1 - c0 (sheetE (tau l s) (kap l s) 0 x * (sheetE (tau l s') (kap l s') 0 x)⁻¹) ≤ π ^ 2 / 8 / (l : ℝ) ^ 4 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  rw [sheetE_zero, sheetE_zero, share_cost]
  refine (T_cost _ _).trans ?_
  have hd : |((min s l : ℕ) : ℝ) - ((min s' l : ℕ) : ℝ)| ≤ 1 := by
    obtain ⟨h1, h2⟩ := h
    have a1 : min s l ≤ min s' l + 1 := by omega
    have a2 : min s' l ≤ min s l + 1 := by omega
    rw [abs_le]; constructor
    · have : ((min s' l : ℕ) : ℝ) ≤ ((min s l : ℕ) : ℝ) + 1 := by exact_mod_cast a2
      linarith
    · have : ((min s l : ℕ) : ℝ) ≤ ((min s' l : ℕ) : ℝ) + 1 := by exact_mod_cast a1
      linarith
  have e : tau l s / l - tau l s' / l = π / (2 * (l : ℝ) ^ 2) * (((min s l : ℕ) : ℝ) - ((min s' l : ℕ) : ℝ)) := by unfold tau; field_simp
  rw [e, mul_pow]
  have h1 : (((min s l : ℕ) : ℝ) - ((min s' l : ℕ) : ℝ)) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd
  have h2 : (π / (2 * (l : ℝ) ^ 2)) ^ 2 / 2 = π ^ 2 / 8 / (l : ℝ) ^ 4 := by field_simp; norm_num
  rw [← h2]
  have hp : 0 ≤ (π / (2 * (l : ℝ) ^ 2)) ^ 2 := sq_nonneg _
  nlinarith

/-- **And those along the second side.** -/
theorem step_one {s s' : ℕ} (h : near1 s s') (x : Sh l) :
    1 - c0 (sheetE (tau l s) (kap l s) 1 x * (sheetE (tau l s') (kap l s') 1 x)⁻¹) ≤ π ^ 4 / 32 / (l : ℝ) ^ 4 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have q0 := pos_nonneg x.1
  have q1 := pos_le x.1
  set q := pos x.1 with hq
  rw [sheetE_one, sheetE_one, share_cost]
  rcases near_cases (l := l) h with ⟨a, b⟩ | ⟨a, b⟩
  · -- the closing link turns, the flux stands
    have k1 : kap l s = π / (l : ℝ) ^ 2 := by unfold kap; rw [Nat.sub_eq_zero_of_le a]; simp
    have k2 : kap l s' = π / (l : ℝ) ^ 2 := by unfold kap; rw [Nat.sub_eq_zero_of_le b]; simp
    rw [k1, k2]
    refine (cj_cost_axis _ _ _).trans ?_
    have ha : tilt (π / (l : ℝ) ^ 2) x = -(π / l * (1 - q / l)) := by unfold tilt; field_simp; ring
    have hd : |((s' : ℕ) : ℝ) - (s : ℝ)| ≤ 1 := by
      obtain ⟨h1, h2⟩ := h
      rw [abs_le]; constructor
      · have : (s : ℝ) ≤ (s' : ℝ) + 1 := by exact_mod_cast h1
        linarith
      · have : (s' : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h2
        linarith
    have e : (tau l s' * q / l - tau l s * q / l) * tilt (π / (l : ℝ) ^ 2) x = -(π ^ 2 / (2 * (l : ℝ) ^ 2) * ((s' : ℝ) - s) * (q / l * (1 - q / l))) := by
      rw [ha]; unfold tau; rw [min_eq_left a, min_eq_left b]; field_simp
    rw [e]
    have r0 : 0 ≤ q / l := by positivity
    have r1 : q / l ≤ 1 := by rw [div_le_one hl]; linarith
    have r2 : 0 ≤ q / l * (1 - q / l) := mul_nonneg r0 (by linarith)
    have r3 : q / l * (1 - q / l) ≤ 1 / 4 := by nlinarith [sq_nonneg (q / l - 1 / 2)]
    have h1 : ((s' : ℝ) - s) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd
    have h2 : (q / l * (1 - q / l)) ^ 2 ≤ 1 / 16 := by nlinarith
    have e2 : 2 * (-(π ^ 2 / (2 * (l : ℝ) ^ 2) * ((s' : ℝ) - s) * (q / l * (1 - q / l)))) ^ 2 = π ^ 4 / (2 * (l : ℝ) ^ 4) * (((s' : ℝ) - s) ^ 2 * (q / l * (1 - q / l)) ^ 2) := by field_simp
    rw [e2]
    have h3 : ((s' : ℝ) - s) ^ 2 * (q / l * (1 - q / l)) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg ((s' : ℝ) - s), sq_nonneg (q / l * (1 - q / l))]
    have h4 : π ^ 4 / 32 / (l : ℝ) ^ 4 = π ^ 4 / (2 * (l : ℝ) ^ 4) * (1 / 16) := by field_simp; norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · -- the flux drains, the closing link stands
    have t1 : tau l s = tau l s' := by unfold tau; rw [min_eq_right a, min_eq_right b]
    rw [t1]
    refine (cj_cost_turn _ _ _).trans ?_
    have hd : |((s' - l : ℕ) : ℝ) - ((s - l : ℕ) : ℝ)| ≤ 1 := by
      obtain ⟨h1, h2⟩ := h
      have a1 : s - l ≤ s' - l + 1 := by omega
      have a2 : s' - l ≤ s - l + 1 := by omega
      rw [abs_le]; constructor
      · have : ((s - l : ℕ) : ℝ) ≤ ((s' - l : ℕ) : ℝ) + 1 := by exact_mod_cast a1
        linarith
      · have : ((s' - l : ℕ) : ℝ) ≤ ((s - l : ℕ) : ℝ) + 1 := by exact_mod_cast a2
        linarith
    have e : tilt (kap l s) x - tilt (kap l s') x = π / (2 * (l : ℝ) ^ 2) * ((((s' - l : ℕ) : ℝ) - ((s - l : ℕ) : ℝ)) * (2 * q / l - 1)) := by unfold tilt kap; field_simp; ring
    rw [e, mul_pow, mul_pow]
    have r0 : 0 ≤ q / l := by positivity
    have r1 : q / l ≤ 1 := by rw [div_le_one hl]; linarith
    have h1 : (((s' - l : ℕ) : ℝ) - ((s - l : ℕ) : ℝ)) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd
    have h2 : (2 * q / l - 1) ^ 2 ≤ 1 := by rw [mul_div_assoc]; nlinarith
    have h3 : (((s' - l : ℕ) : ℝ) - ((s - l : ℕ) : ℝ)) ^ 2 * (2 * q / l - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (((s' - l : ℕ) : ℝ) - ((s - l : ℕ) : ℝ)), sq_nonneg (2 * q / l - 1)]
    have h4 : (π / (2 * (l : ℝ) ^ 2)) ^ 2 / 2 = π ^ 2 / 8 / (l : ℝ) ^ 4 := by field_simp; norm_num
    have h5 : π ^ 2 / 8 ≤ π ^ 4 / 32 := by
      have : 4 ≤ π ^ 2 := by nlinarith [pi_gt_three]
      nlinarith [sq_nonneg π]
    calc (π / (2 * (l : ℝ) ^ 2)) ^ 2 * ((((s' - l : ℕ) : ℝ) - ((s - l : ℕ) : ℝ)) ^ 2 * (2 * q / l - 1) ^ 2) / 2 ≤ (π / (2 * (l : ℝ) ^ 2)) ^ 2 * 1 / 2 := by
          have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (π / (2 * (l : ℝ) ^ 2))); linarith
      _ = π ^ 2 / 8 / (l : ℝ) ^ 4 := by rw [mul_one, h4]
      _ ≤ _ := div_le_div_of_nonneg_right h5 (by positivity)

end RH.ThickClog

end

#print axioms RH.ThickClog.sheetE_face
#print axioms RH.ThickClog.step_zero
#print axioms RH.ThickClog.step_one
