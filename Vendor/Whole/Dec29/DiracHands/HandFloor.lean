import Vendor.Whole.Dec29.DiracHands.HandLift
import Vendor.Whole.Dec29.DiracHands.ClogHand

/-!
# The charge floor in the signed frame: the cheapest clog's charge climbs to `2π²` and its defect of one hand goes to nothing

Tom, 2026-12-29: "carry the charge floor into the signed frame".

The tree's floor for the charge (`RH.ClogLimit.cut_charge`) is for the field read from a good cut of a cheapest field on the double of the
block, with no signs on its faces. This file carries it to the twisted torus, where the faces carry the twist.

* **`charge_gauge`**: the charge is unchanged by a change of gauge (`word_gauge`, `cross_gauge`: a way and the signed sum of the ways are
  carried by the gauge at their two ends, which agree because a way through all four directions ends where the first way does,
  `RH.ClogLimit.total`; the real part of a conjugate is the real part, `re_conj`).
* `circ`, `onc`: the field of the double read on the circle of `L` times from the cut, and the place of the circle below a place of the
  double. The double is periodic with period `L` in time (its deck has no sign there), so it is the field on the circle carried up
  (`circ_onc`) and each place of the circle is below two of the double (`onc_sum`).
* **`fld_gauge`**: the field read slice by slice from the cut (`RH.ClogLimit.fld`, `pth`, `bak`) is the field on the circle in the gauge of
  the links of time; **`cut_half`**: its charge is half the charge on the double.
* **`descend`**: every field with two crossed units at `0, 0` on the double is the lift of a field on the block (`RH.SharedLink.su2` is the
  inverse of `qt`; two fields with the same deck that agree on one block agree, `crossed_eq`). **`low_eq`**: moving the units to `0, 0`
  (`crossed_sh`, `en_sh`), the least cost on the double is `64 ·` the least price on the block.
* **`charge_floor`**: for every `ε > 0`, on every block from some size on, every cheapest clog `u` has `|chargeT u| ≥ 2π² − ε` and a hand
  whose defect is at most `ε`. Its lift costs the least on the double (`low_eq`), so it is calm (`RH.ClogLimit.calm`) and its cut has charge
  at least `16π² − ε'` (`cut_charge`); that charge is `charge(lift u)/2 = 8 · chargeT u` (`cut_half`, `lift_charge`); against the price
  `< π²` (`clog_ceiling`), Bogomolny's inequality with the ways' twists (`handsT_le`) leaves the defect at most `ε`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HandJoin

open Real Finset Quaternion StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.ClogLimit RH.Clog Filter

/-! ## The charge does not see a change of gauge -/

section gen

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A)

lemma word_gauge {g : A → Q} (hg : ∀ x, g x ≠ 0) (U : A → Fin 4 → Q) (x : A) (a b c d : Fin 4) :
    word e (ClogLimit.gauge e g U) x a b c d = g x * word e U x a b c d * (g (x + e a + e b + e c + e d))⁻¹ := by
  unfold word ClogLimit.gauge
  simp only [mul_assoc, inv_mul_cancel_left₀ (hg _)]

lemma cross_gauge {g : A → Q} (hg : ∀ x, g x ≠ 0) (U : A → Fin 4 → Q) (x : A) :
    cross e (ClogLimit.gauge e g U) x = g x * cross e U x * (g (x + e 0 + e 1 + e 2 + e 3))⁻¹ := by
  unfold cross
  have h : ∀ a b c d, lc a b c d • word e (ClogLimit.gauge e g U) x a b c d =
      g x * (lc a b c d • word e U x a b c d) * (g (x + e 0 + e 1 + e 2 + e 3))⁻¹ := by
    intro a b c d
    by_cases hl : lc a b c d = 0
    · simp [hl]
    · have ht : x + e a + e b + e c + e d = x + e 0 + e 1 + e 2 + e 3 := by
        calc x + e a + e b + e c + e d = x + (e a + e b + e c + e d) := by abel
          _ = x + (e 0 + e 1 + e 2 + e 3) := by rw [total e hl]
          _ = _ := by abel
      rw [word_gauge e hg, ht, mul_smul_comm, smul_mul_assoc]
  simp only [h]
  unfold S4
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- **The charge does not see a change of gauge.** -/
theorem charge_gauge [Fintype A] {g : A → Q} (hg : ∀ x, g x ≠ 0) (U : A → Fin 4 → Q) : charge e (ClogLimit.gauge e g U) = charge e U := by
  unfold charge
  refine sum_congr rfl fun x _ => ?_
  have hw : way e (ClogLimit.gauge e g U) x = g x * way e U x * (g (x + e 0 + e 1 + e 2 + e 3))⁻¹ := word_gauge e hg U x 0 1 2 3
  rw [hw, cross_gauge e hg, mul_inv_rev, mul_inv_rev, inv_inv]
  have : g (x + e 0 + e 1 + e 2 + e 3) * ((way e U x)⁻¹ * (g x)⁻¹) * (g x * cross e U x * (g (x + e 0 + e 1 + e 2 + e 3))⁻¹) =
      g (x + e 0 + e 1 + e 2 + e 3) * ((way e U x)⁻¹ * cross e U x) * (g (x + e 0 + e 1 + e 2 + e 3))⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left₀ (hg x)]
  rw [this, re_conj (hg _)]

variable {B : Type*} [AddCommGroup B] (e' : Fin 4 → B) (φ : A → B) (hφ : ∀ x μ, φ (x + e μ) = φ x + e' μ)
include hφ

lemma word_pull (V : B → Fin 4 → Q) (x : A) (a b c d : Fin 4) : word e (fun y => V (φ y)) x a b c d = word e' V (φ x) a b c d := by
  unfold word; simp only [hφ]

lemma cross_pull (V : B → Fin 4 → Q) (x : A) : cross e (fun y => V (φ y)) x = cross e' V (φ x) := by
  unfold cross; simp only [word_pull e e' φ hφ]

lemma way_pull (V : B → Fin 4 → Q) (x : A) : way e (fun y => V (φ y)) x = way e' V (φ x) := word_pull e e' φ hφ V x 0 1 2 3

end gen

/-! ## The field read from the cut is the double on a circle of `L` times, in another gauge -/

section cut

variable {L : ℕ} [NeZero L] {w w' : ZMod L} {U : Site (2 * L) → Fin 4 → Q}

/-- The field of the double on the circle of `L` times from the cut. -/
def circ (U : Site (2 * L) → Fin 4 → Q) (t₀ : ZMod (2 * L)) : (Fin 3 → ZMod (2 * L)) × ZMod L → Fin 4 → Q :=
  fun z μ => U (put z.1 (t₀ + (z.2.val : ZMod (2 * L)))) μ

/-- The place of the circle below a place of the double. -/
def onc (t₀ : ZMod (2 * L)) (y : Site (2 * L)) : (Fin 3 → ZMod (2 * L)) × ZMod L := (fun k => y k.castSucc, hf L (y (Fin.last 3) - t₀))

lemma onc_step (t₀ : ZMod (2 * L)) (y : Site (2 * L)) (μ : Fin 4) : onc t₀ (y + stp (2 * L) μ) = onc t₀ y + stT (st3 (2 * L)) L μ := by
  cases μ using Fin.lastCases with
  | last =>
    rw [stT_time]
    refine Prod.ext (funext fun k => ?_) ?_
    · have hk : k.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last k).ne
      simp [onc, stp, Pi.single_apply, hk]
    · simp only [onc, Pi.add_apply, stp, Pi.single_eq_same, Prod.snd_add]
      rw [show y (Fin.last 3) + 1 - t₀ = y (Fin.last 3) - t₀ + 1 by ring, map_add, map_one]
  | cast k =>
    rw [stT_space]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [onc, stp, st3, Pi.single_apply, Fin.castSucc_inj]
    · have hk : (3 : Fin 4) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
      simp [onc, stp, Pi.single_apply, hk]

lemma hf_two {z : ZMod (2 * L)} (h : hf L z = 0) : z = 0 ∨ z = (L : ZMod (2 * L)) := by
  rcases (hf_zero z).1 h with h0 | h1
  · left; rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero]
  · right; rw [← ZMod.natCast_zmod_val z, h1]

/-- **The double is the field on the circle, carried up.** -/
lemma circ_onc (h : Crossed L w w' U) (t₀ : ZMod (2 * L)) : (fun y => circ U t₀ (onc t₀ y)) = U := by
  funext y μ
  set x : Fin 3 → ZMod (2 * L) := fun k => y k.castSucc
  set r : ℕ := (hf L (y (Fin.last 3) - t₀)).val
  have hy : put x (y (Fin.last 3)) = y := putE.right_inv y
  have hz : hf L (y (Fin.last 3) - t₀ - (r : ZMod (2 * L))) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  show U (put x (t₀ + (r : ZMod (2 * L)))) μ = U y μ
  rcases hf_two hz with h0 | h1
  · rw [show t₀ + (r : ZMod (2 * L)) = y (Fin.last 3) by linear_combination -h0, hy]
  · conv_rhs => rw [← hy, show y (Fin.last 3) = t₀ + (r : ZMod (2 * L)) + (L : ZMod (2 * L)) by linear_combination h1]
    rw [put_time L x (t₀ + (r : ZMod (2 * L))), h.deck, dk_no h (fun a => absurd a.1 (by decide)) (fun a => absurd a.1 (by decide)), one_smul]

/-- Each place of the circle is below two places of the double. -/
lemma onc_sum (t₀ : ZMod (2 * L)) (F : (Fin 3 → ZMod (2 * L)) × ZMod L → ℝ) : ∑ y, F (onc t₀ y) = 2 * ∑ z, F z := by
  rw [put_sum, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e1 : ∀ t, F (onc t₀ (put x t)) = F (x, hf L (t - t₀)) := fun t => by
    congr 1; refine Prod.ext (funext fun k => put_space x t k) ?_; show hf L (put x t (Fin.last 3) - t₀) = _; rw [put_last]
  simp only [e1]
  rw [half_circle (g := fun t => F (x, hf L (t - t₀))) (fun t => by rw [show t + (L : ZMod (2 * L)) - t₀ = t - t₀ + (L : ZMod (2 * L)) by ring, hf_half]) t₀]
  congr 1
  rw [← sum_val fun i => F (x, hf L (t₀ + (i : ZMod (2 * L)) - t₀))]
  refine sum_congr rfl fun τ _ => ?_
  rw [add_sub_cancel_left, map_natCast, ZMod.natCast_zmod_val]

/-- **The field read from the cut is the field on the circle, in the gauge of the links of time.** -/
theorem fld_gauge (h : Crossed L w w' U) (t₀ : ZMod (2 * L)) :
    fld (pth U t₀) (bak U t₀ L) = ClogLimit.gauge (stT (st3 (2 * L)) L) (fun z => bak U t₀ z.2.val z.1) (circ U t₀) := by
  funext z μ
  obtain ⟨x, τ⟩ := z
  have nb : ∀ n y, bak U t₀ n y ≠ 0 := fun n y => ne_of_unit (bak_unit h t₀ n y)
  have e1 : bak U t₀ (τ.val + 1) x = bak U t₀ τ.val x * U (put x (t₀ + (τ.val : ZMod (2 * L)))) (Fin.last 3) := by
    unfold bak; rw [run_last, put_time]
  cases μ using Fin.lastCases with
  | cast k =>
    rw [fld_space]
    unfold ClogLimit.gauge
    simp only [stT_space, Prod.mk_add_mk, add_zero]
    rfl
  | last =>
    rw [fld_time]
    unfold ClogLimit.gauge circ
    simp only [stT_time, Prod.mk_add_mk, add_zero]
    split_ifs with hτ
    · have hv := val_last hτ
      rw [hv] at e1
      rw [hτ, ZMod.val_zero, e1]
      have b0 : bak U t₀ 0 x = 1 := by unfold bak run; rfl
      rw [b0, inv_one, mul_one]
    · rw [val_next hτ, e1, mul_inv_cancel₀ (mul_ne_zero (nb _ _) (ne_of_unit (h.unit _ _)))]

/-- **The charge read from the cut is half the charge on the double.** -/
theorem cut_half (h : Crossed L w w' U) (t₀ : ZMod (2 * L)) :
    charge (stT (st3 (2 * L)) L) (fld (pth U t₀) (bak U t₀ L)) = charge (stp (2 * L)) U / 2 := by
  have e1 : charge (stp (2 * L)) U = 2 * charge (stT (st3 (2 * L)) L) (circ U t₀) := by
    have e2 : charge (stp (2 * L)) (fun y => circ U t₀ (onc t₀ y)) =
        ∑ y, ((way (stT (st3 (2 * L)) L) (circ U t₀) (onc t₀ y))⁻¹ * cross (stT (st3 (2 * L)) L) (circ U t₀) (onc t₀ y)).re := by
      unfold charge
      refine sum_congr rfl fun y _ => ?_
      rw [way_pull (stp (2 * L)) (stT (st3 (2 * L)) L) (onc t₀) (onc_step t₀), cross_pull (stp (2 * L)) (stT (st3 (2 * L)) L) (onc t₀) (onc_step t₀)]
    rw [circ_onc h t₀] at e2
    rw [e2, onc_sum t₀ fun z => ((way (stT (st3 (2 * L)) L) (circ U t₀) z)⁻¹ * cross (stT (st3 (2 * L)) L) (circ U t₀) z).re]
    rfl
  rw [fld_gauge h t₀, charge_gauge _ (fun z => ne_of_unit (bak_unit h t₀ _ _)), e1]
  ring

end cut

/-! ## Every field with two crossed units comes from the block -/

section descend

variable {L : ℕ} [NeZero L]

/-- A place of the block, put on the double. -/
def up (y : LatticeSite L) : Site (2 * L) := fun i => ((y i).val : ZMod (2 * L))

lemma dn_up (y : LatticeSite L) : dn (up y) = y := by
  funext i; show hf L ((y i).val : ZMod (2 * L)) = y i; rw [map_natCast, ZMod.natCast_zmod_val]

lemma split_val (z : ZMod (2 * L)) : (((hf L z).val : ℕ) : ZMod (2 * L)) + (((z.val / L) * L : ℕ) : ZMod (2 * L)) = z := by
  have e : hf L z = ((z.val : ℕ) : ZMod L) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  rw [e, ZMod.val_natCast, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]

lemma decomp (x : Site (2 * L)) : x = up (dn x) + ((x 0).val / L) • (L • stp (2 * L) 0) + ((x 1).val / L) • (L • stp (2 * L) 1) +
    ((x 2).val / L) • (L • stp (2 * L) 2) + ((x 3).val / L) • (L • stp (2 * L) 3) := by
  funext j
  simp only [smul_smul, Pi.add_apply, nstp]
  rcases RH.ThickClog.four j with rfl | rfl | rfl | rfl <;> simp only [up, dn, if_true, if_false, add_zero,
    show ((0 : Fin 4) = 1) = False by decide, show ((0 : Fin 4) = 2) = False by decide, show ((0 : Fin 4) = 3) = False by decide,
    show ((1 : Fin 4) = 0) = False by decide, show ((1 : Fin 4) = 2) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide, show ((2 : Fin 4) = 1) = False by decide, show ((2 : Fin 4) = 3) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide, show ((3 : Fin 4) = 2) = False by decide] <;>
    exact (split_val _).symm

variable {w w' : ZMod L}

lemma deck_nsmul {V W : Site (2 * L) → Fin 4 → Q} (hV : Crossed L w w' V) (hW : Crossed L w w' W) {x : Site (2 * L)}
    (hx : ∀ μ, V x μ = W x μ) (ν : Fin 4) (n : ℕ) : ∀ μ, V (x + n • (L • stp (2 * L) ν)) μ = W (x + n • (L • stp (2 * L) ν)) μ := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro μ
    rw [succ_nsmul, ← add_assoc, hV.deck, hW.deck, ih]

/-- **Two fields with the same deck that agree on one block agree.** -/
lemma crossed_eq {V W : Site (2 * L) → Fin 4 → Q} (hV : Crossed L w w' V) (hW : Crossed L w w' W) (h : ∀ y μ, V (up y) μ = W (up y) μ) :
    V = W := by
  funext x μ
  rw [decomp x]
  exact deck_nsmul hV hW (deck_nsmul hV hW (deck_nsmul hV hW (deck_nsmul hV hW (h (dn x)) 0 _) 1 _) 2 _) 3 _ μ

lemma su2_of_unit (q : Q) (hq : ‖q‖ = 1) : ∃ X : SUN 2, qt X = q := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imK ^ 2 + q.imJ ^ 2 = 1 := by have := nsq q; rw [hq] at this; linarith
  exact ⟨RH.SharedLink.su2 q.re q.imI q.imK q.imJ h, by ext <;> rfl⟩

/-- **Every field with two crossed units at `0, 0` is the lift of a field on the block.** -/
theorem descend {V : Site (2 * L) → Fin 4 → Q} (hV : Crossed L 0 0 V) : ∃ u : LatticeConfig 2 L, lift u = V := by
  have hu : ∀ (y : LatticeSite L) (μ : Fin 4), ∃ X : SUN 2, qt X = lsg (up y) μ • V (up y) μ := fun y μ =>
    su2_of_unit _ (by rw [norm_smul, Real.norm_eq_abs, lsg_abs, one_mul, hV.unit])
  choose u hu using hu
  refine ⟨u, crossed_eq (lift_crossed u) hV fun y μ => ?_⟩
  unfold lift
  rw [dn_up, hu, smul_smul, lsg_sq, one_smul]

/-- The field moved by `s`. -/
def sh (s : Site (2 * L)) (V : Site (2 * L) → Fin 4 → Q) : Site (2 * L) → Fin 4 → Q := fun x μ => V (x + s) μ

lemma en_sh (s : Site (2 * L)) (V : Site (2 * L) → Fin 4 → Q) : en (stp (2 * L)) (sh s V) = en (stp (2 * L)) V := by
  unfold en
  have h : ∀ x μ ν, curl (stp (2 * L)) (sh s V) μ ν x = curl (stp (2 * L)) V μ ν (x + s) := by
    intro x μ ν; unfold curl sh; rw [add_right_comm x (stp (2 * L) μ) s, add_right_comm x (stp (2 * L) ν) s]
  simp only [h]
  exact Equiv.sum_comp (Equiv.addRight s) (fun y => ∑ μ, ∑ ν, ‖curl (stp (2 * L)) V μ ν y‖ ^ 2)

/-- The move that takes the units to `0, 0`. -/
def shs (w w' : ZMod L) : Site (2 * L) := w.val • stp (2 * L) 1 + w'.val • stp (2 * L) 3

lemma crossed_sh {V : Site (2 * L) → Fin 4 → Q} (hV : Crossed L w w' V) : Crossed L 0 0 (sh (shs w w') V) where
  unit x μ := hV.unit _ _
  deck ν x μ := by
    show V (x + L • stp (2 * L) ν + shs w w') μ = dk 0 0 ν μ x • V (x + shs w w') μ
    rw [add_right_comm x (L • stp (2 * L) ν) (shs w w'), hV.deck]
    congr 1
    have s1 : hf L (shs w w' 1) = w := by
      simp only [shs, Pi.add_apply, nstp]; simp
    have s3 : hf L (shs w w' 3) = w' := by
      simp only [shs, Pi.add_apply, nstp]; simp
    have k1 : hf L ((x + shs w w') 1) = w ↔ hf L (x 1) = 0 := by rw [Pi.add_apply, map_add, s1, add_eq_right]
    have k3 : hf L ((x + shs w w') 3) = w' ↔ hf L (x 3) = 0 := by rw [Pi.add_apply, map_add, s3, add_eq_right]
    unfold dk
    refine sgn_congr ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
      · exact Or.inl ⟨rfl, rfl, k1.1 h⟩
      · exact Or.inr ⟨rfl, rfl, k3.1 h⟩
    · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
      · exact Or.inl ⟨rfl, rfl, k1.2 h⟩
      · exact Or.inr ⟨rfl, rfl, k3.2 h⟩

/-- **The least cost on the double is `64 ·` the least price on the block.** -/
theorem low_eq : low L = 64 * leastClog L := by
  obtain ⟨u, hu⟩ := exists_cheapest (L := L)
  refine le_antisymm ((low_lift u).trans_eq (by rw [hu])) ?_
  refine le_csInf ⟨_, lift u, ⟨0, 0, lift_crossed u⟩, rfl⟩ ?_
  rintro _ ⟨V, ⟨w, w', hV⟩, rfl⟩
  obtain ⟨v, hv⟩ := descend (crossed_sh hV)
  show 64 * leastClog L ≤ en (stp (2 * L)) V
  rw [← en_sh (shs w w') V, ← hv, lift_en]
  exact mul_le_mul_of_nonneg_left (leastClog_le v) (by norm_num)

end descend

/-! ## The floor -/

/-- **The cheapest clog's charge, read with the ways' twists, climbs to `2π²`, and its defect of one hand goes to nothing.** -/
theorem charge_floor {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ u : LatticeConfig 2 L,
    twistedAction crossed u = leastClog L → 2 * π ^ 2 - ε ≤ |chargeT u| ∧ min (handT 1 u) (handT (-1) u) ≤ ε := by
  have hπ : 1 ≤ 64 * π ^ 2 := by nlinarith [pi_gt_three]
  have hS : ∀ (L : ℕ) [NeZero L], low L ≤ 64 * π ^ 2 := fun L _ => (low_lift (both L)).trans (by linarith [clog_ceiling (L := L)])
  obtain ⟨C, hC, L₁, _, hcalm⟩ := calm hπ hS fun L _ => ⟨lift (both L), 0, 0, lift_crossed _⟩
  set C' := max C 1 with hC'
  have t0 : Tendsto (fun L : ℕ => root4 C' L) atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => C' / (L : ℝ)) atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat C'
    have h2 := (Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0 |>.comp h1
    simpa [root4, Function.comp_def] using h2
  have K0 : 0 < |bigK (64 * π ^ 2) C'| / 4 + 1 := by positivity
  obtain ⟨L₂, h2⟩ := (eventually_atTop.1 (t0.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 1500) (8 * ε / (|bigK (64 * π ^ 2) C'| / 4 + 1)) by positivity))))
  refine ⟨max (max L₁ 2) L₂, fun L _ hL u hu => ?_⟩
  have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have r := h2 L ((le_max_right _ _).trans hL)
  have r1 := r.le.trans (min_le_left _ _)
  have r2 := r.le.trans (min_le_right _ _)
  rw [le_div_iff₀ K0] at r2
  have hlow : en (stp (2 * L)) (lift u) = low L := by rw [lift_en, hu, low_eq]
  have h4 := (hcalm L l1 (lift u) ⟨0, 0, lift_crossed u⟩ hlow).2
  obtain ⟨t₀, -, -, hq⟩ := cut_charge (lift_crossed u) l2 (S := 64 * π ^ 2) (C := C') (by positivity) (hlow.le.trans (hS L))
    (le_max_right _ _) (h4.trans (by gcongr; exact le_max_left _ _)) r1
  rw [cut_half (lift_crossed u), lift_charge, show 16 * chargeT u / 2 = 8 * chargeT u by ring, abs_mul,
    show |(8 : ℝ)| = 8 by norm_num] at hq
  have h6 : bigK (64 * π ^ 2) C' / 4 * root4 C' L ≤ 8 * ε := by
    have h7 : 0 ≤ root4 C' L := Real.sqrt_nonneg _
    calc _ ≤ (|bigK (64 * π ^ 2) C'| / 4 + 1) * root4 C' L := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (bigK (64 * π ^ 2) C')]) h7
      _ = root4 C' L * (|bigK (64 * π ^ 2) C'| / 4 + 1) := mul_comm _ _
      _ ≤ _ := r2
  have hc : 2 * π ^ 2 - ε ≤ |chargeT u| := by linarith
  refine ⟨hc, ?_⟩
  have hlc : leastClog L < π ^ 2 := (leastClog_le (both L)).trans_lt clog_ceiling
  have hen : enS (stp L) (twC L) u = 4 * leastClog L := by rw [enS_twisted, hu]
  rcases le_or_gt 0 (chargeT u) with hp | hn
  · have h8 := handsT_le u (σ := 1) (Or.inl rfl)
    rw [abs_of_nonneg hp] at hc
    rw [hen] at h8
    exact (min_le_left _ _).trans (by linarith)
  · have h8 := handsT_le u (σ := -1) (Or.inr rfl)
    rw [abs_of_neg hn] at hc
    rw [hen] at h8
    exact (min_le_right _ _).trans (by linarith)

end RH.HandJoin

end

#print axioms RH.HandJoin.charge_gauge
#print axioms RH.HandJoin.cut_half
#print axioms RH.HandJoin.descend
#print axioms RH.HandJoin.low_eq
#print axioms RH.HandJoin.charge_floor
