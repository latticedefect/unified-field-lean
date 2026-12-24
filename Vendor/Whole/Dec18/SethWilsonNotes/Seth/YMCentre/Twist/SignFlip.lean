import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Positivity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Basic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2

/-!
# Centre sign flips of SU(2) link configurations (`YMCentre/Twist/SignFlip.lean`)

[AUTHOR: Claude (CLAUDE-T12-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T12-A (ii), draft in `scratch/claude/t12/`. Helpers for `ElectricSectorRP`.

* `cs z = (−1)^z ∈ {1, −1} ⊂ SU(2)` is central, `cs (a + b) = cs a * cs b`, `(cs z)⁻¹ = cs z`.
* `flipConfig c U x μ = cs (c x μ) * U x μ`; **`plaquetteHolonomy_flipConfig`**: the plaquette is
  multiplied by `cs (δc)`, `δc = c x μ + c (x+μ) ν + c (x+ν) μ + c x ν`.
* **`integral_flipConfig`**: `flipConfig c` preserves `latticeHaar 2 L` (left Haar invariance).
* `sgnAction z = wsum + corr z`: a sign field `z` on plaquettes adds `Σ z.val · Re tr U_p`;
  `wilsonAction 2 L β = β · wsum`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist.ElectricRP

open StatementsV3 MeasureTheory YMIRBasin.ConcreteHaar

/-- `Re tr P` for `P ∈ SU(2)`. -/
def rtr (P : SUN 2) : ℝ := (Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re

/-- The centre sign `cs z = (−1)^z`. -/
def cs (z : ZMod 2) : SUN 2 := negOne ^ z.val

theorem val_one_two : (1 : ZMod 2).val = 1 := rfl

theorem one_add_one_two : (1 + 1 : ZMod 2) = 0 := by decide

theorem negOne_mul_self : negOne * negOne = 1 :=
  Subtype.ext (by rw [coe_mul_SUN, coe_negOne, coe_one_SUN, neg_mul_neg, one_mul])

theorem negOne_comm (A : SUN 2) : negOne * A = A * negOne :=
  Subtype.ext (by rw [coe_mul_SUN, coe_mul_SUN, coe_negOne, neg_one_mul, mul_neg_one])

theorem cs_zero : cs 0 = 1 := by rw [cs, ZMod.val_zero, pow_zero]

theorem cs_one : cs 1 = negOne := by rw [cs, val_one_two, pow_one]

theorem cs_add (a b : ZMod 2) : cs (a + b) = cs a * cs b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [add_zero, cs_zero, one_mul]
  · rw [zero_add, cs_zero, one_mul]
  · rw [add_zero, cs_zero, mul_one]
  · rw [one_add_one_two, cs_zero, cs_one, negOne_mul_self]

theorem cs_comm (z : ZMod 2) (A : SUN 2) : cs z * A = A * cs z := by
  rcases zmod2_cases z with rfl | rfl
  · rw [cs_zero, one_mul, mul_one]
  · rw [cs_one, negOne_comm]

theorem cs_inv (z : ZMod 2) : (cs z)⁻¹ = cs z := by
  rcases zmod2_cases z with rfl | rfl
  · rw [cs_zero, inv_one]
  · rw [cs_one]; exact inv_eq_of_mul_eq_one_right negOne_mul_self

theorem cs_mul_inv (z : ZMod 2) (A : SUN 2) : (cs z * A)⁻¹ = cs z * A⁻¹ := by
  rw [mul_inv_rev, cs_inv, cs_comm]

theorem cs_mul_cs_mul (p q : ZMod 2) (X Y : SUN 2) :
    cs p * X * (cs q * Y) = cs (p + q) * (X * Y) := by
  rw [cs_add]
  simp only [mul_assoc]
  rw [← mul_assoc X (cs q) Y, ← cs_comm q X, mul_assoc]

theorem rtr_cs_mul (z : ZMod 2) (P : SUN 2) : rtr (cs z * P) = (-1 : ℝ) ^ z.val * rtr P := by
  rcases zmod2_cases z with rfl | rfl
  · rw [cs_zero, one_mul, ZMod.val_zero, pow_zero, one_mul]
  · rw [cs_one, val_one_two, pow_one, neg_one_mul, rtr, rtr, coe_negOne_mul, Matrix.trace_neg,
      Complex.neg_re]

theorem neg_one_pow_val_add (p q : ZMod 2) :
    (-1 : ℝ) ^ (p + q).val = (-1 : ℝ) ^ p.val * (-1 : ℝ) ^ q.val := by
  rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl <;>
    simp only [add_zero, zero_add, one_add_one_two, ZMod.val_zero, val_one_two] <;> norm_num

/-- Multiply link `(x, μ)` by the centre sign `cs (c x μ)`. -/
def flipConfig {L : ℕ} (c : LatticeSite L → Fin 4 → ZMod 2) (U : LatticeConfig 2 L) :
    LatticeConfig 2 L :=
  fun x μ => cs (c x μ) * U x μ

/-- The coboundary of a link field on the oriented plaquette `(x; μ, ν)`. -/
def cobd {L : ℕ} (c : LatticeSite L → Fin 4 → ZMod 2) (x : LatticeSite L) (μ ν : Fin 4) :
    ZMod 2 :=
  c x μ + c (latticeShift x μ) ν + c (latticeShift x ν) μ + c x ν

theorem plaquetteHolonomy_flipConfig {L : ℕ} (c : LatticeSite L → Fin 4 → ZMod 2)
    (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) :
    plaquetteHolonomy (flipConfig c U) x μ ν = cs (cobd c x μ ν) * plaquetteHolonomy U x μ ν := by
  simp only [plaquetteHolonomy, flipConfig, cobd]
  rw [cs_mul_inv, cs_mul_inv, cs_mul_cs_mul, cs_mul_cs_mul, cs_mul_cs_mul]

theorem rtr_plaq_flip {L : ℕ} (c : LatticeSite L → Fin 4 → ZMod 2) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (μ ν : Fin 4) :
    rtr (plaquetteHolonomy (flipConfig c U) x μ ν) =
      (-1 : ℝ) ^ (cobd c x μ ν).val * rtr (plaquetteHolonomy U x μ ν) := by
  rw [plaquetteHolonomy_flipConfig, rtr_cs_mul]

theorem measurePreserving_flipConfig (L : ℕ) [NeZero L] (c : LatticeSite L → Fin 4 → ZMod 2) :
    MeasurePreserving (flipConfig c) (latticeHaar 2 L) (latticeHaar 2 L) := by
  have h := measurePreserving_pi (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2)
    (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2)
    (f := fun x (V : Fin 4 → SUN 2) μ => cs (c x μ) * V μ)
    (fun x => measurePreserving_pi (fun _ : Fin 4 => sunHaar 2) (fun _ : Fin 4 => sunHaar 2)
      (f := fun μ (g : SUN 2) => cs (c x μ) * g)
      (fun μ => measurePreserving_mul_left (sunHaar 2) (cs (c x μ))))
  exact h

/-- **Centre change of variables**: `∫ g ∘ flipConfig c = ∫ g` for continuous `g`. -/
theorem integral_flipConfig (L : ℕ) [NeZero L] (c : LatticeSite L → Fin 4 → ZMod 2)
    (g : LatticeConfig 2 L → ℝ) (hg : Continuous g) :
    ∫ U, g (flipConfig c U) ∂(latticeHaar 2 L) = ∫ U, g U ∂(latticeHaar 2 L) := by
  have hΦ := measurePreserving_flipConfig L c
  rw [← integral_map hΦ.measurable.aemeasurable (by rw [hΦ.map_eq]; exact hg.aestronglyMeasurable),
    hΦ.map_eq]

theorem continuous_rtr_plaq {L : ℕ} (x : LatticeSite L) (μ ν : Fin 4) :
    Continuous fun U : LatticeConfig 2 L => rtr (plaquetteHolonomy U x μ ν) :=
  Complex.continuous_re.comp
    ((continuous_subtype_val.comp (plaquetteHolonomy_continuous x μ ν)).matrix_trace)

/-- Untwisted SU(2) Wilson sum `Σ_x Σ_{μ<ν} (1 − Re tr U_p / 2)`. -/
def wsum {L : ℕ} [NeZero L] (U : LatticeConfig 2 L) : ℝ :=
  ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
    (1 - rtr (plaquetteHolonomy U x μ ν) / 2)

/-- Sign-field correction `Σ_x Σ_{μ<ν} z.val · Re tr U_p`. -/
def corr {L : ℕ} [NeZero L] (z : LatticeSite L → Fin 4 → Fin 4 → ZMod 2) (U : LatticeConfig 2 L) : ℝ :=
  ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
    ((z x μ ν).val : ℝ) * rtr (plaquetteHolonomy U x μ ν)

/-- Centre-twisted SU(2) plaquette action with sign field `z` (β-free). -/
def sgnAction {L : ℕ} [NeZero L] (z : LatticeSite L → Fin 4 → Fin 4 → ZMod 2) (U : LatticeConfig 2 L) : ℝ :=
  ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
    (1 - (-1 : ℝ) ^ (z x μ ν).val * (rtr (plaquetteHolonomy U x μ ν) / 2))

theorem sign_term (b : ZMod 2) (r : ℝ) :
    1 - (-1 : ℝ) ^ b.val * (r / 2) = (1 - r / 2) + (b.val : ℝ) * r := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · rw [val_one_two]; push_cast; ring

theorem sgnAction_eq {L : ℕ} [NeZero L] (z : LatticeSite L → Fin 4 → Fin 4 → ZMod 2) (U : LatticeConfig 2 L) :
    sgnAction z U = wsum U + corr z U := by
  simp only [sgnAction, wsum, corr, sign_term, Finset.sum_add_distrib]

theorem wilsonAction_two_eq {L : ℕ} [NeZero L] (β : ℝ) (U : LatticeConfig 2 L) :
    wilsonAction 2 L β U = β * wsum U := by
  simp only [wilsonAction, localWilsonDensity, wsum, rtr, Nat.cast_ofNat]

theorem corr_congr {L : ℕ} [NeZero L] {z z' : LatticeSite L → Fin 4 → Fin 4 → ZMod 2}
    (h : ∀ x μ ν, μ < ν → z x μ ν = z' x μ ν) (U : LatticeConfig 2 L) : corr z U = corr z' U := by
  unfold corr
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν hν => ?_
  rw [h x μ ν (Finset.mem_filter.mp hν).2]

theorem continuous_corr {L : ℕ} [NeZero L] (z : LatticeSite L → Fin 4 → Fin 4 → ZMod 2) :
    Continuous (corr (L := L) z) := by
  unfold corr
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ =>
    continuous_finsetSum _ fun ν _ => continuous_const.mul (continuous_rtr_plaq x μ ν)

end YMCentre.Twist.ElectricRP
