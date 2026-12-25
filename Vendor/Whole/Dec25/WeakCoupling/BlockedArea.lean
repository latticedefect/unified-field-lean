import Vendor.Whole.Dec25.WeakCoupling.SignedTorus
import Vendor.Whole.Dec25.WeakCoupling.BlockGap
import Vendor.Whole.Dec25.ToricCode.OddSheets
import Vendor.Whole.Dec25.ToricCode.PublicDeletion

/-!
# The blocked theory confines: the flux costs area, from Wilson's weight at every coupling

**This is the 4D lattice theory with the blocked weight, not Wilson's theory at the coupling `β`.**

* **`torusS_deficit_area`**: for any plaquette weight with values in `[c, 1]` and `576 (1 - c) ≤ ½`, on every side `L`, a wrapped plane of signs takes at
  most the share `L² (576 (1 - c))^{L²}` of the partition function.
* `torusS_renorm`: dividing the weight by its maximum divides `torusS` by a constant that does not see the signs, so the share is that of the weight itself.
* **`blocked_flux_area`**: for every `β ≥ 0` and every `0 < x < 1` there is a number of block steps from which on, for every side, plane and place, the share is
  at most `x^{L²}`: an area law for the electric flux, with a tension as large as one likes.

Used by name: `deletion_deficit_le` (`ToricCode/PublicDeletion.lean`), `exists_oddSheetOf_subset`, `sum_oddSheetsOf_plane_le`
(`ToricCode/OddSheets.lean`), `mk_reaches` (`BlockFlow.lean`), `torusS` (`SignedTorus.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox RH.CubeGlue RH.ToricCode
open YMCentre.Twist.ElectricRP (cs cs_zero flipConfig integral_flipConfig)

/-- `torusS` as one product over the faces. -/
theorem torusS_eq (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (w : Face L → ZMod 2) :
    torusS ω L w = ∫ U, ∏ p : Face L, ω.w (cs (w p) * hol U p) ∂latticeHaar 2 L := by
  unfold torusS partS
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [prodS, pow_one]
  exact (Fintype.prod_prod_type' (f := fun (x : LatticeSite L) (p : Plane) =>
    ω.w (cs (w (x, p)) * plaq4 (fun μ (x : LatticeSite L) => latticeShift x μ) U x p.1.1 p.1.2))).symm

theorem continuous_wface (ω : PlaqWeight 2) {L : ℕ} (z : ZMod 2) (p : Face L) :
    Continuous fun U : LatticeConfig 2 L => ω.w (cs z * hol U p) :=
  ω.cont.comp (continuous_const.mul (continuous_face p))

/-- **A wrapped plane of signs costs area**, for any plaquette weight close enough to a constant. -/
theorem torusS_deficit_area (ω : PlaqWeight 2) (h : (sheetBase : ℝ) * (1 - ω.c) ≤ 1 / 2) (L : ℕ) [NeZero L] (q : Pair) (a b : ZMod L) :
    torusW ω L - torusS ω L (planeSeam q a b) ≤ torusW ω L * ((L : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - ω.c)) ^ (L ^ 2)) := by
  rw [← torusS_zero, torusS_eq, torusS_eq]
  have hc1 : 0 ≤ 1 - ω.c := by linarith [ω.lo 1, ω.hi 1]
  have hm : ∀ (z : ZMod 2) (p : Face L), Measurable fun U : LatticeConfig 2 L => ω.w (cs z * hol U p) := fun z p =>
    (continuous_wface ω z p).measurable
  have key := deletion_deficit_le (latticeHaar 2 L) ω.c_pos.le (w := fun p U => ω.w (cs 0 * hol U p))
    (w' := fun p U => ω.w (cs (planeSeam q a b p) * hol U p)) (fun p => hm _ p) (fun p => hm _ p) (fun _ _ => ω.lo _) (fun _ _ => ω.lo _)
    (fun _ _ => ω.hi _) (fun _ _ => ω.hi _) (oddSheetsOf (planeSeam q a b)) fun S hS => by
      have hz : ∃ z : Link L → ZMod 2, UndoesW (planeSeam q a b) z S := by
        by_contra hn
        exact hS (exists_oddSheetOf_subset _ S hn)
      obtain ⟨z, hz⟩ := hz
      have hcont : Continuous fun U : LatticeConfig 2 L => ∏ p ∈ S, (ω.w (cs 0 * hol U p) - ω.c) :=
        continuous_finsetProd _ fun p _ => (continuous_wface ω 0 p).sub continuous_const
      rw [← integral_flipConfig L (fun x μ => z (x, μ)) _ hcont]
      refine integral_congr_ae (Eventually.of_forall fun U => Finset.prod_congr rfl fun p hp => ?_)
      rw [hol_flipConfig, hz p hp, cs_zero, one_mul]
  refine key.trans (mul_le_mul_of_nonneg_left (sum_oddSheetsOf_plane_le q a b hc1 h) ?_)
  exact integral_nonneg fun U => Finset.prod_nonneg fun p _ => (ω.w_pos _).le

/-! ## The weight divided by its maximum -/

/-- Dividing the weight by its maximum divides the partition function by a constant that does not see the signs. -/
theorem torusS_renorm (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (w : Face L → ZMod 2) :
    torusS (renorm ω) L w = (ω.w (exists_max ω).choose)⁻¹ ^ Fintype.card (Face L) * torusS ω L w := by
  rw [torusS_eq, torusS_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only []
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by
    show ω.w _ / ω.w (exists_max ω).choose = _
    rw [div_eq_inv_mul]

/-- **The same for a weight whose least value is at least `r` times its largest.** -/
theorem torusS_deficit_area_of_osc (ω : PlaqWeight 2) {r : ℝ} (hr : ∀ x y, r * ω.w y ≤ ω.w x) (h : (sheetBase : ℝ) * (1 - r) ≤ 1 / 2) (L : ℕ)
    [NeZero L] (q : Pair) (a b : ZMod L) :
    torusW ω L - torusS ω L (planeSeam q a b) ≤ torusW ω L * ((L : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - r)) ^ (L ^ 2)) := by
  have hM := ω.w_pos (exists_max ω).choose
  have hs : (0 : ℝ) < sheetBase := by norm_num [sheetBase]
  have hrc : r ≤ (renorm ω).c := (le_div_iff₀ hM).2 (hr _ _)
  have hc1 : 0 ≤ 1 - (renorm ω).c := by linarith [(renorm ω).lo 1, (renorm ω).hi 1]
  have hle : (sheetBase : ℝ) * (1 - (renorm ω).c) ≤ sheetBase * (1 - r) := mul_le_mul_of_nonneg_left (by linarith) hs.le
  have h1 := torusS_deficit_area (renorm ω) (hle.trans h) L q a b
  rw [← torusS_zero, torusS_renorm, torusS_renorm, torusS_zero, ← mul_sub, mul_assoc] at h1
  refine (le_of_mul_le_mul_left h1 (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (torusW_pos ω L).le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hs.le hc1) hle _) (by positivity)

/-! ## From every coupling -/

/-- **The blocked theory has an area law for the flux, from Wilson's weight at every coupling.** For every `β ≥ 0` and `0 < x < 1` there is a number of
block steps from which on, on every side `L` and for every wrapped plane, the signs take at most the share `x^{L²}` of the partition function. -/
theorem blocked_flux_area {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L] (q : Pair) (a b : ZMod L),
      torusW (mkIter k (wilson 2 hβ)) L - torusS (mkIter k (wilson 2 hβ)) L (planeSeam q a b) ≤ torusW (mkIter k (wilson 2 hβ)) L * x ^ (L ^ 2) := by
  have hs : (0 : ℝ) < sheetBase := by norm_num [sheetBase]
  have hr : 1 - x / (2 * (sheetBase : ℝ)) < 1 := by
    have : 0 < x / (2 * (sheetBase : ℝ)) := by positivity
    linarith
  obtain ⟨k₀, hk₀⟩ := mk_reaches hβ hr
  refine ⟨k₀, fun k hk L _ q a b => ?_⟩
  have e : (sheetBase : ℝ) * (1 - (1 - x / (2 * sheetBase))) = x / 2 := by field_simp; ring
  have h := torusS_deficit_area_of_osc (mkIter k (wilson 2 hβ)) (hk₀ k hk) (by rw [e]; linarith) L q a b
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (torusW_pos _ L).le)
  have h2 : (L : ℝ) ^ 2 ≤ 2 ^ (L ^ 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := L ^ 2)).le
  calc (L : ℝ) ^ 2 * (x / 2) ^ (L ^ 2) ≤ 2 ^ (L ^ 2) * (x / 2) ^ (L ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = x ^ (L ^ 2) := by rw [← mul_pow]; congr 1; ring

end RH.WeakCoupling

#print axioms RH.WeakCoupling.torusS_deficit_area
#print axioms RH.WeakCoupling.torusS_deficit_area_of_osc
#print axioms RH.WeakCoupling.blocked_flux_area
