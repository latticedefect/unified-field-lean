import Vendor.Whole.Dec25.WeakCoupling.SignedBlock
import Vendor.Whole.Dec25.WeakCoupling.TorusBlock
import Vendor.Whole.Dec25.ToricCode.TwistDeletion

/-!
# A wrapped plane of signs goes through the block step to a wrapped plane of signs

`torusS ω L w` is the partition function of `(ℤ/L)⁴` with the weight `ω` and the faces of the word `w` multiplied by `-1`; for Wilson's weight it is
`RH.ToricCode.wordZ w β` (`torusS_wilson`).

* `torusS_planeSeam`: the place of a wrapped plane `planeSeam q a b` does not matter, for every weight (for Wilson's weight:
  `RH.ToricCode.wordZ_planeSeam`).
* `coarse_plane`: the signs of the plane `q` at the origin of the side `2m` become the signs of the plane `q` at the origin of the side `m`.
* **`torusS_le_mkStep`**: `torusS ω (2m) (planeSeam q a b) ≤ torusS (mkStep ω) m (planeSeam q a' b')`, for every weight, plane and place.
* **`wordZ_le_mkIter`**: at every `β ≥ 0`, `wordZ (planeSeam q a b) β` on the side `2^k m` is at most the partition function, with the same plane of signs, of
  the `k` times blocked weight on the side `m`.

With `wilson_le_mkIter` this bounds the partition function from above with the plane and without it. The weight of the electric flux is
`(1 - wordZ/Z)/2`, a ratio, and two upper bounds do not bound a ratio. **No area law is proved here**, for the blocked weight or for Wilson's.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox RH.CubeGlue RH.ToricCode
open YMCentre.Twist.ElectricRP (cs cobd)

/-- The partition function of `(ℤ/L)⁴` with the weight `ω`, the faces of the word `w` multiplied by `-1`. -/
def torusS (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (w : Face L → ZMod 2) : ℝ :=
  partS ω (fun μ (x : LatticeSite L) => latticeShift x μ) (fun _ _ => 1) fun x p => w (x, p)

theorem torusS_zero (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : torusS ω L (fun _ => 0) = torusW ω L := partS_zero ω _ _

/-- **For Wilson's weight it is the partition function of the word.** -/
theorem torusS_wilson {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (w : Face L → ZMod 2) : torusS (wilson 2 hβ) L w = wordZ w β := by
  unfold torusS partS wordZ
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [prodS]
  rw [← Fintype.prod_prod_type' (f := fun (x : LatticeSite L) (p : Plane) => (wilson 2 hβ).w
    (cs (w (x, p)) * plaq4 (fun μ (x : LatticeSite L) => latticeShift x μ) U x p.1.1 p.1.2) ^ 1), ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp : ∀ g : SUN 2, (wilson 2 hβ).w g = Real.exp (-β) * YMCentre.Toy2D.plaqWeight β g := fun g => by
    show Real.exp (-(β * RH.TransferOperator.plaq 2 g)) = _
    rw [YMCentre.Toy2D.plaqWeight, ← Real.exp_add]
    congr 1
    have : RH.TransferOperator.plaq 2 g = 1 - YMCentre.Compactified.halfReTr g := by
      unfold RH.TransferOperator.plaq YMCentre.Compactified.halfReTr; norm_num
    rw [this]; ring
  rw [pow_one, hp]
  rfl

/-! ## The place of the plane does not matter -/

section place

variable (m : ℕ) [NeZero m]

/-- On the doubled lattice, with any exponents: signs of the fine torus that differ by signs on its links. -/
theorem partS_fine_eq [NeZero (2 * m)] (ω : PlaqWeight 2) (θ : Dbl (LatticeSite m) → Plane → ℕ) {w w' : Face (2 * m) → ZMod 2}
    (z : LatticeSite (2 * m) → Fin 4 → ZMod 2) (h : ∀ p, cobd z p.1 p.2.1.1 p.2.1.2 = w p - w' p) :
    partS ω (dstep (shiftP m)) θ (fun x p => w (fineSite m x, p)) = partS ω (dstep (shiftP m)) θ fun x p => w' (fineSite m x, p) := by
  rw [← partS_cob ω (dstep (shiftP m)) θ (fun x p => w' (fineSite m x, p)) fun x μ => z (fineSite m x) μ]
  congr 1
  funext x p
  have h1 := h (fineSite m x, p)
  simp only [cobd] at h1
  simp only [cob, fineSite_step]
  rw [h1]; ring

/-- The place of a wrapped plane does not matter on the doubled lattice, with any exponents. -/
theorem partS_fine_plane [NeZero (2 * m)] (ω : PlaqWeight 2) (θ : Dbl (LatticeSite m) → Plane → ℕ) (q : Pair) (a b a' b' : ZMod (2 * m)) :
    partS ω (dstep (shiftP m)) θ (fun x p => planeSeam q a b (fineSite m x, p)) =
      partS ω (dstep (shiftP m)) θ fun x p => planeSeam q a' b' (fineSite m x, p) :=
  (zmod_eq_of_step (f := fun a => partS ω (dstep (shiftP m)) θ fun x p => planeSeam q a b (fineSite m x, p))
    (fun a => partS_fine_eq m ω θ _ (cobd_step_fst q a b)) a a').trans
  (zmod_eq_of_step (f := fun b => partS ω (dstep (shiftP m)) θ fun x p => planeSeam q a' b (fineSite m x, p))
    (fun b => partS_fine_eq m ω θ _ (cobd_step_snd q a' b)) b b')

end place

/-- **The place of a wrapped plane does not matter**, for every weight. -/
theorem torusS_planeSeam (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (q : Pair) (a b a' b' : ZMod L) :
    torusS ω L (planeSeam q a b) = torusS ω L (planeSeam q a' b') := by
  have key : ∀ {w w' : Face L → ZMod 2} (z : LatticeSite L → Fin 4 → ZMod 2), (∀ p, cobd z p.1 p.2.1.1 p.2.1.2 = w p - w' p) →
      torusS ω L w = torusS ω L w' := fun {w w'} z h => by
    unfold torusS
    rw [← partS_cob ω _ _ (fun x p => w' (x, p)) z]
    congr 1
    funext x p
    have h1 := h (x, p)
    simp only [cobd] at h1
    simp only [cob]
    rw [h1]; ring
  exact (zmod_eq_of_step (f := fun a => torusS ω L (planeSeam q a b)) (fun a => key _ (cobd_step_fst q a b)) a a').trans
    (zmod_eq_of_step (f := fun b => torusS ω L (planeSeam q a' b)) (fun b => key _ (cobd_step_snd q a' b)) b b')

/-! ## The corners as translations of the fine torus -/

section corners

variable (m : ℕ) [NeZero m]

theorem fineSite_opt (b : Bool) (μ : Fin 4) (x : Dbl (LatticeSite m)) (ρ : Fin 4) :
    fineSite m ((if b then dperm (shiftP m) μ else 1) x) ρ = fineSite m x ρ + if ρ = μ then (b.toNat : ZMod (2 * m)) else 0 := by
  cases b
  · simp
  · show fineSite m (dstep (shiftP m) μ x) ρ = _
    rw [fineSite_step]
    by_cases h : ρ = μ
    · subst h; simp [latticeShift]
    · simp [latticeShift, h]

theorem fineSite_corner (δ : Fin 4 → Bool) (x : Dbl (LatticeSite m)) (ρ : Fin 4) :
    fineSite m (corner (shiftP m) δ x) ρ = fineSite m x ρ + ((δ ρ).toNat : ZMod (2 * m)) := by
  unfold corner
  simp only [Equiv.Perm.mul_apply, fineSite_opt]
  fin_cases ρ <;> simp

/-- The plane at the origin, translated by a corner, is the plane at that corner. -/
theorem planeSeam_corner (δ : Fin 4 → Bool) (q : Pair) (x : Dbl (LatticeSite m)) (p : Plane) :
    planeSeam q (0 : ZMod (2 * m)) 0 (fineSite m ((corner (shiftP m) δ).symm x), p) =
      planeSeam q ((δ q.1.1).toNat : ZMod (2 * m)) ((δ q.1.2).toNat : ZMod (2 * m)) (fineSite m x, p) := by
  obtain ⟨x', rfl⟩ := (corner (shiftP m) δ).surjective x
  rw [Equiv.symm_apply_apply]
  simp only [planeSeam, fineSite_corner, add_eq_right]

theorem fineSite_zero_iff (x : Dbl (LatticeSite m)) (ρ : Fin 4) : fineSite m x ρ = 0 ↔ x.1 ρ = 0 ∧ x.2 ρ = false := by
  have b1 := ZMod.val_lt (x.1 ρ)
  have c1 := Bool.toNat_le (x.2 ρ)
  simp only [fineSite]
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h1 := Nat.eq_zero_of_dvd_of_lt h (by omega)
    refine ⟨(ZMod.val_eq_zero _).1 (by omega), ?_⟩
    have h2 : (x.2 ρ).toNat = 0 := by omega
    revert h2; cases x.2 ρ <;> simp
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- **The plane of signs at the origin of the side `2m` becomes the one at the origin of the side `m`.** -/
theorem coarse_plane (q : Pair) :
    coarse (fun (x : Dbl (LatticeSite m)) p => planeSeam q (0 : ZMod (2 * m)) 0 (fineSite m x, p)) = fun y p => planeSeam q (0 : ZMod m) 0 (y, p) := by
  funext y p
  simp only [coarse, planeSeam, fineSite_zero_iff]
  by_cases h : p = q
  · subst h
    simp [one1, two2]
  · simp [h]

end corners

/-! ## The torus -/

/-- **A wrapped plane of signs goes through the block step**: every weight, every plane, every place. -/
theorem torusS_le_mkStep (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (q : Pair) (a b : ZMod (2 * m)) (a' b' : ZMod m) :
    torusS ω (2 * m) (planeSeam q a b) ≤ torusS (mkStep ω) m (planeSeam q a' b') := by
  rw [torusS_planeSeam ω (2 * m) q a b 0 0, torusS_planeSeam (mkStep ω) m q a' b' 0 0]
  have h1 := partS_le_mkStep (shiftP m) ω (fun μ ν y => by
    show y + _ + _ = y + _ + _
    rw [add_right_comm]) (fun x p => planeSeam q (0 : ZMod (2 * m)) 0 (fineSite m x, p)) fun δ => by
      simp only [planeSeam_corner]
      exact partS_fine_plane m ω move q _ _ 0 0
  rw [coarse_plane] at h1
  have h2 := partS_equiv ω (dstep (shiftP m)) (fun μ (x : LatticeSite (2 * m)) => latticeShift x μ)
    (Equiv.ofBijective _ (fineSite_bij m)) (fun μ x => fineSite_step m μ x) (fun _ _ => 1) fun x p => planeSeam q (0 : ZMod (2 * m)) 0 (x, p)
  unfold torusS
  rw [← h2]
  exact h1

/-- **The plane of signs through `k` block steps.** -/
theorem torusS_le_mkIter (q : Pair) (k : ℕ) : ∀ (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 ^ k * m)] (a b : ZMod (2 ^ k * m)) (a' b' : ZMod m),
    torusS ω (2 ^ k * m) (planeSeam q a b) ≤ torusS (mkIter k ω) m (planeSeam q a' b') := by
  induction k with
  | zero =>
    intro ω m _ _
    have e : 2 ^ 0 * m = m := by simp
    revert ‹NeZero (2 ^ 0 * m)›
    rw [e]
    intro _ a b a' b'
    exact (torusS_planeSeam ω m q a b a' b').le
  | succ k ih =>
    intro ω m _ _
    have e : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    revert ‹NeZero (2 ^ (k + 1) * m)›
    rw [e]
    intro _ a b a' b'
    have : NeZero (2 ^ k * m) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne m)⟩
    exact (torusS_le_mkStep ω (2 ^ k * m) q a b 0 0).trans (ih (mkStep ω) m 0 0 a' b')

/-- **Wilson's theory with a wrapped plane of signs is at most the blocked theory with the same plane of signs**, at every `β ≥ 0`. -/
theorem wordZ_le_mkIter {β : ℝ} (hβ : 0 ≤ β) (q : Pair) (k m : ℕ) [NeZero m] [NeZero (2 ^ k * m)] (a b : ZMod (2 ^ k * m)) (a' b' : ZMod m) :
    wordZ (planeSeam q a b) β ≤ torusS (mkIter k (wilson 2 hβ)) m (planeSeam q a' b') := by
  rw [← torusS_wilson hβ]
  exact torusS_le_mkIter q k _ m a b a' b'

end RH.WeakCoupling

#print axioms RH.WeakCoupling.torusS_wilson
#print axioms RH.WeakCoupling.torusS_planeSeam
#print axioms RH.WeakCoupling.coarse_plane
#print axioms RH.WeakCoupling.torusS_le_mkStep
#print axioms RH.WeakCoupling.wordZ_le_mkIter
