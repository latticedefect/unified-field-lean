import Vendor.Whole.Dec25.WeakCoupling.SpaceDecimation
import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling

/-!
# The partition function of Wilson's theory is at most that of the blocked theory

`torusW ω L` is the partition function of the 4D lattice `(ℤ/L)⁴` with the weight `ω` on every plaquette; for Wilson's weight it is
`wilsonPartitionFunction 2 L β` (`torusW_wilson`).

* **`torusW_le_mkStep`**: `torusW ω (2m) ≤ torusW (mkStep ω) m`, for every weight and every `m ≥ 1`.
* **`wilson_le_mkIter`**: `wilsonPartitionFunction 2 (2^k m) β ≤ torusW (mkIter k (wilson 2 β)) m`, for every `β ≥ 0`, `k` and `m ≥ 1`.
* `freeEnergy_le_mkIter`: so `freeEnergy 2 β ≤ log (torusW (mkIter k (wilson 2 β)) m) / (2^k m)⁴`.

This is one side of the comparison, and it is about partition functions. It gives no bound of a gap: the gap is a second difference of
`log Z`, and an upper bound on each `log Z` does not bound it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox

/-- Relabelling the sites. -/
theorem partW_relabel {X Y : Type} [Fintype X] [Fintype Y] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) (shY : Fin 4 → Y → Y) (e : X ≃ Y)
    (h : ∀ μ x, e (sh μ x) = shY μ (e x)) : partW ω sh (fun _ _ => 1) = partW ω shY (fun _ _ => 1) := by
  have m : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN 2) e).symm (linkM Y) (linkM X) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar 2) e).symm _
  unfold partW
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN 2) e).symm)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show prodW ω sh (fun _ _ => 1) (fun x μ => V (e x) μ) = prodW ω shY (fun _ _ => 1) V
  refine Eq.trans (Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun p _ => ?_)
    (Equiv.prod_comp e fun y => ∏ p : Plane, ω.w (plaq4 shY V y p.1.1 p.1.2) ^ 1)
  simp only [plaq4, h]

/-- The partition function of `(ℤ/L)⁴` with the weight `ω` on every plaquette. -/
def torusW (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : ℝ :=
  partW ω (fun μ (x : LatticeSite L) => latticeShift x μ) fun _ _ => 1

theorem torusW_pos (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : 0 < torusW ω L := by
  unfold torusW partW
  exact (continuous_prodW ω _ _).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun U => (prodW_pos ω _ _ U).le) (x := 1) (prodW_pos ω _ _ 1).ne'

theorem torusW_wilson {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] : torusW (wilson 2 hβ) L = wilsonPartitionFunction 2 L β :=
  (partW_one_wilson _ hβ).trans (siteZ_wilson 2 L β)

/-- The shifts of `(ℤ/m)⁴` as permutations. -/
def shiftP (m : ℕ) (μ : Fin 4) : Equiv.Perm (LatticeSite m) := Equiv.addRight (Pi.single μ 1)

/-- A site of the coarse lattice and a corner, as a site of the fine lattice. -/
def fineSite (m : ℕ) (x : Dbl (LatticeSite m)) : LatticeSite (2 * m) :=
  fun ρ => ((2 * (x.1 ρ).val + (x.2 ρ).toNat : ℕ) : ZMod (2 * m))

theorem fineSite_inj (m : ℕ) [NeZero m] : Function.Injective (fineSite m) := by
  rintro ⟨y, ε⟩ ⟨y', ε'⟩ h
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have key : ∀ ρ, (y ρ).val = (y' ρ).val ∧ ε ρ = ε' ρ := fun ρ => by
    have h1 := congrArg ZMod.val (congrFun h ρ)
    have b1 := ZMod.val_lt (y ρ)
    have b2 := ZMod.val_lt (y' ρ)
    have c1 := Bool.toNat_le (ε ρ)
    have c2 := Bool.toNat_le (ε' ρ)
    simp only [fineSite] at h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    refine ⟨by omega, ?_⟩
    have h2 : (ε ρ).toNat = (ε' ρ).toNat := by omega
    revert h2
    cases ε ρ <;> cases ε' ρ <;> simp
  exact Prod.ext (funext fun ρ => ZMod.val_injective m (key ρ).1) (funext fun ρ => (key ρ).2)

theorem fineSite_bij (m : ℕ) [NeZero m] : Function.Bijective (fineSite m) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fineSite_inj m, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem fineSite_step (m : ℕ) [NeZero m] (μ : Fin 4) (x : Dbl (LatticeSite m)) :
    fineSite m (dstep (shiftP m) μ x) = latticeShift (fineSite m x) μ := by
  obtain ⟨y, ε⟩ := x
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ
    cases h : ε ρ
    · simp [fineSite, dstep, h, latticeShift]
    · have e : ((2 * (y ρ + 1).val : ℕ) : ZMod (2 * m)) = ((2 * (y ρ).val + 2 : ℕ) : ZMod (2 * m)) := by
        rw [ZMod.natCast_eq_natCast_iff]
        have h1 : (y ρ + 1).val ≡ (y ρ).val + 1 [MOD m] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simp
        have h2 := Nat.ModEq.mul_left' 2 h1
        rwa [Nat.mul_add] at h2
      have e2 : fineSite m (dstep (shiftP m) ρ (y, ε)) ρ = ((2 * (y ρ + 1).val : ℕ) : ZMod (2 * m)) := by
        simp [fineSite, dstep, h, shiftP]
      have e3 : latticeShift (fineSite m (y, ε)) ρ ρ = ((2 * (y ρ).val + 2 : ℕ) : ZMod (2 * m)) := by
        simp [fineSite, h, latticeShift]
        ring
      rw [e2, e3, e]
  · cases h : ε μ <;> simp [fineSite, dstep, h, latticeShift, shiftP, hρ]

/-- **The fine torus against the coarse torus with the blocked weight.** -/
theorem torusW_le_mkStep (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] : torusW ω (2 * m) ≤ torusW (mkStep ω) m := by
  have h1 := partW_le_mkStep (shiftP m) ω fun μ ν y => by
    show y + _ + _ = y + _ + _
    rw [add_right_comm]
  have h2 := partW_relabel ω (dstep (shiftP m)) (fun μ (x : LatticeSite (2 * m)) => latticeShift x μ)
    (Equiv.ofBijective _ (fineSite_bij m)) (fun μ x => fineSite_step m μ x)
  unfold torusW
  rw [← h2]
  exact h1

/-- **Wilson's partition function on the side `2^k m` is at most the one of the `k` times blocked weight on the side `m`.** -/
theorem torusW_le_mkIter (k : ℕ) : ∀ (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 ^ k * m)],
    torusW ω (2 ^ k * m) ≤ torusW (mkIter k ω) m := by
  induction k with
  | zero =>
    intro ω m _ _
    have e : 2 ^ 0 * m = m := by simp
    revert ‹NeZero (2 ^ 0 * m)›
    rw [e]
    intro _
    exact le_rfl
  | succ k ih =>
    intro ω m _ _
    have e : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    revert ‹NeZero (2 ^ (k + 1) * m)›
    rw [e]
    intro _
    have : NeZero (2 ^ k * m) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne m)⟩
    exact (torusW_le_mkStep ω (2 ^ k * m)).trans (ih (mkStep ω) m)

theorem wilson_le_mkIter {β : ℝ} (hβ : 0 ≤ β) (k m : ℕ) [NeZero m] [NeZero (2 ^ k * m)] :
    wilsonPartitionFunction 2 (2 ^ k * m) β ≤ torusW (mkIter k (wilson 2 hβ)) m := by
  rw [← torusW_wilson hβ]
  exact torusW_le_mkIter k _ m

/-- An upper bound of the free energy at every coupling from one torus of the blocked theory. -/
theorem freeEnergy_le_mkIter {β : ℝ} (hβ : 0 ≤ β) (k m : ℕ) [NeZero m] (hm : 2 ≤ 2 ^ k * m) :
    freeEnergy 2 β ≤ Real.log (torusW (mkIter k (wilson 2 hβ)) m) / ((2 ^ k * m : ℕ) : ℝ) ^ 4 := by
  have : NeZero (2 ^ k * m) := ⟨by omega⟩
  refine (bulk_le (extensive_boxZ 2 hβ) hm).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [boxZ_wilson]
  refine Real.log_le_log ?_ (wilson_le_mkIter hβ k m)
  rw [← torusW_wilson hβ]
  exact torusW_pos _ _

end RH.WeakCoupling

#print axioms RH.WeakCoupling.torusW_wilson
#print axioms RH.WeakCoupling.torusW_le_mkStep
#print axioms RH.WeakCoupling.wilson_le_mkIter
#print axioms RH.WeakCoupling.freeEnergy_le_mkIter
