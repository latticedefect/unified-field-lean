import Vendor.Whole.Dec24.WittRoots.RootBoundCore
import Vendor.Nov02.E8Hodge

/-!
# WittRoots: the root counts of `E₆`, `E₇`, `E₈`

Part of `RootBound.lean`. The count is the tree's: `RH.E8Hodge.e8_roots_card_vendored` (`Vendor/Nov02/E8Hodge.lean`) has the
240 roots of `E₈` in the coordinates of Mathlib's Cartan matrix `CartanMatrix.E₈`, as the kernel-checked list
`RH.E8Hodge.rootList` (`roots_eq_rootList`, `rootList_nodup`). Here

* `tau8`, `tau7`, `tau6`: the nodes of `eDiag 8`, `eDiag 7`, `eDiag 6` (path `0 − ⋯ − (k−2)`, node `k − 1` on `2`) as nodes of
  Mathlib's `E₈` (path `0 − 2 − 3 − ⋯ − 7`, node `1` on `3`); `tau8_cartan`, `tau7_cartan`, `tau6_cartan`: the Cartan
  matrices agree;
* `e7_count`, `e6_count`: of the 240, those with coordinate `7` zero are 126, with coordinates `6, 7` zero 72 (kernel);
* **`roots_eDiag8`**, **`roots_eDiag7`**, **`roots_eDiag6`**: at most 240, 126, 72 roots, through the model
  `c ↦ Σ cᵢ e_{τ i}` of `roots_bound_of_model` with the form `E₈`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix Finset

namespace Diagram

/-- The nodes of `eDiag 8` as nodes of Mathlib's `E₈`. -/
def tau8 : Fin 8 → Fin 8 := ![0, 2, 3, 4, 5, 6, 7, 1]

/-- The nodes of `eDiag 7` as nodes of Mathlib's `E₈` (all but `7`). -/
def tau7 : Fin 7 → Fin 8 := ![0, 2, 3, 4, 5, 6, 1]

/-- The nodes of `eDiag 6` as nodes of Mathlib's `E₈` (all but `6`, `7`). -/
def tau6 : Fin 6 → Fin 8 := ![0, 2, 3, 4, 5, 1]

theorem tau8_sub : CartanMatrix.E₈.submatrix tau8 tau8 = (eDiag 8).cartan := by decide

theorem tau7_sub : CartanMatrix.E₈.submatrix tau7 tau7 = (eDiag 7).cartan := by decide

theorem tau6_sub : CartanMatrix.E₈.submatrix tau6 tau6 = (eDiag 6).cartan := by decide

theorem tau8_cartan (i j : Fin 8) : CartanMatrix.E₈ (tau8 i) (tau8 j) = (eDiag 8).cartan i j :=
  congrFun (congrFun tau8_sub i) j

theorem tau7_cartan (i j : Fin 7) : CartanMatrix.E₈ (tau7 i) (tau7 j) = (eDiag 7).cartan i j :=
  congrFun (congrFun tau7_sub i) j

theorem tau6_cartan (i j : Fin 6) : CartanMatrix.E₈ (tau6 i) (tau6 j) = (eDiag 6).cartan i j :=
  congrFun (congrFun tau6_sub i) j

theorem tau7_ne : ∀ i, tau7 i ≠ 7 := by decide

theorem tau6_ne : ∀ i, tau6 i ≠ 6 ∧ tau6 i ≠ 7 := by decide

/-- Of the 240 roots of `E₈`, 126 have coordinate `7` zero (kernel-checked). -/
theorem e7_count : (RH.E8Hodge.rootList.filter fun v => decide (v 7 = 0)).length = 126 := by decide +kernel

/-- Of the 240 roots of `E₈`, 72 have coordinates `6` and `7` zero (kernel-checked). -/
theorem e6_count : (RH.E8Hodge.rootList.filter fun v => decide (v 6 = 0 ∧ v 7 = 0)).length = 72 := by
  decide +kernel

theorem mem_rootList_of {v : Fin 8 → ℤ} (h : v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) = 2) : v ∈ RH.E8Hodge.rootList := by
  have := Set.ext_iff.1 RH.E8Hodge.roots_eq_rootList v
  exact this.1 h

theorem ncard_filter_rootList (p : (Fin 8 → ℤ) → Prop) [DecidablePred p] :
    {v | v ∈ RH.E8Hodge.rootList ∧ p v}.ncard = (RH.E8Hodge.rootList.filter fun v => decide (p v)).length := by
  have h : {v | v ∈ RH.E8Hodge.rootList ∧ p v} = ↑(RH.E8Hodge.rootList.filter fun v => decide (p v)).toFinset := by
    ext v
    simp
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup (RH.E8Hodge.rootList_nodup.filter _)]

/-- The model `c ↦ Σ cᵢ e_{τ i}` for the form `E₈`. -/
theorem roots_bound_E {k : ℕ} (D : Diagram k) (hD : D.PosDef) (τ : Fin k → Fin 8)
    (hτ : ∀ i j, CartanMatrix.E₈ (τ i) (τ j) = D.cartan i j) (T : Set (Fin 8 → ℤ)) (hT : T.Finite)
    (hS : ∀ v : Fin 8 → ℤ, v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) = 2 → (∀ x, (∀ i, τ i ≠ x) → v x = 0) → v ∈ T) :
    D.roots.Finite ∧ D.roots.ncard ≤ T.ncard := by
  refine roots_bound_of_model D hD CartanMatrix.E₈ (fun i => Pi.single (τ i) 1) (fun i j => ?_) T hT
    (fun c hc => hS _ hc fun x hx => ?_)
  · rw [single_dotProduct, one_mul, ← hτ]
    simp [mulVec, dotProduct_single]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [if_neg (Ne.symm (hx i)), mul_zero]

/-- **`E₈` has at most 240 roots** (the tree's count `e8_roots_card_vendored`). -/
theorem roots_eDiag8 (hD : (eDiag 8).PosDef) : (eDiag 8).roots.Finite ∧ (eDiag 8).roots.ncard ≤ 240 := by
  have h := roots_bound_E (eDiag 8) hD tau8 tau8_cartan _ RH.E8Hodge.e8_roots_card_vendored.1 fun v hv _ => hv
  exact ⟨h.1, h.2.trans RH.E8Hodge.e8_roots_card_vendored.2.le⟩

/-- **`E₇` has at most 126 roots.** -/
theorem roots_eDiag7 (hD : (eDiag 7).PosDef) : (eDiag 7).roots.Finite ∧ (eDiag 7).roots.ncard ≤ 126 := by
  have h := roots_bound_E (eDiag 7) hD tau7 tau7_cartan {v | v ∈ RH.E8Hodge.rootList ∧ v 7 = 0}
    (RH.E8Hodge.rootList.finite_toSet.subset fun v hv => hv.1)
    fun v hv hz => ⟨mem_rootList_of hv, hz 7 fun i => tau7_ne i⟩
  refine ⟨h.1, h.2.trans ?_⟩
  rw [ncard_filter_rootList, e7_count]

/-- **`E₆` has at most 72 roots.** -/
theorem roots_eDiag6 (hD : (eDiag 6).PosDef) : (eDiag 6).roots.Finite ∧ (eDiag 6).roots.ncard ≤ 72 := by
  have h := roots_bound_E (eDiag 6) hD tau6 tau6_cartan {v | v ∈ RH.E8Hodge.rootList ∧ (v 6 = 0 ∧ v 7 = 0)}
    (RH.E8Hodge.rootList.finite_toSet.subset fun v hv => hv.1)
    fun v hv hz => ⟨mem_rootList_of hv, hz 6 fun i => (tau6_ne i).1, hz 7 fun i => (tau6_ne i).2⟩
  refine ⟨h.1, h.2.trans ?_⟩
  rw [ncard_filter_rootList, e6_count]

end Diagram

end RH.WittRoots
