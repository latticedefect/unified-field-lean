import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCNesting
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInterface

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes
noncomputable section
namespace R35.Block

/-- The Wilson exterior at stride h on a fixed lattice of length L.
The natural index can pass through the periodic seam. -/
def slab {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) (h i : ℕ) : Submodule ℝ (Space L) :=
  (Submodule.span ℝ {v | ∃ F : C(LatticeConfig 2 L, ℝ),
    (∀ U V : LatticeConfig 2 L, (∀ z : LatticeSite L,
      ¬ (∃ j : ℕ, j < 2*h-1 ∧ ((i*h+j : ℕ) : ZMod L) = z d) → U z = V z) → F U = F V) ∧
      v = physical d β F}).topologicalClosure

theorem slab_fin {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ) (i : Fin n) :
    slab (L := n*h) d β h i.val = exterior (h := h) d β i := rfl

theorem slab_periodic {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ) :
    Function.Periodic (slab (L := n*h) d β h) n := by
  intro i
  unfold slab
  simp only [Nat.add_mul, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Each of the three fine intervals lies in the double-stride interval.
This gives inclusion of the closed exterior spaces in the reverse direction. -/
theorem slab_sub {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) {h : ℕ} (hh : 2 ≤ h) (i : ℕ) :
    slab (L := L) d β (2*h) i ≤ squeeze (slab (L := L) d β h) i := by
  have part (k : ℕ) (hk : k ≤ 2) :
      slab (L := L) d β (2*h) i ≤ slab (L := L) d β h (2*i+k) := by
    unfold slab
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨F,hF,rfl⟩
    refine ⟨F,?_,rfl⟩
    intro U V he
    apply hF U V
    intro z hz
    apply he z
    rintro ⟨j,hj,hj'⟩
    refine hz ⟨k*h+j, ?_, ?_⟩
    · have hm := Nat.mul_le_mul_right h hk
      omega
    · rw [show i*(2*h)+(k*h+j) = (2*i+k)*h+j by ring]
      exact hj'
  exact le_inf (le_inf (part 0 (by decide)) (part 1 (by decide))) (part 2 le_rfl)

/-- The actual Wilson exteriors satisfy the periodic strip hypotheses
under the interface test, including adjacency across the seam. -/
theorem slab_strip {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
    (hn : 8 ≤ n) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c) (ht : InterfaceTest d β n h c) :
    Strip (slab (L := n*h) d β h) n c := by
  let f : ℕ → Fin n := fun i => ⟨i % n, Nat.mod_lt i (by omega)⟩
  have hp := slab_periodic (n := n) (h := h) d β
  have he (i : ℕ) : slab (L := n*h) d β h i = exterior (h := h) d β (f i) :=
    (hp.map_mod_nat i).symm.trans (slab_fin (h := h) d β (f i))
  refine ⟨?_, hp, ?_, ?_⟩
  · intro i
    unfold slab
    exact Submodule.isClosed_topologicalClosure _
  · intro i
    rw [he i, he (i+1)]
    have hm := Nat.add_mod_add_ite i 1 n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at hm
    have hd : f i ≠ f (i+1) := by
      intro hfi
      have hv : i % n = (i+1) % n := congrArg Fin.val hfi
      split_ifs at hm <;> omega
    have ha : ¬ Apart (f i) (f (i+1)) := by
      simp only [Apart, f]
      split_ifs at hm <;> omega
    exact mean_angle d β (f i) (f (i+1)) hc (interface_neighbor d β hc ht _ _ hd ha)
  · intro i j hij hji
    rw [he i, he j]
    have ha : Apart (f i) (f j) := by
      have hm := Nat.add_mod_add_ite i (j-i) n
      rw [Nat.add_sub_of_le (show i ≤ j by omega), Nat.mod_eq_of_lt (show j-i < n by omega)] at hm
      simp only [Apart, f]
      split_ifs at hm <;> omega
    exact separated_invariance d β hn hh ha

end R35.Block
