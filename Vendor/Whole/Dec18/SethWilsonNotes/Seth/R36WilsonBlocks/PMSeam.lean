import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMMean
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMScalar

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- Only links within a single group are required to share no face. -/
structure Wire (S : Finset (Link L)) where
  links : Finset (Link L)
  pivot : Link L
  mem : pivot ∈ links
  len : links.card = L
  free : links ⊆ S
  sep : ∀ e ∈ links, ∀ f ∈ links, e ≠ f → ¬ coface e f

variable {S : Finset (Link L)}

def swing : List (Wire S) → Ω → Ω
  | [], u => u
  | a :: l, u => toggle a.pivot (swing l u)

theorem swing_cont (l : List (Wire S)) : Continuous (swing l) := by
  induction l with
  | nil => exact continuous_id
  | cons a l ih => exact (toggle_cont a.pivot).comp ih

theorem swing_comm (l : List (Wire S)) (e : Link L) (u : Ω) :
    swing l (toggle e u) = toggle e (swing l u) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [swing, ih, toggle_comm a.pivot e, swing]

def afterSwing (l : List (Wire S)) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun u => F (swing l u), F.continuous.comp (swing_cont l)⟩

/-- The effect of a flip on the probe can depend on which wire is
selected, but must be the same at every position along that wire. -/
def coherent (l : List (Wire S)) (F : C(Ω, ℝ)) : Prop :=
  ∀ a ∈ l, ∀ e ∈ a.links, ∀ u, F (toggle e u) = F (toggle a.pivot u)

def cost (β : ℝ) (l : List (Wire S)) : ℝ := (l.length : ℝ) * damp β ^ L

theorem total_seam (β : ℝ) (x : Ω) (l : List (Wire S)) (F : C(Ω, ℝ))
    (hf : ∀ u, 0 ≤ F u) (hc : coherent l F) :
    (1 - cost β l) * total β S x (afterSwing l F) ≤
      (1 + cost β l) * total β S x F := by
  induction l with
  | nil =>
    change (1 - cost β ([] : List (Wire S))) * total β S x F ≤ _
    simp [cost]
  | cons a l ih =>
    have ht := total_swap β S x a.links a.free a.sep (afterSwing l F) (afterSwing (a::l) F)
      (fun u => hf _) (fun u => hf _) (by
        intro e he u
        change F (swing l (toggle e u)) = F (toggle a.pivot (swing l u))
        rw [swing_comm, hc a (List.mem_cons_self) e he])
    rw [a.len] at ht
    unfold cost
    rw [List.length_cons]
    exact compose_cost _ _ _ _ _ (pow_nonneg (damp_bounds β).1 _)
      (total_nonneg β S x F hf)
      (total_nonneg β S x (afterSwing (a::l) F) (fun u => hf _))
      (ih fun b hb => hc b (List.mem_cons_of_mem _ hb)) ht

theorem eventual_seam (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {A : Finset (Link N)} (l : List (Wire A)),
      l.length ≤ N^2 → cost β l ≤ ε := by
  filter_upwards [eventual_cost (damp_bounds β).1 (damp_bounds β).2 hε] with N hN
  intro _ A l hl
  refine le_trans ?_ hN
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (pow_nonneg (damp_bounds β).1 _)

end R35.Twist
