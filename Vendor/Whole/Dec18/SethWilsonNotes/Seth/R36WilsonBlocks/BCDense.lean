import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Cross R35.Spokes

noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]

private def physicalLinear (d : Fin 4) (β : ℝ) :
    C(LatticeConfig 2 L, ℝ) →ₗ[ℝ] Space L where
  toFun := physical d β
  map_add' F G := by
    unfold physical state
    rw [← map_add]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, mul_add]
  map_smul' c F := by
    change physical d β (c • F) = c • physical d β F
    unfold physical state
    rw [← map_smul]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, mul_left_comm]

theorem physical_sub (d : Fin 4) (β : ℝ) (F G : C(LatticeConfig 2 L, ℝ)) :
    physical d β (F - G) = physical d β F - physical d β G :=
  map_sub (physicalLinear d β) F G

variable {n h : ℕ} [NeZero (n * h)]
local notation "Ω" => LatticeConfig 2 (n * h)
local notation "W" => Space (n * h)

private def exteriorTests (d : Fin 4) (β : ℝ) (i : Fin n) : Submodule ℝ W where
  carrier := {v | ∃ F : C(Ω, ℝ), ExteriorFn d i F ∧ v = physical d β F}
  zero_mem' := ⟨0, fun _ _ _ => rfl, (map_zero (physicalLinear (L := n*h) d β)).symm⟩
  add_mem' := by
    rintro _ _ ⟨F, hf, rfl⟩ ⟨G, hg, rfl⟩
    refine ⟨F + G, ?_, (map_add (physicalLinear d β) F G).symm⟩
    intro x y he
    exact congrArg₂ (fun a b : ℝ => a + b) (hf x y he) (hg x y he)
  smul_mem' := by
    rintro c _ ⟨F, hf, rfl⟩
    refine ⟨c • F, ?_, (map_smul (physicalLinear d β) c F).symm⟩
    intro x y he
    exact congrArg (fun a : ℝ => c • a) (hf x y he)

/-- Every vector in the completed exterior is approximated by individual
continuous exterior observables in the physical Hilbert norm. -/
theorem exterior_closure (d : Fin 4) (β : ℝ) (i : Fin n) {x : W}
    (hx : x ∈ exterior (h := h) d β i) :
    x ∈ closure {v : W | ∃ F : C(Ω, ℝ), ExteriorFn d i F ∧ v = physical d β F} := by
  change x ∈ (Submodule.span ℝ (exteriorTests (h := h) d β i : Set W)).topologicalClosure at hx
  rw [Submodule.span_eq] at hx
  exact hx

end R35.Block
