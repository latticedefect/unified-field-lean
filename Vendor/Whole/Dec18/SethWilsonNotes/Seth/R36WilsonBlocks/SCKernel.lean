import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def offSpace (d : Fin 4) (β : ℝ) (A : Finset (Link L)) : Submodule ℝ (Space L) :=
  (Submodule.span ℝ {v | ∃ F : C(Ω, ℝ), Supports Aᶜ F ∧ v = physical d β F}).topologicalClosure

def singles (d : Fin 4) (β : ℝ) (S : Finset (Link L)) (e : S) : Submodule ℝ (Space L) :=
  offSpace d β {e.val}

theorem off_mem (d : Fin 4) (β : ℝ) (A : Finset (Link L)) (F : C(Ω, ℝ))
    (hf : Supports Aᶜ F) : physical d β F ∈ offSpace d β A :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨F, hf, rfl⟩)

theorem off_fiber (d : Fin 4) (β : ℝ) (A : Finset (Link L)) (F G : C(Ω, ℝ))
    (he : refresh A (F * mass β) = refresh A (G * mass β)) :
    physical d β F - physical d β G ∈ (offSpace d β A)ᗮ := by
  unfold offSpace
  apply orthogonal_closed_span
  rintro _ ⟨J, hj, rfl⟩
  rw [inner_sub_right, pairing d β A J F hj, pairing d β A J G hj, he, sub_self]

/-- The second fresh field overwrites the first on the overlap.
Exchanging its B coordinates into the first field preserves product Haar. -/
private theorem sc_refresh_union (A B : Finset (Link L)) (F : C(Ω, ℝ)) :
    refresh A (refresh B F) = refresh (A ∪ B) F := by
  ext x
  let f := fun p : Pair L => pin (A ∪ B) x F p.1
  have hf : Continuous f := (pin (A ∪ B) x F).continuous.comp continuous_fst
  have hi {g : Pair L → ℝ} (hg : Continuous g) : Integrable g (pairHaar L) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := exchange_integral B f hf
  have hc : Continuous (fun p => f (exchange B p)) := hf.comp (exchange_cont B)
  rw [integral_prod _ (hi hc), integral_prod _ (hi hf)] at he
  have hs (u v : Ω) :
      splice (A ∪ B) x (splice B u v) = splice B (splice A x u) v := by
    funext z d
    by_cases ha : (z,d) ∈ A <;> by_cases hb : (z,d) ∈ B <;> simp [splice, ha, hb]
  change (∫ u, ∫ v, F (splice B (splice A x u) v) ∂H ∂H) =
    ∫ u, F (splice (A ∪ B) x u) ∂H
  simpa only [f, pin, ContinuousMap.coe_mk, exchange, hs, integral_const,
    probReal_univ, one_smul] using he

private theorem sc_invariant (S : Finset (Link L)) (P : C(Ω, ℝ) → ℝ)
    (hi : ∀ e : S, ∀ G, P G = P (refresh {e.val} G)) (G : C(Ω, ℝ)) :
    P G = P (refresh S G) := by
  have go (s : Finset (Link L)) : s ⊆ S → P G = P (refresh s G) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : refresh ∅ G = G := by
        ext x
        have hx (u : Ω) : splice ∅ x u = x := by funext z d; simp [splice]
        change (∫ u, G (splice ∅ x u) ∂H) = G x
        simp [hx]
      exact fun _ => congrArg P h.symm
    | @insert a s _ ih =>
      intro h
      have ha : a ∈ S := h (Finset.mem_insert_self a s)
      have hs : s ⊆ S := fun k hk => h (Finset.mem_insert_of_mem hk)
      refine (ih hs).trans ?_
      rw [hi ⟨a, ha⟩ (refresh s G), sc_refresh_union, Finset.singleton_union]
  exact go S (Finset.Subset.refl _)

/-- Every continuous probe centered on each exterior fiber is orthogonal
to the joint kernel of the individual link updates inside S. -/
theorem restricted_kernel (d : Fin 4) (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ))
    (hf : CenteredOff d β S F) :
    physical d β F ∈ (LinearMap.ker (generator (singles d β S)).toLinearMap)ᗮ := by
  intro y hy
  let P := fun G : C(Ω, ℝ) => ⟪y, physical d β (undo β G)⟫
  have hi (e : S) (G : C(Ω, ℝ)) : P G = P (refresh {e.val} G) := by
    unfold P
    rw [← sub_eq_zero, ← inner_sub_right]
    apply kernel_orth (singles d β S) hy e
    apply off_fiber d β {e.val}
    rw [undo_mass, undo_mass, refresh_twice]
  have hz : refresh S (F * mass β) = 0 :=
    ContinuousMap.ext ((centered_iff d β S F).mp hf)
  have hu : undo β (0 : C(Ω, ℝ)) = 0 := by ext; simp [undo]
  have hp : physical d β (0 : C(Ω, ℝ)) = 0 := by
    apply norm_eq_zero.mp
    rw [physical_norm]
    simp [wilsonExpectation]
  have he := sc_invariant S P hi (F * mass β)
  unfold P at he
  rwa [mass_undo, hz, hu, hp, inner_zero_right] at he

end R35.Block
