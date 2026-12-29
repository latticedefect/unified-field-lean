import Mathlib

/-!
# Popa–Zagier's trace lemma

If `T` maps `A` into `B` and `B` into `A`, and `A + B = V`, then `T` preserves `A ∩ B` and
`tr(T, V) = tr(T, A ∩ B)` (Popa–Zagier, proof of their Proposition 3). On `V/(A ∩ B) = A/(A ∩ B) ⊕ B/(A ∩ B)` the
induced map exchanges the two summands, so it has trace zero (`trace_eq_zero_of_swap`).
-/

set_option autoImplicit false

namespace RH.EichlerSelberg

open Submodule LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **An endomorphism exchanging two complementary subspaces has trace zero.** -/
theorem trace_eq_zero_of_swap (P Q : Submodule ℂ V) (h : IsCompl P Q) (f : V →ₗ[ℂ] V)
    (hP : ∀ x ∈ P, f x ∈ Q) (hQ : ∀ x ∈ Q, f x ∈ P) : LinearMap.trace ℂ V f = 0 := by
  have e : f = (f ∘ₗ P.subtype) ∘ₗ P.projectionOnto Q h + (f ∘ₗ Q.subtype) ∘ₗ Q.projectionOnto P h.symm := by
    rw [comp_assoc, comp_assoc, ← comp_add]
    change f = f ∘ₗ (P.projection Q h + Q.projection P h.symm)
    rw [projection_add_projection_eq_id, comp_id]
  rw [e, map_add, trace_comp_comm' (P.projectionOnto Q h) (f ∘ₗ P.subtype),
    trace_comp_comm' (Q.projectionOnto P h.symm) (f ∘ₗ Q.subtype)]
  have h1 : P.projectionOnto Q h ∘ₗ (f ∘ₗ P.subtype) = 0 := LinearMap.ext fun x => by
    simp only [comp_apply, subtype_apply, LinearMap.zero_apply]
    exact (projectionOnto_apply_eq_zero_iff h).2 (hP x x.2)
  have h2 : Q.projectionOnto P h.symm ∘ₗ (f ∘ₗ Q.subtype) = 0 := LinearMap.ext fun x => by
    simp only [comp_apply, subtype_apply, LinearMap.zero_apply]
    exact (projectionOnto_apply_eq_zero_iff h.symm).2 (hQ x x.2)
  rw [h1, h2, map_zero, map_zero, add_zero]

theorem mapsTo_inf {A B : Submodule ℂ V} {T : V →ₗ[ℂ] V} (hA : ∀ x ∈ A, T x ∈ B) (hB : ∀ x ∈ B, T x ∈ A) :
    ∀ x ∈ A ⊓ B, T x ∈ A ⊓ B := fun x hx => ⟨hB x hx.2, hA x hx.1⟩

/-- **Popa–Zagier's trace lemma**: if `T(A) ⊆ B`, `T(B) ⊆ A` and `A + B = V`, then `tr(T, V) = tr(T, A ∩ B)`. -/
theorem trace_eq_trace_restrict_inf (A B : Submodule ℂ V) (hAB : A ⊔ B = ⊤) (T : V →ₗ[ℂ] V)
    (hA : ∀ x ∈ A, T x ∈ B) (hB : ∀ x ∈ B, T x ∈ A) :
    LinearMap.trace ℂ V T = LinearMap.trace ℂ (A ⊓ B : Submodule ℂ V) (T.restrict (mapsTo_inf hA hB)) := by
  set W := A ⊓ B with hWdef
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  have e : T = (T ∘ₗ W.subtype) ∘ₗ W.projectionOnto C hC + (T ∘ₗ C.subtype) ∘ₗ C.projectionOnto W hC.symm := by
    rw [comp_assoc, comp_assoc, ← comp_add]
    change T = T ∘ₗ (W.projection C hC + C.projection W hC.symm)
    rw [projection_add_projection_eq_id, comp_id]
  conv_lhs => rw [e]
  rw [map_add, trace_comp_comm' (W.projectionOnto C hC) (T ∘ₗ W.subtype),
    trace_comp_comm' (C.projectionOnto W hC.symm) (T ∘ₗ C.subtype)]
  -- the `W` block is `T` on `W`
  have hWb : W.projectionOnto C hC ∘ₗ (T ∘ₗ W.subtype) = T.restrict (mapsTo_inf hA hB) := by
    ext x
    simp only [comp_apply, subtype_apply]
    rw [projectionOnto_apply_of_mem_left hC (mapsTo_inf hA hB x x.2)]
    rfl
  -- the `C` block exchanges `A ∩ C` and `B ∩ C`
  set g := C.projectionOnto W hC.symm ∘ₗ (T ∘ₗ C.subtype) with hg
  have hproj : ∀ y : V, (C.projectionOnto W hC.symm y : V) = y - W.projection C hC y := fun y =>
    projection_eq_self_sub_projection hC y
  have hWA : ∀ y : V, W.projection C hC y ∈ A := fun y => (projection_apply_mem hC y).1
  have hWB : ∀ y : V, W.projection C hC y ∈ B := fun y => (projection_apply_mem hC y).2
  have hcompl : IsCompl (A.comap C.subtype) (B.comap C.subtype) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxA hxB
      have hxW : (x : V) ∈ W := ⟨hxA, hxB⟩
      have : (x : V) ∈ W ⊓ C := ⟨hxW, x.2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at this
      exact Subtype.ext this
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : (x : V) ∈ A ⊔ B := by rw [hAB]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
      rw [Submodule.mem_sup]
      refine ⟨C.projectionOnto W hC.symm a, ?_, C.projectionOnto W hC.symm b, ?_, ?_⟩
      · show (C.projectionOnto W hC.symm a : V) ∈ A
        rw [hproj]; exact A.sub_mem ha (hWA a)
      · show (C.projectionOnto W hC.symm b : V) ∈ B
        rw [hproj]; exact B.sub_mem hb (hWB b)
      · rw [← map_add, hab]
        exact projectionOnto_apply_left hC.symm x
  have hgA : ∀ x ∈ A.comap C.subtype, g x ∈ B.comap C.subtype := by
    intro x hx
    show (g x : V) ∈ B
    simp only [hg, comp_apply, subtype_apply]
    rw [hproj]; exact B.sub_mem (hA x hx) (hWB _)
  have hgB : ∀ x ∈ B.comap C.subtype, g x ∈ A.comap C.subtype := by
    intro x hx
    show (g x : V) ∈ A
    simp only [hg, comp_apply, subtype_apply]
    rw [hproj]; exact A.sub_mem (hB x hx) (hWA _)
  rw [hWb, trace_eq_zero_of_swap _ _ hcompl g hgA hgB, add_zero]

end RH.EichlerSelberg
