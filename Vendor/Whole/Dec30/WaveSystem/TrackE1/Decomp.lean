import Vendor.Whole.Dec30.WaveSystem.TrackE1.Constants

/-!
# Layer 2c, Track E1, module 3: `L²(tile) = ℂ·1 ⊕ L²_cont ⊕ L²_cusp`

**Tree hits used by name.**
* `RH.WaveSystem.decomp_pseis` (`closure(span Ψ) ⊔ cusp = ⊤`), `cusp` (`WaveSystem/Plancherel.lean`).
* Module 2: **`oneH_mem_closure`**.
* Mathlib: `Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection` (`K₁ ≤ K₂ → K₁ ⊔ K₁ᗮ ⊓ K₂ = K₂`),
  `Submodule.orthogonal_orthogonal_eq_closure`, `Submodule.isOrtho_iff_le`, `IsClosed.completeSpace_coe`.

**Here.**
* `Kc = closure(span ℂ (range Ψ))`, the closed span of the pseudo-Eisenstein series, and **`Hc = Kc ⊓ (ℂ·1)ᗮ`**, the
  continuous subspace; `mem_Hc`, `isClosed_Hc`, and `CompleteSpace Hc`.
* **`one_sup_Hc`**: `ℂ·1 ⊔ Hc = Kc`.
* **`decomp_three`**: `ℂ·1 ⊔ Hc ⊔ cusp = ⊤`, with **`one_orth_Hc`**, **`Hc_orth_cusp`**, **`one_orth_cusp`**: the three
  pieces are pairwise orthogonal.

**What it teaches.** The even part of `L²` of the space of lattices is the orthogonal sum of three pieces read off the cusp:
the constants (the residual spectrum, from the pole of `φ` at `s = 1`), the continuous subspace (the pseudo-Eisenstein series
with their means removed, and their limits), and the cusp forms (no constant term). That the constants sit inside the closed
span of the pseudo-Eisenstein series (module 2) is what lets the three pieces be cut out by one closure and one orthogonal
complement.

**What is not here.** The isometry of `Hc` onto the symmetric functions on the line (modules 4–6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set
open RH.BilliardBound (H)
open RH.WaveSystem (cusp decomp_pseis)
open RH.WaveSystem.TrackD1 (pseisH oneH)

/-- **The closed span of the pseudo-Eisenstein series.** -/
def Kc : Submodule ℂ H := (Submodule.span ℂ (Set.range pseisH)).topologicalClosure

/-- **The continuous subspace**: the closed span of the pseudo-Eisenstein series, orthogonal to the constants. -/
def Hc : Submodule ℂ H := Kc ⊓ (ℂ ∙ oneH)ᗮ

theorem mem_Hc {x : H} : x ∈ Hc ↔ x ∈ Kc ∧ inner ℂ oneH x = 0 := by
  rw [Hc, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem oneH_mem_Kc : oneH ∈ Kc := oneH_mem_closure

theorem pseisH_mem_Kc (P : Profile) : pseisH P ∈ Kc :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨P, rfl⟩)

theorem span_one_le_Kc : (ℂ ∙ oneH) ≤ Kc := (Submodule.span_singleton_le_iff_mem _ _).2 oneH_mem_Kc

theorem isClosed_Kc : IsClosed (Kc : Set H) := Submodule.isClosed_topologicalClosure _

theorem isClosed_Hc : IsClosed (Hc : Set H) := isClosed_Kc.inter (Submodule.isClosed_orthogonal _)

instance : CompleteSpace Hc := isClosed_Hc.completeSpace_coe

/-- **`ℂ·1 ⊔ Hc = Kc`.** -/
theorem one_sup_Hc : (ℂ ∙ oneH) ⊔ Hc = Kc := by
  rw [Hc, inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection span_one_le_Kc

/-- **`L²(tile) = ℂ·1 ⊕ Hc ⊕ cusp`**: the constants, the continuous subspace and the cusp forms span everything. -/
theorem decomp_three : (ℂ ∙ oneH) ⊔ Hc ⊔ cusp = ⊤ := by
  rw [one_sup_Hc]
  exact decomp_pseis

theorem Hc_orth_one : Hc ⟂ (ℂ ∙ oneH) := Submodule.isOrtho_iff_le.2 inf_le_right

theorem one_orth_Hc : (ℂ ∙ oneH) ⟂ Hc := Hc_orth_one.symm

theorem Kc_orth_cusp : Kc ⟂ cusp := by
  refine Submodule.isOrtho_iff_le.2 ?_
  rw [cusp, Submodule.orthogonal_orthogonal_eq_closure]
  exact le_rfl

theorem Hc_orth_cusp : Hc ⟂ cusp := Kc_orth_cusp.mono_left inf_le_left

theorem one_orth_cusp : (ℂ ∙ oneH) ⟂ cusp := Kc_orth_cusp.mono_left span_one_le_Kc

end RH.WaveSystem.TrackE1
