import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.SimpleRoots24
import Vendor.Whole.Dec24.NiemeierClasses.DiagramDesign

/-!
# The root system of an even unimodular lattice of `ℚ²⁴` is one of the table's

Tom, 2026-12-24 (the Niemeier job, item 4). For an even unimodular `A ⊂ ℚ²⁴` with roots, the simple system
`simpleRoots24` is a frame (`DiagramDesign.lean`) with Venkov's design property `Σ_r (r · x)² = (N/6)(x · x)`
(`design_of_goodLat`). By `coxeter_of_design` every component has Coxeter number `N/24`; by `SimpleSystem24.n_eq` the
ranks add up to 24; by `coxeter_list` the components are those of one of the 23 classes of `RH.Rank24Ladder.niemeier`
with roots.

* **`rootSystem_of_goodLat`**: `A` has no roots, or its diagram decomposes (`Decomp`) into a list of components that is a
  permutation of the components of a class `i ≠ 23`, all of Coxeter number `hᵢ`, and `N = 24 hᵢ`.
* **`roots_mem_table`**: `N` is one of the 24 values `24 hᵢ` of the table (the Leech class has `h = 0`).
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp
open RH.PlaneJoins (rL)

variable {A : AddSubgroup V24}

/-- The simple system as a frame. -/
def SimpleSystem24.frame (S : SimpleSystem24 A) : Frame24 S.n := ⟨S.α, S.D, S.gram, S.indep⟩

theorem SimpleSystem24.frame_R (S : SimpleSystem24 A) : S.frame.R = rootsOf24 A := by
  rw [S.roots_eq]; rfl

theorem SimpleSystem24.roots_finite (S : SimpleSystem24 A) (hA : GoodLatN A) : S.D.roots.Finite := by
  have h := rootsOf_finite hA
  rw [S.roots_eq] at h
  exact h.of_finite_image S.vec_injective.injOn

theorem SimpleSystem24.design (S : SimpleSystem24 A) (hA : GoodLatN A) : S.frame.Design ((rL A 1 : ℚ) / 6) := by
  intro x _
  rw [S.frame_R]
  exact design_of_goodLat hA x

theorem coxeter_class (i : Fin 24) {c : RootComp} (hc : c ∈ (niemeier.get i).comps) :
    c.coxeter = (niemeier.get i).coxeter :=
  niemeier_coxeter _ (List.get_mem _ _) c hc

/-- **The root system of an even unimodular lattice of `ℚ²⁴`.** -/
theorem rootSystem_of_goodLat (hA : GoodLatN A) :
    rL A 1 = 0 ∨ ∃ (S : SimpleSystem24 A) (cs : List RootComp) (i : Fin 24), i ≠ 23 ∧ Decomp S.D cs ∧
      cs.Perm (niemeier.get i).comps ∧ rL A 1 = 24 * (niemeier.get i).coxeter ∧
      ∀ c ∈ cs, c.coxeter = (niemeier.get i).coxeter := by
  by_cases hN : rL A 1 = 0
  · exact Or.inl hN
  right
  obtain ⟨S⟩ := simpleRoots24 A hA.integral (rootsOf_finite hA)
  obtain ⟨cs, hdec, hcv, hrk, hcnt⟩ := coxeter_of_design S.frame _ (S.roots_finite hA) (S.design hA)
  have hn : S.n = 24 := S.n_eq hA (Nat.pos_of_ne_zero hN)
  have hcox : ∀ c ∈ cs, c.coxeter = rL A 1 / 24 := by
    intro c hc
    have h := (hcv c hc).2
    have h' : rL A 1 = 24 * c.coxeter := by
      have : ((rL A 1 : ℕ) : ℚ) = ((24 * c.coxeter : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  obtain ⟨i, hi, hperm, hsum⟩ := coxeter_list cs (fun c hc => (hcv c hc).1) _ hcox (by rw [hrk]; exact hn)
  have hN' : rL A 1 = 24 * (rL A 1 / 24) := by
    conv_lhs => rw [S.rL_eq]
    exact hcnt.trans hsum
  obtain ⟨c, hc⟩ : ∃ c, c ∈ cs := by
    rcases cs with _ | ⟨c, cs⟩
    · simp at hrk; omega
    · exact ⟨c, List.mem_cons_self⟩
  have hL : (niemeier.get i).coxeter = rL A 1 / 24 := by
    rw [← coxeter_class i (hperm.subset hc), hcox c hc]
  refine ⟨S, cs, i, hi, hdec, hperm, by rw [hL]; exact hN', fun c hc => by rw [hL, hcox c hc]⟩

theorem leech_coxeter : (niemeier.get (23 : Fin 24)).coxeter = 0 := by decide

/-- **The number of roots is one of the table's 24 values.** -/
theorem roots_mem_table (hA : GoodLatN A) : ∃ i : Fin 24, rL A 1 = 24 * (niemeier.get i).coxeter := by
  rcases rootSystem_of_goodLat hA with h | ⟨-, -, i, -, -, -, h, -⟩
  · exact ⟨23, by rw [h, leech_coxeter]⟩
  · exact ⟨i, h⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.SimpleSystem24.design
#print axioms RH.NiemeierClasses.rootSystem_of_goodLat
#print axioms RH.NiemeierClasses.roots_mem_table
