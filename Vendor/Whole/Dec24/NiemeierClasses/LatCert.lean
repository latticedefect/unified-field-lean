import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.FrameCert
import Vendor.Whole.Dec24.NiemeierClasses.OddSteps

/-!
# Simple roots of code lattices and of their 2-neighbours, from integer data

Tom, 2026-12-24 (the Niemeier job, item 4, step 2). A root `α = y + k v/2` (`y ∈ ℤ²⁴`, `k ∈ {0, 1}`) is stored through
`z = 2α = 2y + k v`. For a code `maskGen 24 g`:

* `LatData.mem_latA`: if `k = 0` and `y mod 2` is the codeword of a coefficient mask, `α ∈ latA (maskGen 24 g)`.
* `LatData.mem_nbVN`: if `y mod 2` is a codeword and `4 ∣ y · v`, `α ∈ nbVN (latA (maskGen 24 g)) 2 v`.
* `LatData.gram`: `z_i · z_j = 8 Cᵢⱼ` gives `αᵢ · αⱼ = 2 Cᵢⱼ`.

Each hypothesis is a kernel check on lists of integers, one entry at a time.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp RH.D16Rung RH.CodeLadder
  RH.OpenAIERH.Tensor
open RH.PlaneJoins (rL)

/-- Integer data for vectors `αᵢ = yᵢ + kᵢ v/2`. -/
structure LatData (n : ℕ) where
  g : Fin 12 → ℕ
  v : Fin 24 → ℤ
  y : Fin n → Fin 24 → ℤ
  k : Fin n → Bool
  c : Fin n → ℕ

namespace LatData

variable {n : ℕ} (L : LatData n)

def α (i : Fin n) : V24 := toQ 24 (L.y i) + if L.k i then (2 : ℚ)⁻¹ • toQ 24 L.v else 0

def z (i : Fin n) : Fin 24 → ℤ := 2 • L.y i + if L.k i then L.v else 0

theorem α_eq (i : Fin n) : L.α i = (2 : ℚ)⁻¹ • toQ 24 (L.z i) := by
  funext j
  simp only [α, z]
  cases L.k i <;> simp [toQ_apply] <;> ring

theorem gram (C : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, ldot (L.z i) (L.z j) = 8 * C i j) (i j : Fin n) :
    L.α i ⬝ᵥ L.α j = 2 * (C i j : ℚ) := by
  rw [L.α_eq, L.α_eq, smul_dotProduct, dotProduct_smul, toQ_dot, dot_eq_ldot, h]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- The codeword condition, as a kernel check. -/
def RedOk (i : Fin n) : Prop := ∀ j : Fin 24, redN 24 (L.y i) j = maskWord 24 (spanMask 12 L.g (L.c i)) j

instance (i : Fin n) : Decidable (L.RedOk i) := by
  unfold RedOk
  exact Fintype.decidableForallFintype (α := Fin 24)

theorem y_mem {i : Fin n} (h : L.RedOk i) : L.y i ∈ constrA (maskGen 24 L.g) := by
  show redN 24 (L.y i) ∈ rowCode (maskGen 24 L.g)
  rw [funext h, maskWord_spanMask]
  exact LinearMap.mem_range.2 ⟨_, rfl⟩

theorem mem_latA {i : Fin n} (h : L.RedOk i) (hk : L.k i = false) : L.α i ∈ latA (maskGen 24 L.g) := by
  simp only [α, hk, Bool.false_eq_true, if_false, add_zero]
  exact RH.D16Rung.mem_latA.2 ⟨_, L.y_mem h, rfl⟩

theorem mem_nbVN {i : Fin n} (h : L.RedOk i) (hd : (4 : ℤ) ∣ ldot (L.y i) L.v) :
    L.α i ∈ nbVN (latA (maskGen 24 L.g)) 2 (toQ 24 L.v) := by
  obtain ⟨t, ht⟩ := hd
  refine RH.NiemeierClasses.mem_nbVN.2 ⟨toQ 24 (L.y i), ⟨RH.D16Rung.mem_latA.2 ⟨_, L.y_mem h, rfl⟩, t, ?_⟩,
    if L.k i then 1 else 0, ?_⟩
  · rw [toQ_dot, dot_eq_ldot, ht]; push_cast; ring
  · simp only [α]
    cases L.k i <;> simp

end LatData

/-- Rows of a list of lists as a vector. -/
def rowOf (l : List (List ℤ)) (i : ℕ) : Fin 24 → ℤ := fun j => (l.getD i []).getD j.val 0

/-- A list of lists as a matrix. -/
def matOf {n : ℕ} (l : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (l.getD i.val []).getD j.val 0

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.LatData.α_eq
#print axioms RH.NiemeierClasses.LatData.gram
#print axioms RH.NiemeierClasses.LatData.mem_latA
#print axioms RH.NiemeierClasses.LatData.mem_nbVN
