import Vendor.Whole.Dec29.DimensionVelocity.Classes16

/-!
# Class vectors of long products, in pieces

The kernel computes `coefsL` by a right fold, so a list of more than a few thousand terms recurses too deep. A product `pmulL A B` is
computed instead by folding over `A` and, for each term of `A`, over `B` (`coefsP`, `coefsP_eq`), and a concatenation as the sum of the
class vectors of its pieces (`coefsL_append`, `coefsL_append_eq`). No list longer than its factors is ever folded.
-/

set_option autoImplicit false

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

theorem pmulL_append_left (P P' Q : Poly8) : pmulL (P ++ P') Q = pmulL P Q ++ pmulL P' Q := by
  simp [pmulL, List.flatMap_append]

theorem coefs16_append (P Q : Poly8) (c : Fin 28) : coefs16 (P ++ Q) c = coefs16 P c + coefs16 Q c := by
  simp [coefs16, List.map_append, List.sum_append]

/-- **The class vector of a concatenation is the sum of the class vectors.** -/
theorem coefsL_append_eq {P Q : Poly8} {l₁ l₂ l : List ℤ} (h₁ : coefsL P = l₁) (h₂ : coefsL Q = l₂)
    (h : List.zipWith (· + ·) l₁ l₂ = l) : coefsL (P ++ Q) = l := by
  have hl₁ : l₁.length = 28 := h₁ ▸ coefsL_length P
  have hl₂ : l₂.length = 28 := h₂ ▸ coefsL_length Q
  subst h
  apply List.ext_getElem
  · rw [coefsL_length, List.length_zipWith, hl₁, hl₂]; rfl
  · intro i hi _
    have hi' : i < 28 := by rwa [coefsL_length] at hi
    have e := coefsL_getD (P ++ Q) ⟨i, hi'⟩
    rw [coefs16_append, ← coefsL_getD, ← coefsL_getD, h₁, h₂] at e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < l₁.length by omega),
      List.getElem?_eq_getElem (show i < l₂.length by omega), Option.getD_some] at e
    rw [List.getElem_zipWith]
    exact e

theorem coefsL_append (P Q : Poly8) : coefsL (P ++ Q) = List.zipWith (· + ·) (coefsL P) (coefsL Q) :=
  coefsL_append_eq rfl rfl rfl

/-- The class vector of `pmulL A B`, folding over `A` and, inside, over `B`. -/
def coefsP (A B : Poly8) : List ℤ :=
  A.foldr (fun s acc => List.zipWith (· + ·) (coefsL (B.map fun t => (s.1 * t.1, fun k => s.2 k + t.2 k))) acc) (List.replicate 28 0)

/-- **`coefsP` is the class vector of the product.** -/
theorem coefsP_eq (A B : Poly8) : coefsP A B = coefsL (pmulL A B) := by
  induction A with
  | nil => rfl
  | cons s A ih =>
    have hp : pmulL (s :: A) B = (B.map fun t => (s.1 * t.1, fun k => s.2 k + t.2 k)) ++ pmulL A B := by
      simp [pmulL]
    rw [coefsP, List.foldr_cons, ← coefsP, ih, hp, coefsL_append]

end RH.DimensionVelocity
