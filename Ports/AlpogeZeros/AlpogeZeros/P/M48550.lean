module
public import AlpogeZeros.P.M52545
public import AlpogeZeros.P.M30227
import AlpogeZeros.P.M62551
import AlpogeZeros.P.M89781
import AlpogeZeros.P.M71103
import AlpogeZeros.P.M65838
import AlpogeZeros.P.M94857
import AlpogeZeros.P.M73837
import AlpogeZeros.P.M59184
import AlpogeZeros.P.M01722
import AlpogeZeros.P.M17797

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (A : v746865)

def w816920 {Γ : Type} (Z : w131897 → Γ) : Set A.M.F := {x | v050344 Z x ∧ x.v463997 = 0}

theorem w471628 {Γ : Type} (Z : w131897 → Γ) : w848504 (w816920 A Z) := by
  refine ⟨⟨v887503.w918122 Z, w560912.w745794⟩, fun c x hx => ⟨w181844.w979112 hx.1 c, ?_⟩,
    fun x hx y hy => ⟨w181844.w005887 hx.1 hy.1, ?_⟩⟩
  · rw [w560912.w064075, hx.2, mul_zero]
  · rw [w560912.w115079, hx.2, hy.2, add_zero]

theorem w734171 {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k} (hX : w380137 w975236)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ w816920 A (w975236 k)) (hx' : ∀ k, x' k ∈ w816920 A (w975236 k)) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := w890687 (W := A.tow058570) (Z' := fun _ : w131897 => ()) hX
    (v724198.w873154 (Loc.v361912 hX.1)) (fun k => w471628 A (w975236 k))
    (fun k y hy => ⟨w518011 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (v887503.w918122 _) (v887503.w918122 _)
  refine ⟨?_, hb⟩
  simpa using hd

end w883580
