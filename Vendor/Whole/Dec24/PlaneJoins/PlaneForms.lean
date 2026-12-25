import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.WallPlane
import Vendor.Nov05.WLevel
import Vendor.Nov07.HyperbolicKappa
import Vendor.Nov07.SwitchAlgebra
import Vendor.Whole.Nov17.GrossKeatingHeight
import Vendor.Nov03.DoorCascade

/-!
# The plane `U` is the tree's other hyperbolic planes, and `E8 ⊕ U`, `E8 ⊕ E8 ⊕ U` its Hodge forms

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".
Found by a search of the whole tree for hyperbolic planes and indefinite forms (one Opus agent, briefed with the tree's
hits; its statements were compiled outside the tree and are checked here in the build).

* `formU_hypB`, `formU_hyp`, `formU_qHyp`: the plane of `RH.D16Rung.formU` is `RH.ZQSwitch.hypB`, is
  `RH.GrossKeatingHeight.hyp` over `ℝ`, and in the coordinates `a + b`, `a − b` is half of `RH.DoorCascade.qHyp`.
* `toIdx`, `C8_dot`, **`latB_toIdx`**, **`wall_latB`**: the Hodge model `RH.E8Hodge.latB` (`U ⊕ E8(−1)`, the form of
  `lattice_hodgeHyp_vendored` and `lattice_signature_1_9_vendored`) is minus `formU` of the Cartan form, and so minus the
  pairing of the M-theory walls (`RH.PlaneJoins.pair_wallMap`). The map flips the sign of `b`: it turns `U` into `U(−1)`.
* `latB_nbrIso`: every Kneser step of this `E8` keeps `latB` (with `RH.E8Hodge.shioda_e8_vendored`, the lattice of the
  rational elliptic surface: the step acts on the elliptic-curve side).
* `cartan2`, `toV16`, **`B16_toV16`**: the form `RH.WLevel.B16` of the tree's `D16⁺` rung (`U ⊕ (E8 ⊕ E8)(−1)`, rank 18,
  over `ℝ`) is minus `formU` of two Cartan forms.
* `coords2`, **`cartan2_coords2`**, **`coords2_e8e8`**: the Cartan coordinates of the two blocks carry `½ x · y` on `ℚ¹⁶` to
  that form, and `E8 ⊕ E8` (`latA (hamPow 2)`) to `ℤ⁸ × ℤ⁸`. So the lattice of `RH.D16Rung.e8e8_d16_rank18` sits in `B16`.

Why it is here: the tree had the rank-10 and rank-18 forms as real Hodge forms and the plane in three other places;
these are the same forms as the `V ⊕ U` of the neighbour step.

Not here: the composite that carries `D16⁺ ⊕ U` onto the integral points of `B16` (it is `toV16`, `coords2` and the map
of `e8e8_d16_rank18`, not composed); the Hodge index of `formU cartanQ` pulled back through `toIdx`.
-/

namespace RH.PlaneJoins

section Forms

open RH.D16Rung Matrix

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)

-- J4
theorem formU_hypB (X Y : V × ℚ × ℚ) : formU B X Y = B X.1 Y.1 + RH.ZQSwitch.hypB X.2 Y.2 := rfl
theorem formU_hyp (X Y : V × ℚ × ℚ) :
    ((formU B X Y : ℚ) : ℝ) = (B X.1 Y.1 : ℚ) +
      RH.GrossKeatingHeight.hyp ((X.2.1 : ℝ), (X.2.2 : ℝ)) ((Y.2.1 : ℝ), (Y.2.2 : ℝ)) := by
  simp only [formU, RH.GrossKeatingHeight.hyp]; push_cast; ring

-- J1
noncomputable def toIdx (X : (Fin 8 → ℚ) × ℚ × ℚ) : RH.E8Hodge.Idx → ℝ :=
  Sum.elim ![(X.2.1 : ℝ), -(X.2.2 : ℝ)] fun i => (X.1 i : ℝ)

theorem C8_dot (c c' : Fin 8 → ℚ) :
    (fun i => (c i : ℝ)) ⬝ᵥ (RH.E8Hodge.C8 *ᵥ fun i => (c' i : ℝ)) = ((cartanQ c c' : ℚ) : ℝ) := by
  rw [cartanQ_apply]
  simp only [dotProduct, Matrix.mulVec, RH.E8Hodge.C8, cartanM, cartan_eq, Matrix.map_apply]
  push_cast; rfl

theorem latB_toIdx (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    RH.E8Hodge.latB (toIdx X) (toIdx Y) = -((formU cartanQ X Y : ℚ) : ℝ) := by
  rw [RH.E8Hodge.latB_apply]
  have := C8_dot X.1 Y.1
  simp only [toIdx, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at *
  rw [this, formU]; push_cast; ring

theorem wall_latB (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    ((RH.WallLattice.pair (wallMap X) (wallMap Y) : ℚ) : ℝ) = -RH.E8Hodge.latB (toIdx X) (toIdx Y) := by
  rw [latB_toIdx, neg_neg, pair_wallMap]

-- J2
def cartan2 : LinearMap.BilinForm ℚ ((Fin 8 → ℚ) × (Fin 8 → ℚ)) :=
  cartanQ.compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) + cartanQ.compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)
noncomputable def toV16 (X : ((Fin 8 → ℚ) × (Fin 8 → ℚ)) × ℚ × ℚ) : RH.WLevel.V16 :=
  (toIdx (X.1.1, X.2), fun i => (X.1.2 i : ℝ))
theorem B16_toV16 (X Y) : RH.WLevel.B16 (toV16 X) (toV16 Y) = -((formU cartan2 X Y : ℚ) : ℝ) := by
  rw [RH.WLevel.B16_apply, RH.E8Hodge.negForm_apply]
  show RH.E8Hodge.latB (toIdx _) (toIdx _) + -((fun i => (X.1.2 i : ℝ)) ⬝ᵥ (RH.E8Hodge.C8 *ᵥ fun i => (Y.1.2 i : ℝ))) = _
  rw [latB_toIdx, C8_dot]
  simp only [formU, cartan2, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  push_cast; ring

theorem formU_qHyp {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (X : V × ℚ × ℚ) :
    ((formU B X X : ℚ) : ℝ) = (B X.1 X.1 : ℝ) + RH.DoorCascade.qHyp (((X.2.1 + X.2.2 : ℚ) : ℝ), ((X.2.1 - X.2.2 : ℚ) : ℝ)) / 2 := by
  simp only [formU, RH.DoorCascade.qHyp, Real.norm_eq_abs, sq_abs]; push_cast; ring

/-- **Every Kneser step of this `E8`, read on the Hodge model, keeps `latB`.** -/
theorem latB_nbrIso (K : RH.AbsoluteShtuka.KneserData cartanQ) (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    RH.E8Hodge.latB (toIdx (nbrIso cartanQ K.p K.v K.y X)) (toIdx (nbrIso cartanQ K.p K.v K.y Y)) =
      RH.E8Hodge.latB (toIdx X) (toIdx Y) := by
  rw [latB_toIdx, latB_toIdx, (kneser_plane K).2.2.1]

end Forms

section Coords

open Matrix RH.D16Rung RH.CodeLadder RH.AbsoluteShtuka RH.OpenAIERH.Tensor

def coords2 (x : Fin (2 * 8) → ℚ) : (Fin 8 → ℚ) × (Fin 8 → ℚ) := (cartanCoords (blk 0 x), cartanCoords (blk 1 x))
theorem cartan2_coords2 (x y : Fin (2 * 8) → ℚ) : cartan2 (coords2 x) (coords2 y) = halfDot (2 * 8) x y := by
  simp only [cartan2, coords2, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply, cartanQ_cartanCoords, halfDot_apply]
  rw [dotProduct_blk x y, Fin.sum_univ_two]; ring
theorem coords2_e8e8 (x : Fin (2 * 8) → ℚ) : x ∈ latA (hamPow 2) ↔ (coords2 x).1 ∈ intLat ∧ (coords2 x).2 ∈ intLat := by
  have k : ∀ z : Fin 8 → ℚ, cartanCoords z ∈ intLat ↔ z ∈ e8 := by
    intro z; rw [← map_e8_cartanCoords]
    constructor
    · rintro ⟨w, hw, h⟩; rwa [← cartanCoords.injective h]
    · intro h; exact ⟨z, h, rfl⟩
  simp only [coords2, k]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := (constrA_hamPow_iff 2 y).1 hy
    exact ⟨⟨_, this 0, rfl⟩, ⟨_, this 1, rfl⟩⟩
  · rintro ⟨⟨a, ha, h0⟩, ⟨b, hb, h1⟩⟩
    refine ⟨fun i => ![a, b] ((blockEquiv 8 2).symm i).2 ((blockEquiv 8 2).symm i).1, (constrA_hamPow_iff 2 _).2 ?_, ?_⟩
    · intro j; fin_cases j
      · have e : (blk (0 : Fin 2) fun i => ![a, b] ((blockEquiv 8 2).symm i).2 ((blockEquiv 8 2).symm i).1) = a := by funext i; simp [blk]
        exact (congrArg (· ∈ cA) e).mpr ha
      · have e : (blk (1 : Fin 2) fun i => ![a, b] ((blockEquiv 8 2).symm i).2 ((blockEquiv 8 2).symm i).1) = b := by funext i; simp [blk]
        exact (congrArg (· ∈ cA) e).mpr hb
    · funext i
      obtain ⟨⟨r, j⟩, rfl⟩ := (blockEquiv 8 2).surjective i
      fin_cases j
      · have := congrFun h0 r; simpa [blk, toQ_apply, castVec] using this
      · have := congrFun h1 r; simpa [blk, toQ_apply, castVec] using this

end Coords

end RH.PlaneJoins

#print axioms RH.PlaneJoins.formU_hypB
#print axioms RH.PlaneJoins.formU_hyp
#print axioms RH.PlaneJoins.formU_qHyp
#print axioms RH.PlaneJoins.latB_toIdx
#print axioms RH.PlaneJoins.wall_latB
#print axioms RH.PlaneJoins.B16_toV16
#print axioms RH.PlaneJoins.latB_nbrIso
#print axioms RH.PlaneJoins.cartan2_coords2
#print axioms RH.PlaneJoins.coords2_e8e8
