import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka
import Vendor.Whole.Dec22.HartnollAdelic.ShtukaOneClass
import Vendor.Whole.Dec21.EichlerRelation.Rank16Neighbours

/-!
# The leg of the absolute shtuka as a map: reverse steps, walks, every rung

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".

`RH.AbsoluteShtuka.KneserData.kneser_shtuka` says a Kneser step at `p` is a one-leg modification, balanced, with both
indices `p`. `RH.D16Rung.kneser_plane` says the same step is an isometry of `V ⊕ U`. Here the two are put together and
the map is followed along the tree's other statements about steps.

* `kneser_shtuka_plane`: for every `KneserData`, the leg `{p}`, the indices `p` and `p`, balance, degree change 0, and
  the isometry `nbrIso` carrying `L' ⊕ U` onto `L ⊕ U`. The two indices `p` are the boost's two eigenvalues `p`, `1/p`.
* **`kneserReverse`**, **`kneserReverse_L'`**, **`reverse_plane`**: the reverse of a step is a step. From `L'` the
  step at `p` along `p y` with dual `v/p` has neighbour `L`; so `L ⊕ U` is carried onto `L' ⊕ U` by the map of that
  reverse step. On counts this is the reciprocity `RH.GluedGenus.BalancedAt`; here it is a statement about lattices.
* `swapNeg`, **`nbrIso_reverse`**: the map of the reverse step is the inverse map with the two null directions of the
  plane exchanged: `nbrIso p (p y) (v/p) = swapNeg ∘ nbrIsoInv p v y ∘ swapNeg`.
* `Walk`, `Walk.iso`, **`Walk.plane`**: a walk of steps from `L` to `L'` is one isometry carrying `L' ⊕ U` onto `L ⊕ U`;
  a closed walk is an automorphism of `L ⊕ U`.
* `plusU_map_prodMap`, **`nbrIso_equivariant`**: an isometry `g` of `V` carries the map of a step to the map of the
  carried step (`RH.ColourLattice.kneserMap`).
* **`rung_plane`**: at every rung `8(k + 1)` and every prime, the step `RH.GlobalShtuka.rungStep` of `E8^{k+1}`.
* **`d4_plane`**, **`d4_step_aut`**: at rank 4, the step `RH.HurwitzShtuka.d4Kneser` of `D₄` at every odd prime; and
  since `D₄` has one class (`RH.BilliardBound.d4_kneser_one_class`), every step of `D₄` with its class isometry is an
  automorphism of `D₄ ⊕ U`.
* **`e8e8_line_plane`**: along every isotropic line of `E8 ⊕ E8` mod an odd prime
  (`RH.EichlerRelation.e8e8_eichler_line`).

Why it is here: the absolute shtuka's leg records indices; this gives the leg its map, with its inverse, its reverse,
its composites and its behaviour under isometries, at every rank where the tree has a step.

Not here: a count of walks against powers of the Hecke matrix `RH.GluedGenus.nbr` (its tables are data, not counts of
`KneserData`); a `KneserData` for an Eichler order of level `N` (the Brandt tables are numeric matrices).
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open RH.D16Rung RH.AbsoluteShtuka

section General

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

/-! ## 1. The leg and its map -/

/-- **The leg of a Kneser step and its map.** One leg `p`, both indices `p`, balanced, degree change 0; and the
isometry of `V ⊕ U` carrying `L' ⊕ U` onto `L ⊕ U`. -/
theorem kneser_shtuka_plane (K : KneserData B) :
    (K.toLegModification.legs = {K.p} ∧ K.toLegModification.down = K.p ∧ K.toLegModification.up = K.p ∧
        K.toLegModification.Balanced ∧ K.toLegModification.degChange = 0) ∧
      (plusU K.L').map (nbrIso B K.p K.v K.y).toAddMonoidHom = plusU K.L ∧
      ∀ X Y, formU B (nbrIso B K.p K.v K.y X) (nbrIso B K.p K.v K.y Y) = formU B X Y := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := K.kneser_shtuka
  exact ⟨⟨h1, h2, h3, h4, h5⟩, (kneser_plane K).1, (kneser_plane K).2.2.1⟩

/-! ## 2. The reverse of a step -/

/-- **The reverse of a Kneser step**: from `L'`, at the same prime, along `p y` with dual `v/p`. -/
noncomputable def kneserReverse (K : KneserData B) : KneserData B where
  L := K.L'
  p := K.p
  hp := K.hp
  v := (K.p : ℚ) • K.y
  y := K.w
  hv := by
    refine K.M_le_L' ⟨?_, 1, ?_⟩
    · rw [Nat.cast_smul_eq_nsmul ℚ]
      exact AddSubgroup.nsmul_mem _ K.hy _
    · rw [map_smul, LinearMap.smul_apply, K.hyv, smul_eq_mul]
      push_cast
      ring
  hy := K.w_mem_L'
  hyv := by
    rw [map_smul, smul_eq_mul, K.B_w_left, K.B_v_y]
    field_simp [K.p_ne_zero]
  hvv := by
    obtain ⟨e, he⟩ := K.even K.y K.hy
    refine ⟨e, ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he]
    ring
  symm := K.symm
  integral := K.integral_L'
  even := K.even_L'

/-- **The neighbour of the reverse step is the lattice one started from.** -/
theorem kneserReverse_L' (K : KneserData B) : (kneserReverse K).L' = K.L := by
  have hy : (K.p : ℚ)⁻¹ • ((K.p : ℚ) • K.y) = K.y := inv_smul_smul₀ K.p_ne_zero _
  show kneserM B K.L' K.p ((K.p : ℚ) • K.y) ⊔ AddSubgroup.zmultiples ((K.p : ℚ)⁻¹ • ((K.p : ℚ) • K.y)) = K.L
  rw [hy]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro x ⟨hx, z, hz⟩
      refine K.M_le_L (K.mem_M_of_int hx ⟨z, ?_⟩)
      rw [map_smul, smul_eq_mul] at hz
      exact mul_left_cancel₀ K.p_ne_zero hz
    · rw [AddSubgroup.zmultiples_le]
      exact K.hy
  · intro x hx
    obtain ⟨γ, hγ⟩ := K.integral x hx K.v K.hv
    have hxL : x - γ • K.y ∈ K.L := K.L.sub_mem hx (K.L.zsmul_mem K.hy γ)
    have hxM : x - γ • K.y ∈ K.M := by
      refine ⟨hxL, 0, ?_⟩
      rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, hγ, K.hyv, zsmul_eq_mul]
      push_cast
      ring
    obtain ⟨β, hβ⟩ := K.integral _ hxL K.y K.hy
    have hmem : x - γ • K.y ∈ kneserM B K.L' K.p ((K.p : ℚ) • K.y) := by
      refine ⟨K.M_le_L' hxM, β, ?_⟩
      rw [map_smul, smul_eq_mul, hβ]
    have hx' : x = (x - γ • K.y) + γ • K.y := by abel
    rw [hx']
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hmem)
      (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) γ))

/-- **Reciprocity of an edge, on lattices.** The map of the reverse step carries `L ⊕ U` onto `L' ⊕ U`. -/
theorem reverse_plane (K : KneserData B) :
    (plusU K.L).map (nbrIso B K.p ((K.p : ℚ) • K.y) K.w).toAddMonoidHom = plusU K.L' := by
  have h := (kneser_plane (kneserReverse K)).1
  rw [kneserReverse_L'] at h
  exact h

/-- The exchange of the two null directions of the plane, with a sign on `V`: `(x, a, b) ↦ (−x, b, a)`. -/
def swapNeg : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ) where
  toFun X := (-X.1, X.2.2, X.2.1)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show -(X.1 + Y.1) = -X.1 + -Y.1
    rw [neg_add]
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show -(c • X.1) = c • -X.1
    rw [smul_neg]

theorem swapNeg_apply (x : V) (a b : ℚ) : swapNeg (x, a, b) = (-x, b, a) := rfl

variable (B)

/-- It keeps the form. -/
theorem formU_swapNeg (X Y : V × ℚ × ℚ) : formU B (swapNeg X) (swapNeg Y) = formU B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  simp only [swapNeg_apply, formU, map_neg, LinearMap.neg_apply, neg_neg]
  ring

theorem swap_shearF (u : V) (X : V × ℚ × ℚ) : swapNeg (shearF B u (swapNeg X)) = shearE B (-u) X := by
  obtain ⟨x, a, b⟩ := X
  rw [swapNeg_apply, shearF_apply, swapNeg_apply, shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show -(-x + b • u) = x + b • -u
    module
  · show a - B (-x) u - b * (B u u / 2) = a - B x (-u) - b * (B (-u) (-u) / 2)
    simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem swap_shearE (w : V) (X : V × ℚ × ℚ) : swapNeg (shearE B w (swapNeg X)) = shearF B (-w) X := by
  obtain ⟨x, a, b⟩ := X
  rw [swapNeg_apply, shearE_apply, swapNeg_apply, shearF_apply]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show -(-x + a • w) = x + a • -w
    module
  · show b - B (-x) w - a * (B w w / 2) = b - B x (-w) - a * (B (-w) (-w) / 2)
    simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem swap_boostU {c : ℚ} (X : V × ℚ × ℚ) : swapNeg (boostU c (swapNeg X)) = boostU c⁻¹ X := by
  obtain ⟨x, a, b⟩ := X
  rw [swapNeg_apply, boostU_apply, swapNeg_apply, boostU_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show - -x = x
    rw [neg_neg]
  · show c * a = a / c⁻¹
    rw [div_inv_eq_mul, mul_comm]
  · show b / c = c⁻¹ * b
    rw [div_eq_inv_mul]

theorem swapNeg_swapNeg (X : V × ℚ × ℚ) : swapNeg (swapNeg X) = X := by
  obtain ⟨x, a, b⟩ := X
  rw [swapNeg_apply, swapNeg_apply, neg_neg]

/-- **The map of the reverse step is the inverse map with the two null directions exchanged.** -/
theorem nbrIso_reverse {p : ℚ} (hp : p ≠ 0) (v y : V) (X : V × ℚ × ℚ) :
    nbrIso B p (p • y) (p⁻¹ • v) X = swapNeg (nbrIsoInv B p v y (swapNeg X)) := by
  have hy : p⁻¹ • (p • y) = y := inv_smul_smul₀ hp _
  simp only [nbrIso, nbrIsoInv, LinearMap.comp_apply]
  rw [hy]
  have h1 := swap_shearE B (-(p⁻¹ • v)) X
  rw [neg_neg] at h1
  have h2 := swap_boostU (c := p⁻¹) (shearF B (p⁻¹ • v) X)
  rw [inv_inv] at h2
  have h3 := swap_shearF B (-y) (boostU p (shearF B (p⁻¹ • v) X))
  rw [neg_neg] at h3
  rw [← h3, ← h2, ← h1, swapNeg_swapNeg, swapNeg_swapNeg]

variable {B}

/-! ## 3. Walks -/

/-- A walk of Kneser steps from `L` to `L'`. -/
inductive Walk (B : LinearMap.BilinForm ℚ V) : AddSubgroup V → AddSubgroup V → Type _
  | nil (L : AddSubgroup V) : Walk B L L
  | cons {L L'' : AddSubgroup V} (K : KneserData B) (hL : K.L = L) (w : Walk B K.L' L'') : Walk B L L''

/-- The map of a walk: the composite of the maps of its steps. -/
noncomputable def Walk.iso : {L L' : AddSubgroup V} → Walk B L L' → ((V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ))
  | _, _, .nil _ => LinearMap.id
  | _, _, .cons K _ w => nbrIso B K.p K.v K.y ∘ₗ w.iso

/-- **A walk of steps is one isometry.** It carries `L' ⊕ U` onto `L ⊕ U` and keeps the form; a closed walk is an
automorphism of `L ⊕ U`. -/
theorem Walk.plane : ∀ {L L' : AddSubgroup V} (w : Walk B L L'),
    (plusU L').map w.iso.toAddMonoidHom = plusU L ∧ ∀ X Y, formU B (w.iso X) (w.iso Y) = formU B X Y
  | _, _, .nil L => by
    refine ⟨?_, fun _ _ => rfl⟩
    show (plusU L).map (AddMonoidHom.id _) = plusU L
    exact AddSubgroup.map_id _
  | _, _, .cons K hL w => by
    obtain ⟨h1, h2⟩ := w.plane
    refine ⟨?_, fun X Y => ?_⟩
    · show (plusU _).map ((nbrIso B K.p K.v K.y).toAddMonoidHom.comp w.iso.toAddMonoidHom) = plusU _
      rw [← AddSubgroup.map_map, h1, (kneser_plane K).1, hL]
    · show formU B (nbrIso B K.p K.v K.y (w.iso X)) (nbrIso B K.p K.v K.y (w.iso Y)) = formU B X Y
      rw [(kneser_plane K).2.2.1, h2]

/-! ## 4. Isometries of `V` -/

/-- An isometry of `V`, extended by the identity on the plane, carries `A ⊕ U` onto `g A ⊕ U`. -/
theorem plusU_map_prodMap {W : Type*} [AddCommGroup W] [Module ℚ W] (g : V →ₗ[ℚ] W) (A : AddSubgroup V) :
    (plusU A).map (g.prodMap LinearMap.id).toAddMonoidHom = plusU (A.map g.toAddMonoidHom) := by
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨hX1, ha, hb⟩ := mem_plusU.1 hX
    exact mem_plusU.2 ⟨⟨X.1, hX1, rfl⟩, ha, hb⟩
  · intro hZ
    obtain ⟨⟨x, hx, hxe⟩, ha, hb⟩ := mem_plusU.1 hZ
    exact ⟨(x, Z.2), mem_plusU.2 ⟨hx, ha, hb⟩, Prod.ext hxe rfl⟩

/-- **The map of a step is carried by isometries.** For an isometry `g : (V, B) → (W, B')`, the map of the step
`(g v, g y)` after `g ⊕ 1` is `g ⊕ 1` after the map of the step `(v, y)`. -/
theorem nbrIso_equivariant {W : Type*} [AddCommGroup W] [Module ℚ W] {B' : LinearMap.BilinForm ℚ W}
    (g : V →ₗ[ℚ] W) (hg : ∀ x x', B' (g x) (g x') = B x x') {p : ℚ} (hp : p ≠ 0) (v y : V) (X : V × ℚ × ℚ) :
    nbrIso B' p (g v) (g y) (g.prodMap LinearMap.id X) = g.prodMap LinearMap.id (nbrIso B p v y X) := by
  obtain ⟨x, a, b⟩ := X
  show nbrIso B' p (g v) (g y) (g x, a, b) = g.prodMap LinearMap.id (nbrIso B p v y (x, a, b))
  rw [nbrIso_apply B' hp, nbrIso_apply B hp]
  simp only [hg, LinearMap.prodMap_apply, LinearMap.id_apply, map_add, map_smul]

end General

/-! ## 5. Every rung -/

/-- **`E8^{k+1} ⊕ U` at every rung and every prime**: the step `RH.GlobalShtuka.rungStep`, plus the plane, is carried
onto `E8^{k+1} ⊕ U`. -/
theorem rung_plane (k p : ℕ) (hp : p.Prime) :
    (plusU (RH.GlobalShtuka.rungStep k p hp).L').map
        (nbrIso (halfDot (8 * (k + 1))) p (RH.GlobalShtuka.rungStep k p hp).v
          (RH.GlobalShtuka.rungStep k p hp).y).toAddMonoidHom =
      plusU (RH.GlobalShtuka.e8Rung k) := by
  have h := (kneser_plane (RH.GlobalShtuka.rungStep k p hp)).1
  rw [RH.GlobalShtuka.rungStep_L, RH.GlobalShtuka.rungStep_p] at h
  exact h

/-- **`D₄ ⊕ U` at every odd prime**: the step `RH.HurwitzShtuka.d4Kneser`, plus the plane, is carried onto
`D₄ ⊕ U`. -/
theorem d4_plane (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (plusU (RH.HurwitzShtuka.d4Kneser p hp hp2).L').map
        (nbrIso (RH.HurwitzShtuka.dotForm 4) p (RH.HurwitzShtuka.d4Kneser p hp hp2).v
          (RH.HurwitzShtuka.d4Kneser p hp hp2).y).toAddMonoidHom =
      plusU RH.HurwitzShtuka.d4 :=
  (kneser_plane (RH.HurwitzShtuka.d4Kneser p hp hp2)).1

/-- **Every step of `D₄` is an automorphism of `D₄ ⊕ U`.** `D₄` has one class
(`RH.BilliardBound.d4_kneser_one_class`): the neighbour is `g D₄` for an isometry `g` of `ℚ⁴`, and `g ⊕ 1` followed by
the map of the step carries `D₄ ⊕ U` onto itself and keeps the form. -/
theorem d4_step_aut (K : KneserData (RH.HurwitzShtuka.dotForm 4)) (hL : K.L = RH.HurwitzShtuka.d4) :
    ∃ g : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ),
      (plusU RH.HurwitzShtuka.d4).map
          (nbrIso (RH.HurwitzShtuka.dotForm 4) K.p K.v K.y ∘ₗ g.prodMap LinearMap.id).toAddMonoidHom =
        plusU RH.HurwitzShtuka.d4 ∧
      ∀ X Y, formU (RH.HurwitzShtuka.dotForm 4)
          ((nbrIso (RH.HurwitzShtuka.dotForm 4) K.p K.v K.y ∘ₗ g.prodMap LinearMap.id) X)
          ((nbrIso (RH.HurwitzShtuka.dotForm 4) K.p K.v K.y ∘ₗ g.prodMap LinearMap.id) Y) =
        formU (RH.HurwitzShtuka.dotForm 4) X Y := by
  obtain ⟨g, hg, hK⟩ := RH.BilliardBound.d4_kneser_one_class K hL
  refine ⟨g, ?_, fun X Y => ?_⟩
  · show (plusU RH.HurwitzShtuka.d4).map ((nbrIso (RH.HurwitzShtuka.dotForm 4) K.p K.v K.y).toAddMonoidHom.comp
        (g.prodMap LinearMap.id).toAddMonoidHom) = plusU RH.HurwitzShtuka.d4
    rw [← AddSubgroup.map_map, plusU_map_prodMap, ← hK, (kneser_plane K).1, hL]
  · show formU (RH.HurwitzShtuka.dotForm 4) (nbrIso (RH.HurwitzShtuka.dotForm 4) K.p K.v K.y (g.prodMap LinearMap.id X))
        (nbrIso (RH.HurwitzShtuka.dotForm 4) K.p K.v K.y (g.prodMap LinearMap.id Y)) = _
    rw [(kneser_plane K).2.2.1]
    simp only [formU, LinearMap.prodMap_apply, LinearMap.id_apply, hg]

/-- **Along every isotropic line of `E8 ⊕ E8` mod an odd prime**: the Kneser step of
`RH.EichlerRelation.e8e8_eichler_line` on the line of `u₀`, plus the plane, is carried onto `E8 ⊕ E8 ⊕ U`. -/
theorem e8e8_line_plane {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u0 : Fin 16 → ℚ}
    (hu0 : u0 ∈ RH.EichlerRelation.e8e8) {i : Fin 16} {a : ℤ} (hai : u0 i = a) (hpa : ¬ (p : ℤ) ∣ a) {m : ℤ}
    (hiso : halfDot 16 u0 u0 = 2 * p * m) :
    ∃ K : KneserData (halfDot 16), K.L = RH.EichlerRelation.e8e8 ∧ K.p = p ∧
      (∃ z ∈ RH.EichlerRelation.e8e8, K.v = u0 + (p : ℤ) • z) ∧
      (plusU K.L').map (nbrIso (halfDot 16) p K.v K.y).toAddMonoidHom = plusU RH.EichlerRelation.e8e8 := by
  obtain ⟨K, hL, hKp, hv, -⟩ := RH.EichlerRelation.e8e8_eichler_line hp hp2 hu0 hai hpa hiso
  refine ⟨K, hL, hKp, hv, ?_⟩
  have h := (kneser_plane K).1
  rw [hL, hKp] at h
  exact h

end RH.PlaneJoins

#print axioms RH.PlaneJoins.kneser_shtuka_plane
#print axioms RH.PlaneJoins.kneserReverse_L'
#print axioms RH.PlaneJoins.reverse_plane
#print axioms RH.PlaneJoins.nbrIso_reverse
#print axioms RH.PlaneJoins.Walk.plane
#print axioms RH.PlaneJoins.plusU_map_prodMap
#print axioms RH.PlaneJoins.nbrIso_equivariant
#print axioms RH.PlaneJoins.rung_plane
#print axioms RH.PlaneJoins.d4_plane
#print axioms RH.PlaneJoins.d4_step_aut
#print axioms RH.PlaneJoins.e8e8_line_plane
