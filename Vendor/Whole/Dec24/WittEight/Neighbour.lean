import Vendor.Whole.Dec24.WittEight.Mordell
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec24.PlaneJoins.TriangleStar

/-!
# `E8` has one class: its Kneser neighbours are `E8`, and every step is an automorphism of `E8 ⊕ U`

From `mordellRank8` (`Mordell.lean`).

* **`kneser_dual`**: Kneser's neighbour of a self-dual lattice is self-dual, for the tree's `KneserData` over any
  `ℚ`-space, with no dimension or determinant (rank 16: `RH.D16Rung.goodLat_nbV`; for a Gram matrix:
  `RH.PlaneJoins.nbrG_unimodular`).
* **`e8Kneser_isIsom`** (every prime), **`kneser_isIsom_e8`** (every `K` with `K.L = e8`): the neighbour is `E8`.
* **`kneser_plane_aut`, `e8_plane_aut`**: with `g` the isometry `L' → E8`, the inverse step `E8 ⊕ U → L' ⊕ U` of
  `RH.D16Rung.e8_plane` followed by `g ⊕ 1` is an automorphism of `E8 ⊕ U`. It sends the null vector `e` of the plane to a
  vector with `e`-coordinate `p`, so it is not `h ⊕ 1` for any `h`, and it differs from prime to prime.
* **`e8_star_aut`**: the same for `RH.PlaneJoins.e8_star_step`, an automorphism of the lattice of the `(2, 3, 7)` star.
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.AbsoluteShtuka RH.D16Rung

/-! ## 1. The neighbour is self-dual -/

section Dual

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

/-- **Kneser's neighbour of a self-dual lattice is self-dual.** For `x` integral on `L'`, let `k = p B(x, y)` (an integer,
`p y ∈ M`). Then `x − k w` is integral on `L = M + ℤ y`, so it is in `L`, and in `M`. -/
theorem kneser_dual (K : KneserData B) (hd : ∀ x, (∀ y ∈ K.L, ∃ z : ℤ, B x y = z) → x ∈ K.L) :
    ∀ x, (∀ y ∈ K.L', ∃ z : ℤ, B x y = z) → x ∈ K.L' := by
  intro x hx
  have hp0 := K.p_ne_zero
  have hpy : (K.p : ℤ) • K.y ∈ K.M :=
    ⟨K.L.zsmul_mem K.hy _, 1, by rw [map_zsmul, LinearMap.smul_apply, K.hyv, zsmul_eq_mul]; push_cast; ring⟩
  obtain ⟨k, hk⟩ := hx _ (K.M_le_L' hpy)
  rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast] at hk
  have huy : B (x - k • K.w) K.y = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, K.B_w_left, K.B_v_y, zsmul_eq_mul, ← hk]
    field_simp
    ring
  have huL : x - k • K.w ∈ K.L := by
    refine hd _ fun l hl => ?_
    obtain ⟨n, hn⟩ := K.integral l hl K.v K.hv
    have hm0 : B (l - n • K.y) K.v = 0 := by
      rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, K.hyv, hn, zsmul_eq_mul]
      ring
    have hm : l - n • K.y ∈ K.M := ⟨K.L.sub_mem hl (K.L.zsmul_mem K.hy n), 0, by rw [hm0]; simp⟩
    obtain ⟨z, hz⟩ := hx _ (K.M_le_L' hm)
    refine ⟨z, ?_⟩
    have h1 : B (x - k • K.w) l = B (x - k • K.w) (l - n • K.y) := by
      rw [map_sub (B (x - k • K.w)), map_zsmul, huy, smul_zero, sub_zero]
    have h2 : B K.w (l - n • K.y) = 0 := by rw [K.B_w_left, K.symm, hm0, mul_zero]
    rw [h1, map_sub B, LinearMap.sub_apply, map_zsmul B, LinearMap.smul_apply, h2, smul_zero, sub_zero, hz]
  refine K.mem_L'_iff.2 ⟨x - k • K.w, ⟨huL, ?_⟩, k, sub_add_cancel _ _⟩
  obtain ⟨a, ha⟩ := hx _ K.w_mem_L'
  obtain ⟨b, hb⟩ := K.integral_L' _ K.w_mem_L' _ K.w_mem_L'
  refine ⟨a - k * b, ?_⟩
  have h3 : B (x - k • K.w) K.w = a - k * b := by
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, ha, hb, zsmul_eq_mul]
  rw [K.B_w_right] at h3
  push_cast
  rw [← h3]
  field_simp

end Dual

/-! ## 2. Even unimodular lattices of `ℚ⁸` in the form `halfDot 8` -/

/-- `mordell_equiv` for `halfDot 8`. -/
theorem mordell_halfDot {A : AddSubgroup (Fin 8 → ℚ)} (hint : IsIntegral (halfDot 8) A) (heven : IsEven (halfDot 8) A)
    (hdual : ∀ x, (∀ y ∈ A, ∃ z : ℤ, halfDot 8 x y = z) → x ∈ A) :
    ∃ g : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      e8 = A.map (g : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) := by
  refine mordell_equiv (fun x hx y hy => ?_) (fun x hx => ?_) (fun x hx => hdual x fun y hy => ?_)
  · obtain ⟨z, hz⟩ := hint x hx y hy
    rw [halfDot_apply] at hz
    exact ⟨z, by linarith⟩
  · obtain ⟨z, hz⟩ := heven x hx
    rw [halfDot_apply] at hz
    exact ⟨z, by linarith⟩
  · obtain ⟨z, hz⟩ := hx y hy
    exact ⟨z, by rw [halfDot_apply, hz]; ring⟩

theorem e8_dual_halfDot : ∀ x, (∀ y ∈ e8, ∃ z : ℤ, halfDot 8 x y = z) → x ∈ e8 := fun x hx =>
  e8_dual x fun y hy => by
    obtain ⟨z, hz⟩ := hx y hy
    rw [halfDot_apply] at hz
    exact ⟨z, by linarith⟩

/-- **Every Kneser neighbour of a self-dual lattice of `ℚ⁸` is `E8`**, with the isometry invertible. -/
theorem kneser_equiv (K : KneserData (halfDot 8)) (hd : ∀ x, (∀ y ∈ K.L, ∃ z : ℤ, halfDot 8 x y = z) → x ∈ K.L) :
    ∃ g : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      e8 = K.L'.map (g : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) :=
  mordell_halfDot K.integral_L' K.even_L' (kneser_dual K hd)

/-- **`E8` has one class**: every neighbour of `e8`, at every prime and along every vector, is `e8`. -/
theorem kneser_isIsom_e8 (K : KneserData (halfDot 8)) (hL : K.L = e8) : IsIsom K.L' e8 := by
  obtain ⟨g, hg, hgA⟩ := kneser_equiv K (by rw [hL]; exact e8_dual_halfDot)
  exact ⟨g.toLinearMap, hg, hgA.symm⟩

/-- **At every prime `p` the neighbour of `RH.AbsoluteShtuka.e8Kneser` is `e8`.** -/
theorem e8Kneser_isIsom (p : ℕ) (hp : p.Prime) : IsIsom (e8Kneser p hp).L' e8 :=
  kneser_isIsom_e8 (e8Kneser p hp) rfl

/-! ## 3. The step is an automorphism of `E8 ⊕ U` -/

theorem map_plusU {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W)
    (A : AddSubgroup V) :
    (plusU A).map (f.prodMap (LinearMap.id : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ)).toAddMonoidHom = plusU (A.map f.toAddMonoidHom) := by
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨hX1, ha, hb⟩ := mem_plusU.1 hX
    exact mem_plusU.2 ⟨⟨X.1, hX1, rfl⟩, ha, hb⟩
  · intro hZ
    obtain ⟨⟨x, hx, hxe⟩, ha, hb⟩ := mem_plusU.1 hZ
    exact ⟨(x, Z.2), mem_plusU.2 ⟨hx, ha, hb⟩, Prod.ext hxe rfl⟩

/-- The `e`-coordinate of the image of `e` under the inverse step is `p`. -/
theorem nbrIsoInv_e {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (p : ℚ) (v y : V) :
    (nbrIsoInv B p v y (0, 1, 0)).2.1 = p := by
  simp [nbrIsoInv, shearE_apply, boostU_apply, shearF_apply]

/-- **A Kneser step of `E8`, followed by the isometry of its neighbour with `E8`, is an automorphism of `E8 ⊕ U`.** It
keeps the form, carries `E8 ⊕ U` onto itself, and moves the plane: the `e`-coordinate of the image of `e` is `p`. -/
theorem kneser_plane_aut (K : KneserData (halfDot 8)) (hL : K.L = e8) :
    ∃ g : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      K.L'.map g.toLinearMap.toAddMonoidHom = e8 ∧
      (plusU e8).map (g.toLinearMap.prodMap LinearMap.id ∘ₗ nbrIsoInv (halfDot 8) K.p K.v K.y).toAddMonoidHom =
        plusU e8 ∧
      (∀ X Y, formU (halfDot 8) ((g.toLinearMap.prodMap LinearMap.id ∘ₗ nbrIsoInv (halfDot 8) K.p K.v K.y) X)
        ((g.toLinearMap.prodMap LinearMap.id ∘ₗ nbrIsoInv (halfDot 8) K.p K.v K.y) Y) = formU (halfDot 8) X Y) ∧
      ((g.toLinearMap.prodMap LinearMap.id ∘ₗ nbrIsoInv (halfDot 8) K.p K.v K.y) (0, 1, 0)).2.1 = K.p := by
  obtain ⟨g, hg, hgA⟩ := kneser_equiv K (by rw [hL]; exact e8_dual_halfDot)
  have hgA' : K.L'.map g.toLinearMap.toAddMonoidHom = e8 := hgA.symm
  obtain ⟨-, h2, -, h4, -⟩ := kneser_plane K
  refine ⟨g, hg, hgA', ?_, fun X Y => ?_, nbrIsoInv_e _ _ _ _⟩
  · rw [hL] at h2
    have h := map_plusU g.toLinearMap K.L'
    rw [← h2, hgA', AddSubgroup.map_map] at h
    exact h
  · rw [← h4 X Y]
    simp only [formU, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply, halfDot_apply,
      LinearEquiv.coe_coe, hg]

/-- **`RH.D16Rung.e8_plane` closed up**: at every prime `p` the step of `E8`, followed by the isometry of the neighbour with
`E8`, is an automorphism of `E8 ⊕ U` that sends `e` to a vector with `e`-coordinate `p`. -/
theorem e8_plane_aut (p : ℕ) (hp : p.Prime) :
    ∃ g : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
      (e8Kneser p hp).L'.map g.toLinearMap.toAddMonoidHom = e8 ∧
      (plusU e8).map (g.toLinearMap.prodMap LinearMap.id ∘ₗ
        nbrIsoInv (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y).toAddMonoidHom = plusU e8 ∧
      (∀ X Y, formU (halfDot 8)
        ((g.toLinearMap.prodMap LinearMap.id ∘ₗ nbrIsoInv (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y) X)
        ((g.toLinearMap.prodMap LinearMap.id ∘ₗ nbrIsoInv (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y) Y) =
          formU (halfDot 8) X Y) ∧
      ((g.toLinearMap.prodMap LinearMap.id ∘ₗ
        nbrIsoInv (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y) (0, 1, 0)).2.1 = p :=
  kneser_plane_aut (e8Kneser p hp) rfl

/-! ## 4. The same on the `(2, 3, 7)` star -/

open RH.PlaneJoins

/-- **`RH.PlaneJoins.e8_star_step` closed up**: at every prime `p` there is an isometry `h` of the Cartan form carrying
`ℤ⁸` onto the neighbour in Cartan coordinates, and `h ⊕ 1` followed by the step `starStep` is an automorphism of the
lattice of the `(2, 3, 7)` star: it keeps the star's form and carries `starLat` onto itself. -/
theorem e8_star_aut (p : ℕ) (hp : p.Prime) :
    ∃ h : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ x y, cartanQ (h x) (h y) = cartanQ x y) ∧
      intLat.map h.toLinearMap.toAddMonoidHom =
        (e8Kneser p hp).L'.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) ∧
      (∀ v w, starQB
        ((starStep (e8KneserC p hp) ∘ₗ starMapQ.toLinearMap ∘ₗ h.toLinearMap.prodMap LinearMap.id ∘ₗ
          starMapQ.symm.toLinearMap) v)
        ((starStep (e8KneserC p hp) ∘ₗ starMapQ.toLinearMap ∘ₗ h.toLinearMap.prodMap LinearMap.id ∘ₗ
          starMapQ.symm.toLinearMap) w) = starQB v w) ∧
      starLat.map (starStep (e8KneserC p hp) ∘ₗ starMapQ.toLinearMap ∘ₗ h.toLinearMap.prodMap LinearMap.id ∘ₗ
        starMapQ.symm.toLinearMap).toAddMonoidHom = starLat := by
  obtain ⟨g, hg, hgA⟩ := kneser_equiv (e8Kneser p hp) e8_dual_halfDot
  let h : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ) := (cartanCoords.symm.trans g.symm).trans cartanCoords
  have hh : ∀ x, h x = cartanCoords (g.symm (cartanCoords.symm x)) := fun _ => rfl
  have hiso : ∀ x y, cartanQ (h x) (h y) = cartanQ x y := fun x y => by
    obtain ⟨a, rfl⟩ := cartanCoords.surjective x
    obtain ⟨b, rfl⟩ := cartanCoords.surjective y
    rw [hh, hh, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, cartanQ_cartanCoords,
      cartanQ_cartanCoords, halfDot_apply, halfDot_apply, ← hg (g.symm a) (g.symm b), LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hmap : intLat.map h.toLinearMap.toAddMonoidHom =
      (e8Kneser p hp).L'.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) := by
    rw [← map_e8_cartanCoords, hgA, AddSubgroup.map_map, AddSubgroup.map_map]
    congr 1
    refine AddMonoidHom.ext fun x => ?_
    show cartanCoords (g.symm (cartanCoords.symm (cartanCoords (g x)))) = cartanCoords x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨h, hiso, hmap, fun v w => ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := starMapQ.surjective v
    obtain ⟨Y, rfl⟩ := starMapQ.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [starStep_isometry, starQB_starMapQ, starQB_starMapQ]
    simp only [formU, LinearMap.prodMap_apply, LinearMap.id_apply, LinearEquiv.coe_coe, hiso]
  · have h1 : starLat.map starMapQ.symm.toLinearMap.toAddMonoidHom = plusU intLat := by
      rw [← map_starMapQ, AddSubgroup.map_map]
      convert AddSubgroup.map_id (plusU intLat) using 2
      ext X : 1
      exact starMapQ.symm_apply_apply X
    have h2 := map_plusU h.toLinearMap intLat
    rw [hmap] at h2
    have h3 := e8_star_step p hp
    rw [← h2, ← h1, AddSubgroup.map_map, AddSubgroup.map_map] at h3
    exact h3

end RH.WittEight

#print axioms RH.WittEight.kneser_dual
#print axioms RH.WittEight.mordell_halfDot
#print axioms RH.WittEight.e8_dual_halfDot
#print axioms RH.WittEight.kneser_equiv
#print axioms RH.WittEight.kneser_isIsom_e8
#print axioms RH.WittEight.e8Kneser_isIsom
#print axioms RH.WittEight.map_plusU
#print axioms RH.WittEight.nbrIsoInv_e
#print axioms RH.WittEight.kneser_plane_aut
#print axioms RH.WittEight.e8_plane_aut
#print axioms RH.WittEight.e8_star_aut
