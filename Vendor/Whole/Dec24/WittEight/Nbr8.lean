import Vendor.Whole.Dec24.WittEight.Neighbour
import Vendor.Whole.Dec24.WittEight.E8Two
import Vendor.Whole.Dec24.WittEight.Aut8
import Vendor.Whole.Dec24.PlaneJoins.NeighbourGenus16

/-!
# The rank-8 genus is the genus of the actual lattices of `ℝ⁸`

`Nbr8` of `Genus8.lean`: `E8 ⊂ ℝ⁸` has `e8Neighbours p` even unimodular `p`-neighbours, every prime `p`. A real neighbour is
Kneser's neighbour along a vector of `E8` (`RH.PlaneJoins.kneser_of_index`, over `ℝ`), so it is the image of a rational one
(`nbrs_eq_image`), and those are counted by the isotropic lines of `E8/pE8` (`e8_nbSet`). With `aut8`:

**`isGenusOfLattices_rank8`**: `RH.GlobalShtuka.IsGenusOfLattices` for the layer `e8Layer`, with no hypothesis.
-/

set_option autoImplicit false

namespace RH.WittEight

attribute [-instance] Classical.decEq Classical.propDecidable

open Matrix RH.AbsoluteShtuka RH.PlaneJoins RH.WittSixteen RH.GlobalShtuka

/-- Cartan coordinates to `ℝ⁸`. -/
noncomputable def Dm : (Fin 8 → ℚ) →+ (Fin 8 → ℝ) :=
  Eight.castQ.comp (cartanCoords.symm : (Fin 8 → ℚ) →+ (Fin 8 → ℚ))

theorem Dm_apply (c : Fin 8 → ℚ) : Dm c = Eight.castQ (cartanCoords.symm c) := rfl

theorem Dm_injective : Function.Injective Dm := fun _ _ h => cartanCoords.symm.injective (Eight.castQ_injective h)

theorem Dm_smul (q : ℚ) (c : Fin 8 → ℚ) : Dm (q • c) = (q : ℝ) • Dm c := by
  rw [Dm_apply, map_smul]
  funext i
  simp [Dm_apply, Eight.castQ_apply]

theorem bf_eq (c c' : Fin 8 → ℚ) : bf e8Gram c c' = halfDot 8 (cartanCoords.symm c) (cartanCoords.symm c') := by
  rw [← cartanQ_cartanCoords, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, bf, Matrix.toBilin'_apply',
    cartanQ_apply]
  rfl

theorem Dm_form (c c' : Fin 8 → ℚ) : halfDotR 8 (Dm c) (Dm c') = ((bf e8Gram c c' : ℚ) : ℝ) := by
  rw [bf_eq, halfDotR_apply, halfDot_apply, Dm_apply, Dm_apply, Eight.castQ_dot]
  push_cast
  rfl

theorem map_Dm (A : AddSubgroup (Fin 8 → ℚ)) :
    A.map Dm = Eight.latQ (A.map (cartanCoords.symm : (Fin 8 → ℚ) →+ (Fin 8 → ℚ))) := by
  rw [Eight.latQ, AddSubgroup.map_map]
  rfl

theorem lat_symm : (lat 8).map (cartanCoords.symm : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) = e8 := by
  have h : lat 8 = e8.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) := map_e8_cartanCoords.symm
  rw [h, AddSubgroup.map_map]
  convert AddSubgroup.map_id e8 using 2
  exact AddMonoidHom.ext fun x => cartanCoords.symm_apply_apply x

theorem map_Dm_lat : (lat 8).map Dm = e8R := by rw [map_Dm, lat_symm]; rfl

theorem mem_e8R_Dm {x : Fin 8 → ℝ} : x ∈ e8R ↔ ∃ u : Fin 8 → ℤ, Dm (castVec 8 u) = x := by
  rw [← map_Dm_lat]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, rfl⟩

/-- Kneser's sublattice, real and rational. -/
theorem map_kneserM (p : ℕ) (v : Fin 8 → ℚ) :
    (kneserM (bf e8Gram) (lat 8) p v).map Dm = RH.PlaneJoins.kM (halfDotR 8) e8R p (Dm v) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, z, hz⟩, rfl⟩
    refine ⟨by rw [← map_Dm_lat]; exact ⟨y, hy, rfl⟩, z, ?_⟩
    rw [Dm_form, hz]
    push_cast
    ring
  · rintro ⟨hx, z, hz⟩
    rw [← map_Dm_lat] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Dm_form] at hz
    exact ⟨y, ⟨hy, z, by exact_mod_cast hz⟩, rfl⟩

/-- The rational neighbour along an admissible vector is an even unimodular `p`-neighbour of `E8` in `ℝ⁸`. -/
theorem nbrG_good {p : ℕ} [Fact p.Prime] {v : Fin 8 → ℤ} (hv : IsAdm e8Gram p v) :
    IsEvenUnimodular ((nbrG e8Gram p v).map Dm) ∧ IsNeighbour p e8R ((nbrG e8Gram p v).map Dm) := by
  have hξ : RH.D16Rung.redModP 8 p v ∈ lineVecsG e8Gram p := (mem_lineVecsG e8Gram p).2 ⟨hv.1, red_isotropic e8Gram p hv⟩
  obtain ⟨K, hKL, -, hKL', h1, h2, -, -⟩ := kneser_of_line e8Gram p det_e8Gram (by norm_num) hξ
  rw [lineNbrG_eq e8Gram p det_e8Gram hξ hv rfl] at hKL'
  rw [← hKL']
  constructor
  · rw [map_Dm]
    have hint : ∀ x ∈ K.L'.map (cartanCoords.symm : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)),
        ∀ y ∈ K.L'.map (cartanCoords.symm : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)), ∃ t : ℤ, x ⬝ᵥ y = 2 * t := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz⟩ := K.integral_L' x hx y hy
      rw [bf_eq, halfDot_apply] at hz
      refine ⟨z, ?_⟩
      show cartanCoords.symm x ⬝ᵥ cartanCoords.symm y = _
      linarith
    refine ⟨Eight.latQ_even ?_, Eight.latQ_dual hint fun x hx => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := K.even_L' x hx
      rw [bf_eq, halfDot_apply] at hz
      refine ⟨z, ?_⟩
      show cartanCoords.symm x ⬝ᵥ cartanCoords.symm x = _
      linarith
    · obtain ⟨y, rfl⟩ := cartanCoords.symm.surjective x
      refine ⟨y, kneser_dual K (fun u hu => ?_) y fun u hu => ?_, rfl⟩
      · rw [hKL] at hu ⊢
        exact lat_unimodular e8Gram det_e8Gram hu
      · obtain ⟨t, ht⟩ := hx _ ⟨u, hu, rfl⟩
        have ht' : cartanCoords.symm y ⬝ᵥ cartanCoords.symm u = 2 * t := ht
        exact ⟨t, by rw [bf_eq, halfDot_apply, ht']; ring⟩
  · rw [hKL] at h1 h2
    unfold IsNeighbour
    rw [← map_Dm_lat, ← AddSubgroup.map_inf_eq _ _ _ Dm_injective,
      AddSubgroup.relIndex_map_map_of_injective _ _ Dm_injective,
      AddSubgroup.relIndex_map_map_of_injective _ _ Dm_injective]
    exact ⟨h1, h2⟩

/-- **The even unimodular `p`-neighbours of `E8` in `ℝ⁸` are the images of its Kneser neighbours.** -/
theorem nbrs_eq_image (p : ℕ) [Fact p.Prime] :
    {L' | IsEvenUnimodular L' ∧ IsNeighbour p e8R L'} = (fun A => A.map Dm) '' NbSet e8Gram p := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  ext L'
  constructor
  · rintro ⟨hEU, hN⟩
    obtain ⟨w, hw, hwL⟩ := exists_off_lat hp hN.2
    obtain ⟨hvL, ⟨z, hz⟩, -, hL'⟩ := kneser_of_index (halfDotR_symm 8) hp ((evenSD_iff e8R).1 e8R_isEvenUnimodular)
      ((evenSD_iff L').1 hEU) hN.1 hN.2 hw hwL
    obtain ⟨v, hv⟩ := mem_e8R_Dm.1 hvL
    have hwe : Dm ((p : ℚ)⁻¹ • castVec 8 v) = w := by
      rw [Dm_smul, hv, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), one_smul]
    have hadm : IsAdm e8Gram p v := by
      constructor
      · intro h0
        have hd : ∀ i, (p : ℤ) ∣ v i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h0 i)
        choose u hu using hd
        refine hwL (mem_e8R_Dm.2 ⟨u, ?_⟩)
        rw [← hwe]
        congr 1
        funext i
        show ((u i : ℤ) : ℚ) = (p : ℚ)⁻¹ * ((v i : ℤ) : ℚ)
        rw [hu]
        push_cast
        field_simp
      · refine ⟨z, ?_⟩
        rw [← hv, Dm_form, bf_cast, ← two_qz] at hz
        have h2 : ((qz e8Gram.U v : ℤ) : ℝ) = (((p : ℤ) ^ 2 * z : ℤ) : ℝ) := by
          push_cast at hz ⊢
          linarith
        exact_mod_cast h2
    refine ⟨nbrG e8Gram p v, ⟨v, hadm, rfl⟩, ?_⟩
    show (kneserM (bf e8Gram) (lat 8) p (castVec 8 v) ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • castVec 8 v)).map Dm = L'
    rw [AddSubgroup.map_sup, map_kneserM, AddMonoidHom.map_zmultiples, hwe, hv]
    exact hL'.symm
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact nbrG_good hv

/-- **`E8` has `e8Neighbours p` even unimodular `p`-neighbours in `ℝ⁸`**, every prime `p`, `2` included. -/
theorem nbr8 : Nbr8 := by
  intro p hp
  have := Fact.mk hp
  rw [nbrs_eq_image, Set.ncard_image_of_injective _ (AddSubgroup.map_injective Dm_injective), ← e8_nbSet p,
    Nat.card_coe_set_eq]

/-- **The rank-8 genus is the genus of the actual lattices of `ℝ⁸`**, every clause a theorem: one class, `|Aut E8|`, the
theta counts `240 σ₃(m)`, and `e8Neighbours p` neighbours at every prime. -/
theorem isGenusOfLattices_rank8 : IsGenusOfLattices (n := 8) e8Layer.genus.G e8Layer.cls :=
  isGenusOfLattices_rank8_of aut8 nbr8

end RH.WittEight

#print axioms RH.WittEight.Dm_apply
#print axioms RH.WittEight.Dm_injective
#print axioms RH.WittEight.Dm_smul
#print axioms RH.WittEight.bf_eq
#print axioms RH.WittEight.Dm_form
#print axioms RH.WittEight.map_Dm
#print axioms RH.WittEight.lat_symm
#print axioms RH.WittEight.map_Dm_lat
#print axioms RH.WittEight.mem_e8R_Dm
#print axioms RH.WittEight.map_kneserM
#print axioms RH.WittEight.nbrG_good
#print axioms RH.WittEight.nbrs_eq_image
#print axioms RH.WittEight.nbr8
#print axioms RH.WittEight.isGenusOfLattices_rank8
