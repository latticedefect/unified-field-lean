import Mathlib
import Vendor.Whole.Dec24.WittRoots.Genus16
import Vendor.Whole.Dec24.WittSixteen.Witt

/-!
# The neighbour clause of the rank-16 genus of the actual lattices

Tom, 2026-12-24: "yeah I wouldn't just focus on 167 and brandt".

`RH.WittRoots.NbrClause16 cls16` is the last clause of `RH.GlobalShtuka.IsGenusOfLattices (rank16 genusNbr) cls16`:
at every prime `p`, for every even unimodular lattice `L` of `ℝ¹⁶` and every class `j`, the table entry
`nbr p (cls16 L) j` is the number of even unimodular `L'` of class `j` with `[L : L ∩ L'] = [L' : L ∩ L'] = p`.

* **Every index-neighbour is a Kneser neighbour** (`EvenSD`, `kM`, `exists_off_lat`, `smul_mem_inf`,
  `kneser_of_index`), for any symmetric form over any field of characteristic `0`, every rank, every prime: if `L` and
  `L'` are even and self-dual with both indices `p`, then `p L' ⊆ L ∩ L'`; for any `w ∈ L' \ L` the vector `v = p w`
  lies in `L`, `B(v, v) ∈ 2p²ℤ`, `L ∩ L' = {x ∈ L : B(x, v) ∈ pℤ}` (self-duality of `L` makes this subgroup proper,
  and `p` is prime), and `L' = (L ∩ L') + ℤ w`. Over `ℚ¹⁶` with `½ x · y` (`index_nbr_eq_nbV`): every `GoodLat`
  index-neighbour is `RH.D16Rung.nbV A p v` for an admissible `v`, so (`RH.PlaneJoins.stepNbrs_eq_NbV`) a Kneser step.
  Over `ℝⁿ` (`evenSD_iff`): `RH.GlobalShtuka.IsEvenUnimodular` is `EvenSD (halfDotR n)`.
* **Real to rational** (`evenUnimodR_of_goodLat`, `isometricR_of_isIsom`, `cls16_realOf`, `realNbrs_model`): for the
  two models `realOf '' latA (classGen i)`, the real even unimodular index-neighbours of class `j` are exactly the
  images of the rational Kneser steps of class `j` (`RH.PlaneJoins.StepNbrs`), and the real class map
  `RH.WittRoots.cls16` of an image is the rational `RH.PlaneJoins.cls16` (rational Witt `RH.WittSixteen.wittRank16`,
  base change `RH.WittRoots.WittReal.extendR`, `RH.D16Rung.d16_not_e8e8`, `RH.WittRoots.not_isometric_d16R`).
* **Transport** (`map_iso_mem`, `ncard_transport`): real isometries carry even unimodularity, both indices and the
  class, so the count for `L` is the count for its model (`RH.WittSixteen.wittRank16_real`).
* **`nbrClause16`**: with `RH.PlaneJoins.nbr_eq_card_steps`, the clause at every prime, `2` included.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka

/-! ## 1. Every index-neighbour is a Kneser neighbour -/

section Converse

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `L` is even and self-dual for `B`: `B(x, x) ∈ 2ℤ` on `L`, and `L = {x : B(x, y) ∈ ℤ for all y ∈ L}`. -/
def EvenSD (B : LinearMap.BilinForm K V) (L : AddSubgroup V) : Prop :=
  (∀ x ∈ L, ∃ z : ℤ, B x x = 2 * z) ∧ ∀ x, (∀ y ∈ L, ∃ z : ℤ, B x y = z) ↔ x ∈ L

/-- Kneser's `{x ∈ L : B(x, v) ∈ pℤ}`. -/
def kM (B : LinearMap.BilinForm K V) (L : AddSubgroup V) (p : ℕ) (v : V) : AddSubgroup V where
  carrier := {x | x ∈ L ∧ ∃ z : ℤ, B x v = p * z}
  add_mem' := by
    rintro x x' ⟨hx, z, hz⟩ ⟨hx', z', hz'⟩
    exact ⟨L.add_mem hx hx', z + z', by simp only [map_add, LinearMap.add_apply, hz, hz']; push_cast; ring⟩
  zero_mem' := ⟨L.zero_mem, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨hx, z, hz⟩
    exact ⟨L.neg_mem hx, -z, by simp only [map_neg, LinearMap.neg_apply, hz]; push_cast; ring⟩

theorem mem_kM {B : LinearMap.BilinForm K V} {L : AddSubgroup V} {p : ℕ} {v x : V} :
    x ∈ kM B L p v ↔ x ∈ L ∧ ∃ z : ℤ, B x v = p * z := Iff.rfl

/-- A neighbour of index `p` has a vector off `L`. -/
theorem exists_off_lat {L L' : AddSubgroup V} {p : ℕ} (hp : p.Prime) (hN' : (L ⊓ L').relIndex L' = p) :
    ∃ w ∈ L', w ∉ L := by
  by_contra h
  push Not at h
  have hle : L' ≤ L ⊓ L' := fun x hx => ⟨h x hx, hx⟩
  rw [AddSubgroup.relIndex_eq_one.2 hle] at hN'
  exact hp.one_lt.ne hN'

/-- `p L' ⊆ L ∩ L'` when `[L' : L ∩ L'] = p`. -/
theorem smul_mem_inf {L L' : AddSubgroup V} {p : ℕ} (hN' : (L ⊓ L').relIndex L' = p) {y : V} (hy : y ∈ L') :
    (p : K) • y ∈ L ⊓ L' := by
  have h := AddSubgroup.nsmul_relIndex_mem (L ⊓ L') hy
  rw [hN'] at h
  rwa [Nat.cast_smul_eq_nsmul]

/-- **Every index-neighbour is Kneser's neighbour along `v = p w`.** -/
theorem kneser_of_index {B : LinearMap.BilinForm K V} (hB : ∀ x y, B x y = B y x) {L L' : AddSubgroup V} {p : ℕ}
    (hp : p.Prime) (hL : EvenSD B L) (hL' : EvenSD B L') (hN : (L ⊓ L').relIndex L = p)
    (hN' : (L ⊓ L').relIndex L' = p) {w : V} (hw : w ∈ L') (hwL : w ∉ L) :
    (p : K) • w ∈ L ∧ (∃ z : ℤ, B ((p : K) • w) ((p : K) • w) = 2 * (p : K) ^ 2 * z) ∧
      L ⊓ L' = kM B L p ((p : K) • w) ∧ L' = kM B L p ((p : K) • w) ⊔ AddSubgroup.zmultiples w := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvM : (p : K) • w ∈ L ⊓ L' := smul_mem_inf hN' hw
  have hint' : ∀ x ∈ L', ∀ y ∈ L', ∃ z : ℤ, B x y = z := fun x hx => (hL'.2 x).2 hx
  have hBv : ∀ x, B x ((p : K) • w) = (p : K) * B x w := fun x => by rw [map_smul, smul_eq_mul]
  have hMk : L ⊓ L' ≤ kM B L p ((p : K) • w) := fun x hx => by
    obtain ⟨z, hz⟩ := hint' x hx.2 w hw
    exact ⟨hx.1, z, by rw [hBv, hz]⟩
  have hkL : kM B L p ((p : K) • w) ≤ L := fun x hx => hx.1
  have hnot : ¬ L ≤ kM B L p ((p : K) • w) := by
    intro h
    apply hwL
    refine (hL.2 w).1 fun y hy => ?_
    obtain ⟨-, z, hz⟩ := h hy
    refine ⟨z, ?_⟩
    rw [hB, ← mul_right_inj' hp0, ← hBv]
    exact hz
  -- `L ∩ L' = kM`
  have h1 := AddSubgroup.relIndex_mul_relIndex _ _ _ hMk hkL
  rw [hN] at h1
  have h2 : (kM B L p ((p : K) • w)).relIndex L ≠ 1 := fun h => hnot (AddSubgroup.relIndex_eq_one.1 h)
  have h3 : (L ⊓ L').relIndex (kM B L p ((p : K) • w)) = 1 := by
    rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ h1) with h | h
    · exact absurd h h2
    · rw [h] at h1
      exact Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans (one_mul p).symm)
  have hMeq : L ⊓ L' = kM B L p ((p : K) • w) := le_antisymm hMk (AddSubgroup.relIndex_eq_one.1 h3)
  -- `L' = (L ∩ L') + ℤ w`
  have hMN : L ⊓ L' ≤ L ⊓ L' ⊔ AddSubgroup.zmultiples w := le_sup_left
  have hNL' : L ⊓ L' ⊔ AddSubgroup.zmultiples w ≤ L' := sup_le inf_le_right ((AddSubgroup.zmultiples_le).2 hw)
  have g1 := AddSubgroup.relIndex_mul_relIndex _ _ _ hMN hNL'
  rw [hN'] at g1
  have g2 : (L ⊓ L').relIndex (L ⊓ L' ⊔ AddSubgroup.zmultiples w) ≠ 1 := fun h =>
    hwL ((AddSubgroup.relIndex_eq_one.1 h) (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples w))).1
  have g3 : (L ⊓ L' ⊔ AddSubgroup.zmultiples w).relIndex L' = 1 := by
    rcases (Nat.dvd_prime hp).1 (Dvd.intro _ g1) with h | h
    · exact absurd h g2
    · rw [h] at g1
      exact Nat.eq_of_mul_eq_mul_left hp.pos (g1.trans (mul_one p).symm)
  have hL'eq : L' = L ⊓ L' ⊔ AddSubgroup.zmultiples w := le_antisymm (AddSubgroup.relIndex_eq_one.1 g3) hNL'
  obtain ⟨z, hz⟩ := hL'.1 w hw
  refine ⟨hvM.1, ⟨z, ?_⟩, hMeq, ?_⟩
  · rw [hBv, hB, hBv, hz]
    ring
  · conv_lhs => rw [hL'eq]
    rw [hMeq]

end Converse

/-! ## 2. The forms -/

/-- `½ x · y` on `ℝⁿ`. -/
noncomputable def halfDotR (n : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (x ⬝ᵥ y) / 2)
    (fun x x' y => by rw [add_dotProduct, add_div])
    (fun c x y => by rw [smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_div_assoc])
    (fun x y y' => by rw [dotProduct_add, add_div])
    (fun c x y => by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc])

theorem halfDotR_apply (n : ℕ) (x y : Fin n → ℝ) : halfDotR n x y = (x ⬝ᵥ y) / 2 := rfl

theorem halfDotR_symm (n : ℕ) (x y : Fin n → ℝ) : halfDotR n x y = halfDotR n y x := by
  rw [halfDotR_apply, halfDotR_apply, dotProduct_comm]

/-- **`IsEvenUnimodular` is `EvenSD` for `½ x · y`.** -/
theorem evenSD_iff {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) :
    RH.GlobalShtuka.IsEvenUnimodular L ↔ EvenSD (halfDotR n) L := by
  have e1 : ∀ x y : Fin n → ℝ, (∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ ∃ z : ℤ, halfDotR n x y = z := fun x y =>
    ⟨fun ⟨z, hz⟩ => ⟨z, by rw [halfDotR_apply, hz]; ring⟩,
      fun ⟨z, hz⟩ => ⟨z, by rw [halfDotR_apply] at hz; linarith⟩⟩
  have e2 : ∀ x : Fin n → ℝ, (∃ z : ℤ, x ⬝ᵥ x = 4 * z) ↔ ∃ z : ℤ, halfDotR n x x = 2 * z := fun x =>
    ⟨fun ⟨z, hz⟩ => ⟨z, by rw [halfDotR_apply, hz]; ring⟩,
      fun ⟨z, hz⟩ => ⟨z, by rw [halfDotR_apply] at hz; linarith⟩⟩
  unfold RH.GlobalShtuka.IsEvenUnimodular EvenSD
  simp only [e1, e2]

/-- `GoodLat` is `EvenSD` for `½ x · y` on `ℚ¹⁶`. -/
theorem evenSD_of_goodLat {A : AddSubgroup V16} (hA : GoodLat A) : EvenSD (halfDot 16) A := by
  refine ⟨fun x hx => ?_, fun x => ⟨fun h => hA.dual x fun y hy => ?_, fun hx y hy => ?_⟩⟩
  · obtain ⟨t, ht⟩ := hA.even x hx
    exact ⟨t, by rw [halfDot_apply, ht]; ring⟩
  · obtain ⟨z, hz⟩ := h y hy
    exact ⟨z, by rw [halfDot_apply] at hz; linarith⟩
  · obtain ⟨t, ht⟩ := hA.integral x hx y hy
    exact ⟨t, by rw [halfDot_apply, ht]; ring⟩

theorem kM_halfDot (A : AddSubgroup V16) (p : ℕ) (v : V16) : kM (halfDot 16) A p v = subV A p v := by
  ext x
  rw [mem_kM, mem_subV, halfDot_apply]
  constructor
  · rintro ⟨hx, z, hz⟩
    exact ⟨hx, z, by linarith⟩
  · rintro ⟨hx, z, hz⟩
    exact ⟨hx, z, by rw [hz]; ring⟩

/-- **Over `ℚ¹⁶`: every even unimodular index-neighbour is a Kneser neighbour `nbV A p v`.** -/
theorem index_nbr_eq_nbV {A A' : AddSubgroup V16} {p : ℕ} (hp : p.Prime) (hA : GoodLat A) (hA' : GoodLat A')
    (hN : (A ⊓ A').relIndex A = p) (hN' : (A ⊓ A').relIndex A' = p) : ∃ v, AdmV A p v ∧ A' = nbV A p v := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨w, hw, hwA⟩ := exists_off_lat hp hN'
  obtain ⟨hv, ⟨z, hz⟩, -, hA'eq⟩ :=
    kneser_of_index (halfDot_symm 16) hp (evenSD_of_goodLat hA) (evenSD_of_goodLat hA') hN hN' hw hwA
  have hwv : (p : ℚ)⁻¹ • ((p : ℚ) • w) = w := inv_smul_smul₀ hp0 w
  refine ⟨(p : ℚ) • w, ⟨hv, by rw [hwv]; exact hwA, z, ?_⟩, ?_⟩
  · rw [halfDot_apply] at hz
    linarith
  · rw [nbV, ← kM_halfDot, hwv]
    exact hA'eq

/-! ## 3. Real points of rational lattices -/

open RH.WittRoots (realOf realOf_apply e8e8R d16R EvenUnimodR IsometricR)

theorem realOf_smul (c : ℚ) (x : V16) : realOf (c • x) = (c : ℝ) • realOf x := by
  funext i
  simp [realOf_apply]

theorem realOf_inj : Function.Injective realOf := RH.WittRoots.D16Aut.realOf_injective

theorem rdot (x y : V16) : realOf x ⬝ᵥ realOf y = ((x ⬝ᵥ y : ℚ) : ℝ) := RH.WittRoots.WittReal.realOf_dot x y

theorem realOf_single (i : Fin 16) : realOf (Pi.single i 1 : V16) = Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [realOf_apply]
  · simp [realOf_apply, hj]

/-- The real points of a `GoodLat` containing a multiple of each basis vector are even unimodular in `ℝ¹⁶`. -/
theorem evenUnimodR_of_goodLat {A : AddSubgroup V16} (hA : GoodLat A)
    (hN : ∀ i : Fin 16, ∃ c : ℚ, c ≠ 0 ∧ c • (Pi.single i 1 : V16) ∈ A) : EvenUnimodR (A.map realOf) := by
  refine ⟨?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := hA.even y hy
    exact ⟨t, by rw [rdot, ht]; push_cast; ring⟩
  · have hint : ∀ i, ∃ q : ℚ, x i = q := by
      intro i
      obtain ⟨c, hc, hcA⟩ := hN i
      obtain ⟨z, hz⟩ := hx _ ⟨_, hcA, rfl⟩
      refine ⟨2 * z / c, ?_⟩
      have h1 : x ⬝ᵥ realOf (c • (Pi.single i 1 : V16)) = (c : ℝ) * x i := by
        rw [realOf_smul, dotProduct_smul, smul_eq_mul, realOf_single, dotProduct_single, mul_one]
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      rw [h1] at hz
      push_cast
      field_simp
      linarith
    choose q hq using hint
    have hxq : x = realOf q := funext fun i => by rw [realOf_apply, hq]
    refine ⟨q, hA.dual _ fun y hy => ?_, hxq.symm⟩
    obtain ⟨t, ht⟩ := hx (realOf y) ⟨y, hy, rfl⟩
    refine ⟨t, ?_⟩
    rw [hxq, rdot] at ht
    exact_mod_cast ht
  · rintro ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    obtain ⟨t, ht⟩ := hA.integral y hy y' hy'
    exact ⟨t, by rw [rdot, ht]; push_cast; ring⟩

theorem two_single_mem (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) (i : Fin 16) :
    (2 : ℚ) • (Pi.single i 1 : V16) ∈ latA gen := by
  have h := RH.D16Rung.mem_latA.2 ⟨_, RH.D16Rung.two_smul_mem gen (Pi.single i (1 : ℤ)), rfl⟩
  convert h using 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [RH.D16Rung.toQ_apply]
  · simp [RH.D16Rung.toQ_apply, hj]

theorem single_mem_nbV {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (hA : GoodLat (latA gen)) {p : ℕ}
    (hp : p.Prime) {w : V16} (hw : AdmV (latA gen) p w) (i : Fin 16) :
    ∃ c : ℚ, c ≠ 0 ∧ c • (Pi.single i 1 : V16) ∈ nbV (latA gen) p w := by
  have h2 := two_single_mem gen i
  obtain ⟨t, ht⟩ := hA.integral _ h2 w hw.1
  refine ⟨(p : ℚ) * 2, mul_ne_zero (by exact_mod_cast hp.ne_zero) two_ne_zero, AddSubgroup.mem_sup_left ⟨?_, t, ?_⟩⟩
  · rw [mul_smul, Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem _ h2 p
  · rw [mul_smul, smul_dotProduct, ht, smul_eq_mul]
    ring

/-- **A rational isometry is a real isometry of the real points.** -/
theorem isometricR_of_isIsom {A B : AddSubgroup V16} (h : IsIsom A B) : IsometricR (A.map realOf) (B.map realOf) := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨ψR, hψR, hψRr⟩ := RH.WittRoots.WittReal.extendR f hf
  let e := LinearEquiv.ofInjectiveEndo ψR (RH.WittRoots.WittReal.dot_injectiveR hψR)
  have he : ∀ x, e x = ψR x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo ψR _) x
  refine ⟨e, fun x y => by rw [he, he, hψR], ?_⟩
  ext x
  simp only [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨realOf z, ⟨z, hz, rfl⟩, ?_⟩
    show e (realOf z) = realOf (f z)
    rw [he, hψRr]
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨f z, ⟨z, hz, rfl⟩, ?_⟩
    show realOf (f z) = e (realOf z)
    rw [he, hψRr]

/-- **The real class of the real points is the rational class.** -/
theorem cls16_realOf {A : AddSubgroup V16} (hA : GoodLat A) : RH.WittRoots.cls16 (A.map realOf) = cls16 A := by
  rcases RH.WittSixteen.wittRank16 A hA with h | h
  · rw [cls16_eq_zero.2 h]
    exact RH.WittRoots.cls16_of_isometric (isometricR_of_isIsom h)
  · rw [cls16_eq_one.2 fun h' => d16_not_e8e8 (h.symm'.trans h')]
    exact RH.WittRoots.cls16_of_not_isometric fun hE =>
      RH.WittRoots.not_isometric_d16R ((isometricR_of_isIsom h).symm.trans hE)

theorem relIndex_realOf (A B : AddSubgroup V16) : (A.map realOf).relIndex (B.map realOf) = A.relIndex B :=
  AddSubgroup.relIndex_map_map_of_injective A B realOf_inj

theorem inf_realOf (A B : AddSubgroup V16) : A.map realOf ⊓ B.map realOf = (A ⊓ B).map realOf :=
  (AddSubgroup.map_inf_eq A B realOf realOf_inj).symm

theorem map_subV {A : AddSubgroup V16} {p : ℕ} {v0 : V16} :
    (subV A p v0).map realOf = kM (halfDotR 16) (A.map realOf) p (realOf v0) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, t, ht⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, t, by rw [halfDotR_apply, rdot, ht]; push_cast; ring⟩
  · rintro ⟨⟨y, hy, rfl⟩, t, ht⟩
    refine ⟨y, ⟨hy, t, ?_⟩, rfl⟩
    rw [halfDotR_apply, rdot] at ht
    have : ((y ⬝ᵥ v0 : ℚ) : ℝ) = ((2 * p * t : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem goodLat_classGen (i : Fin 2) : GoodLat (latA (classGen i)) := by
  fin_cases i
  · exact goodLat_E
  · exact goodLat_D

theorem evenUnimodR_model (i : Fin 2) : EvenUnimodR ((latA (classGen i)).map realOf) :=
  evenUnimodR_of_goodLat (goodLat_classGen i) fun k => ⟨2, two_ne_zero, two_single_mem _ k⟩

/-! ## 4. The neighbours of the two models are the images of the rational steps -/

/-- The even unimodular `p`-neighbours of class `j` of a lattice of `ℝ¹⁶`, as in `NbrClause16`. -/
def realNbrs (p : ℕ) (L : AddSubgroup (Fin 16 → ℝ)) (j : Fin 2) : Set (AddSubgroup (Fin 16 → ℝ)) :=
  {L' | RH.GlobalShtuka.IsEvenUnimodular L' ∧ RH.GlobalShtuka.IsNeighbour p L L' ∧ RH.WittRoots.cls16 L' = j}

/-- **For the two models, the real neighbours are the real points of the rational Kneser steps.** -/
theorem realNbrs_model {p : ℕ} (hp : p.Prime) (i j : Fin 2) :
    realNbrs p ((latA (classGen i)).map realOf) j =
      (fun A' => A'.map realOf) '' {A' | A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j} := by
  have hA := goodLat_classGen i
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  ext L'
  constructor
  · rintro ⟨hEU, hN, hj⟩
    have hsd := (evenSD_iff L').1 hEU
    have hsdL := (evenSD_iff ((latA (classGen i)).map realOf)).1 (evenUnimodR_model i)
    obtain ⟨w, hw, hwL⟩ := exists_off_lat hp hN.2
    obtain ⟨hvL, ⟨z, hz⟩, -, hL'⟩ := kneser_of_index (halfDotR_symm 16) hp hsdL hsd hN.1 hN.2 hw hwL
    obtain ⟨v0, hv0, hv0e⟩ := AddSubgroup.mem_map.1 hvL
    have hwe : realOf ((p : ℚ)⁻¹ • v0) = w := by
      rw [realOf_smul, hv0e, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), one_smul]
    have hadm : AdmV (latA (classGen i)) p v0 := by
      refine ⟨hv0, fun h => hwL (hwe ▸ ⟨_, h, rfl⟩), z, ?_⟩
      rw [← hv0e, halfDotR_apply, rdot] at hz
      have : ((v0 ⬝ᵥ v0 : ℚ) : ℝ) = ((4 * p ^ 2 * z : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hmap : (nbV (latA (classGen i)) p v0).map realOf = L' := by
      rw [← hv0e] at hL'
      rw [hL', nbV, AddSubgroup.map_sup, map_subV, AddMonoidHom.map_zmultiples, hwe]
    refine ⟨nbV (latA (classGen i)) p v0, ⟨?_, ?_⟩, hmap⟩
    · rw [stepNbrs_eq_NbV i hp]
      exact ⟨v0, hadm, rfl⟩
    · rw [← cls16_realOf (goodLat_nbV hA hp hadm), hmap]
      exact hj
  · rintro ⟨A', ⟨hstep, hj⟩, rfl⟩
    obtain ⟨K, hKL, hKp, hKL'⟩ := hstep
    have hNb : A' ∈ NbV p (latA (classGen i)) := by
      rw [← stepNbrs_eq_NbV i hp]
      exact ⟨K, hKL, hKp, hKL'⟩
    obtain ⟨w, hw, rfl⟩ := hNb
    have hgood := goodLat_nbV hA hp hw
    refine ⟨evenUnimodR_of_goodLat hgood (single_mem_nbV hA hp hw), ⟨?_, ?_⟩, ?_⟩
    · rw [inf_realOf, relIndex_realOf, ← hKL', ← hKL]
      conv_rhs => rw [← hKp]
      exact K.down_eq
    · rw [inf_realOf, relIndex_realOf, ← hKL', ← hKL]
      conv_rhs => rw [← hKp]
      exact K.up_eq
    · rw [cls16_realOf hgood]
      exact hj

/-- **The table entry is the number of real neighbours of the model.** -/
theorem model_count {p : ℕ} (hp : p.Prime) (i j : Fin 2) :
    (RH.GluedGenus.rank16 genusNbr).nbr p i j = Set.ncard (realNbrs p ((latA (classGen i)).map realOf) j) := by
  rw [realNbrs_model hp, Set.ncard_image_of_injective _ (AddSubgroup.map_injective realOf_inj),
    nbr_eq_card_steps hp, Nat.card_coe_set_eq]

/-! ## 5. Transport along a real isometry -/

theorem map_iso_mem {L L' : AddSubgroup (Fin 16 → ℝ)} {p : ℕ} {j : Fin 2} (g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ))
    (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) (h : L' ∈ realNbrs p L j) :
    L'.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) ∈ realNbrs p (L.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))) j := by
  obtain ⟨hEU, ⟨h1, h2⟩, hj⟩ := h
  have hinj : Function.Injective (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) := fun x y hxy => g.injective hxy
  have hEU' := RH.WittRoots.WittReal.evenUnimodR_map hEU g hg
  refine ⟨hEU', ⟨?_, ?_⟩, ?_⟩
  · rw [← AddSubgroup.map_inf_eq _ _ _ hinj, AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
    exact h1
  · rw [← AddSubgroup.map_inf_eq _ _ _ hinj, AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
    exact h2
  · rw [← hj]
    exact (RH.WittRoots.cls16_iff hEU' hEU).2 (RH.WittRoots.IsometricR.symm ⟨g, hg, rfl⟩)

theorem ncard_transport (L : AddSubgroup (Fin 16 → ℝ)) {p : ℕ} {j : Fin 2} (g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ))
    (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) :
    (realNbrs p (L.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))) j).ncard = (realNbrs p L j).ncard := by
  have hgs := RH.WittRoots.D16Aut.symm_dot hg
  have hset : realNbrs p (L.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))) j =
      (fun L' => L'.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))) '' realNbrs p L j := by
    ext L''
    constructor
    · intro h
      have h' := map_iso_mem g.symm hgs h
      rw [RH.WittRoots.D16Aut.map_map_symm] at h'
      refine ⟨_, h', ?_⟩
      have := RH.WittRoots.D16Aut.map_map_symm L'' g.symm
      rwa [LinearEquiv.symm_symm] at this
    · rintro ⟨L', h, rfl⟩
      exact map_iso_mem g hg h
  rw [hset, Set.ncard_image_of_injective _ (AddSubgroup.map_injective fun x y hxy => g.injective hxy)]

end RH.PlaneJoins

/-! ## 6. The neighbour clause -/

/-- **The neighbour clause of the rank-16 genus of the actual lattices**, at every prime, `2` included: for every even
unimodular `L` of `ℝ¹⁶` and every class `j`, `nbr p (cls16 L) j` is the number of even unimodular `p`-neighbours of `L`
in class `j`. -/
theorem RH.PlaneJoins.nbrClause16 : RH.WittRoots.NbrClause16 RH.WittRoots.cls16 := by
  intro p hp L hL j
  have hL' : RH.WittRoots.EvenUnimodR L := hL
  have key : ∀ i : Fin 2,
      RH.WittRoots.IsometricR L ((RH.D16Rung.latA (RH.D16Rung.classGen i)).map RH.WittRoots.realOf) →
      (RH.GluedGenus.rank16 RH.D16Rung.genusNbr).nbr p (RH.WittRoots.cls16 L) j =
        Set.ncard {L' | RH.GlobalShtuka.IsEvenUnimodular L' ∧ RH.GlobalShtuka.IsNeighbour p L L' ∧
          RH.WittRoots.cls16 L' = j} := by
    rintro i ⟨g, hg, hgL⟩
    have hcls : RH.WittRoots.cls16 L = i := by
      rw [← RH.PlaneJoins.cls16_classGen i, ← RH.PlaneJoins.cls16_realOf (RH.PlaneJoins.goodLat_classGen i)]
      exact (RH.WittRoots.cls16_iff hL' (RH.PlaneJoins.evenUnimodR_model i)).2 ⟨g, hg, hgL⟩
    rw [hcls, RH.PlaneJoins.model_count hp i j, hgL, RH.PlaneJoins.ncard_transport L g hg]
    rfl
  rcases RH.WittSixteen.wittRank16_real L hL' with h | h
  · exact key 0 h
  · exact key 1 h

/-- **The rank-16 genus is the genus of the actual lattices**: `IsGenusOfLattices (rank16 genusNbr) cls16`, every
clause a theorem. -/
theorem RH.PlaneJoins.isGenusOfLattices_rank16 :
    RH.GlobalShtuka.IsGenusOfLattices (RH.GluedGenus.rank16 RH.D16Rung.genusNbr) RH.WittRoots.cls16 :=
  RH.WittRoots.isGenusOfLattices_rank16_of_nbr RH.PlaneJoins.nbrClause16

#print axioms RH.PlaneJoins.exists_off_lat
#print axioms RH.PlaneJoins.smul_mem_inf
#print axioms RH.PlaneJoins.kneser_of_index
#print axioms RH.PlaneJoins.halfDotR_symm
#print axioms RH.PlaneJoins.evenSD_iff
#print axioms RH.PlaneJoins.evenSD_of_goodLat
#print axioms RH.PlaneJoins.kM_halfDot
#print axioms RH.PlaneJoins.index_nbr_eq_nbV
#print axioms RH.PlaneJoins.realOf_smul
#print axioms RH.PlaneJoins.realOf_single
#print axioms RH.PlaneJoins.evenUnimodR_of_goodLat
#print axioms RH.PlaneJoins.two_single_mem
#print axioms RH.PlaneJoins.single_mem_nbV
#print axioms RH.PlaneJoins.isometricR_of_isIsom
#print axioms RH.PlaneJoins.cls16_realOf
#print axioms RH.PlaneJoins.relIndex_realOf
#print axioms RH.PlaneJoins.inf_realOf
#print axioms RH.PlaneJoins.map_subV
#print axioms RH.PlaneJoins.goodLat_classGen
#print axioms RH.PlaneJoins.evenUnimodR_model
#print axioms RH.PlaneJoins.realNbrs_model
#print axioms RH.PlaneJoins.model_count
#print axioms RH.PlaneJoins.map_iso_mem
#print axioms RH.PlaneJoins.ncard_transport
#print axioms RH.PlaneJoins.nbrClause16
#print axioms RH.PlaneJoins.isGenusOfLattices_rank16
