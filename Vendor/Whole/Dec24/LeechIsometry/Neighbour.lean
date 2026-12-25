import Vendor.Whole.Dec24.LeechIsometry.Isometry
import Vendor.Whole.Dec24.PlaneJoins.LeechPlane

/-!
# Three `E8`s glued, in `ℚ²⁴`: isometric to `leechQ`, so the 2-neighbour of `N(A₁²⁴)`

`RH.PlaneJoins.leechQ` is the tree's Leech lattice in `ℚ²⁴` for `½ x · y`, and `RH.D16Rung.IsIsom` is isometry of lattices
there. `RH.LeechIsometry.turyn_isometry` is the isometry at the level of `ℤ²⁴`, where the two forms are `¼ u · u'` and
`x · x'/8`; this file puts the glued lattices in `ℚ²⁴` with the same form `½ x · y` and reads off what the tree knows of
`leechQ`.

* `glueQ`: `u ↦ ½ had24 u`, with `½ glueQ u · glueQ u' = ¼ u · u'` (`halfDot_glueQ`). `gluedQ K`: the image of the lattice glued
  by a twist `K`; `K = KB` is the Turyn twist (`leechT_eq_glued`) and `K = KF` the fivefold turn.
* **`mem_gluedQ_iff`**: `gluedQ K` is the set of `(z + y, z' + y, z + z' + y)` with `z, z'` in the tree's `E8` and `y = ½ had x`,
  `x` in the twisted copy: three `E8`s and the glue, since `½ had` undoes the doubling `A = had(E8)`.
* **`gluedQ_isIsom`**, **`gluedQ_five_isIsom`**: `IsIsom (gluedQ KB) leechQ` and `IsIsom (gluedQ KF) leechQ`, by a signed
  permutation of the 24 coordinates (`signedPerm`); `leechQ_isIsom_gluedQ`, `leechQ_isIsom_five` are the inverses and
  `gluedQ_isIsom_five` compares the two gluings.
* **`three_E8_neighbour`**: three `E8`s glued are, up to isometry, Kneser's neighbour at 2 of `N(A₁²⁴)`, Construction A of the
  Golay code, along `(−3, 1, …, 1)` (`RH.PlaneJoins.leechQ_eq_neighbour`); `five_neighbour` for the fivefold turn.
* **`three_E8_one_lattice`**: with the plane `U` added, three `E8`s glued and `N(A₁²⁴)` are one lattice; without it they are not
  isometric (`RH.PlaneJoins.leech_one_lattice`).

Used by name: `turyn_onto`, `five_onto` (this folder), `RH.PlaneJoins.mem_leechQ`, `RH.PlaneJoins.leechQ_eq_neighbour`,
`RH.PlaneJoins.leech_one_lattice`, `RH.D16Rung.IsIsom.trans`, `RH.D16Rung.IsIsom.toPlane`, `RH.D16Rung.IsIsomU.trans`,
`RH.Turyn.latA_eq_had`.
-/

set_option autoImplicit false

namespace RH.LeechIsometry

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.Turyn RH.InversionPath RH.LeechLattice RH.PlaneJoins

/-! ## 1. The glued lattices in `ℚ²⁴` -/

/-- `u ↦ ½ had24 u`. -/
def glueQ : (Fin 24 → ℤ) →+ (Fin 24 → ℚ) where
  toFun u := (2 : ℚ)⁻¹ • toQ 24 (had24 *ᵥ u)
  map_zero' := by simp
  map_add' u v := by rw [Matrix.mulVec_add, map_add, smul_add]

theorem glueQ_apply (u : Fin 24 → ℤ) : glueQ u = (2 : ℚ)⁻¹ • toQ 24 (had24 *ᵥ u) := rfl

/-- **The form**: `½ glueQ u · glueQ u' = ¼ u · u'`. -/
theorem halfDot_glueQ (u u' : Fin 24 → ℤ) : halfDot 24 (glueQ u) (glueQ u') = ((u ⬝ᵥ u' : ℤ) : ℚ) / 4 := by
  rw [glueQ_apply, glueQ_apply, halfDot_leechQ, had24_dot]
  push_cast
  ring

/-- The Turyn lattice is the lattice glued by the twist `KB`. -/
theorem leechT_eq_glued : leechT = glued KB := AddSubgroup.ext fun _ => Iff.rfl

/-- The lattice glued from three `E8`s by the twist `K`, in `ℚ²⁴` with the form `½ x · y`. -/
def gluedQ (K : Matrix (Fin 8) (Fin 8) ℤ) : AddSubgroup (Fin 24 → ℚ) := (glued K).map glueQ

theorem glueQ_glue_had (z z' x : Fin 8 → ℤ) :
    glueQ (glue3 (had *ᵥ z + x) (had *ᵥ z' + x) (had *ᵥ z + had *ᵥ z' + x)) =
      toQ 24 (glue3 z z' (z + z')) + (2 : ℚ)⁻¹ • toQ 24 (glue3 (had *ᵥ x) (had *ᵥ x) (had *ᵥ x)) := by
  have h2 : ∀ y : Fin 8 → ℤ, had *ᵥ (had *ᵥ y) = (2 : ℤ) • y := fun y => by
    rw [Matrix.mulVec_mulVec, had_sq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e : had24 *ᵥ glue3 (had *ᵥ z + x) (had *ᵥ z' + x) (had *ᵥ z + had *ᵥ z' + x) =
      (2 : ℤ) • glue3 z z' (z + z') + glue3 (had *ᵥ x) (had *ᵥ x) (had *ᵥ x) := by
    rw [had24_glue3, ← glue3_smul, ← glue3_add]
    simp only [Matrix.mulVec_add, h2, smul_add]
  rw [glueQ_apply, e, map_add, smul_add, half_two_smul]

/-- **Three `E8`s and the glue**: the vectors of `gluedQ K` are `(z, z', z + z') + ½ (had x, had x, had x)` with `z, z'` in the
tree's `E8` and `x` in the copy of `√2 E8` moved by the twist. -/
theorem mem_gluedQ_iff (K : Matrix (Fin 8) (Fin 8) ℤ) (q : Fin 24 → ℚ) :
    q ∈ gluedQ K ↔ ∃ z ∈ cA, ∃ z' ∈ cA, ∃ x ∈ twistLat K,
      q = toQ 24 (glue3 z z' (z + z')) + (2 : ℚ)⁻¹ • toQ 24 (glue3 (had *ᵥ x) (had *ᵥ x) (had *ᵥ x)) := by
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, x, hx, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := latA_eq_had.1 ha
    obtain ⟨z', hz', rfl⟩ := latA_eq_had.1 hb
    exact ⟨z, hz, z', hz', x, hx, glueQ_glue_had z z' x⟩
  · rintro ⟨z, hz, z', hz', x, hx, rfl⟩
    exact ⟨_, ⟨_, latA_eq_had.2 ⟨z, hz, rfl⟩, _, latA_eq_had.2 ⟨z', hz', rfl⟩, x, hx, rfl⟩, glueQ_glue_had z z' x⟩

/-! ## 2. Signed permutations -/

/-- The signed permutation `x ↦ (εᵢ x_{f i})ᵢ` of `ℚ²⁴`. -/
def signedPerm (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) : (Fin 24 → ℚ) →ₗ[ℚ] (Fin 24 → ℚ) where
  toFun x i := (ε i : ℚ) * x (f i)
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem signedPerm_apply (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) (x : Fin 24 → ℚ) (i : Fin 24) :
    signedPerm ε f x i = (ε i : ℚ) * x (f i) := rfl

theorem signedPerm_dot {ε : Fin 24 → ℤ} (hε : ∀ i, ε i * ε i = 1) (f : Equiv.Perm (Fin 24)) (x y : Fin 24 → ℚ) :
    signedPerm ε f x ⬝ᵥ signedPerm ε f y = x ⬝ᵥ y := by
  show ∑ i, (ε i : ℚ) * x (f i) * ((ε i : ℚ) * y (f i)) = ∑ i, x i * y i
  rw [← Equiv.sum_comp f fun i => x i * y i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (ε i : ℚ) * ε i = 1 := by exact_mod_cast hε i
  linear_combination x (f i) * y (f i) * h

/-- The inverse signed permutation. -/
theorem signedPerm_inv {ε : Fin 24 → ℤ} (hε : ∀ i, ε i * ε i = 1) (f : Equiv.Perm (Fin 24)) (x : Fin 24 → ℚ) :
    signedPerm (fun i => ε (f.symm i)) f.symm (signedPerm ε f x) = x := by
  funext i
  have h : (ε (f.symm i) : ℚ) * ε (f.symm i) = 1 := by exact_mod_cast hε (f.symm i)
  rw [signedPerm_apply, signedPerm_apply, f.apply_symm_apply, ← mul_assoc, h, one_mul]

/-- `carry` is `had24` followed by the signed permutation. -/
theorem signedPerm_glueQ (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) (u : Fin 24 → ℤ) :
    signedPerm ε f (glueQ u) = (2 : ℚ)⁻¹ • toQ 24 (carry ε f u) := by
  funext i
  simp only [signedPerm_apply, glueQ_apply, Pi.smul_apply, toQ_apply, carry_apply, smul_eq_mul]
  push_cast
  ring

/-- If `carry ε f` maps a lattice onto `√8 Λ`, the signed permutation maps its image in `ℚ²⁴` onto `leechQ`. -/
theorem map_signedPerm {L : AddSubgroup (Fin 24 → ℤ)} {ε : Fin 24 → ℤ} {f : Equiv.Perm (Fin 24)}
    (h : (∀ u, carry ε f u ∈ leechInt ↔ u ∈ L) ∧ ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x) :
    (L.map glueQ).map (signedPerm ε f).toAddMonoidHom = leechQ := by
  ext q
  rw [mem_leechQ]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, (h.1 u).2 hu, (signedPerm_glueQ ε f u).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.2 x hx
    exact ⟨_, ⟨u, hu, rfl⟩, signedPerm_glueQ ε f u⟩

/-- A lattice carried onto another by a signed permutation is carried back by the inverse one. -/
theorem isIsom_of_signedPerm {A A' : AddSubgroup (Fin 24 → ℚ)} {ε : Fin 24 → ℤ} (hε : ∀ i, ε i * ε i = 1)
    {f : Equiv.Perm (Fin 24)} (h : A.map (signedPerm ε f).toAddMonoidHom = A') : IsIsom A A' ∧ IsIsom A' A := by
  refine ⟨⟨_, signedPerm_dot hε f, h⟩, ⟨_, signedPerm_dot (fun i => hε (f.symm i)) f.symm, ?_⟩⟩
  rw [← h]
  ext q
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (signedPerm_inv hε f x).symm ▸ hx
  · intro hq
    exact ⟨_, ⟨q, hq, rfl⟩, signedPerm_inv hε f q⟩

/-! ## 3. The isometries -/

theorem turyn_onto_glued : (∀ u, carry signT permT u ∈ leechInt ↔ u ∈ glued KB) ∧
    ∀ x ∈ leechInt, ∃ u ∈ glued KB, carry signT permT u = x := turyn_onto

/-- **Three `E8`s glued by the Turyn twist are the tree's Leech lattice `leechQ`**, by the signed permutation `signT`,
`permT`. -/
theorem gluedQ_isIsom : IsIsom (gluedQ KB) leechQ :=
  (isIsom_of_signedPerm signT_sq (map_signedPerm turyn_onto_glued)).1

theorem leechQ_isIsom_gluedQ : IsIsom leechQ (gluedQ KB) :=
  (isIsom_of_signedPerm signT_sq (map_signedPerm turyn_onto_glued)).2

/-- **Three `E8`s glued by the fivefold turn are `leechQ`**, by the signed permutation `signF`, `permF`. -/
theorem gluedQ_five_isIsom : IsIsom (gluedQ KF) leechQ :=
  (isIsom_of_signedPerm signF_sq (map_signedPerm five_onto)).1

theorem leechQ_isIsom_five : IsIsom leechQ (gluedQ KF) :=
  (isIsom_of_signedPerm signF_sq (map_signedPerm five_onto)).2

/-- **The two gluings are isometric.** -/
theorem gluedQ_isIsom_five : IsIsom (gluedQ KB) (gluedQ KF) := gluedQ_isIsom.trans leechQ_isIsom_five

/-! ## 4. The neighbour, and rank 26 -/

/-- **Three `E8`s glued are the 2-neighbour of `N(A₁²⁴)`** along `(−3, 1, …, 1)`, up to isometry. -/
theorem three_E8_neighbour :
    IsIsom (gluedQ KB) (kneserL' (halfDot 24) (latA golayLeech) 2 (toQ 24 (leechM 23))) :=
  leechQ_eq_neighbour ▸ gluedQ_isIsom

/-- The same for the fivefold turn. -/
theorem five_neighbour :
    IsIsom (gluedQ KF) (kneserL' (halfDot 24) (latA golayLeech) 2 (toQ 24 (leechM 23))) :=
  leechQ_eq_neighbour ▸ gluedQ_five_isIsom

/-- **One lattice at rank 26**: three `E8`s glued, plus the plane `U`, are `N(A₁²⁴) ⊕ U`, in both directions; at rank 24 the two
are not isometric. -/
theorem three_E8_one_lattice :
    IsIsomU (halfDot 24) (gluedQ KB) (latA golayLeech) ∧ IsIsomU (halfDot 24) (latA golayLeech) (gluedQ KB) ∧
      ¬ IsIsom (latA golayLeech) (gluedQ KB) :=
  ⟨gluedQ_isIsom.toPlane.trans leech_one_lattice.1, leech_one_lattice.2.1.trans leechQ_isIsom_gluedQ.toPlane,
    fun h => leech_one_lattice.2.2 (h.trans gluedQ_isIsom)⟩

end RH.LeechIsometry

#print axioms RH.LeechIsometry.halfDot_glueQ
#print axioms RH.LeechIsometry.mem_gluedQ_iff
#print axioms RH.LeechIsometry.gluedQ_isIsom
#print axioms RH.LeechIsometry.leechQ_isIsom_gluedQ
#print axioms RH.LeechIsometry.gluedQ_five_isIsom
#print axioms RH.LeechIsometry.gluedQ_isIsom_five
#print axioms RH.LeechIsometry.three_E8_neighbour
#print axioms RH.LeechIsometry.five_neighbour
#print axioms RH.LeechIsometry.three_E8_one_lattice
