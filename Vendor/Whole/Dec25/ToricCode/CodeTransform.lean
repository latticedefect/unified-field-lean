import Vendor.Whole.Dec25.ToricCode.EdgeDual
import Vendor.Whole.Dec25.ToricCode.WalshDual

/-!
# The tensor code exchanges the two sides of the toric code

The tree's tensor code `RH.OpenAIERH.Tensor.code` is OpenAI's tensor power of the hole, the character table of `ℤ/2` on
every bit: the Hadamard gate on every qubit, unnormalised. `Vendor.Whole.Dec25.ToricCode.WalshDual` carries it and its
transform `walsh` to the words on any finite set of bits (`codeOn`, `walshOn`, with `walshOn_eq_walsh` and
`codeOn_eq_tpow` for the join) and proves that the transform carries a linear code to its orthogonal code. Here the bits
are the `2L²` edges of the lattice `(ℤ/L)²`, and the codes are the four codes of the toric code over `ℤ/2`
(`EdgeCode`, `EdgeDual`): `edgeCode` and `faces` on one side, `coCode` and `stars` on the other.

* **`perp_stars`**, **`perp_faces`**: the words orthogonal to every star are the code `edgeCode`, and the words orthogonal
  to every boundary of faces are `coCode`. These are the transposes `sum_cobdy₀_mul`, `sum_mul_bdy₂` of `EdgeDual`.
  `perp_edgeCode`, `perp_coCode`: and back (`perp_perp`).
* **`walshOn_stars`**, **`walshOn_edgeCode`**, `walshOn_faces`, `walshOn_coCode`: the tensor code's transform carries the
  indicator of the stars to `|stars|` times the indicator of `edgeCode`, and the indicator of `edgeCode` back to the
  stars; the same for the faces and `coCode`. In the words of the lecture (H. Zhou, MIT 6.S980 Lecture 5, 2026-09-24): the
  Hadamard gate on every qubit exchanges the `X` side and the `Z` side, the checks of one side with the operators that
  commute with the checks of the other. **`walsh_stars`** is the same statement with the tree's own `walsh` on the cube
  `Fin n → Fin 2`, for any enumeration of the edges.
* **`card_faces`**, `card_stars`, `card_edgeCode`, `card_coCode`: over `ℤ/2` there are `2^{L² − 1}` boundaries of faces,
  `2^{L² − 1}` stars and `2^{L² + 1}` words on each side of the code. This is the lecture's count: `L²` checks of each
  kind with one dependency each, and `2L² − (L² − 1) − (L² − 1) = 2` encoded qubits (`checks_and_classes`). It is read off
  from `card_mul_card_perp` (the tensor code's transform applied twice, `RH.OpenAIERH.Tensor.walsh_walsh`), the two
  quotients `homology`, `cohomology` and the quarter turn `dual`.

Why it is here: it joins the toric code to the tensor code of the proof of ERH's price geometry, the same tensor that
`RH.Turyn` and `RH.TwistLadder` arrange into the Golay code and the Kloosterman sums. In ym_gap the same duality for the
`ℤ/2` torus in four dimensions is `Z2Poisson.poisson` with `Z2Count.d2T_eq_d1` (`.lake/ym_gap/YMGap`, not in this build).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open RH.OpenAIERH.Tensor

variable {L : ℕ} [NeZero L]

/-! ## The two sides are orthogonal codes -/

/-- **Over `ℤ/2`, the words orthogonal to every star are the code.** -/
theorem perp_stars : perp (stars (ZMod 2) L) = edgeCode (ZMod 2) L := by
  ext y
  rw [mem_perp, mem_edgeCode_iff_sum]
  constructor
  · intro h g; exact h _ ⟨g, rfl⟩
  · rintro h _ ⟨g, rfl⟩; exact h g

/-- **Over `ℤ/2`, the words orthogonal to every boundary of faces are the other side of the code.** -/
theorem perp_faces : perp (faces (ZMod 2) L) = coCode (ZMod 2) L := by
  ext y
  rw [mem_perp, mem_coCode_iff_sum]
  constructor
  · intro h f
    rw [Finset.sum_congr rfl fun e _ => mul_comm (y e) (bdy₂ f e)]; exact h _ ⟨f, rfl⟩
  · rintro h _ ⟨f, rfl⟩
    rw [Finset.sum_congr rfl fun e _ => mul_comm (bdy₂ f e) (y e)]; exact h f

/-- The words orthogonal to the whole code are the stars. -/
theorem perp_edgeCode : perp (edgeCode (ZMod 2) L) = stars (ZMod 2) L := by
  rw [← perp_stars, perp_perp]

/-- The words orthogonal to the whole other side are the boundaries of faces. -/
theorem perp_coCode : perp (coCode (ZMod 2) L) = faces (ZMod 2) L := by
  rw [← perp_faces, perp_perp]

/-! ## The tensor code's transform -/

open Classical in
/-- **The tensor code carries the stars to the code**: the transform of the indicator of the stars is their number times
the indicator of `edgeCode`. -/
theorem walshOn_stars (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (y : Edge L → ZMod 2) :
    walshOn K (fun x => if x ∈ stars (ZMod 2) L then 1 else 0) y
      = if y ∈ edgeCode (ZMod 2) L then (Nat.card (stars (ZMod 2) L) : K) else 0 := by
  rw [walshOn_indicator K h2, perp_stars]

open Classical in
/-- **And the code back to the stars.** -/
theorem walshOn_edgeCode (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (y : Edge L → ZMod 2) :
    (Nat.card (stars (ZMod 2) L) : K) * walshOn K (fun x => if x ∈ edgeCode (ZMod 2) L then 1 else 0) y
      = if y ∈ stars (ZMod 2) L then (2 : K) ^ (2 * L ^ 2) else 0 := by
  have h := walshOn_indicator_perp K h2 (stars (ZMod 2) L) y
  rwa [perp_stars, card_edge] at h

open Classical in
/-- The tensor code carries the boundaries of faces to the other side of the code. -/
theorem walshOn_faces (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (y : Edge L → ZMod 2) :
    walshOn K (fun x => if x ∈ faces (ZMod 2) L then 1 else 0) y
      = if y ∈ coCode (ZMod 2) L then (Nat.card (faces (ZMod 2) L) : K) else 0 := by
  rw [walshOn_indicator K h2, perp_faces]

open Classical in
/-- And the other side back to the boundaries of faces. -/
theorem walshOn_coCode (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (y : Edge L → ZMod 2) :
    (Nat.card (faces (ZMod 2) L) : K) * walshOn K (fun x => if x ∈ coCode (ZMod 2) L then 1 else 0) y
      = if y ∈ faces (ZMod 2) L then (2 : K) ^ (2 * L ^ 2) else 0 := by
  have h := walshOn_indicator_perp K h2 (faces (ZMod 2) L) y
  rwa [perp_faces, card_edge] at h

open Classical in
/-- **The same with the tree's own `walsh` on the cube**, for any enumeration `e` of the `2L²` edges: the tensor code of
`RH.OpenAIERH.Tensor` carries the stars to the code. -/
theorem walsh_stars (K : Type) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (e : Edge L ≃ Fin n) (y : Edge L → ZMod 2) :
    walsh K (fun z : Cube n => if (fun i => z (e i) : Edge L → ZMod 2) ∈ stars (ZMod 2) L then 1 else 0) (toCube e y)
      = if y ∈ edgeCode (ZMod 2) L then (Nat.card (stars (ZMod 2) L) : K) else 0 :=
  (walshOn_eq_walsh K e (fun x => if x ∈ stars (ZMod 2) L then 1 else 0) y).symm.trans (walshOn_stars K h2 y)

/-! ## The count of the checks -/

theorem card_stars_mul_card_edgeCode :
    Nat.card (stars (ZMod 2) L) * Nat.card (edgeCode (ZMod 2) L) = 2 ^ (2 * L ^ 2) := by
  have h := card_mul_card_perp (stars (ZMod 2) L)
  rwa [perp_stars, card_edge] at h

theorem card_faces_mul_card_coCode :
    Nat.card (faces (ZMod 2) L) * Nat.card (coCode (ZMod 2) L) = 2 ^ (2 * L ^ 2) := by
  have h := card_mul_card_perp (faces (ZMod 2) L)
  rwa [perp_faces, card_edge] at h

theorem card_classes : Nat.card (Fin 2 → ZMod 2) = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

/-- The code has four words for each boundary of faces: its four classes. -/
theorem card_edgeCode_eq : Nat.card (edgeCode (ZMod 2) L) = Nat.card (faces (ZMod 2) L) * 4 := by
  have h := Submodule.card_eq_card_quotient_mul_card ((faces (ZMod 2) L).comap (edgeCode (ZMod 2) L).subtype)
  rw [Nat.card_congr (Submodule.comapSubtypeEquivOfLe faces_le).toEquiv,
    Nat.card_congr (homology (ZMod 2) L).toEquiv, card_classes] at h
  exact h

theorem card_coCode_eq : Nat.card (coCode (ZMod 2) L) = Nat.card (stars (ZMod 2) L) * 4 := by
  have h := Submodule.card_eq_card_quotient_mul_card ((stars (ZMod 2) L).comap (coCode (ZMod 2) L).subtype)
  rw [Nat.card_congr (Submodule.comapSubtypeEquivOfLe stars_le).toEquiv,
    Nat.card_congr (cohomology (ZMod 2) L).toEquiv, card_classes] at h
  exact h

/-- There are as many stars as boundaries of faces: the quarter turn carries one to the other. -/
theorem card_stars_eq_card_faces : Nat.card (stars (ZMod 2) L) = Nat.card (faces (ZMod 2) L) := by
  have hsurj : Function.Surjective (dual : (Edge L → ZMod 2) → (Edge L → ZMod 2)) :=
    Finite.injective_iff_surjective.1 dual_injective
  refine Nat.card_congr (Equiv.ofBijective
    (fun y : stars (ZMod 2) L => (⟨dual y.1, dual_mem_faces.2 y.2⟩ : faces (ZMod 2) L)) ⟨?_, ?_⟩)
  · intro y z h
    exact Subtype.ext (dual_injective (congrArg Subtype.val h))
  · rintro ⟨f, hf⟩
    obtain ⟨y, rfl⟩ := hsurj f
    exact ⟨⟨y, dual_mem_faces.1 hf⟩, rfl⟩

/-- **Over `ℤ/2` there are `2^{L² − 1}` boundaries of faces**: `L²` face checks with one dependency. -/
theorem card_faces : Nat.card (faces (ZMod 2) L) = 2 ^ (L ^ 2 - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, L ^ 2 = m + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (NeZero.ne L))
  have h1 := card_stars_mul_card_edgeCode (L := L)
  rw [card_edgeCode_eq, card_stars_eq_card_faces, hm] at h1
  have h3 : 2 ^ (2 * (m + 1)) = (2 ^ m) ^ 2 * 4 := by ring
  have h4 : Nat.card (faces (ZMod 2) L) ^ 2 * 4 = (2 ^ m) ^ 2 * 4 := by rw [← h3, ← h1]; ring
  have h5 := Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) h4
  rw [hm, Nat.add_sub_cancel]
  exact Nat.pow_left_injective two_ne_zero h5

/-- **And `2^{L² − 1}` stars**: `L²` vertex checks with one dependency. -/
theorem card_stars : Nat.card (stars (ZMod 2) L) = 2 ^ (L ^ 2 - 1) := by
  rw [card_stars_eq_card_faces, card_faces]

theorem card_edgeCode : Nat.card (edgeCode (ZMod 2) L) = 2 ^ (L ^ 2 + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, L ^ 2 = m + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (NeZero.ne L))
  rw [card_edgeCode_eq, card_faces, hm, Nat.add_sub_cancel]; ring

theorem card_coCode : Nat.card (coCode (ZMod 2) L) = 2 ^ (L ^ 2 + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, L ^ 2 = m + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (NeZero.ne L))
  rw [card_coCode_eq, card_stars, hm, Nat.add_sub_cancel]; ring

/-- The lecture's count: `2L²` qubits, `L² − 1` independent checks of each kind, two encoded qubits. -/
theorem checks_and_classes : 2 * L ^ 2 = (L ^ 2 - 1) + (L ^ 2 - 1) + 2 := by
  have : 0 < L ^ 2 := pow_pos (NeZero.pos L) 2
  omega

end RH.ToricCode
