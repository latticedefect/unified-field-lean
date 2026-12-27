import Vendor.Whole.Dec21.EichlerRelation.Rank16Neighbours
import Vendor.Whole.Dec24.D16Rung.Neighbours

/-!
# Eichler's relation in degree `g`, on the frames

The degree-one count (`RH.EichlerProof.neighbour_sum`) summed vectors. Here the same sum is taken over `g`-frames: `g`-tuples
`x` with Gram matrix `T`, `B(xᵢ, xⱼ) = Tᵢⱼ`. This is the step `(E_g)` of the record's chain toward `RH.GluedGenus.CountCL`
(`intake/raw/plans_2026-12-21/eichler_relation/NOTES.md`): at rank 16, `E8 ⊕ E8` and `D16⁺` agree in degrees `≤ 3` and first
differ in degree 4.

**The setting** (`LatModP`). The lattice is a subgroup `Λ` of `ℤⁿ` in `ℚⁿ` with a form `B`, integral on `Λ`. Mod `p` it
goes to `𝔽_pⁿ` with kernel `pΛ`, the form going to `x̄ᵀ Ḡ ȳ`, and its shells are finite. The Gram-matrix lattices of
`RH.EichlerProof.NeighbourSum` and Construction A of a code (`RH.D16Rung`) are both of this kind. A Kneser step along a
nonzero isotropic `u` mod `p` (`IsStep`) is the tree's `KneserData` on `Λ`, with `v` reducing to a nonzero multiple of `u`.

**One neighbour** (`frames_step_eq`, `ncard_frames_step`, from the tree's `RH.EichlerRelation.tuple_mem_L'_iff_lift`). Let
`T` have even diagonal. The frames of the neighbour with Gram `T` are of two kinds:
- the old frames of `Λ` with Gram `T`, orthogonal to `u` mod `p`;
- `1/p` times the new frames of `Λ` with Gram `p²T` that are not zero mod `p` and lie on the line of `u` mod `p`.

A frame is old exactly when all its vectors lie in `Λ`. If one of them does not, all of `p x` lies in `pΛ + ℤv`.

**Summed over the isotropic vectors** (`sum_oldF`, `card_newLine`, `sum_newF`, `frame_sum`):

  `Σ_u r_{L_u}(T) = Σ_{x ∈ R(Λ, T)} λ(x̄) + (p − 1)·#{z ∈ R(Λ, p²T) : z̄ has rank one}`.

Here `λ(x̄)` is the number of nonzero isotropic vectors orthogonal to every `x̄ᵢ` (`perpCount`). A new frame lies on
exactly one line, isotropic since its norms are `p²Tᵢᵢ`, and that line holds `p − 1` of the `u`. At `g = 1` this is the
degree-one relation: a vector `z ∉ pΛ` has rank one, and `λ` is the hyperplane count.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.AbsoluteShtuka RH.D16Rung

attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq Fintype.decidablePiFintype

/-- **A lattice of integer vectors, reduced mod `p`.** `Λ ⊆ ℤⁿ` with a form `B` on `ℚⁿ`, integral on `Λ`; reduction mod `p`
has kernel `pΛ` and carries `B` to `x̄ᵀ Ḡ ȳ`; the shells are finite. -/
structure LatModP (n p : ℕ) where
  Λ : AddSubgroup (Fin n → ℤ)
  B : LinearMap.BilinForm ℚ (Fin n → ℚ)
  Gb : Matrix (Fin n) (Fin n) (ZMod p)
  form : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ t : ℤ, B (toQ n x) (toQ n y) = t ∧
    (t : ZMod p) = redModP n p x ⬝ᵥ (Gb *ᵥ redModP n p y)
  ker : ∀ y ∈ Λ, redModP n p y = 0 → ∃ z ∈ Λ, y = (p : ℤ) • z
  fin : ∀ c : ℚ, {x : Fin n → ℤ | x ∈ Λ ∧ B (toQ n x) (toQ n x) = c}.Finite

/-- The `g`-frames of `A ⊂ ℚⁿ` with Gram matrix `T`. -/
def frames {n g : ℕ} (B : LinearMap.BilinForm ℚ (Fin n → ℚ)) (A : AddSubgroup (Fin n → ℚ))
    (T : Matrix (Fin g) (Fin g) ℤ) : Set (Fin g → Fin n → ℚ) :=
  {x | (∀ i, x i ∈ A) ∧ ∀ i j, B (x i) (x j) = T i j}

theorem p_zsmul_zmod {n p : ℕ} (w : Fin n → ZMod p) : (p : ℤ) • w = 0 := by
  funext i
  simp [zsmul_eq_mul]

namespace LatModP

variable {n p : ℕ} [Fact p.Prime] (S : LatModP n p) {g : ℕ}

/-- `Λ ⊂ ℚⁿ`. -/
def L : AddSubgroup (Fin n → ℚ) := S.Λ.map (toQ n)

/-- The nonzero isotropic vectors mod `p`. -/
def iso : Finset (Fin n → ZMod p) := univ.filter fun u => u ≠ 0 ∧ u ⬝ᵥ (S.Gb *ᵥ u) = 0

/-- **A Kneser step of `S` along `u`**: the tree's `KneserData` on `Λ` at `p`, with `v ∈ Λ` reducing to a nonzero multiple
of `u`. -/
def IsStep (u : Fin n → ZMod p) (K : KneserData S.B) : Prop :=
  K.L = S.L ∧ K.p = p ∧ ∃ v ∈ S.Λ, K.v = toQ n v ∧ ∃ μ : ZMod p, μ ≠ 0 ∧ redModP n p v = μ • u

/-- The integer `g`-frames of `Λ` with Gram matrix `T`, as a set. -/
def framesZSet (T : Matrix (Fin g) (Fin g) ℤ) : Set (Fin g → Fin n → ℤ) :=
  {x | (∀ i, x i ∈ S.Λ) ∧ ∀ i j, S.B (toQ n (x i)) (toQ n (x j)) = T i j}

theorem framesZ_finite (T : Matrix (Fin g) (Fin g) ℤ) : (S.framesZSet T).Finite :=
  Set.Finite.subset (Set.Finite.pi (t := fun i : Fin g =>
      {x : Fin n → ℤ | x ∈ S.Λ ∧ S.B (toQ n x) (toQ n x) = T i i}) fun i => S.fin _)
    fun x hx i _ => ⟨hx.1 i, hx.2 i i⟩

/-- The integer `g`-frames of `Λ` with Gram matrix `T`. -/
def framesZ (T : Matrix (Fin g) (Fin g) ℤ) : Finset (Fin g → Fin n → ℤ) := (S.framesZ_finite T).toFinset

theorem mem_framesZ {T : Matrix (Fin g) (Fin g) ℤ} {x : Fin g → Fin n → ℤ} :
    x ∈ S.framesZ T ↔ (∀ i, x i ∈ S.Λ) ∧ ∀ i j, S.B (toQ n (x i)) (toQ n (x j)) = T i j := by
  simp [framesZ, framesZSet]

/-- The old frames along `u`: frames of `Λ` with Gram `T`, orthogonal to `u` mod `p`. -/
def oldF (u : Fin n → ZMod p) (T : Matrix (Fin g) (Fin g) ℤ) : Finset (Fin g → Fin n → ℤ) :=
  (S.framesZ T).filter fun x => ∀ i, redModP n p (x i) ⬝ᵥ (S.Gb *ᵥ u) = 0

/-- The new frames along `u`: frames of `Λ` with Gram `p²T`, not zero mod `p`, on the line of `u` mod `p`. -/
def newF (u : Fin n → ZMod p) (T : Matrix (Fin g) (Fin g) ℤ) : Finset (Fin g → Fin n → ℤ) :=
  (S.framesZ ((p : ℤ) ^ 2 • T)).filter fun z =>
    (∃ i, redModP n p (z i) ≠ 0) ∧ ∀ i, ∃ μ : ZMod p, redModP n p (z i) = μ • u

/-- `B(x, v) ∈ pℤ` is `x̄ ⊥ u` mod `p`, for `v̄` a nonzero multiple of `u`. -/
theorem dot_step_iff {x v : Fin n → ℤ} (hx : x ∈ S.Λ) (hv : v ∈ S.Λ) {μ : ZMod p} (hμ : μ ≠ 0)
    {u : Fin n → ZMod p} (hvu : redModP n p v = μ • u) :
    (∃ z : ℤ, S.B (toQ n x) (toQ n v) = p * z) ↔ redModP n p x ⬝ᵥ (S.Gb *ᵥ u) = 0 := by
  obtain ⟨t, ht, htr⟩ := S.form x hx v hv
  rw [ht]
  have h1 : (∃ z : ℤ, (t : ℚ) = p * z) ↔ (p : ℤ) ∣ t :=
    ⟨fun ⟨z, hz⟩ => ⟨z, by exact_mod_cast hz⟩, fun ⟨z, hz⟩ => ⟨z, by rw [hz]; push_cast; ring⟩⟩
  rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd, htr, hvu, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right hμ]

/-- A vector of `Λ` of norm `p²c` is isotropic mod `p`. -/
theorem red_iso_of {z : Fin n → ℤ} (hz : z ∈ S.Λ) {c : ℤ}
    (h : S.B (toQ n z) (toQ n z) = (((p : ℤ) ^ 2 * c : ℤ) : ℚ)) :
    redModP n p z ⬝ᵥ (S.Gb *ᵥ redModP n p z) = 0 := by
  obtain ⟨t, ht, htr⟩ := S.form z hz z hz
  rw [← htr]
  have : t = (p : ℤ) ^ 2 * c := by exact_mod_cast ht.symm.trans h
  rw [this]
  push_cast
  simp

/-- **The frames of one neighbour are the old ones and `1/p` times the new ones** (the tree's
`RH.EichlerRelation.tuple_mem_L'_iff_lift`). -/
theorem frames_step_eq (u : Fin n → ZMod p) (K : KneserData S.B) (hK : S.IsStep u K)
    (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    frames S.B K.L' T = ↑((S.oldF u T).image (fun x i => toQ n (x i)) ∪
      (S.newF u T).image (fun z i => (p : ℚ)⁻¹ • toQ n (z i))) := by
  obtain ⟨hKL, hKp, v, hv, hKv, μ, hμ, hvu⟩ := hK
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmemL : ∀ w, w ∈ K.L ↔ ∃ a ∈ S.Λ, toQ n a = w := fun w => by
    rw [hKL]
    exact AddSubgroup.mem_map
  ext x
  simp only [frames, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe, oldF, newF, Finset.mem_filter, mem_framesZ]
  constructor
  · rintro ⟨hx, hG⟩
    have hint : ∀ i j, ∃ t : ℤ, S.B (x i) (x j) = t := fun i j => ⟨T i j, hG i j⟩
    have heven : ∀ i, ∃ c : ℤ, S.B (x i) (x i) = 2 * c := fun i => by
      obtain ⟨c, hc⟩ := hTe i
      exact ⟨c, by rw [hG, hc]; push_cast; ring⟩
    obtain ⟨hlift, horth⟩ := (RH.EichlerRelation.tuple_mem_L'_iff_lift K x hint heven).mp hx
    by_cases hall : ∀ i, x i ∈ K.L
    · left
      choose a ha hax using fun i => (hmemL (x i)).mp (hall i)
      refine ⟨a, ⟨⟨ha, fun i j => by rw [hax, hax]; exact hG i j⟩, fun i => ?_⟩, funext hax⟩
      rw [← S.dot_step_iff (ha i) hv hμ hvu]
      obtain ⟨z, hz⟩ := horth hall i
      rw [hKv, ← hax i, hKp] at hz
      exact ⟨z, hz⟩
    · right
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      choose m hm k hk using hlift
      have hk' : ∀ i, (p : ℤ) • x i = (p : ℤ) • m i + k i • toQ n v := fun i => by
        have := hk i
        rw [hKp, hKv] at this
        exact this
      choose m₀ hm₀ hm₀x using fun i => (hmemL (m i)).mp (hm i)
      obtain ⟨z, hz⟩ : ∃ z : Fin g → Fin n → ℤ, z = fun i => (p : ℤ) • m₀ i + k i • v := ⟨_, rfl⟩
      have hzi : ∀ i, z i = (p : ℤ) • m₀ i + k i • v := fun i => by rw [hz]
      have hcz : ∀ i, toQ n (z i) = (p : ℤ) • x i := fun i => by
        rw [hzi i, map_add, map_zsmul, map_zsmul, hm₀x i]
        exact (hk' i).symm
      have hxz : ∀ i, (p : ℚ)⁻¹ • toQ n (z i) = x i := fun i => by
        rw [hcz i, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ hp0, one_smul]
      have hzΛ : ∀ i, z i ∈ S.Λ := fun i => by
        rw [hzi i]
        exact add_mem (S.Λ.zsmul_mem (hm₀ i) _) (S.Λ.zsmul_mem hv _)
      refine ⟨z, ⟨⟨hzΛ, fun i j => ?_⟩, ⟨j, fun h0 => ?_⟩, fun i => ⟨(k i : ZMod p) * μ, ?_⟩⟩, funext hxz⟩
      · rw [hcz i, hcz j, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, LinearMap.map_smul₂, map_smul,
          smul_eq_mul, smul_eq_mul, hG i j, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      · obtain ⟨w, hw, hzw⟩ := S.ker (z j) (hzΛ j) h0
        apply hj
        refine (hmemL _).mpr ⟨w, hw, RH.EichlerRelation.zsmul_cancel K ?_⟩
        rw [hKp, ← map_zsmul, ← hzw, hcz j]
      · rw [hzi i, map_add, map_zsmul, map_zsmul, p_zsmul_zmod, zero_add, hvu, ← Int.cast_smul_eq_zsmul (ZMod p),
          smul_smul]
  · rintro (⟨a, ⟨⟨ha, hG⟩, horth⟩, rfl⟩ | ⟨z, ⟨⟨hzΛ, hG⟩, ⟨j, hj⟩, hline⟩, rfl⟩)
    · have hint : ∀ i j, ∃ t : ℤ, S.B (toQ n (a i)) (toQ n (a j)) = t := fun i j => ⟨T i j, hG i j⟩
      have heven : ∀ i, ∃ c : ℤ, S.B (toQ n (a i)) (toQ n (a i)) = 2 * c := fun i => by
        obtain ⟨c, hc⟩ := hTe i
        exact ⟨c, by rw [hG, hc]; push_cast; ring⟩
      refine ⟨(RH.EichlerRelation.tuple_mem_L'_iff_lift K (fun i => toQ n (a i)) hint heven).mpr
        ⟨fun i => ⟨toQ n (a i), (hmemL _).mpr ⟨a i, ha i, rfl⟩, 0, by simp⟩, fun _ i => ?_⟩, hG⟩
      obtain ⟨z, hz⟩ := (S.dot_step_iff (ha i) hv hμ hvu).mpr (horth i)
      exact ⟨z, by rw [hKv, hKp]; exact hz⟩
    · have hxz : ∀ i, toQ n (z i) = (p : ℤ) • ((p : ℚ)⁻¹ • toQ n (z i)) := fun i => by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0, one_smul]
      have hGx : ∀ i j, S.B ((p : ℚ)⁻¹ • toQ n (z i)) ((p : ℚ)⁻¹ • toQ n (z j)) = T i j := fun i j => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hG i j, Matrix.smul_apply]
        push_cast
        field_simp
      have hint : ∀ i j, ∃ t : ℤ, S.B ((p : ℚ)⁻¹ • toQ n (z i)) ((p : ℚ)⁻¹ • toQ n (z j)) = t :=
        fun i j => ⟨T i j, hGx i j⟩
      have heven : ∀ i, ∃ c : ℤ, S.B ((p : ℚ)⁻¹ • toQ n (z i)) ((p : ℚ)⁻¹ • toQ n (z i)) = 2 * c := fun i => by
        obtain ⟨c, hc⟩ := hTe i
        exact ⟨c, by rw [hGx, hc]; push_cast; ring⟩
      have hnotL : ¬ ∀ i, (p : ℚ)⁻¹ • toQ n (z i) ∈ K.L := fun hall => by
        obtain ⟨w, -, hwz⟩ := (hmemL _).mp (hall j)
        apply hj
        have : z j = (p : ℤ) • w := toQ_injective (by rw [map_zsmul, hwz, ← hxz])
        rw [this, map_zsmul, p_zsmul_zmod]
      refine ⟨(RH.EichlerRelation.tuple_mem_L'_iff_lift K (fun i => (p : ℚ)⁻¹ • toQ n (z i)) hint heven).mpr
        ⟨fun i => ?_, fun h => absurd h hnotL⟩, hGx⟩
      obtain ⟨ν, hν⟩ := hline i
      obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (((ν * μ⁻¹).val : ℕ) : ℤ) := ⟨_, rfl⟩
      have hr : redModP n p (z i - k • v) = 0 := by
        rw [map_sub, map_zsmul, hν, hvu, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul, hk, Int.cast_natCast,
          ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hμ, mul_one, sub_self]
      obtain ⟨y, hy, hzy⟩ := S.ker _ (sub_mem (hzΛ i) (S.Λ.zsmul_mem hv k)) hr
      refine ⟨toQ n y, (hmemL _).mpr ⟨y, hy, rfl⟩, k, ?_⟩
      rw [hKp, hKv, ← hxz i, ← map_zsmul, ← map_zsmul, ← map_add, ← hzy, sub_add_cancel]

/-- **The count for one neighbour**: `r_{L_u}(T) = #old + #new`. -/
theorem ncard_frames_step (u : Fin n → ZMod p) (K : KneserData S.B) (hK : S.IsStep u K)
    (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    (frames S.B K.L' T).ncard = (S.oldF u T).card + (S.newF u T).card := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hinj1 : Function.Injective fun (x : Fin g → Fin n → ℤ) (i : Fin g) => toQ n (x i) := fun a b h =>
    funext fun i => toQ_injective (congrFun h i)
  have hinj2 : Function.Injective fun (z : Fin g → Fin n → ℤ) (i : Fin g) => (p : ℚ)⁻¹ • toQ n (z i) :=
    fun a b h => funext fun i => toQ_injective (smul_right_injective (Fin n → ℚ) (inv_ne_zero hp0) (congrFun h i))
  rw [S.frames_step_eq u K hK T hTe, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw1
  obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hw2
  obtain ⟨-, ⟨j, hj⟩, -⟩ := Finset.mem_filter.mp hz
  apply hj
  have h1 : (p : ℚ)⁻¹ • toQ n (z j) = toQ n (a j) := congrFun hza j
  have : z j = (p : ℤ) • a j := toQ_injective (by
    rw [map_zsmul, ← h1, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0, one_smul])
  rw [this, map_zsmul, p_zsmul_zmod]

/-! ## Summed over the isotropic vectors -/

/-- `λ(x̄)`: the nonzero isotropic vectors mod `p` orthogonal to every vector of the frame `x` mod `p`. -/
def perpCount (x : Fin g → Fin n → ℤ) : ℕ :=
  (S.iso.filter fun u => ∀ i, redModP n p (x i) ⬝ᵥ (S.Gb *ᵥ u) = 0).card

/-- The frames of rank one mod `p`: not zero, on one line. -/
def rankOne (T : Matrix (Fin g) (Fin g) ℤ) : Finset (Fin g → Fin n → ℤ) :=
  (S.framesZ T).filter fun z => (∃ i, redModP n p (z i) ≠ 0) ∧
    ∃ w : Fin n → ZMod p, ∀ i, ∃ μ : ZMod p, redModP n p (z i) = μ • w

/-- **The old frames, summed**: each frame `x` is old for `λ(x̄)` of the isotropic vectors. -/
theorem sum_oldF (T : Matrix (Fin g) (Fin g) ℤ) :
    ∑ u ∈ S.iso, (S.oldF u T).card = ∑ x ∈ S.framesZ T, S.perpCount x := by
  simp only [oldF, perpCount, Finset.card_filter]
  exact Finset.sum_comm

/-- A new frame of rank one is new for exactly `p − 1` of the isotropic vectors, the nonzero vectors of its line; a
frame of rank `≥ 2` mod `p` is new for none. -/
theorem card_newLine {T : Matrix (Fin g) (Fin g) ℤ} {z : Fin g → Fin n → ℤ} (hz : z ∈ S.framesZ ((p : ℤ) ^ 2 • T)) :
    (S.iso.filter fun u => (∃ i, redModP n p (z i) ≠ 0) ∧ ∀ i, ∃ μ : ZMod p, redModP n p (z i) = μ • u).card =
      if z ∈ S.rankOne ((p : ℤ) ^ 2 • T) then p - 1 else 0 := by
  split_ifs with h1
  · obtain ⟨-, ⟨j, hj⟩, w, hw⟩ := Finset.mem_filter.mp h1
    have hiso : redModP n p (z j) ⬝ᵥ (S.Gb *ᵥ redModP n p (z j)) = 0 :=
      S.red_iso_of ((S.mem_framesZ.mp hz).1 j) (c := T j j)
        (by rw [(S.mem_framesZ.mp hz).2 j j, Matrix.smul_apply, smul_eq_mul])
    obtain ⟨a, ha⟩ := hw j
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hj (by rw [ha, zero_smul])
    have hset : (S.iso.filter fun u => (∃ i, redModP n p (z i) ≠ 0) ∧
        ∀ i, ∃ μ : ZMod p, redModP n p (z i) = μ • u) =
        (univ.filter fun e : ZMod p => e ≠ 0).image fun e => e • redModP n p (z j) := by
      ext u
      simp only [Finset.mem_filter, iso, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨-, -, hu⟩
        obtain ⟨b, hb⟩ := hu j
        have hb0 : b ≠ 0 := by
          rintro rfl
          exact hj (by rw [hb, zero_smul])
        exact ⟨b⁻¹, inv_ne_zero hb0, by rw [hb, smul_smul, inv_mul_cancel₀ hb0, one_smul]⟩
      · rintro ⟨e, he, rfl⟩
        refine ⟨⟨smul_ne_zero he hj, ?_⟩, ⟨j, hj⟩, fun i => ?_⟩
        · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, hiso, smul_zero, smul_zero]
        · obtain ⟨b, hb⟩ := hw i
          refine ⟨b * a⁻¹ * e⁻¹, ?_⟩
          rw [hb, ha, smul_smul, smul_smul]
          congr 1
          field_simp
    rw [hset, Finset.card_image_of_injective _ (smul_left_injective (ZMod p) hj), Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ hu => h1 ?_)
    exact Finset.mem_filter.mpr ⟨hz, hu.1, u, hu.2⟩

/-- **The new frames, summed**: `(p − 1)` times the frames of rank one with Gram `p²T`. -/
theorem sum_newF (T : Matrix (Fin g) (Fin g) ℤ) :
    ∑ u ∈ S.iso, (S.newF u T).card = (S.rankOne ((p : ℤ) ^ 2 • T)).card * (p - 1) := by
  calc ∑ u ∈ S.iso, (S.newF u T).card
      = ∑ z ∈ S.framesZ ((p : ℤ) ^ 2 • T), (S.iso.filter fun u => (∃ i, redModP n p (z i) ≠ 0) ∧
          ∀ i, ∃ μ : ZMod p, redModP n p (z i) = μ • u).card := by
        simp only [newF, Finset.card_filter]
        exact Finset.sum_comm
    _ = ∑ z ∈ S.framesZ ((p : ℤ) ^ 2 • T), if z ∈ S.rankOne ((p : ℤ) ^ 2 • T) then p - 1 else 0 :=
        Finset.sum_congr rfl fun z hz => S.card_newLine hz
    _ = _ := by
        have hsub : S.rankOne ((p : ℤ) ^ 2 • T) ⊆ S.framesZ ((p : ℤ) ^ 2 • T) := Finset.filter_subset _ _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hsub]

/-- **Eichler's relation in degree `g`, on the frames** (`(E_g)`): for any Kneser step along each nonzero isotropic `u`
mod `p`, `Σ_u r_{L_u}(T) = Σ_{x ∈ R(Λ, T)} λ(x̄) + (p − 1)·#{z ∈ R(Λ, p²T) : rank z̄ = 1}`. -/
theorem frame_sum (K : ∀ u ∈ S.iso, KneserData S.B) (hK : ∀ u (hu : u ∈ S.iso), S.IsStep u (K u hu))
    (T : Matrix (Fin g) (Fin g) ℤ) (hTe : ∀ i, ∃ c : ℤ, T i i = 2 * c) :
    ∑ u ∈ S.iso.attach, (frames S.B (K u.1 u.2).L' T).ncard =
      ∑ x ∈ S.framesZ T, S.perpCount x + (S.rankOne ((p : ℤ) ^ 2 • T)).card * (p - 1) := by
  rw [Finset.sum_congr rfl fun u _ => S.ncard_frames_step u.1 (K u.1 u.2) (hK u.1 u.2) T hTe,
    Finset.sum_add_distrib, Finset.sum_attach S.iso (fun u => (S.oldF u T).card),
    Finset.sum_attach S.iso (fun u => (S.newF u T).card), S.sum_oldF, S.sum_newF]

end LatModP

end RH.EichlerProof

#print axioms RH.EichlerProof.LatModP.frames_step_eq
#print axioms RH.EichlerProof.LatModP.ncard_frames_step
#print axioms RH.EichlerProof.LatModP.sum_oldF
#print axioms RH.EichlerProof.LatModP.card_newLine
#print axioms RH.EichlerProof.LatModP.sum_newF
#print axioms RH.EichlerProof.LatModP.frame_sum
