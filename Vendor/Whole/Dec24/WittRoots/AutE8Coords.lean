import Mathlib
import Vendor.Whole.Dec24.WittRoots.AutE8Group
import Vendor.Whole.Dec24.WittRoots.AutE8Data
import Vendor.Nov02.E8Hodge

/-!
# AutE8Coords: `E8 ⊕ E8` in the coordinates of its simple roots, reflections, the swap, and one level of the count

Found in the tree and used by name:
* `RH.OpenAIERH.Tensor.rootB`, `phi c = c ᵥ* rootB`, `gram_phi`, `phi_mem`, `phi_surjective`, `phi_injective`
  (`Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean`): the simple roots of `E₈` (Mathlib's `CartanMatrix.E₈`) inside
  Construction A `cA` of the Hamming code, a basis of `cA` with Gram matrix `2 E₈`;
* `RH.CodeLadder.rung16` (`Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`): `y ∈ constrA (hamPow 2)` exactly when both
  blocks of eight coordinates lie in `cA`;
* `RH.D16Rung.mem_latA`, `RH.D16Rung.twoE16_mem`, `RH.D16Rung.dot_append`, `RH.D16Rung.append_add_append`;
* `RH.E8Hodge.roots_eq_rootList`, `RH.E8Hodge.e8_even_vendored` (`Vendor/Nov02/E8Hodge.lean`): the 240 roots of `E₈` and
  the evenness of its form.

The pieces:
* `toR : ℤ⁸ × ℤ⁸ →+ ℝ¹⁶`, `(a, a') ↦ (phi a, phi a')`; `mem_e8e8R`: `e8e8R` is its range; `toR_dot`: the dot product is
  twice `bZ = E₈ ⊕ E₈`; `root_split`: a root of `E₈ ⊕ E₈` lies in one block.
* `refl β`: the reflection in a root, an isometry of `e8e8R` fixing every vector orthogonal to `β` (`refl_mem`);
  `swapR`: the exchange of the two blocks (`swapR_mem`).
* `level`: with `F` the vectors `z` of norm `2` with the products of `v` against `S` (`condZ`), and every vector of `F`
  reachable from `v` by reflections (`Reach`), `|Stab(S)| = |F| · |Stab(v :: S)|`. `reach_move`: two vectors of `F`
  with product `1` differ by a root orthogonal to `S`, whose reflection carries one to the other; `reach_path` follows a
  certified path of such steps.
* `fix_all`: an isometry fixing the 16 simple roots is the identity (it fixes `e8e8R`, so the vectors `2 eᵢ`).
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

namespace AutE8

open RH.OpenAIERH.Tensor (phi cA gram_phi phi_mem phi_surjective phi_injective)

/-! ## 1. The form of `E₈` -/

/-- The form of Mathlib's `CartanMatrix.E₈`. -/
def bE (a c : V8) : ℤ := a ⬝ᵥ (CartanMatrix.E₈ *ᵥ c)

theorem bE_eq (a c : V8) : bE a c = bEf a c := by
  simp [bE, bEf, dotProduct, mulVec, Fin.sum_univ_succ, CartanMatrix.E₈]
  ring

theorem bE_symm (a c : V8) : bE a c = bE c a := by
  rw [bE_eq, bE_eq]
  unfold bEf
  ring

theorem bE_sub_left (a a' c : V8) : bE (a - a') c = bE a c - bE a' c := sub_dotProduct _ _ _

theorem bE_sub_right (a c c' : V8) : bE a (c - c') = bE a c - bE a c' := by
  simp only [bE, mulVec_sub, dotProduct_sub]

theorem bE_zero_left (c : V8) : bE 0 c = 0 := zero_dotProduct _

theorem bE_zero_right (a : V8) : bE a 0 = 0 := by simp [bE]

theorem bE_self_nonneg (a : V8) : 0 ≤ bE a a := by
  have h := gram_phi a a
  have h0 : 0 ≤ phi a ⬝ᵥ phi a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  unfold bE
  omega

theorem eq_zero_of_bE_self {a : V8} (h : bE a a = 0) : a = 0 := by
  have h1 : phi a ⬝ᵥ phi a = 0 := by
    rw [gram_phi]
    unfold bE at h
    rw [h, mul_zero]
  have h2 : phi a = 0 := dotProduct_self_eq_zero.1 h1
  apply phi_injective
  rw [h2]
  simp [phi]

theorem bE_self_even (a : V8) : Even (bE a a) := RH.E8Hodge.e8_even_vendored.2 a

/-- A vector of norm `2` is one of the 240 roots of the search `RH.E8Hodge.rootList`. -/
theorem mem_rootList {a : V8} (h : bE a a = 2) : a ∈ RH.E8Hodge.rootList := by
  have h' : a ∈ {v : Fin 8 → ℤ | v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) = 2} := h
  rw [RH.E8Hodge.roots_eq_rootList] at h'
  exact h'

theorem condB_iff (S : List V8) (w a : V8) :
    condB S w a = true ↔ bE a a = 2 ∧ ∀ s ∈ S, bE a s = bE w s := by
  simp [condB, List.all_eq_true, bE_eq]

/-- `bE (e₈ⱼ) (e₈ⱼ) = 2`. -/
theorem bEf_e8v : ∀ j : Fin 8, bEf (e8v j) (e8v j) = 2 := by decide +kernel

/-- A vector orthogonal to every simple root is `0`. -/
theorem eq_zero_of_orth {a : V8} (h : ∀ j, bE a (e8v j) = 0) : a = 0 := by
  have h1 : a ᵥ* CartanMatrix.E₈ = 0 := funext fun j => by
    have := h j
    simp only [bE, e8v, mulVec_single_one] at this
    rw [Pi.zero_apply, ← this]
    rfl
  have hinv : CartanMatrix.E₈ * RH.OpenAIERH.Tensor.e8Inv = 1 :=
    mul_eq_one_comm.1 RH.OpenAIERH.Tensor.e8Inv_mul
  calc a = a ᵥ* (CartanMatrix.E₈ * RH.OpenAIERH.Tensor.e8Inv) := by rw [hinv, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, h1, zero_vecMul]

/-! ## 2. `ℤ⁸ × ℤ⁸` with the form `E₈ ⊕ E₈` -/

/-- Pairs of coordinate vectors, one for each `E₈`. -/
abbrev Z := V8 × V8

/-- The form `E₈ ⊕ E₈`. -/
def bZ (z w : Z) : ℤ := bE z.1 w.1 + bE z.2 w.2

theorem bZ_symm (z w : Z) : bZ z w = bZ w z := by
  simp only [bZ, bE_symm z.1, bE_symm z.2]

theorem bZ_sub_left (z z' w : Z) : bZ (z - z') w = bZ z w - bZ z' w := by
  simp only [bZ, Prod.fst_sub, Prod.snd_sub, bE_sub_left]
  ring

theorem bZ_sub_right (z w w' : Z) : bZ z (w - w') = bZ z w - bZ z w' := by
  simp only [bZ, Prod.fst_sub, Prod.snd_sub, bE_sub_right]
  ring

/-- **A root of `E₈ ⊕ E₈` lies in one block.** -/
theorem root_split {z : Z} (h : bZ z z = 2) : (bE z.1 z.1 = 2 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ bE z.2 z.2 = 2) := by
  have h1 := bE_self_nonneg z.1
  have h2 := bE_self_nonneg z.2
  obtain ⟨t1, ht1⟩ := bE_self_even z.1
  obtain ⟨t2, ht2⟩ := bE_self_even z.2
  unfold bZ at h
  rcases (by omega : bE z.2 z.2 = 0 ∨ bE z.1 z.1 = 0) with h0 | h0
  · exact Or.inl ⟨by omega, eq_zero_of_bE_self h0⟩
  · exact Or.inr ⟨eq_zero_of_bE_self h0, by omega⟩

/-! ## 3. The embedding into `ℝ¹⁶` -/

/-- `(a, a') ↦ (phi a, phi a')`, the two blocks of eight coordinates. -/
def emb (z : Z) : Fin 16 → ℤ := Fin.append (phi z.1) (phi z.2)

theorem emb_add (z w : Z) : emb (z + w) = emb z + emb w := by
  simp only [emb, Prod.fst_add, Prod.snd_add, phi, Matrix.add_vecMul]
  exact (RH.D16Rung.append_add_append _ _ _ _).symm

theorem emb_zero : emb 0 = 0 := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i <;>
    simp only [emb, Fin.append_left, Fin.append_right, Prod.fst_zero, Prod.snd_zero, phi, zero_vecMul, Pi.zero_apply]

/-- `ℤ⁸ × ℤ⁸ → ℝ¹⁶`. -/
noncomputable def toR : Z →+ VR where
  toFun z i := (emb z i : ℝ)
  map_zero' := by
    funext i
    simp [emb_zero]
  map_add' z w := by
    funext i
    simp [emb_add]

theorem toR_apply (z : Z) (i : Fin 16) : toR z i = (emb z i : ℝ) := rfl

/-- **The dot product is twice `E₈ ⊕ E₈`.** -/
theorem toR_dot (z w : Z) : toR z ⬝ᵥ toR w = 2 * (bZ z w : ℝ) := by
  have h : emb z ⬝ᵥ emb w = 2 * bZ z w := by
    rw [emb, emb, RH.D16Rung.dot_append, gram_phi, gram_phi]
    simp only [bZ, bE]
    ring
  have h' : toR z ⬝ᵥ toR w = ((emb z ⬝ᵥ emb w : ℤ) : ℝ) := by
    simp [dotProduct, toR_apply]
  rw [h', h]
  push_cast
  ring

theorem toR_inj : Function.Injective toR := by
  intro z w h
  have he : emb z = emb w := funext fun i => by
    have := congrFun h i
    rw [toR_apply, toR_apply] at this
    exact_mod_cast this
  have h1 : phi z.1 = phi w.1 := funext fun i => by
    have := congrFun he (Fin.castAdd 8 i)
    simp only [emb, Fin.append_left] at this
    exact this
  have h2 : phi z.2 = phi w.2 := funext fun i => by
    have := congrFun he (Fin.natAdd 8 i)
    simp only [emb, Fin.append_right] at this
    exact this
  exact Prod.ext (phi_injective h1) (phi_injective h2)

theorem blk0 (y : Fin 16 → ℤ) : RH.CodeLadder.blk (k := 2) (n := 8) 0 y = fun i => y (Fin.castAdd 8 i) :=
  funext fun i => congrArg y (Fin.ext (by simp [RH.CodeLadder.blockEquiv, finProdFinEquiv]))

theorem blk1 (y : Fin 16 → ℤ) : RH.CodeLadder.blk (k := 2) (n := 8) 1 y = fun i => y (Fin.natAdd 8 i) :=
  funext fun i => congrArg y (Fin.ext (by simp [RH.CodeLadder.blockEquiv, finProdFinEquiv]))

/-- **`E8 ⊕ E8` is the range of `toR`.** -/
theorem mem_e8e8R {x : VR} : x ∈ e8e8R ↔ ∃ z, toR z = x := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨y, hy, rfl⟩ := RH.D16Rung.mem_latA.1 hq
    have hy' := (RH.CodeLadder.rung16.2.2.2 y).1 hy
    rw [blk0, blk1] at hy'
    obtain ⟨a, ha⟩ := phi_surjective hy'.1
    obtain ⟨a', ha'⟩ := phi_surjective hy'.2
    have hemb : emb (a, a') = y := by
      funext i
      refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i
      · simp only [emb, Fin.append_left, ha]
      · simp only [emb, Fin.append_right, ha']
    refine ⟨(a, a'), funext fun i => ?_⟩
    rw [toR_apply, hemb, realOf_apply, RH.D16Rung.toQ_apply, Rat.cast_intCast]
  · rintro ⟨z, rfl⟩
    refine ⟨RH.D16Rung.toQ 16 (emb z), RH.D16Rung.mem_latA.2 ⟨emb z, ?_, rfl⟩, ?_⟩
    · refine (RH.CodeLadder.rung16.2.2.2 _).2 ⟨?_, ?_⟩
      · rw [blk0]
        simp only [emb, Fin.append_left]
        exact phi_mem z.1
      · rw [blk1]
        simp only [emb, Fin.append_right]
        exact phi_mem z.2
    · funext i
      rw [realOf_apply, RH.D16Rung.toQ_apply, Rat.cast_intCast, toR_apply]

theorem toR_mem (z : Z) : toR z ∈ e8e8R := mem_e8e8R.2 ⟨z, rfl⟩

/-- An isometry carrying the points of `toR` among them, in both directions, is an isometry of `e8e8R`. -/
theorem autGrp_mem_of {g : VR ≃ₗ[ℝ] VR} (hiso : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y)
    (h₁ : ∀ z, ∃ w, g (toR z) = toR w) (h₂ : ∀ z, ∃ w, g.symm (toR z) = toR w) : g ∈ autGrp e8e8R := by
  refine mem_autGrp.2 ⟨hiso, map_eq_of (fun x hx => ?_) (fun x hx => ?_)⟩
  · obtain ⟨z, rfl⟩ := mem_e8e8R.1 hx
    obtain ⟨w, hw⟩ := h₁ z
    rw [hw]
    exact toR_mem w
  · obtain ⟨z, rfl⟩ := mem_e8e8R.1 hx
    obtain ⟨w, hw⟩ := h₂ z
    rw [hw]
    exact toR_mem w

/-! ## 4. Reflections and the swap -/

/-- The reflection in `toR β`: `x ↦ x − ((x · β)/2) β`. -/
noncomputable def reflLin (β : Z) : VR →ₗ[ℝ] VR where
  toFun x := x - ((x ⬝ᵥ toR β) / 2) • toR β
  map_add' x y := by
    simp only [add_dotProduct, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, smul_sub, mul_div_assoc, mul_smul]

theorem reflLin_apply (β : Z) (x : VR) : reflLin β x = x - ((x ⬝ᵥ toR β) / 2) • toR β := rfl

theorem toR_self {β : Z} (hβ : bZ β β = 2) : toR β ⬝ᵥ toR β = 4 := by
  rw [toR_dot, hβ]
  norm_num

theorem reflLin_reflLin {β : Z} (hβ : bZ β β = 2) (x : VR) : reflLin β (reflLin β x) = x := by
  have hb := toR_self hβ
  rw [reflLin_apply, reflLin_apply, sub_dotProduct, smul_dotProduct, hb, smul_eq_mul, sub_sub, ← add_smul]
  have : x ⬝ᵥ toR β / 2 + (x ⬝ᵥ toR β - x ⬝ᵥ toR β / 2 * 4) / 2 = 0 := by ring
  rw [this, zero_smul, sub_zero]

theorem reflLin_dot {β : Z} (hβ : bZ β β = 2) (x y : VR) : reflLin β x ⬝ᵥ reflLin β y = x ⬝ᵥ y := by
  have hb := toR_self hβ
  rw [reflLin_apply, reflLin_apply]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hb,
    dotProduct_comm (toR β) y]
  ring

/-- **The reflection in a root `β`**, as a linear automorphism. -/
noncomputable def refl (β : Z) (hβ : bZ β β = 2) : VR ≃ₗ[ℝ] VR :=
  LinearEquiv.ofInvolutive (reflLin β) (reflLin_reflLin hβ)

theorem refl_apply {β : Z} (hβ : bZ β β = 2) (x : VR) : refl β hβ x = reflLin β x := rfl

theorem refl_symm_apply {β : Z} (hβ : bZ β β = 2) (x : VR) : (refl β hβ).symm x = reflLin β x := rfl

theorem reflLin_toR (β z : Z) : reflLin β (toR z) = toR (z - bZ z β • β) := by
  rw [reflLin_apply, toR_dot, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
    mul_div_cancel_left₀ _ ((two_ne_zero : (2 : ℝ) ≠ 0))]

/-- The isometries of `e8e8R` fixing the points `toR s`, `s ∈ S`. -/
noncomputable def stabZ (S : List Z) : Subgroup (VR ≃ₗ[ℝ] VR) := stabL e8e8R (S.map toR)

theorem mem_stabZ {S : List Z} {g : VR ≃ₗ[ℝ] VR} :
    g ∈ stabZ S ↔ g ∈ autGrp e8e8R ∧ ∀ s ∈ S, g (toR s) = toR s := by
  rw [stabZ, mem_stabL, List.forall_mem_map]

/-- **A reflection in a root orthogonal to `S` fixes `S`.** -/
theorem refl_mem {S : List Z} {β : Z} (hβ : bZ β β = 2) (hS : ∀ s ∈ S, bZ s β = 0) : refl β hβ ∈ stabZ S := by
  refine mem_stabZ.2 ⟨autGrp_mem_of (reflLin_dot hβ) (fun z => ⟨_, reflLin_toR β z⟩)
    (fun z => ⟨_, reflLin_toR β z⟩), fun s hs => ?_⟩
  rw [refl_apply, reflLin_toR, hS s hs, zero_smul, sub_zero]

/-- The exchange of the two halves of `Fin 16`. -/
def flip16 : Fin 16 ≃ Fin 16 := finAddFlip (m := 8) (n := 8)

theorem flip16_castAdd (i : Fin 8) : flip16 (Fin.castAdd 8 i) = Fin.natAdd 8 i := finAddFlip_apply_castAdd i 8

theorem flip16_natAdd (i : Fin 8) : flip16 (Fin.natAdd 8 i) = Fin.castAdd 8 i := finAddFlip_apply_natAdd i 8

/-- The exchange of the two blocks of eight coordinates. -/
noncomputable def swapR : VR ≃ₗ[ℝ] VR := LinearEquiv.funCongrLeft ℝ ℝ flip16

theorem swapR_apply (x : VR) (i : Fin 16) : swapR x i = x (flip16 i) := rfl

theorem emb_flip (z : Z) (i : Fin 16) : emb z (flip16 i) = emb (z.2, z.1) i := by
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i
  · rw [flip16_castAdd]
    simp only [emb, Fin.append_left, Fin.append_right]
  · rw [flip16_natAdd]
    simp only [emb, Fin.append_left, Fin.append_right]

theorem swapR_toR (z : Z) : swapR (toR z) = toR (z.2, z.1) :=
  funext fun i => by rw [swapR_apply, toR_apply, toR_apply, emb_flip]

theorem swapR_dot (x y : VR) : swapR x ⬝ᵥ swapR y = x ⬝ᵥ y := by
  simp only [dotProduct, swapR_apply]
  exact Equiv.sum_comp flip16 (fun i => x i * y i)

theorem swapR_symm_toR (z : Z) : swapR.symm (toR z) = toR (z.2, z.1) := by
  rw [LinearEquiv.symm_apply_eq, swapR_toR]

/-- **The swap is an isometry of `E8 ⊕ E8`.** -/
theorem swapR_mem : swapR ∈ stabZ [] :=
  mem_stabZ.2 ⟨autGrp_mem_of swapR_dot (fun z => ⟨_, swapR_toR z⟩) (fun z => ⟨_, swapR_symm_toR z⟩),
    fun _ h => absurd h (List.not_mem_nil)⟩

/-! ## 5. One level: the orbit of `v` under `Stab(S)` -/

/-- `z` has norm `2` and the products of `v` against `S`. -/
def condZ (S : List Z) (v z : Z) : Prop := bZ z z = 2 ∧ ∀ s ∈ S, bZ z s = bZ v s

/-- `toR z` is in the orbit of `toR v` under `Stab(S)`. -/
def Reach (S : List Z) (v z : Z) : Prop := toR z ∈ MulAction.orbit (stabZ S) (toR v)

theorem image_of_mem {S : List Z} {v : Z} (hv : bZ v v = 2) {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ stabZ S) :
    ∃ z, g (toR v) = toR z ∧ condZ S v z := by
  obtain ⟨hga, hfix⟩ := mem_stabZ.1 hg
  obtain ⟨hiso, hmap⟩ := mem_autGrp.1 hga
  have hmem : g (toR v) ∈ e8e8R := by
    rw [← hmap]
    exact ⟨toR v, toR_mem v, rfl⟩
  obtain ⟨z, hz⟩ := mem_e8e8R.1 hmem
  refine ⟨z, hz.symm, ?_, fun s hs => ?_⟩
  · have h := hiso (toR v) (toR v)
    rw [← hz, toR_dot, toR_dot, hv] at h
    have h2 : (bZ z z : ℝ) = ((2 : ℤ) : ℝ) := mul_left_cancel₀ ((two_ne_zero : (2 : ℝ) ≠ 0)) h
    exact_mod_cast h2
  · have h := hiso (toR v) (toR s)
    rw [← hz, hfix s hs, toR_dot, toR_dot] at h
    exact_mod_cast mul_left_cancel₀ ((two_ne_zero : (2 : ℝ) ≠ 0)) h

theorem cond_of_reach {S : List Z} {v z : Z} (hv : bZ v v = 2) (h : Reach S v z) : condZ S v z := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h
  obtain ⟨z', hz', hc⟩ := image_of_mem hv g.2
  have : z' = z := toR_inj (hz'.symm.trans hg)
  exact this ▸ hc

theorem reach_self (S : List Z) (v : Z) : Reach S v v := MulAction.mem_orbit_self _

/-- **One reflection**: two vectors of norm `2` with the same products against `S` and product `1` with each other
differ by a root orthogonal to `S`, whose reflection carries the one to the other. -/
theorem reach_move {S : List Z} {v y z : Z} (hv : bZ v v = 2) (hy : Reach S v y) (hz : condZ S v z)
    (hyz : bZ y z = 1) : Reach S v z := by
  obtain ⟨hyy, hys⟩ := cond_of_reach hv hy
  have hzy : bZ z y = 1 := by rw [bZ_symm]; exact hyz
  have hβ : bZ (y - z) (y - z) = 2 := by
    rw [bZ_sub_left, bZ_sub_right, bZ_sub_right, hyy, hyz, hzy, hz.1]
    norm_num
  have hS : ∀ s ∈ S, bZ s (y - z) = 0 := fun s hs => by
    rw [bZ_sub_right, bZ_symm s y, bZ_symm s z, hys s hs, hz.2 s hs, sub_self]
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hy
  refine MulAction.mem_orbit_iff.2 ⟨⟨refl (y - z) hβ, refl_mem hβ hS⟩ * g, ?_⟩
  rw [mul_smul, hg]
  show refl (y - z) hβ (toR y) = toR z
  have hyb : bZ y (y - z) = 1 := by
    rw [bZ_sub_right, hyy, hyz]
    norm_num
  rw [refl_apply, reflLin_toR, hyb, one_smul, sub_sub_cancel]

theorem orbit_eq {S : List Z} {v : Z} (hv : bZ v v = 2) (hall : ∀ z, condZ S v z → Reach S v z) :
    MulAction.orbit (stabZ S) (toR v) = toR '' {z | condZ S v z} := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hx
    obtain ⟨z, hz, hc⟩ := image_of_mem hv g.2
    exact ⟨z, hc, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact hall z hz

/-- **One level of the count**: `|Stab(S)| = |F| · |Stab(v :: S)|`. -/
theorem level {S : List Z} {v : Z} (hv : bZ v v = 2) (F : List Z) (hF : F.Nodup)
    (hmem : ∀ z, condZ S v z ↔ z ∈ F) (hreach : ∀ z ∈ F, Reach S v z) :
    Nat.card (stabZ S) = F.length * Nat.card (stabZ (v :: S)) := by
  have h : Nat.card (stabZ S) = (MulAction.orbit (stabZ S) (toR v)).ncard * Nat.card (stabZ (v :: S)) :=
    card_stab_cons e8e8R (S.map toR) (toR v)
  rw [orbit_eq hv (fun z hz => hreach z ((hmem z).1 hz)), Set.ncard_image_of_injective _ toR_inj] at h
  have hset : {z | condZ S v z} = ↑F.toFinset := by
    ext z
    simp [hmem]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hF] at h
  exact h

/-- **A certified path of reflections**, from the 8-dimensional data of `AutE8Data.lean`. -/
theorem reach_path {S : List Z} {v : Z} (hv : bZ v v = 2) (f : V8 → Z) (hf : ∀ y z, bZ (f y) (f z) = bE y z)
    (S8 : List V8) (w : V8) (hcond : ∀ a, condB S8 w a = true → condZ S v (f a)) :
    ∀ (p : List V8) (y : V8), Reach S v (f y) → chainB S8 w y p = true → Reach S v (f (endpt y p))
  | [], _, hy, _ => hy
  | z :: p, y, hy, hc => by
    simp only [chainB, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hyz, hz⟩, hp⟩ := hc
    exact reach_path hv f hf S8 w hcond p z
      (reach_move hv hy (hcond z hz) (by rw [hf, bE_eq]; exact hyz)) hp

/-! ## 6. The last level: an isometry fixing the 16 simple roots is the identity -/

theorem decompZ (z : Z) :
    z = ∑ j, z.1 j • ((e8v j, 0) : Z) + ∑ j, z.2 j • (((0 : V8), e8v j) : Z) := by
  have h1 : ∀ a : V8, ∑ j, a j • e8v j = a := fun a => by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, e8v, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero, h1]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add, h1]

theorem fix_all {g : VR ≃ₗ[ℝ] VR} (hl : ∀ j, g (toR (e8v j, 0)) = toR (e8v j, 0))
    (hr : ∀ j, g (toR (0, e8v j)) = toR (0, e8v j)) : g = 1 := by
  have hZ : ∀ z, g (toR z) = toR z := fun z => by
    rw [decompZ z]
    simp only [map_add, map_sum, map_zsmul, hl, hr]
  have hL : ∀ x ∈ e8e8R, g x = x := fun x hx => by
    obtain ⟨z, rfl⟩ := mem_e8e8R.1 hx
    exact hZ z
  have hsingle : ∀ i : Fin 16, g (Pi.single i 1) = Pi.single i 1 := fun i => by
    have hmem : realOf (RH.D16Rung.twoE16 i) ∈ e8e8R :=
      AddSubgroup.mem_map_of_mem _ (RH.D16Rung.twoE16_mem _ i)
    have h2 : realOf (RH.D16Rung.twoE16 i) = (2 : ℝ) • Pi.single i 1 := by
      funext j
      rw [realOf_apply]
      by_cases hj : j = i
      · subst hj
        simp [RH.D16Rung.twoE16]
      · simp [RH.D16Rung.twoE16, hj]
    have h := hL _ hmem
    rw [h2, map_smul] at h
    exact smul_right_injective VR ((two_ne_zero : (2 : ℝ) ≠ 0)) h
  refine (Pi.basisFun ℝ (Fin 16)).ext' fun i => ?_
  rw [Pi.basisFun_apply, hsingle i]
  rfl

end AutE8

end RH.WittRoots

#print axioms RH.WittRoots.AutE8.mem_e8e8R
#print axioms RH.WittRoots.AutE8.toR_dot
#print axioms RH.WittRoots.AutE8.root_split
#print axioms RH.WittRoots.AutE8.refl_mem
#print axioms RH.WittRoots.AutE8.swapR_mem
#print axioms RH.WittRoots.AutE8.level
#print axioms RH.WittRoots.AutE8.reach_path
#print axioms RH.WittRoots.AutE8.fix_all
