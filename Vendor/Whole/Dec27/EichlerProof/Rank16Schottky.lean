import Vendor.Whole.Dec27.EichlerProof.Rank16Frames
import Vendor.Whole.Dec27.EichlerProof.PerpQuadric

/-!
# The Schottky input at `D₄`, made explicit

`RH.EichlerProof.SchottkyEigen` is the degree-4 Eichler identity at `T = D₄`. Its old side is a count of isotropic vectors.
The frames of Gram `D₄` are nondegenerate mod an odd `p` (`det D₄ = 4`). The form `2⁻¹ · 1` on `𝔽_p¹⁶` has square
discriminant, and so does `D₄`. So each frame is orthogonal to exactly `λ = p¹¹ + p⁶ − p⁵ − 1` nonzero isotropic vectors
(`perpCount_D4`, from `RH.EichlerProof.card_isotropic_perp_span_ne_zero`, corank 12, character `1`). The Eichler side is
then `λ · r(D₄) + (p − 1) · #{rank-one frames of Gram p²D₄}` (`eichler_D4`, with `card_framesZ`).

**What the Ikeda lift has to say** (`schottkyEigen_iff_rankOne`). `SchottkyEigen`, and with `ThetaFourDiffers` therefore
`CountCL`, is the statement that at every odd prime

  `#rk₁(E8 ⊕ E8, p²D₄) − #rk₁(D16⁺, p²D₄) = ((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵) · (r_{E8⊕E8}(D₄) − r_{D16⁺}(D₄))`.

The new frames' difference is `τ(p) − 1` times the cube of the line count, plus `p⁷ − p⁵`, times the old difference. At
`p = 3` this is a theorem (`rankOne_three`): the factor is `251 · 40 + 2187 − 243 = 11984`, from the lattice count
`4147200` (`RH.Rank16Joins.countCLAt_three`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.AbsoluteShtuka RH.D16Rung RH.GluedGenus RH.Rank16Holonomy RH.CodeLadder RH.OpenAIERH.Tensor

attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq Fintype.decidablePiFintype

variable {p : ℕ} [Fact p.Prime]

theorem det_cartanD4 : cartanD4.det = 4 := by
  rw [show cartanD4 = !![2, -1, -1, -1; -1, 2, 0, 0; -1, 0, 2, 0; -1, 0, 0, 2] from rfl, Matrix.det_succ_row_zero]
  first
  | (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
     rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
     simp [Fin.succAbove]
     try norm_num
     done)
  | (simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succAbove]
     try norm_num
     done)
  | (simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
     try norm_num
     done)

omit [Fact p.Prime] in
theorem halfGb_symm : (halfGb 16 p)ᵀ = halfGb 16 p := by
  simp [halfGb, Matrix.transpose_smul]

theorem halfGb_det : (halfGb 16 p).det = ((2 : ZMod p)⁻¹) ^ 16 := by
  simp [halfGb, Matrix.det_smul]

/-- **Every `D₄`-frame is orthogonal to `p¹¹ + p⁶ − p⁵ − 1` nonzero isotropic vectors mod `p`.** -/
theorem perpCount_D4 (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') {x : Fin 4 → Fin 16 → ℤ}
    (hx : x ∈ (latModPA gen hp2 hdot).framesZ cartanD4) :
    ((latModPA gen hp2 hdot).perpCount x : ℤ) = (p : ℤ) ^ 11 + (p : ℤ) ^ 6 - (p : ℤ) ^ 5 - 1 := by
  obtain ⟨hxΛ, hxG⟩ := (latModPA gen hp2 hdot).mem_framesZ.mp hx
  have h2 : (2 : ZMod p) ≠ 0 := RH.HurwitzShtuka.two_ne_zero_zmod hp2
  have hgram : (Matrix.of fun i j => redModP 16 p (x i) ⬝ᵥ (halfGb 16 p *ᵥ redModP 16 p (x j))) =
      cartanD4.map (Int.cast : ℤ → ZMod p) := by
    ext i j
    obtain ⟨t, ht, htr⟩ := (latModPA gen hp2 hdot).form (x i) (hxΛ i) (x j) (hxΛ j)
    have : t = cartanD4 i j := by exact_mod_cast ht.symm.trans (hxG i j)
    rw [Matrix.of_apply, Matrix.map_apply, ← this]
    exact htr.symm
  have hdetT : (cartanD4.map (Int.cast : ℤ → ZMod p)).det = 4 := by
    have h := RingHom.map_det (Int.castRingHom (ZMod p)) cartanD4
    rw [RingHom.mapMatrix_apply, det_cartanD4] at h
    have h' : cartanD4.map (Int.castRingHom (ZMod p)) = cartanD4.map (Int.cast : ℤ → ZMod p) := rfl
    rw [← h', ← h]
    simp
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hT : IsUnit (Matrix.of fun i j => redModP 16 p (x i) ⬝ᵥ (halfGb 16 p *ᵥ redModP 16 p (x j))).det := by
    rw [hgram, hdetT]
    exact isUnit_iff_ne_zero.mpr h4
  have hG : IsUnit (halfGb 16 p).det := by
    rw [halfGb_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h2))
  have hc := card_isotropic_perp_span_ne_zero hp2 (halfGb 16 p) halfGb_symm hG (fun i => redModP 16 p (x i)) hT
  beta_reduce at hc
  have hchi : quadraticChar (ZMod p) ((-1) ^ ((16 - 4) / 2) * (halfGb 16 p).det *
      (Matrix.of fun i j => redModP 16 p (x i) ⬝ᵥ (halfGb 16 p *ᵥ redModP 16 p (x j))).det) = 1 := by
    rw [hgram, hdetT, halfGb_det]
    rw [show ((-1 : ZMod p) ^ ((16 - 4) / 2) * ((2 : ZMod p)⁻¹) ^ 16 * 4) = (((2 : ZMod p)⁻¹) ^ 8 * 2) ^ 2 by ring]
    exact quadraticChar_sq_one' (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2)) h2)
  rw [hchi, if_pos (by decide)] at hc
  have hcard : (latModPA gen hp2 hdot).perpCount x = (Finset.univ.filter fun y : Fin 16 → ZMod p =>
      y ≠ 0 ∧ y ⬝ᵥ (halfGb 16 p *ᵥ y) = 0 ∧ ∀ i, redModP 16 p (x i) ⬝ᵥ (halfGb 16 p *ᵥ y) = 0).card := by
    unfold LatModP.perpCount LatModP.iso
    rw [Finset.filter_filter]
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_assoc
  rw [hcard, hc]
  norm_num
  ring

/-- The integer frames of Construction A are its frames in `ℚ¹⁶`. -/
theorem card_framesZ (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) :
    ((latModPA gen hp2 hdot).framesZ T).card = rFrames (latA gen) T := by
  have hinj : Function.Injective fun (x : Fin g → Fin 16 → ℤ) (i : Fin g) => toQ 16 (x i) := fun a b h =>
    funext fun i => toQ_injective (congrFun h i)
  have heq : frames (halfDot 16) (latA gen) T =
      ↑(((latModPA gen hp2 hdot).framesZ T).image fun x i => toQ 16 (x i)) := by
    ext y
    simp only [frames, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, LatModP.mem_framesZ]
    constructor
    · rintro ⟨hy, hG⟩
      choose a ha hay using fun i => mem_latA.mp (hy i)
      exact ⟨a, ⟨ha, fun i j => by rw [hay, hay]; exact hG i j⟩, funext hay⟩
    · rintro ⟨a, ⟨ha, hG⟩, rfl⟩
      exact ⟨fun i => mem_latA.mpr ⟨a i, ha i, rfl⟩, hG⟩
  rw [rFrames, heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]

/-- **The Eichler side at `D₄`**: `λ · r(D₄) + (p − 1) · #{rank-one frames of Gram p²D₄}`. -/
theorem eichler_D4 (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    (hdot : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') :
    (eichlerSide p hp2 hdot cartanD4 : ℚ) =
      ((p : ℚ) ^ 11 + (p : ℚ) ^ 6 - (p : ℚ) ^ 5 - 1) * rFrames (latA gen) cartanD4 +
        (((latModPA gen hp2 hdot).rankOne ((p : ℤ) ^ 2 • cartanD4)).card : ℚ) * ((p : ℚ) - 1) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hlam : ∀ x ∈ (latModPA gen hp2 hdot).framesZ cartanD4, ((latModPA gen hp2 hdot).perpCount x : ℚ) =
      (p : ℚ) ^ 11 + (p : ℚ) ^ 6 - (p : ℚ) ^ 5 - 1 := fun x hx => by
    have h := perpCount_D4 hp2 hdot hx
    have h' : (((latModPA gen hp2 hdot).perpCount x : ℤ) : ℚ) = (((p : ℤ) ^ 11 + (p : ℤ) ^ 6 - (p : ℤ) ^ 5 - 1 : ℤ) : ℚ) :=
      congrArg _ h
    push_cast at h'
    exact h'
  unfold eichlerSide
  rw [Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl hlam, Finset.sum_const, nsmul_eq_mul, card_framesZ hp2 hdot,
    Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  ring

/-- **The Ikeda input, explicitly.** `SchottkyEigen` says that at every odd prime the rank-one frames of Gram `p²D₄`
differ between `E8 ⊕ E8` and `D16⁺` by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵)` times the `D₄` difference. -/
theorem schottkyEigen_iff_rankOne : SchottkyEigen ↔ ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2),
    (((latModPA H2 hp2 dot_H2).rankOne ((p : ℤ) ^ 2 • cartanD4)).card : ℚ) -
        ((latModPA d16Gen hp2 dot_D16).rankOne ((p : ℤ) ^ 2 • cartanD4)).card =
      (((tau p : ℚ) - 1) * (1 + p + p ^ 2 + p ^ 3) + (p : ℚ) ^ 7 - (p : ℚ) ^ 5) *
        ((rFrames (latA H2) cartanD4 : ℚ) - rFrames (latA d16Gen) cartanD4) := by
  unfold SchottkyEigen
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hp2 => ?_
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  rw [eichlerE, eichlerD, eichler_D4 hp2 dot_H2, eichler_D4 hp2 dot_D16]
  simp only [mu16, Finset.sum_range_succ, Finset.sum_range_zero]
  constructor
  · intro h
    refine mul_left_cancel₀ hp1 ?_
    linear_combination h
  · intro h
    linear_combination ((p : ℚ) - 1) * h

/-- **At `p = 3` the rank-one frames of Gram `9 D₄` differ by `11984` times the `D₄` difference**, a theorem from the
lattice count `RH.Rank16Joins.countCLAt_three`. -/
theorem rankOne_three :
    (((latModPA H2 (p := 3) (by norm_num) dot_H2).rankOne ((3 : ℤ) ^ 2 • cartanD4)).card : ℚ) -
        ((latModPA d16Gen (p := 3) (by norm_num) dot_D16).rankOne ((3 : ℤ) ^ 2 • cartanD4)).card =
      11984 * ((rFrames (latA H2) cartanD4 : ℚ) - rFrames (latA d16Gen) cartanD4) := by
  have h := schottky_three
  rw [eichlerE, eichlerD, eichler_D4 (p := 3) (by norm_num) dot_H2, eichler_D4 (p := 3) (by norm_num) dot_D16] at h
  push_cast at h ⊢
  linear_combination h / 2

end RH.EichlerProof

#print axioms RH.EichlerProof.det_cartanD4
#print axioms RH.EichlerProof.perpCount_D4
#print axioms RH.EichlerProof.card_framesZ
#print axioms RH.EichlerProof.eichler_D4
#print axioms RH.EichlerProof.schottkyEigen_iff_rankOne
#print axioms RH.EichlerProof.rankOne_three
