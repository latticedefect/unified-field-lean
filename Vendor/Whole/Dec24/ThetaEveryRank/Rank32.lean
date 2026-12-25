import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Joins
import Vendor.Whole.Dec24.ThetaEveryRank.Rational
import Vendor.Whole.Dec24.PlaneJoins.GluePlane
import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessCount

/-!
# Rank 32: one theta series for every rootless lattice

Tom, 2026-12-25. `dim M₁₆ = 2`, so for `L ⊂ ℝ³²` even unimodular with `N` roots `Θ_L = E₄⁴ + (N − 960) E₄ Δ`
(`theta32_E4`), which is `Θ_BW + N E₄Δ` (`theta32`) with `Θ_BW = RH.LeechLock.ThetaBW`; the second shell has `146880 + 216 N` vectors
(`second_shell32`).

* **`rootless32`**: every even unimodular lattice of rank 32 without roots has theta series `Θ_BW`, hence every shell count is a
  coefficient of `Θ_BW`, and exactly 146880 vectors of norm 4.
* **`rootless_theta`**: the same for the tree's integer models (`RH.RootlessRungs.EvenUnimodularRootless L`, form `⅛ x · y`), every
  shell; at `L32rm`, `L32qr` (`rm_qr_theta`), where `rm_shell_ncard`, `qr_shell_ncard` are the shell `m = 2`, now for every such `L`
  (`rootless_shell_ncard`) and without the count of the weight-8 words.
* **`plane_forgets_theta32`**: the code lattices of `RM(2, 5)`, `QR(31)` have 64 roots and the glued lattices none; the pairs are one
  lattice once the plane is added (`rootless32_rm_plane`, `rootless32_qr_plane`), and their theta series differ by `64 E₄Δ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open Complex UpperHalfPlane ModularForm EisensteinSeries RH.LeechLock RH.RootlessRungs RH.D16Rung RH.PlaneJoins
  RH.OpenAIERH.Tensor RH.CodeLadder
open scoped MatrixGroups ModularForm

/-! ## 1. Every even unimodular lattice of rank 32 -/

section Real

variable {L : AddSubgroup (Fin 32 → ℝ)}

/-- `Θ_BW = E₄⁴ − 960 E₄Δ`. -/
theorem thetaBW_eq_oneCusp : ThetaBW = oneCusp 4 (by norm_num) 0 :=
  (bw_theta_unique _
    (by rw [oneCusp_coeff, (e4pow_coeff 4).1, (e4Delta_coeff 4 (by norm_num)).1]; norm_num)
    (by rw [oneCusp_coeff, (e4pow_coeff 4).2.1, (e4Delta_coeff 4 (by norm_num)).2.1]; norm_num)).symm

theorem thetaBW_apply (z : ℍ) : ThetaBW z = E₄ z ^ 4 - 960 * (E₄ z * discriminant z) := by
  rw [thetaBW_eq_oneCusp]
  show e4pow 4 z + (0 - 240 * ((4 : ℕ) : ℂ)) * e4Delta 4 _ z = _
  rw [e4pow_apply, e4Delta_apply]
  push_cast
  ring

/-- **Rank 32: `Θ_L = E₄⁴ + (N − 960) E₄Δ`**, `N` the number of roots. -/
theorem theta32_E4 (hL : EvenUni L) (z : ℍ) :
    Theta L z = E₄ z ^ 4 + ((cnt L 1 : ℂ) - 960) * (E₄ z * discriminant z) := by
  have h := theta_one_cusp (k := 4) rfl (by norm_num) (by norm_num) hL z
  rw [h]
  push_cast
  ring

/-- **Rank 32: `Θ_L = Θ_BW + N E₄Δ`.** -/
theorem theta32 (hL : EvenUni L) (z : ℍ) :
    Theta L z = ThetaBW z + (cnt L 1 : ℂ) * (E₄ z * discriminant z) := by
  rw [theta32_E4 hL, thetaBW_apply]
  ring

/-- **Rank 32: the second shell has `146880 + 216 N` vectors.** -/
theorem second_shell32 (hL : EvenUni L) : cnt L 2 = 146880 + 216 * cnt L 1 := by
  have h := second_shell (k := 4) rfl (by norm_num) (by norm_num) hL
  push_cast at h
  omega

/-- **Every even unimodular lattice of rank 32 without roots has the theta series `Θ_BW`**, so every shell count is its
coefficient, and it has exactly 146880 vectors of norm 4. -/
theorem rootless32 (hL : EvenUni L) (h1 : cnt L 1 = 0) :
    (∀ z : ℍ, Theta L z = ThetaBW z) ∧ (∀ m, (cnt L m : ℂ) = (qExpansion 1 ThetaBW).coeff m) ∧ cnt L 2 = 146880 := by
  refine ⟨fun z => by rw [theta32 hL, h1]; simp, fun m => ?_, by rw [second_shell32 hL, h1]⟩
  have hw : ((32 : ℕ) : ℤ) = 2 * 16 := by norm_num
  have he : latMF hL hw = ThetaBW := bw_theta_unique _
    (by rw [latMF_coeff, cnt_zero hL, Nat.cast_one]) (by rw [latMF_coeff, h1, Nat.cast_zero])
  rw [← latMF_coeff hL hw, he]

end Real

/-! ## 2. The tree's integer models -/

/-- The halves of the vectors of `L ⊂ ℤ³²`: `⅛ z · z'` becomes `½ x · y`. On `L32rm`, `L32qr` it is `glueQ` (`RH.PlaneJoins.glueQ_L32`). -/
def halfQ (L : AddSubgroup (Fin 32 → ℤ)) : AddSubgroup (Fin 32 → ℚ) :=
  (L.map (toQ 32)).map (DistribSMul.toAddMonoidHom (Fin 32 → ℚ) ((2 : ℚ)⁻¹))

theorem mem_halfQ {L : AddSubgroup (Fin 32 → ℤ)} {q : Fin 32 → ℚ} :
    q ∈ halfQ L ↔ ∃ z ∈ L, (2 : ℚ)⁻¹ • toQ 32 z = q := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem half_dot (z z' : Fin 32 → ℤ) :
    ((2 : ℚ)⁻¹ • toQ 32 z) ⬝ᵥ ((2 : ℚ)⁻¹ • toQ 32 z') = ((z ⬝ᵥ z' : ℤ) : ℚ) / 4 := by
  rw [smul_dotProduct, dotProduct_smul, toQ_dot, smul_eq_mul, smul_eq_mul]
  ring

variable {L : AddSubgroup (Fin 32 → ℤ)}

theorem ratEvenUni_halfQ (hL : EvenUnimodularRootless L) : RatEvenUni (halfQ L) := by
  obtain ⟨hint, heven, hdual, -⟩ := hL
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_halfQ.1 hx
    obtain ⟨t, ht⟩ := heven z hz
    exact ⟨t, by rw [half_dot, ht]; push_cast; ring⟩
  · obtain ⟨z, hz, hxz⟩ := (hdual ((2 : ℚ) • x)).1 fun z hz => by
      obtain ⟨t, ht⟩ := h _ (mem_halfQ.2 ⟨z, hz, rfl⟩)
      refine ⟨t, ?_⟩
      have h2 : x ⬝ᵥ ((2 : ℚ)⁻¹ • toQ 32 z) = 2⁻¹ * (x ⬝ᵥ toQ 32 z) := by rw [dotProduct_smul, smul_eq_mul]
      rw [h2] at ht
      show ((2 : ℚ) • x) ⬝ᵥ toQ 32 z = 8 * t
      rw [smul_dotProduct, smul_eq_mul]
      linarith
    refine mem_halfQ.2 ⟨z, hz, ?_⟩
    rw [show toQ 32 z = (2 : ℚ) • x from hxz.symm, smul_smul]
    norm_num
  · rintro hx _ hy
    obtain ⟨z, hz, rfl⟩ := mem_halfQ.1 hx
    obtain ⟨z', hz', rfl⟩ := mem_halfQ.1 hy
    obtain ⟨t, ht⟩ := hint z hz z' hz'
    exact ⟨t, by rw [half_dot, ht]; push_cast; ring⟩

theorem cnt_halfQ (L : AddSubgroup (Fin 32 → ℤ)) (m : ℕ) :
    cnt (realOf (halfQ L)) m = {z : Fin 32 → ℤ | z ∈ L ∧ z ⬝ᵥ z = 16 * (m : ℤ)}.ncard := by
  have hinj : Function.Injective fun z : Fin 32 → ℤ => (2 : ℚ)⁻¹ • toQ 32 z := fun z z' h =>
    toQ_injective (smul_right_injective _ (by norm_num : (2 : ℚ)⁻¹ ≠ 0) h)
  rw [cnt_realOf, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext q
  constructor
  · rintro ⟨hq, h⟩
    obtain ⟨z, hz, rfl⟩ := mem_halfQ.1 hq
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [half_dot] at h
    have h' : ((z ⬝ᵥ z : ℤ) : ℚ) = ((16 * (m : ℤ) : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨mem_halfQ.2 ⟨z, hz, rfl⟩, ?_⟩
    rw [half_dot, h]
    push_cast
    ring

theorem cnt_one_halfQ (hL : EvenUnimodularRootless L) : cnt (realOf (halfQ L)) 1 = 0 := by
  have h : {z : Fin 32 → ℤ | z ∈ L ∧ z ⬝ᵥ z = 16 * ((1 : ℕ) : ℤ)} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz h16
    by_cases h0 : z = 0
    · subst h0
      simp at h16
    · have := hL.2.2.2 z hz h0
      omega
  rw [cnt_halfQ, h, Set.ncard_empty]

/-- **Every rootless even unimodular `L ⊂ ℤ³²` (form `⅛ x · y`) has the theta series `Θ_BW`**: `#{z ∈ L : z · z = 16m}` is its `q^m`
coefficient, every `m`. -/
theorem rootless_theta (hL : EvenUnimodularRootless L) :
    (∀ τ : ℍ, Theta (realOf (halfQ L)) τ = ThetaBW τ) ∧
      ∀ m : ℕ, (({z : Fin 32 → ℤ | z ∈ L ∧ z ⬝ᵥ z = 16 * (m : ℤ)}.ncard : ℕ) : ℂ) =
        (qExpansion 1 ThetaBW).coeff m := by
  have h := rootless32 (evenUni_realOf (ratEvenUni_halfQ hL)) (cnt_one_halfQ hL)
  exact ⟨h.1, fun m => by rw [← cnt_halfQ, h.2.1]⟩

/-- **`rm_shell_ncard` and `qr_shell_ncard` for every rootless lattice**: 146880 vectors of norm 4. -/
theorem rootless_shell_ncard (hL : EvenUnimodularRootless L) :
    {z : Fin 32 → ℤ | z ∈ L ∧ z ⬝ᵥ z = 32}.ncard = 146880 := by
  have h := (rootless32 (evenUni_realOf (ratEvenUni_halfQ hL)) (cnt_one_halfQ hL)).2.2
  rw [cnt_halfQ] at h
  exact h

/-- **`L32rm` and `L32qr` have one theta series, `Θ_BW`**, and the same number of vectors in every shell. -/
theorem rm_qr_theta :
    (∀ τ : ℍ, Theta (realOf (halfQ L32rm)) τ = ThetaBW τ ∧ Theta (realOf (halfQ L32qr)) τ = ThetaBW τ) ∧
      (∀ m : ℕ, {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 16 * (m : ℤ)}.ncard =
        {z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 16 * (m : ℤ)}.ncard) ∧
      {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard = 146880 ∧
      {z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 32}.ncard = 146880 := by
  have h1 := rootless_theta rootless32_rm.1
  have h2 := rootless_theta rootless32_qr.1
  refine ⟨fun τ => ⟨h1.1 τ, h2.1 τ⟩, fun m => ?_, rootless_shell_ncard rootless32_rm.1,
    rootless_shell_ncard rootless32_qr.1⟩
  have := (h1.2 m).trans (h2.2 m).symm
  exact_mod_cast this

/-! ## 3. The code lattices, with 64 roots -/

/-- Construction A of a self-dual doubly-even code is even unimodular in `ℚⁿ`. -/
theorem ratEvenUni_latA {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hA : SelfDualEven (constrA gen)) :
    RatEvenUni (latA gen) := by
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    obtain ⟨t, ht⟩ := hA.even y hy
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · have hint : ∀ i, ∃ t : ℤ, x i = t := by
      intro i
      obtain ⟨t, ht⟩ := h _ (mem_latA.2 ⟨_, two_single_mem' hA i, rfl⟩)
      refine ⟨t, ?_⟩
      have h1 : ∀ v : Fin n → ℤ, (∀ j, v j = if j = i then 2 else 0) → x ⬝ᵥ toQ n v = 2 * x i := by
        intro v hv
        have h2 : toQ n v = fun j => if j = i then (2 : ℚ) else 0 := funext fun j => by
          rw [toQ_apply, hv]
          split_ifs <;> simp
        rw [h2]
        simp only [dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      have h3 := (h1 _ (fun j => by simp [Pi.single_apply])).symm.trans ht
      linarith
    choose w hw using hint
    have hwx : toQ n w = x := funext fun i => (hw i).symm
    refine mem_latA.2 ⟨w, hA.dual w fun y hy => ?_, hwx⟩
    obtain ⟨t, ht⟩ := h _ (mem_latA.2 ⟨y, hy, rfl⟩)
    rw [← hwx, toQ_dot] at ht
    exact ⟨t, by exact_mod_cast ht⟩
  · rintro hx0 _ hy0
    obtain ⟨x, hx, rfl⟩ := mem_latA.1 hx0
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hy0
    obtain ⟨t, ht⟩ := hA.dot x hx y hy
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩

theorem cnt_latA {n k : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) :
    cnt (realOf (latA gen)) m = {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4 * (m : ℤ)}.ncard := by
  rw [cnt_realOf, ← Set.ncard_image_of_injective _ toQ_injective]
  congr 1
  ext q
  constructor
  · rintro ⟨hq, h⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hq
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rw [toQ_dot] at h
    exact_mod_cast h
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨mem_latA.2 ⟨y, hy, rfl⟩, ?_⟩
    rw [toQ_dot, h]
    push_cast
    ring

/-- **Adding the plane forgets the theta series, at rank 32.** The lattices of `RM(2, 5)` and `QR(31)` have 64 roots; the glued ones have
none, and each pair is one lattice at rank 34 (`rootless32_rm_plane`, `rootless32_qr_plane`). The theta series differ by `64 E₄Δ`,
and the second shells are `160704` and `146880`. -/
theorem plane_forgets_theta32 :
    (∀ τ : ℍ, Theta (realOf (latA rmGenF)) τ - Theta (realOf (halfQ L32rm)) τ = 64 * (E₄ τ * discriminant τ) ∧
      Theta (realOf (latA qrGenF)) τ - Theta (realOf (halfQ L32qr)) τ = 64 * (E₄ τ * discriminant τ)) ∧
      cnt (realOf (latA rmGenF)) 2 = 160704 ∧ cnt (realOf (latA qrGenF)) 2 = 160704 := by
  have r1 : cnt (realOf (latA rmGenF)) 1 = 64 := by
    rw [cnt_latA]
    exact rootless32_rm.2.1
  have r2 : cnt (realOf (latA qrGenF)) 1 = 64 := by
    rw [cnt_latA]
    exact rootless32_qr.2.1
  have e1 := evenUni_realOf (ratEvenUni_latA rm_selfDualEven)
  have e2 := evenUni_realOf (ratEvenUni_latA qr_selfDualEven)
  refine ⟨fun τ => ⟨?_, ?_⟩, by rw [second_shell32 e1, r1], by rw [second_shell32 e2, r2]⟩
  · rw [theta32 e1, r1, (rm_qr_theta.1 τ).1]
    push_cast
    ring
  · rw [theta32 e2, r2, (rm_qr_theta.1 τ).2]
    push_cast
    ring

/-- The glued lattices of `RH.PlaneJoins` are these. -/
theorem halfQ_eq_glueQ :
    halfQ L32rm = glueQ (constrA rmGenF) (onesV_mem_sumFour rm_selfDualEven (by norm_num)) ∧
      halfQ L32qr = glueQ (constrA qrGenF) (onesV_mem_sumFour qr_selfDualEven (by norm_num)) :=
  ⟨glueQ_L32.1.symm, glueQ_L32.2.symm⟩

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.thetaBW_eq_oneCusp
#print axioms RH.ThetaEveryRank.thetaBW_apply
#print axioms RH.ThetaEveryRank.theta32_E4
#print axioms RH.ThetaEveryRank.theta32
#print axioms RH.ThetaEveryRank.second_shell32
#print axioms RH.ThetaEveryRank.rootless32
#print axioms RH.ThetaEveryRank.mem_halfQ
#print axioms RH.ThetaEveryRank.half_dot
#print axioms RH.ThetaEveryRank.ratEvenUni_halfQ
#print axioms RH.ThetaEveryRank.cnt_halfQ
#print axioms RH.ThetaEveryRank.cnt_one_halfQ
#print axioms RH.ThetaEveryRank.rootless_theta
#print axioms RH.ThetaEveryRank.rootless_shell_ncard
#print axioms RH.ThetaEveryRank.rm_qr_theta
#print axioms RH.ThetaEveryRank.ratEvenUni_latA
#print axioms RH.ThetaEveryRank.cnt_latA
#print axioms RH.ThetaEveryRank.plane_forgets_theta32
#print axioms RH.ThetaEveryRank.halfQ_eq_glueQ
