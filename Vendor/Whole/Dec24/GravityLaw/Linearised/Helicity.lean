import Vendor.Whole.Dec24.GravityLaw.Linearised.Polarisation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two polarisations, helicity ±2, and the square of the photon

For a null `k ≠ 0`: the polarisations of the weak gravitational field modulo gauge have dimension 2, the rotation by `z`
about the direction of propagation acts on them with eigenvalues `e^{−2iz}` and `e^{2iz}`, and the classes of helicity `±2` are
the classes of `a ⊗ a` for `a` a photon amplitude of helicity `±1` with the same `k`.

On the proof path: spin 2 as a theorem about the first-order Ricci tensor, and the double copy as a theorem about fields.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Matrix

/-- `(w, 0, 0, −w)`, the null covector of a wave travelling along the third axis. -/
def kz (w : ℂ) : Fin 4 → ℂ := ![w, 0, 0, -w]

/-- `1/√2`. -/
def rt : ℂ := ((√2 : ℝ) : ℂ)⁻¹

theorem rt_sq : rt * rt = 1 / 2 := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [rt, ← mul_inv, h]; norm_num

/-- The circular polarisation vectors `(0, 1, ±i, 0)/√2` of a wave along the third axis. -/
def circ : Fin 2 → Fin 4 → ℂ := ![![0, rt, rt * Complex.I, 0], ![0, rt, -(rt * Complex.I), 0]]

/-- The other index. -/
def oth : Fin 2 → Fin 2 := ![1, 0]

theorem circ_dot (i j : Fin 2) : circ (oth i) ⬝ᵥ circ j = if i = j then 1 else 0 := by
  have h := rt_sq
  have hI := Complex.I_mul_I
  fin_cases i <;> fin_cases j <;> simp [circ, oth, dotProduct, Fin.sum_univ_four]
  · linear_combination 2 * h - rt * rt * hI
  · linear_combination rt * rt * hI
  · linear_combination rt * rt * hI
  · linear_combination 2 * h - rt * rt * hI

/-- The eigenvalues `e^{−iz}`, `e^{iz}` of the rotation by `z` on the two circular polarisations. -/
def weight (z : ℂ) : Fin 2 → ℂ := ![Complex.exp (-(z * Complex.I)), Complex.exp (z * Complex.I)]

theorem rotZ_circ (z : ℂ) (i : Fin 2) : rotZ z *ᵥ circ i = weight z i • circ i := by
  have hI := Complex.I_mul_I
  have e1 : Complex.exp (z * Complex.I) = Complex.cos z + Complex.sin z * Complex.I := Complex.exp_mul_I z
  have e2 : Complex.exp (-(z * Complex.I)) = Complex.cos z - Complex.sin z * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  funext a
  fin_cases i <;> fin_cases a <;>
    simp [rotZ, circ, weight, Matrix.mulVec, dotProduct, Fin.sum_univ_four, e1, e2]
  · ring
  · linear_combination Complex.sin z * rt * hI
  · ring
  · linear_combination Complex.sin z * rt * hI

/-! ## The standard frame -/

theorem gauge_std {w : ℂ} (hw : w ≠ 0) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ polarisations (kz w)) :
    A ∈ gaugeTensors (kz w) ↔ ∀ i, circ (oth i) ⬝ᵥ (A *ᵥ circ (oth i)) = 0 := by
  have hI := Complex.I_mul_I
  constructor
  · rintro ⟨ξ, rfl⟩ i
    fin_cases i <;> simp [circ, oth, kz, pureGauge_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro h
    obtain ⟨hs, hL⟩ := hA
    have s10 : A 1 0 = A 0 1 := hs.apply 0 1
    have s20 : A 2 0 = A 0 2 := hs.apply 0 2
    have s30 : A 3 0 = A 0 3 := hs.apply 0 3
    have s21 : A 2 1 = A 1 2 := hs.apply 1 2
    have s31 : A 3 1 = A 1 3 := hs.apply 1 3
    have s32 : A 3 2 = A 2 3 := hs.apply 2 3
    have hrt : rt ≠ 0 := fun h0 => by have := rt_sq; rw [h0] at this; norm_num at this
    have p1 := h 0
    have p2 := h 1
    simp [circ, oth, Matrix.mulVec, dotProduct, Fin.sum_univ_four, s21] at p1 p2
    have q1 : A 1 1 - A 2 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hrt hrt)
      linear_combination (1 / 2 : ℂ) * p1 + (1 / 2 : ℂ) * p2 - rt * rt * A 2 2 * hI
    have q2 : A 1 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hrt hrt) Complex.I_ne_zero)
      linear_combination (1 / 4 : ℂ) * p2 - (1 / 4 : ℂ) * p1
    have L : ∀ l j, symbol (kz w) A l j = 0 := fun l j => by rw [hL]; rfl
    simp only [symbol_apply hs] at L
    have e00 := L 0 0
    have e01 := L 0 1
    have e02 := L 0 2
    have e03 := L 0 3
    simp [kz, eta, Matrix.diagonal_apply, Fin.sum_univ_four, s10, s20, s30, s31, s32] at e00 e01 e02 e03
    have hw2 : w * w ≠ 0 := mul_ne_zero hw hw
    have r01 : A 1 3 = -A 0 1 := by
      apply mul_left_cancel₀ hw2; linear_combination (exp := 1) (-1 : ℂ) * e01
    have r02 : A 2 3 = -A 0 2 := by
      apply mul_left_cancel₀ hw2; linear_combination (-1 : ℂ) * e02
    have r1 : A 1 1 + A 2 2 = 0 := by
      apply mul_left_cancel₀ hw2; linear_combination e03
    have r2 : 2 * A 0 3 = -A 0 0 - A 3 3 := by
      apply mul_left_cancel₀ hw2; linear_combination (-1 : ℂ) * e00 - w * w * r1
    have a11 : A 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * q1 + (1 / 2 : ℂ) * r1
    have a22 : A 2 2 = 0 := by linear_combination (1 / 2 : ℂ) * r1 - (1 / 2 : ℂ) * q1
    have a03 : A 0 3 = (-A 0 0 - A 3 3) / 2 := by linear_combination (1 / 2 : ℂ) * r2
    refine ⟨![A 0 0 / (2 * w), A 0 1 / w, A 0 2 / w, -A 3 3 / (2 * w)], ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pureGauge_apply, kz, s10, s20, s30, s21, s31, s32, r01, r02, a11, a22, a03, q2] <;> field_simp <;> ring

theorem symbol_circ (w : ℂ) (i : Fin 2) : vecMulVec (circ i) (circ i) ∈ polarisations (kz w) := by
  have hI := Complex.I_mul_I
  have hs : (vecMulVec (circ i) (circ i)).IsSymm := by
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  refine ⟨hs, ?_⟩
  ext l j
  rw [symbol_apply hs]
  fin_cases i <;> fin_cases l <;> fin_cases j <;>
    simp [kz, circ, eta, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four] <;>
    first
      | ring1
      | linear_combination (-(w * w * rt * rt)) * hI
      | linear_combination (w * w * rt * rt) * hI

/-! ## Any null covector -/

theorem isFrame_mulVec {F : Matrix (Fin 4) (Fin 4) ℂ} (hF : IsFrame F) (x : Fin 4 → ℂ) : Fᵀ *ᵥ (F *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hF.left, Matrix.one_mulVec]

theorem conj_conj {F : Matrix (Fin 4) (Fin 4) ℂ} (hF : IsFrame F) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    conj F (conj Fᵀ A) = A := by
  change F * (Fᵀ * A * Fᵀᵀ) * Fᵀ = A
  rw [transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.right, Matrix.one_mul, Matrix.mul_assoc,
    hF.right, Matrix.mul_one]

theorem conj_pureGauge (F : Matrix (Fin 4) (Fin 4) ℂ) (k ξ : Fin 4 → ℂ) :
    conj F (pureGauge k ξ) = pureGauge (F *ᵥ k) (F *ᵥ ξ) := by
  rw [pureGauge, map_add, conj_vecMulVec, conj_vecMulVec]; rfl

theorem conj_mem_pol {F : Matrix (Fin 4) (Fin 4) ℂ} (hF : IsFrame F) {k : Fin 4 → ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A ∈ polarisations k) : conj F A ∈ polarisations (F *ᵥ k) := by
  obtain ⟨h1, h2⟩ := hA
  have h := symbol_conj hF.transpose k A
  rw [transpose_transpose, h2, Matrix.mul_zero, Matrix.zero_mul] at h
  refine ⟨?_, h⟩
  change (_ * A * _)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, h1.eq, ← Matrix.mul_assoc]; rfl

/-- The functional `A ↦ v·A v`. -/
def quadAt (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun A := v ⬝ᵥ (A *ᵥ v)
  map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem quadAt_mulVec (F A : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    quadAt (F *ᵥ v) A = quadAt v (conj Fᵀ A) := by
  change (F *ᵥ v) ⬝ᵥ (A *ᵥ (F *ᵥ v)) = v ⬝ᵥ ((Fᵀ * A * Fᵀᵀ) *ᵥ v)
  rw [transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Fᵀ,
    Matrix.vecMul_transpose]

/-- The functional `a ↦ v·a`. -/
def dotAt (v : Fin 4 → ℂ) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun a := v ⬝ᵥ a
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

/-- **The circular polarisations.** For a null `k ≠ 0` there are two vectors `ε_0`, `ε_1`, amplitudes of photons with
covector `k`, on which the rotation by `z` about the direction of propagation is `e^{−iz}` and `e^{iz}`; their classes are a
basis of the photon's polarisations modulo gauge, and the classes of `ε_i ⊗ ε_i` are a basis of the gravitational
polarisations modulo gauge. -/
theorem exists_circular {k : Fin 4 → ℝ} (hk : IsNull k) :
    ∃ (ε : Fin 2 → Fin 4 → ℂ) (hγ : ∀ i, ε i ∈ photonPolarisations (toC k))
      (hG : ∀ i, vecMulVec (ε i) (ε i) ∈ polarisations (toC k))
      (bγ : Module.Basis (Fin 2) ℂ (Photon (toC k))) (bG : Module.Basis (Fin 2) ℂ (Graviton (toC k))),
      (∀ i, bγ i = Submodule.Quotient.mk ⟨ε i, hγ i⟩) ∧
      (∀ i, bG i = Submodule.Quotient.mk ⟨vecMulVec (ε i) (ε i), hG i⟩) ∧
      ∀ z i, rotation (direction k) z *ᵥ ε i = weight z i • ε i := by
  obtain ⟨F, hF, hFk, hR⟩ := exists_frame hk
  have hw : (k 0 : ℂ) ≠ 0 := by exact_mod_cast hk.zero_ne
  change toC k = F *ᵥ kz (k 0) at hFk
  have hkF : Fᵀ *ᵥ toC k = kz (k 0) := by rw [hFk, isFrame_mulVec hF]
  have hdot : ∀ x y : Fin 4 → ℂ, (F *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Fᵀ *ᵥ y) := fun x y => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsq : sq (toC k) = 0 := by rw [sq_toC, hk.null]; simp
  have hkη : ∀ a, toC k ⬝ᵥ (etaC *ᵥ a) = kz (k 0) ⬝ᵥ (etaC *ᵥ (Fᵀ *ᵥ a)) := fun a => by
    rw [hFk, hdot, Matrix.mulVec_mulVec, hF.transpose.comm, ← Matrix.mulVec_mulVec]
  have hγiff : ∀ a, a ∈ photonPolarisations (toC k) ↔ kz (k 0) ⬝ᵥ (etaC *ᵥ (Fᵀ *ᵥ a)) = 0 := by
    intro a
    change sq (toC k) • a = _ • toC k ↔ _
    rw [hsq, zero_smul, hkη, eq_comm, smul_eq_zero]
    refine or_iff_left fun h0 => hk.ne ?_
    funext a; simpa [toC] using congrFun h0 a
  have hγ : ∀ i, F *ᵥ circ i ∈ photonPolarisations (toC k) := by
    intro i
    rw [hγiff, isFrame_mulVec hF]
    fin_cases i <;> simp [kz, circ, etaC, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  have hG : ∀ i, vecMulVec (F *ᵥ circ i) (F *ᵥ circ i) ∈ polarisations (toC k) := by
    intro i
    rw [hFk, ← conj_vecMulVec]
    exact conj_mem_pol hF (symbol_circ _ i)
  obtain ⟨bγ, hbγ⟩ := exists_quotient_basis (photonPolarisations (toC k)) (ℂ ∙ toC k) (fun i => F *ᵥ circ i) hγ
    (fun i => dotAt (F *ᵥ circ (oth i)))
    (fun i j => by
      change (F *ᵥ circ (oth i)) ⬝ᵥ (F *ᵥ circ j) = _
      rw [hdot, isFrame_mulVec hF, circ_dot])
    (by
      intro a ha
      rw [hγiff] at ha
      have hv : ∀ i, dotAt (F *ᵥ circ (oth i)) a = circ (oth i) ⬝ᵥ (Fᵀ *ᵥ a) := fun i => hdot _ _
      simp only [hv]
      have haF : a = F *ᵥ (Fᵀ *ᵥ a) := by rw [Matrix.mulVec_mulVec, hF.right, Matrix.one_mulVec]
      generalize hc : Fᵀ *ᵥ a = c at *
      constructor
      · intro hm i
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
        rw [← hc, Matrix.mulVec_smul, hkF]
        fin_cases i <;> simp [circ, oth, kz, dotProduct, Fin.sum_univ_four]
      · intro h
        have hrt : rt ≠ 0 := fun h0 => by have := rt_sq; rw [h0] at this; norm_num at this
        have p1 := h 0
        have p2 := h 1
        simp [circ, oth, dotProduct, Fin.sum_univ_four] at p1 p2
        have c1 : c 1 = 0 := by
          apply mul_left_cancel₀ hrt; linear_combination (1 / 2 : ℂ) * p1 + (1 / 2 : ℂ) * p2
        have c2 : c 2 = 0 := by
          apply mul_left_cancel₀ (mul_ne_zero hrt Complex.I_ne_zero)
          linear_combination (1 / 2 : ℂ) * p2 - (1 / 2 : ℂ) * p1
        have c3 : c 3 = -c 0 := by
          simp [kz, etaC, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four] at ha
          apply mul_left_cancel₀ hw; linear_combination (-1 : ℂ) * ha
        refine Submodule.mem_span_singleton.2 ⟨c 0 / k 0, ?_⟩
        rw [haF, hFk, ← Matrix.mulVec_smul]
        congr 1
        funext i
        fin_cases i <;> simp [kz, c1, c2, c3] <;> field_simp)
  obtain ⟨bG, hbG⟩ := exists_quotient_basis (polarisations (toC k)) (gaugeTensors (toC k))
    (fun i => vecMulVec (F *ᵥ circ i) (F *ᵥ circ i)) hG (fun i => quadAt (F *ᵥ circ (oth i)))
    (fun i j => by
      change (F *ᵥ circ (oth i)) ⬝ᵥ (vecMulVec (F *ᵥ circ j) (F *ᵥ circ j) *ᵥ (F *ᵥ circ (oth i))) = _
      have h1 : (F *ᵥ circ (oth i)) ⬝ᵥ (F *ᵥ circ j) = if i = j then 1 else 0 := by
        rw [hdot, isFrame_mulVec hF, circ_dot]
      have h2 : (F *ᵥ circ j) ⬝ᵥ (F *ᵥ circ (oth i)) = if i = j then 1 else 0 := by rw [dotProduct_comm, h1]
      rw [Matrix.vecMulVec_mulVec, h2]
      by_cases hij : i = j <;> simp [hij] at h1 ⊢
      exact h1)
    (by
      intro A hA
      have hA' : conj Fᵀ A ∈ polarisations (kz (k 0)) := by
        have := conj_mem_pol hF.transpose hA
        rwa [hkF] at this
      simp only [quadAt_mulVec]
      refine Iff.trans ?_ (gauge_std hw hA')
      constructor
      · rintro ⟨ξ, hξ⟩
        exact ⟨Fᵀ *ᵥ ξ, by rw [hξ, conj_pureGauge, hkF]⟩
      · rintro ⟨ξ, hξ⟩
        exact ⟨F *ᵥ ξ, by rw [← conj_conj hF A, hξ, conj_pureGauge, ← hFk]⟩)
  refine ⟨fun i => F *ᵥ circ i, hγ, hG, bγ, bG, hbγ, hbG, fun z i => ?_⟩
  rw [hR, Matrix.mulVec_mulVec, Matrix.mul_assoc, hF.left, Matrix.mul_one, ← Matrix.mulVec_mulVec, rotZ_circ,
    Matrix.mulVec_smul]

end RH.GravityLaw.Linearised
