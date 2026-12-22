import Vendor.Whole.Dec22.HartnollAdelic.BianchiHecke
import Vendor.Whole.Dec21.BilliardBound.HeckeCoset

/-!
# The slices `ℍ², ℍ³ ⊂ ℍ⁵` and the Hecke operators on them

A point of `ℍ⁵` is `(z, t)` with `z ∈ ℍ[ℝ]`, `t > 0` (`RH.QuaternionRung.Pt`). The points with `z` real form a copy of `ℍ²`; with
`z ∈ ℝ + ℝi`, or `z ∈ ℝ + ℝ(i + j + k)`, a copy of `ℍ³`.

* `act_plane`: a matrix whose entries lie in a plane of the quaternions closed under sums, products, conjugation and real
  scaling (`IsPlane`) moves a point with `z` in that plane to a point with `z` in it (`isPlane_re`, `isPlane_cx`,
  `isPlane_eis`).
* `ints_slice`, `gaussian_slice`, `eisenstein_slice`: the Hecke operators of `Gam ℤ`, `Gam ℤ[i]`, `Gam ℤ[ω]` keep their slices:
  on the slice `heckeOp R F` depends only on `F` there.
* `act_upper`: on `ℍ²`, the real matrix `[[a, b], [0, d]]`, `a, d > 0`, acts as `z ↦ (az + b)/d`.
* `isReps_ints`: the matrices `rmat p k` of `RH.BilliardBound` (`pz` and `(z + j)/p`) represent the cosets of `Gam ℤ` in the
  integer matrices of `δ = p²`, i.e. of determinant `±p`, by `hnf_exists` and `hnf_unique`.
* `ints_hecke_eq_billiard`: on `ℍ²` the operator of `Gam ℤ` with these representatives is Hartnoll–Yang's `T_p` of
  `RH.BilliardBound`; `ints_hecke_slice_billiard`: with any representatives, on functions invariant under `Gam ℤ`.

Why it is here: it makes the Hecke operator of `RH.BilliardBound` (Hartnoll–Yang's `ℍ²`) the restriction of the one of
`RH.QuaternionRung`, so the rungs `ℍ², ℍ³, ℍ⁵` carry one operator.
-/

set_option autoImplicit false

namespace RH.QuaternionRung

open Matrix Quaternion
open scoped Quaternion Matrix Classical

/-! ## 1. Planes of the quaternions -/

/-- Real quaternions. -/
def IsRe (x : ℍ[ℝ]) : Prop := x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0

/-- The plane `ℝ + ℝi`. -/
def IsCx (x : ℍ[ℝ]) : Prop := x.imJ = 0 ∧ x.imK = 0

/-- The plane `ℝ + ℝ(i + j + k)`. -/
def IsEis (x : ℍ[ℝ]) : Prop := x.imI = x.imJ ∧ x.imJ = x.imK

/-- A set of quaternions closed under what the action uses. -/
structure IsPlane (A : ℍ[ℝ] → Prop) : Prop where
  add : ∀ {x y}, A x → A y → A (x + y)
  mul : ∀ {x y}, A x → A y → A (x * y)
  star : ∀ {x}, A x → A (star x)
  smul : ∀ (c : ℝ) {x}, A x → A (c • x)
  coe : ∀ c : ℝ, A (c : ℍ[ℝ])

theorem isPlane_re : IsPlane IsRe where
  add := by rintro x y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩; exact ⟨by simp [a1, b1], by simp [a2, b2], by simp [a3, b3]⟩
  mul := by
    rintro x y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact ⟨by simp [a1, a2, a3, b1, b2, b3], by simp [a1, a2, a3, b1, b2, b3], by simp [a1, a2, a3, b1, b2, b3]⟩
  star := by rintro x ⟨a1, a2, a3⟩; exact ⟨by simp [a1], by simp [a2], by simp [a3]⟩
  smul := by rintro c x ⟨a1, a2, a3⟩; exact ⟨by simp [a1], by simp [a2], by simp [a3]⟩
  coe := fun c => ⟨by simp, by simp, by simp⟩

theorem isPlane_cx : IsPlane IsCx where
  add := by rintro x y ⟨a2, a3⟩ ⟨b2, b3⟩; exact ⟨by simp [a2, b2], by simp [a3, b3]⟩
  mul := by rintro x y ⟨a2, a3⟩ ⟨b2, b3⟩; exact ⟨by simp [a2, a3, b2, b3], by simp [a2, a3, b2, b3]⟩
  star := by rintro x ⟨a2, a3⟩; exact ⟨by simp [a2], by simp [a3]⟩
  smul := by rintro c x ⟨a2, a3⟩; exact ⟨by simp [a2], by simp [a3]⟩
  coe := fun c => ⟨by simp, by simp⟩

theorem isPlane_eis : IsPlane IsEis where
  add := by rintro x y ⟨a1, a2⟩ ⟨b1, b2⟩; exact ⟨by simp [a1, b1], by simp [a2, b2]⟩
  mul := by
    rintro x y ⟨a1, a2⟩ ⟨b1, b2⟩
    have hxJ : x.imJ = x.imI := a1.symm
    have hxK : x.imK = x.imI := (a1.trans a2).symm
    have hyJ : y.imJ = y.imI := b1.symm
    have hyK : y.imK = y.imI := (b1.trans b2).symm
    constructor
    · simp only [Quaternion.imI_mul, Quaternion.imJ_mul, hxJ, hxK, hyJ, hyK]; ring
    · simp only [Quaternion.imJ_mul, Quaternion.imK_mul, hxJ, hxK, hyJ, hyK]; ring
  star := by rintro x ⟨a1, a2⟩; exact ⟨by simp [a1], by simp [a2]⟩
  smul := by rintro c x ⟨a1, a2⟩; exact ⟨by simp [a1], by simp [a2]⟩
  coe := fun c => ⟨by simp, by simp⟩

/-! ## 2. The action keeps a plane -/

theorem conj_entry {A : ℍ[ℝ] → Prop} (hA : IsPlane A) {S X : M2} (hS : ∀ i j, A (S i j)) (hX : ∀ i j, A (X i j))
    (i j : Fin 2) : A ((S * X * Sᴴ) i j) := by
  simp only [mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  exact hA.add (hA.mul (hA.add (hA.mul (hS i 0) (hX 0 0)) (hA.mul (hS i 1) (hX 1 0))) (hA.star (hS j 0)))
    (hA.mul (hA.add (hA.mul (hS i 0) (hX 0 1)) (hA.mul (hS i 1) (hX 1 1))) (hA.star (hS j 1)))

theorem herm_entry {A : ℍ[ℝ] → Prop} (hA : IsPlane A) {P : Pt} (hP : A P.z) (i j : Fin 2) : A (herm P i j) := by
  fin_cases i <;> fin_cases j
  · exact hA.coe _
  · exact hA.smul _ hP
  · exact hA.star (hA.smul _ hP)
  · exact hA.coe _

/-- **The action keeps a plane**: if `S` has its entries in `A` and `P.z ∈ A`, then `(S · P).z ∈ A`. -/
theorem act_plane {A : ℍ[ℝ] → Prop} (hA : IsPlane A) {S : M2} (hS : ∀ i j, A (S i j)) {P : Pt} (hP : A P.z) :
    A (act S P).z := by
  unfold act
  split_ifs with h
  · exact hA.smul _ (conj_entry hA hS (herm_entry hA hP) 0 1)
  · exact hP

/-- **A Hecke operator keeps the slice of a plane**: on the slice, `heckeOp R F` depends only on `F` there. -/
theorem heckeOp_slice {A : ℍ[ℝ] → Prop} (hA : IsPlane A) {R : Finset M2} (hR : ∀ r ∈ R, ∀ i j, A (r i j))
    {F G : Pt → ℂ} (hFG : ∀ Q : Pt, A Q.z → F Q = G Q) {P : Pt} (hP : A P.z) : heckeOp R F P = heckeOp R G P :=
  Finset.sum_congr rfl fun r hr => hFG _ (act_plane hA (hR r hr) hP)

theorem reps_plane {O : Subring ℍ[ℝ]} {A : ℍ[ℝ] → Prop} (hO : ∀ x ∈ O, A x) {n : ℝ} {R : Finset M2}
    (hR : IsReps O n R) : ∀ r ∈ R, ∀ i j, A (r i j) := fun r hr i j => hO _ ((hR.mem r hr).1 i j)

theorem ints_isRe : ∀ x ∈ ints, IsRe x := by
  rintro _ ⟨a, rfl⟩; exact ⟨rfl, rfl, rfl⟩

theorem gaussian_isCx : ∀ x ∈ gaussian, IsCx x := by
  rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩

theorem eisenstein_isEis : ∀ x ∈ eisenstein, IsEis x := by
  rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩

/-- **The operators of `Gam ℤ` keep `ℍ²`** (the points with `z` real). -/
theorem ints_slice {n : ℝ} {R : Finset M2} (hR : IsReps ints n R) {F G : Pt → ℂ}
    (hFG : ∀ Q : Pt, IsRe Q.z → F Q = G Q) {P : Pt} (hP : IsRe P.z) : heckeOp R F P = heckeOp R G P :=
  heckeOp_slice isPlane_re (reps_plane ints_isRe hR) hFG hP

/-- **The operators of `Gam ℤ[i]` keep `ℍ³`** (the points with `z ∈ ℝ + ℝi`). -/
theorem gaussian_slice {n : ℝ} {R : Finset M2} (hR : IsReps gaussian n R) {F G : Pt → ℂ}
    (hFG : ∀ Q : Pt, IsCx Q.z → F Q = G Q) {P : Pt} (hP : IsCx P.z) : heckeOp R F P = heckeOp R G P :=
  heckeOp_slice isPlane_cx (reps_plane gaussian_isCx hR) hFG hP

/-- **The operators of `Gam ℤ[ω]` keep their `ℍ³`** (the points with `z ∈ ℝ + ℝ(i + j + k)`). -/
theorem eisenstein_slice {n : ℝ} {R : Finset M2} (hR : IsReps eisenstein n R) {F G : Pt → ℂ}
    (hFG : ∀ Q : Pt, IsEis Q.z → F Q = G Q) {P : Pt} (hP : IsEis P.z) : heckeOp R F P = heckeOp R G P :=
  heckeOp_slice isPlane_eis (reps_plane eisenstein_isEis hR) hFG hP

/-! ## 3. Real matrices on `ℍ²` -/

/-- The point `(Re z, Im z)` of `ℍ⁵` for `z` in the upper half plane. -/
def embed (z : UpperHalfPlane) : Pt := ⟨((z.re : ℝ) : ℍ[ℝ]), z.im, z.im_pos⟩

theorem embed_isRe (z : UpperHalfPlane) : IsRe (embed z).z := ⟨rfl, rfl, rfl⟩

/-- A real matrix as a quaternionic one. -/
def realMat (A : Matrix (Fin 2) (Fin 2) ℝ) : M2 := A.map fun r => (r : ℍ[ℝ])

theorem realMat_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) : realMat (A * B) = realMat A * realMat B := by
  refine Matrix.ext fun i j => ?_
  simp only [realMat, Matrix.map_apply, mul_apply, Fin.sum_univ_two]
  push_cast
  rfl

theorem realMat_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℝ) : (realMat A)ᴴ = realMat Aᵀ := by
  refine Matrix.ext fun i j => ?_
  simp [realMat, conjTranspose_apply, star_coe]

theorem realMat_one : realMat 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [realMat]

theorem delta_realMat (A : Matrix (Fin 2) (Fin 2) ℝ) : delta (realMat A) = A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  simp [delta, realMat, normSq_coe]

theorem herm_embed (z : UpperHalfPlane) :
    herm (embed z) = realMat !![(z.re ^ 2 + z.im ^ 2) / z.im, z.im⁻¹ * z.re; z.im⁻¹ * z.re, z.im⁻¹] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [herm, mkH, embed, realMat, normSq_coe, smul_coe, star_coe] <;>
    (norm_cast; ring)

/-- **On `ℍ²`, `[[a, b], [0, d]]` is `z ↦ (az + b)/d`**, for real `a, d > 0`. -/
theorem act_upper {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (z : UpperHalfPlane) :
    (act (realMat !![a, b; 0, d]) (embed z)).z = (((a * z.re + b) / d : ℝ) : ℍ[ℝ]) ∧
      (act (realMat !![a, b; 0, d]) (embed z)).t = a / d * z.im := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; 0, d] with hSdef
  have hy := z.im_pos
  have hSS : delta (realMat S * (realMat S)ᴴ) = (a * d) ^ 2 := by
    rw [realMat_conjTranspose, ← realMat_mul, delta_realMat]
    simp [hSdef, mul_apply, Fin.sum_univ_two]
    ring
  have hpos : 0 < delta (realMat S * (realMat S)ᴴ) := by rw [hSS]; positivity
  have hY : realMat S * herm (embed z) * (realMat S)ᴴ =
      realMat (S * !![(z.re ^ 2 + z.im ^ 2) / z.im, z.im⁻¹ * z.re; z.im⁻¹ * z.re, z.im⁻¹] * Sᵀ) := by
    rw [herm_embed, realMat_conjTranspose, realMat_mul, realMat_mul]
  have hD : delta (realMat S * herm (embed z) * (realMat S)ᴴ) = (a * d) ^ 2 := by
    rw [delta_cong _ _ (herm_isHermitian _), delta_herm, mul_one, hSS]
  have hM : S * !![(z.re ^ 2 + z.im ^ 2) / z.im, z.im⁻¹ * z.re; z.im⁻¹ * z.re, z.im⁻¹] * Sᵀ =
      !![(a * ((z.re ^ 2 + z.im ^ 2) / z.im) + b * (z.im⁻¹ * z.re)) * a + (a * (z.im⁻¹ * z.re) + b * z.im⁻¹) * b,
        d * (a * (z.im⁻¹ * z.re) + b * z.im⁻¹); d * (a * (z.im⁻¹ * z.re) + b * z.im⁻¹), d * z.im⁻¹ * d] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hSdef, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have e11 : ((realMat S * herm (embed z) * (realMat S)ᴴ) 1 1).re = d ^ 2 * z.im⁻¹ := by
    rw [hY, hM]
    show ((d * z.im⁻¹ * d : ℝ) : ℍ[ℝ]).re = _
    rw [Quaternion.re_coe]
    ring
  have e01 : (realMat S * herm (embed z) * (realMat S)ᴴ) 0 1 = ((d * z.im⁻¹ * (a * z.re + b) : ℝ) : ℍ[ℝ]) := by
    rw [hY, hM]
    show ((d * (a * (z.im⁻¹ * z.re) + b * z.im⁻¹) : ℝ) : ℍ[ℝ]) = _
    congr 1
    ring
  unfold act
  rw [dif_pos hpos]
  refine ⟨?_, ?_⟩
  · show ((realMat S * herm (embed z) * (realMat S)ᴴ) 1 1).re⁻¹ • (realMat S * herm (embed z) * (realMat S)ᴴ) 0 1 = _
    rw [e11, e01, smul_coe]
    congr 1
    field_simp
  · show √(delta (realMat S * herm (embed z) * (realMat S)ᴴ)) / ((realMat S * herm (embed z) * (realMat S)ᴴ) 1 1).re = _
    rw [hD, e11, Real.sqrt_sq (by positivity)]
    field_simp

/-! ## 4. The integral matrices and their cosets -/

/-- An integer matrix as a quaternionic one. -/
def intMat (N : Matrix (Fin 2) (Fin 2) ℤ) : M2 := realMat (N.map fun n => (n : ℝ))

theorem intMat_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) : intMat (M * N) = intMat M * intMat N := by
  have h : (M * N).map (fun n : ℤ => (n : ℝ)) = M.map (fun n : ℤ => (n : ℝ)) * N.map (fun n : ℤ => (n : ℝ)) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [intMat, intMat, intMat, h, realMat_mul]

theorem intMat_one : intMat 1 = 1 := by
  rw [intMat, Matrix.map_one (fun n : ℤ => (n : ℝ)) (by simp) (by simp), realMat_one]

theorem intMat_injective : Function.Injective intMat := by
  intro M N h
  ext i j
  have := congrFun (congrFun h i) j
  simp only [intMat, realMat, Matrix.map_apply, coe_inj] at this
  exact_mod_cast this

theorem inO_intMat (N : Matrix (Fin 2) (Fin 2) ℤ) : InO ints (intMat N) := fun i j =>
  ⟨N i j, by ext <;> simp [intMat, realMat]⟩

theorem delta_intMat (N : Matrix (Fin 2) (Fin 2) ℤ) : delta (intMat N * (intMat N)ᴴ) = ((N.det : ℤ) : ℝ) ^ 2 := by
  rw [intMat, realMat_conjTranspose, ← realMat_mul, delta_realMat, Matrix.det_fin_two]
  simp [mul_apply, Fin.sum_univ_two]
  ring

theorem exists_intMat {S : M2} (hS : InO ints S) : ∃ N : Matrix (Fin 2) (Fin 2) ℤ, S = intMat N := by
  have h : ∀ i j, ∃ a : ℤ, S i j = qmk a 0 0 0 := hS
  choose N hN using h
  refine ⟨Matrix.of N, Matrix.ext fun i j => ?_⟩
  rw [hN]
  ext <;> simp [intMat, realMat]

variable (p : ℕ) [Fact p.Prime]

/-- The coset matrices of `RH.BilliardBound` as quaternionic matrices: `pz` and `(z + j)/p`. -/
noncomputable def ratReps : Finset M2 := (Finset.range (p + 1)).image fun k => intMat (RH.BilliardBound.rmat p k)

variable {p}

theorem intMat_rmat (k : ℕ) : intMat (RH.BilliardBound.rmat p k) =
    realMat !![(RH.BilliardBound.ra p k : ℝ), (RH.BilliardBound.rb p k : ℝ); 0, (RH.BilliardBound.rd p k : ℝ)] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [intMat, realMat, RH.BilliardBound.rmat]

/-- **The coset maps on `ℍ²`**: `rmat p k` moves the point of `z` to the point of `rgen p k z`. -/
theorem act_rmat {k : ℕ} (hk : k ∈ Finset.range (p + 1)) (z : UpperHalfPlane) :
    act (intMat (RH.BilliardBound.rmat p k)) (embed z) = embed (RH.BilliardBound.rgen p k z) := by
  obtain ⟨ha, hd, -, -⟩ := RH.BilliardBound.rmat_bounds p hk
  have ha' : (0 : ℝ) < RH.BilliardBound.ra p k := by exact_mod_cast ha
  have hd' : (0 : ℝ) < RH.BilliardBound.rd p k := by exact_mod_cast hd
  obtain ⟨hz, ht⟩ := act_upper ha' hd' z
  rw [intMat_rmat]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  ext1
  · rw [hz]
    show ((((RH.BilliardBound.ra p k : ℝ) * z.re + (RH.BilliardBound.rb p k : ℝ)) / (RH.BilliardBound.rd p k : ℝ) : ℝ)
      : ℍ[ℝ]) = (((RH.BilliardBound.rgen p k z : ℂ).re : ℝ) : ℍ[ℝ])
    congr 1
    by_cases h : k = p
    · have hra : RH.BilliardBound.ra p k = p := by simp [RH.BilliardBound.ra, h]
      have hrb : RH.BilliardBound.rb p k = 0 := by simp [RH.BilliardBound.rb, h]
      have hrd : RH.BilliardBound.rd p k = 1 := by simp [RH.BilliardBound.rd, h]
      rw [hra, hrb, hrd, RH.BilliardBound.rgen, if_pos h, RH.HeckeTau.coe_up]
      simp [Complex.mul_re]
    · have hra : RH.BilliardBound.ra p k = 1 := by simp [RH.BilliardBound.ra, h]
      have hrb : RH.BilliardBound.rb p k = k := by simp [RH.BilliardBound.rb, h]
      have hrd : RH.BilliardBound.rd p k = p := by simp [RH.BilliardBound.rd, h]
      rw [hra, hrb, hrd, RH.BilliardBound.rgen, if_neg h, RH.HeckeTau.coe_down]
      rw [show ((z : ℂ) + ((k : ℤ) : ℂ)) / (p : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) * ((z : ℂ) + ((k : ℤ) : ℂ)) by
        push_cast; ring, Complex.re_ofReal_mul]
      simp
      field_simp
      try ring
  · rw [ht]
    show (RH.BilliardBound.ra p k : ℝ) / (RH.BilliardBound.rd p k : ℝ) * z.im = (RH.BilliardBound.rgen p k z : ℂ).im
    by_cases h : k = p
    · have hra : RH.BilliardBound.ra p k = p := by simp [RH.BilliardBound.ra, h]
      have hrd : RH.BilliardBound.rd p k = 1 := by simp [RH.BilliardBound.rd, h]
      rw [hra, hrd, RH.BilliardBound.rgen, if_pos h, RH.HeckeTau.coe_up]
      simp [Complex.mul_im]
    · have hra : RH.BilliardBound.ra p k = 1 := by simp [RH.BilliardBound.ra, h]
      have hrd : RH.BilliardBound.rd p k = p := by simp [RH.BilliardBound.rd, h]
      rw [hra, hrd, RH.BilliardBound.rgen, if_neg h, RH.HeckeTau.coe_down]
      rw [show ((z : ℂ) + ((k : ℤ) : ℂ)) / (p : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) * ((z : ℂ) + ((k : ℤ) : ℂ)) by
        push_cast; ring, Complex.im_ofReal_mul]
      simp

/-- A unit of `GL₂(ℤ)` as an element of `Gam ℤ`. -/
noncomputable def gamOf (B : GL (Fin 2) ℤ) : M2ˣ :=
  ⟨intMat B.val, intMat B⁻¹.val, by rw [← intMat_mul, Units.mul_inv, intMat_one],
    by rw [← intMat_mul, Units.inv_mul, intMat_one]⟩

theorem gamOf_mem (B : GL (Fin 2) ℤ) : gamOf B ∈ Gam ints := by
  refine ⟨inO_intMat _, inO_intMat _, ?_⟩
  show delta (intMat B.val * (intMat B.val)ᴴ) = 1
  rw [delta_intMat]
  have hu : IsUnit (B.val.det) := by
    have := congrArg Matrix.det B.mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.2 ⟨_, this⟩
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> norm_num

/-- **The coset matrices represent `Γ \ Hk(p²)` for `Gam ℤ`**: every integer matrix of determinant `±p` is `g · rmat p k` for a
unique `k`, with `g ∈ Gam ℤ`. -/
theorem isReps_ints : IsReps ints ((p : ℝ) ^ 2) (ratReps p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨inO_intMat _, ?_⟩
    rw [delta_intMat, RH.BilliardBound.rmat_det]
    norm_cast
  · intro S hS
    obtain ⟨N, rfl⟩ := exists_intMat hS.1
    have hd := hS.2
    rw [delta_intMat] at hd
    have hd' : (N.det) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast hd
    have hdet : N.det = p ∨ N.det = -p := sq_eq_sq_iff_eq_or_eq_neg.1 hd'
    obtain ⟨B, k, hk, hN⟩ := RH.BilliardBound.hnf_exists p N hdet
    refine ⟨intMat (RH.BilliardBound.rmat p k), Finset.mem_image.2 ⟨k, hk, rfl⟩, gamOf B, gamOf_mem B, ?_⟩
    rw [hN, intMat_mul]
    rfl
  · intro r hr r' hr' g hg e
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hr'
    obtain ⟨G, hG⟩ := exists_intMat hg.1
    obtain ⟨G', hG'⟩ := exists_intMat hg.2.1
    have h1 : G * G' = 1 := intMat_injective (by rw [intMat_mul, ← hG, ← hG', Units.mul_inv, intMat_one])
    have h2 : G' * G = 1 := intMat_injective (by rw [intMat_mul, ← hG, ← hG', Units.inv_mul, intMat_one])
    let U : GL (Fin 2) ℤ := ⟨G, G', h1, h2⟩
    have e' : RH.BilliardBound.rmat p k' = U.val * RH.BilliardBound.rmat p k := by
      apply intMat_injective
      rw [intMat_mul, e, hG]
    have := RH.BilliardBound.hnf_unique p hk hk' (B := U) (B' := 1) (by rw [← e', Units.val_one, Matrix.one_mul])
    rw [this.1]

/-! ## 5. On `ℍ²` the operator of `Gam ℤ` is Hartnoll–Yang's `T_p` -/

theorem rmat_injOn : Set.InjOn (fun k => intMat (RH.BilliardBound.rmat p k)) (Finset.range (p + 1) : Set ℕ) := by
  intro k hk k' hk' h
  have h' : (1 : GL (Fin 2) ℤ).val * RH.BilliardBound.rmat p k = (1 : GL (Fin 2) ℤ).val * RH.BilliardBound.rmat p k' := by
    rw [Units.val_one, Matrix.one_mul, Matrix.one_mul]
    exact intMat_injective h
  exact (RH.BilliardBound.hnf_unique p hk hk' h').1

/-- **On `ℍ²` the Hecke operator of `Gam ℤ` is `RH.BilliardBound`'s `T_p`**: with the representatives `rmat p k`,
`heckeOp F` at the point of `z` is `F(pz) + ∑_{j<p} F((z + j)/p)` for `F` read on `ℍ²`. -/
theorem ints_hecke_eq_billiard (F : Pt → ℂ) (z : UpperHalfPlane) :
    heckeOp (ratReps p) F (embed z) = RH.BilliardBound.heckeOp p (fun w => F (embed w)) z := by
  rw [RH.BilliardBound.heckeOp_eq_sum, heckeOp, ratReps, Finset.sum_image rmat_injOn]
  exact Finset.sum_congr rfl fun k hk => by rw [act_rmat hk]

/-- **The same with any representatives**, for functions invariant under `Gam ℤ`. -/
theorem ints_hecke_slice_billiard {R : Finset M2} (hR : IsReps ints ((p : ℝ) ^ 2) R) {F : Pt → ℂ}
    (hF : IsAutomorphic ints F) (z : UpperHalfPlane) :
    heckeOp R F (embed z) = RH.BilliardBound.heckeOp p (fun w => F (embed w)) z := by
  have hn : (0 : ℝ) < (p : ℝ) ^ 2 := by have := (Fact.out : p.Prime).pos; positivity
  rw [heckeOp_indep hn hR isReps_ints hF, ints_hecke_eq_billiard]

end RH.QuaternionRung
