import Vendor.Whole.Dec24.IcosianStitch.ComputedLevels

/-!
# Every splitting gives the same icosian family

An icosian level over a field `F` (`RH.QueensKerr.IcoLevel F`) carries a splitting of Hamilton's quaternions into `2 × 2`
matrices. Any two splittings are conjugate (Skolem–Noether for `M₂(F)`, for `char F ≠ 2`): the intertwiner
`X − I'XI − J'XJ − K'XK` carries one to the other (`tw_left_i`, `tw_left_j`); it is nonzero for some matrix unit `X`, since
the diagonal sum of the map is `4` (`exists_tw_ne_zero`); and a nonzero intertwiner is invertible, since `I` and `J` have no
common eigenvector (`det_ne_zero_of_intertwine`). Conjugation by it carries the units, the scalars and the neighbours of
one level to those of the other, so the two families are the same, class by class (`exists_family_equiv_of_r`).

So at `31`, `41`, `61` every level with `φ ↦ 13`, `7`, `18` has the family `fam31`, `fam41`, `fam61` and the bound of
Ramanujan (`ramanujan_of_r31`, …), whatever its splitting: the named input of `RH.QueensKerr.IcoLevel.gap` at every such
level, and of `RH.QueensKerr.ramanujan_of_curve`'s conclusion.
-/

set_option autoImplicit false

namespace RH.IcosianStitch

open GoldenIcosian YangMills RH.QueensKerr Matrix

/-! ## The intertwiner of two splittings -/

section RingRel

variable {A : Type*} [Ring A] {I J K I' J' K' : A}

theorem k_mul_i_rel (hI : I * I = -1) (hK : I * J = K) (hJI : J * I = -K) : K * I = J := by
  rw [← hK, mul_assoc, hJI, mul_neg, ← hK, ← mul_assoc, hI]
  simp

theorem i_mul_k_rel (hI : I * I = -1) (hK : I * J = K) : I * K = -J := by
  rw [← hK, ← mul_assoc, hI]
  simp

theorem k_mul_j_rel (hJ : J * J = -1) (hK : I * J = K) : K * J = -I := by
  rw [← hK, mul_assoc, hJ]
  simp

theorem j_mul_k_rel (hJ : J * J = -1) (hK : I * J = K) (hJI : J * I = -K) : J * K = I := by
  rw [← hK, ← mul_assoc, hJI, neg_mul, k_mul_j_rel hJ hK, neg_neg]

/-- **The intertwiner commutes with `i`**: `I' P = P I` for `P = X − I'XI − J'XJ − K'XK`. -/
theorem tw_left_i (hI : I * I = -1) (hK : I * J = K) (hJI : J * I = -K)
    (hI' : I' * I' = -1) (hK' : I' * J' = K') (X : A) :
    I' * (X - I' * X * I - J' * X * J - K' * X * K) = (X - I' * X * I - J' * X * J - K' * X * K) * I := by
  have r1 : I' * (I' * X * I) = -(X * I) := by rw [← mul_assoc, ← mul_assoc, hI']; simp
  have r2 : I' * (J' * X * J) = K' * X * J := by rw [← mul_assoc, ← mul_assoc, hK']
  have r3 : I' * (K' * X * K) = -(J' * X * K) := by
    rw [← mul_assoc, ← mul_assoc, i_mul_k_rel hI' hK']; simp
  have s1 : I' * X * I * I = -(I' * X) := by rw [mul_assoc (I' * X), hI]; simp
  have s2 : J' * X * J * I = -(J' * X * K) := by rw [mul_assoc (J' * X), hJI]; simp
  have s3 : K' * X * K * I = K' * X * J := by rw [mul_assoc (K' * X), k_mul_i_rel hI hK hJI]
  simp only [mul_sub, sub_mul]
  rw [r1, r2, r3, s1, s2, s3]
  abel

/-- **The intertwiner commutes with `j`**: `J' P = P J`. -/
theorem tw_left_j (hJ : J * J = -1) (hK : I * J = K) (hJ' : J' * J' = -1) (hK' : I' * J' = K')
    (hJI' : J' * I' = -K') (X : A) :
    J' * (X - I' * X * I - J' * X * J - K' * X * K) = (X - I' * X * I - J' * X * J - K' * X * K) * J := by
  have r1 : J' * (I' * X * I) = -(K' * X * I) := by rw [← mul_assoc, ← mul_assoc, hJI']; simp
  have r2 : J' * (J' * X * J) = -(X * J) := by rw [← mul_assoc, ← mul_assoc, hJ']; simp
  have r3 : J' * (K' * X * K) = I' * X * K := by rw [← mul_assoc, ← mul_assoc, j_mul_k_rel hJ' hK' hJI']
  have s1 : I' * X * I * J = I' * X * K := by rw [mul_assoc (I' * X), hK]
  have s2 : J' * X * J * J = -(J' * X) := by rw [mul_assoc (J' * X), hJ]; simp
  have s3 : K' * X * K * J = -(K' * X * I) := by rw [mul_assoc (K' * X), k_mul_j_rel hJ hK]; simp
  simp only [mul_sub, sub_mul]
  rw [r1, r2, r3, s1, s2, s3]
  abel

end RingRel

section Field

variable {F : Type} [Field F]

/-- The relations of a splitting of `(−1, −1)` in ring form. -/
theorem basis_rel (B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) (-1 : F) 0 (-1)) :
    B.i * B.i = -1 ∧ B.j * B.j = -1 ∧ B.i * B.j = B.k ∧ B.j * B.i = -B.k := by
  refine ⟨?_, ?_, B.i_mul_j, ?_⟩
  · rw [B.i_mul_i]; simp
  · rw [B.j_mul_j]; simp
  · rw [B.j_mul_i]; simp

/-- The three units of a splitting are traceless when `2 ≠ 0`. -/
theorem trace_zero (h2 : (2 : F) ≠ 0) {I J K : Matrix (Fin 2) (Fin 2) F} (hI : I * I = -1) (hJ : J * J = -1)
    (hK : I * J = K) (hJI : J * I = -K) : I.trace = 0 ∧ J.trace = 0 ∧ K.trace = 0 := by
  have t2 : ∀ x : F, x = -x → x = 0 := fun x hx => by
    have : (2 : F) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨t2 _ ?_, t2 _ ?_, t2 _ ?_⟩
  · have h1 := Matrix.trace_mul_comm J K
    rw [j_mul_k_rel hJ hK hJI, k_mul_j_rel hJ hK, Matrix.trace_neg] at h1
    exact h1
  · have h1 := Matrix.trace_mul_comm K I
    rw [k_mul_i_rel hI hK hJI, i_mul_k_rel hI hK, Matrix.trace_neg] at h1
    exact h1
  · have h1 := Matrix.trace_mul_comm I J
    rw [hK, hJI, Matrix.trace_neg] at h1
    exact h1

/-- **Some matrix unit has a nonzero intertwiner**: the diagonal entries of `X ↦ X − I'XI − J'XJ − K'XK` on the four matrix
units add up to `4 − tr I' tr I − tr J' tr J − tr K' tr K = 4`. -/
theorem exists_tw_ne_zero (h2 : (2 : F) ≠ 0) {I J K I' J' K' : Matrix (Fin 2) (Fin 2) F}
    (hI : I * I = -1) (hJ : J * J = -1) (hK : I * J = K) (hJI : J * I = -K) :
    ∃ X : Matrix (Fin 2) (Fin 2) F, X - I' * X * I - J' * X * J - K' * X * K ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨tI, tJ, tK⟩ := trace_zero h2 hI hJ hK hJI
  rw [Matrix.trace_fin_two] at tI tJ tK
  have h00 := congrFun (congrFun (hall (Matrix.single 0 0 1)) 0) 0
  have h01 := congrFun (congrFun (hall (Matrix.single 0 1 1)) 0) 1
  have h10 := congrFun (congrFun (hall (Matrix.single 1 0 1)) 1) 0
  have h11 := congrFun (congrFun (hall (Matrix.single 1 1 1)) 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at h00 h01 h10 h11
  have h4 : (2 : F) * 2 = 0 := by
    linear_combination h00 + h01 + h10 + h11 + (I' 0 0 + I' 1 1) * tI + (J' 0 0 + J' 1 1) * tJ +
      (K' 0 0 + K' 1 1) * tK
  exact h2 ((mul_self_eq_zero).1 h4)

/-- The kernel of a nonzero `2 × 2` matrix is at most a line. -/
theorem ker_line {P : Matrix (Fin 2) (Fin 2) F} (hP : P ≠ 0) {v w : Fin 2 → F} (hv : v ≠ 0) (hPv : P *ᵥ v = 0)
    (hPw : P *ᵥ w = 0) : ∃ c : F, w = c • v := by
  have hrow : ∃ i, P i 0 ≠ 0 ∨ P i 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  obtain ⟨i, hi⟩ := hrow
  have ev : P i 0 * v 0 + P i 1 * v 1 = 0 := by
    have := congrFun hPv i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have ew : P i 0 * w 0 + P i 1 * w 1 = 0 := by
    have := congrFun hPw i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hdet : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with h | h
    · apply (mul_eq_zero.1 _).resolve_left h
      linear_combination w 1 * ev - v 1 * ew
    · apply (mul_eq_zero.1 _).resolve_left h
      linear_combination (-w 0) * ev + v 0 * ew
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun j => by fin_cases j <;> simp [h0, h1])
    refine ⟨w 1 / v 1, funext fun j => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.1 hdet).resolve_left h1
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨w 0 / v 0, funext fun j => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hdet

/-- `I` and `J` with `I² = J² = −1` and `JI = −IJ` have no common eigenvector when `2 ≠ 0`. -/
theorem no_common_eigen (h2 : (2 : F) ≠ 0) {I J K : Matrix (Fin 2) (Fin 2) F} (hI : I * I = -1) (hJ : J * J = -1)
    (hK : I * J = K) (hJI : J * I = -K) {v : Fin 2 → F} (hv : v ≠ 0) {a b : F} (ha : I *ᵥ v = a • v)
    (hb : J *ᵥ v = b • v) : False := by
  have sq : ∀ {M : Matrix (Fin 2) (Fin 2) F} {c : F}, M * M = -1 → M *ᵥ v = c • v → c * c + 1 = 0 := by
    intro M c hM hc
    have e : (M * M) *ᵥ v = (c * c) • v := by
      rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hc, smul_smul]
    rw [hM, Matrix.neg_mulVec, Matrix.one_mulVec] at e
    have : (c * c + 1) • v = 0 := by rw [add_smul, one_smul, ← e, neg_add_cancel]
    exact (smul_eq_zero.1 this).resolve_right hv
  have ha2 := sq hI ha
  have hb2 := sq hJ hb
  have e1 : (I * J) *ᵥ v = (a * b) • v := by
    rw [← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul, mul_comm]
  have e2 : (J * I) *ᵥ v = (a * b) • v := by
    rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, hb, smul_smul]
  rw [hJI, Matrix.neg_mulVec, ← hK, e1] at e2
  have : ((2 : F) * (a * b)) • v = 0 := by
    rw [two_mul, add_smul]; nth_rewrite 1 [← e2]; exact neg_add_cancel _
  have hab : a * b = 0 := (mul_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv)).resolve_left h2
  rcases mul_eq_zero.1 hab with h | h
  · rw [h] at ha2; simp at ha2
  · rw [h] at hb2; simp at hb2

/-- **A nonzero intertwiner of two splittings is invertible.** -/
theorem det_ne_zero_of_intertwine (h2 : (2 : F) ≠ 0) {I J K I' J' : Matrix (Fin 2) (Fin 2) F} (hI : I * I = -1)
    (hJ : J * J = -1) (hK : I * J = K) (hJI : J * I = -K) {P : Matrix (Fin 2) (Fin 2) F} (hP : P ≠ 0)
    (hi : I' * P = P * I) (hj : J' * P = P * J) : P.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hIv : P *ᵥ (I *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hi, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero]
  have hJv : P *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hj, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero]
  obtain ⟨a, ha⟩ := ker_line hP hv hPv hIv
  obtain ⟨b, hb⟩ := ker_line hP hv hPv hJv
  exact no_common_eigen h2 hI hJ hK hJI hv ha hb

/-- **Skolem–Noether for the splittings of `(−1, −1)` into `M₂(F)`**, `2 ≠ 0`: any two are conjugate by an invertible `P`,
`I' P = P I` and `J' P = P J`. -/
theorem exists_conj (h2 : (2 : F) ≠ 0) (B B' : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) (-1 : F) 0 (-1)) :
    ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ, B'.i * P = P * B.i ∧ B'.j * P = P * B.j := by
  obtain ⟨hI, hJ, hK, hJI⟩ := basis_rel B
  obtain ⟨hI', hJ', hK', hJI'⟩ := basis_rel B'
  obtain ⟨X, hX⟩ := exists_tw_ne_zero (I' := B'.i) (J' := B'.j) (K' := B'.k) h2 hI hJ hK hJI
  have hi := tw_left_i hI hK hJI hI' hK' X
  have hj := tw_left_j hJ hK hJ' hK' hJI' X
  have hdet := det_ne_zero_of_intertwine h2 hI hJ hK hJI hX hi hj
  have hu : IsUnit (X - B'.i * X * B.i - B'.j * X * B.j - B'.k * X * B.k) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  exact ⟨hu.unit, by rw [hu.unit_spec]; exact hi, by rw [hu.unit_spec]; exact hj⟩

/-- **Two levels with the same `φ` have conjugate reductions**: `L'.red q · P = P · L.red q` for every icosian `q`. -/
theorem red_mul_conj (L L' : IcoLevel F) (hr : L.r = L'.r) (P : Matrix (Fin 2) (Fin 2) F)
    (hi : L'.split.i * P = P * L.split.i) (hj : L'.split.j * P = P * L.split.j) (q : Q8) :
    L'.red q * P = P * L.red q := by
  have hk : L'.split.k * P = P * L.split.k := by
    rw [← L'.split.i_mul_j, mul_assoc, hj, ← mul_assoc, hi, mul_assoc, L.split.i_mul_j]
  have hq : L'.qr q = L.qr q := by simp [IcoLevel.qr, IcoLevel.zr, hr]
  simp only [IcoLevel.red, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift, hq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hi, hj, hk, Algebra.commutes]

end Field

/-! ## Conjugate levels have the same family -/

section Transport

variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem conj_mem {L L' : IcoLevel F} {P : (Matrix (Fin 2) (Fin 2) F)ˣ}
    (hP : ∀ q, L'.red q * P = P * L.red q) {g : (Matrix (Fin 2) (Fin 2) F)ˣ}
    (hg : g ∈ Subgroup.closure L.steps.S) : P * g * P⁻¹ ∈ Subgroup.closure L'.steps.S := by
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    apply Subgroup.subset_closure
    rcases hs with ⟨k, rfl⟩ | ⟨c, rfl⟩
    · refine Or.inl ⟨k, Units.ext ?_⟩
      show L'.red (unitAt k) = (P : Matrix (Fin 2) (Fin 2) F) * L.red (unitAt k) * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F)
      rw [← hP, mul_assoc, Units.mul_inv, mul_one]
    · refine Or.inr ⟨c, Units.ext ?_⟩
      show algebraMap F (Matrix (Fin 2) (Fin 2) F) (c : F) =
        (P : Matrix (Fin 2) (Fin 2) F) * algebraMap F _ (c : F) * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F)
      rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  | one => simp
  | mul g h _ _ ihg ihh =>
    have e : P * (g * h) * P⁻¹ = (P * g * P⁻¹) * (P * h * P⁻¹) := by group
    rw [e]
    exact Subgroup.mul_mem _ ihg ihh
  | inv g _ ih =>
    have e : P * g⁻¹ * P⁻¹ = (P * g * P⁻¹)⁻¹ := by group
    rw [e]
    exact Subgroup.inv_mem _ ih

omit [Finite F] in
theorem red_mul_conj_inv {L L' : IcoLevel F} {P : (Matrix (Fin 2) (Fin 2) F)ˣ}
    (hP : ∀ q, L'.red q * P = P * L.red q) (q : Q8) :
    L.red q * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) = (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) * L'.red q := by
  calc L.red q * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F)
      = (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) * (↑P * L.red q) * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) * (L'.red q * ↑P) * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) := by
        rw [hP q]
    _ = (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) * L'.red q := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- The map of classes along a conjugation. -/
def clsMap {L L' : IcoLevel F} {P : (Matrix (Fin 2) (Fin 2) F)ˣ} (hP : ∀ q, L'.red q * P = P * L.red q) :
    L.steps.Cls → L'.steps.Cls :=
  Quotient.map (fun x => P • x) (by
    rintro x y ⟨g, rfl⟩
    refine ⟨⟨P * g * P⁻¹, conj_mem hP g.2⟩, ?_⟩
    show (P * (g : (Matrix (Fin 2) (Fin 2) F)ˣ) * P⁻¹) • P • y = P • ((g : (Matrix (Fin 2) (Fin 2) F)ˣ) • y)
    rw [mul_smul, mul_smul, inv_smul_smul])

omit [Finite F] in
theorem clsMap_cls {L L' : IcoLevel F} {P : (Matrix (Fin 2) (Fin 2) F)ˣ} (hP : ∀ q, L'.red q * P = P * L.red q)
    (x : Uni F) : clsMap hP (L.steps.cls x) = L'.steps.cls (P • x) := rfl

/-- **Conjugate levels have the same family**: if `L'.red q · P = P · L.red q` for every icosian `q`, the classes of `L` and
`L'` are in bijection with the same counts and the same masses. -/
theorem exists_family_equiv {L L' : IcoLevel F} {P : (Matrix (Fin 2) (Fin 2) F)ˣ}
    (hP : ∀ q, L'.red q * P = P * L.red q) :
    ∃ Ψ : L.steps.Cls ≃ L'.steps.Cls, (∀ i j, L.family.count i j = L'.family.count (Ψ i) (Ψ j)) ∧
      ∀ i, L.family.mass i = L'.family.mass (Ψ i) := by
  have hP' : ∀ q, L.red q * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) = (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) F) * L'.red q :=
    red_mul_conj_inv hP
  let Ψ : L.steps.Cls ≃ L'.steps.Cls :=
    { toFun := clsMap hP
      invFun := clsMap (L := L') (L' := L) (P := P⁻¹) hP'
      left_inv := fun c => by
        induction c using Quotient.inductionOn with
        | h x => exact congrArg L.steps.cls (inv_smul_smul P x)
      right_inv := fun c => by
        induction c using Quotient.inductionOn with
        | h x => exact congrArg L'.steps.cls (smul_inv_smul P x) }
  have hΨ : ∀ x, Ψ (L.steps.cls x) = L'.steps.cls (P • x) := fun x => rfl
  have hn : ∀ (a : Fin 10) (x : Uni F), L'.steps.A a • P • x = P • L.steps.A a • x := by
    intro a x
    rw [← mul_smul, ← mul_smul]
    congr 1
    exact Units.ext (hP (nbrAt a))
  refine ⟨Ψ, fun i j => ?_, fun i => ?_⟩
  · show L.steps.cnt i.out j = L'.steps.cnt (Ψ i).out (Ψ j)
    have hi : L'.steps.cls (Ψ i).out = L'.steps.cls (P • i.out) := by
      rw [show L'.steps.cls (Ψ i).out = Ψ i from Quotient.out_eq _, ← hΨ,
        show L.steps.cls i.out = i from Quotient.out_eq i]
    rw [L'.steps.cnt_eq hi]
    unfold HalfSteps.cnt
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hn, ← hΨ]
    simp only [Ψ.injective.eq_iff]
  · show (L.steps.size i : ℝ) = (L'.steps.size (Ψ i) : ℝ)
    congr 1
    unfold HalfSteps.size
    refine (Fintype.sum_equiv (MulAction.toPerm P) _ _ fun x => ?_)
    simp only [MulAction.toPerm_apply]
    rw [← hΨ]
    simp only [Ψ.injective.eq_iff]

/-- **Two levels over a field with the same `φ` have the same family**, whatever their splittings (`2 ≠ 0`). -/
theorem exists_family_equiv_of_r (h2 : (2 : F) ≠ 0) (L L' : IcoLevel F) (hr : L.r = L'.r) :
    ∃ Ψ : L.steps.Cls ≃ L'.steps.Cls, (∀ i j, L.family.count i j = L'.family.count (Ψ i) (Ψ j)) ∧
      ∀ i, L.family.mass i = L'.family.mass (Ψ i) := by
  obtain ⟨P, hi, hj⟩ := exists_conj h2 L.split L'.split
  exact exists_family_equiv (red_mul_conj L L' hr P hi hj)

end Transport

/-! ## Every level at 31, 41, 61 -/

attribute [local instance] prime31 prime41 prime61

/-- **Every level above `31` with `φ ↦ 13` has the family `fam31`**, whatever its splitting, with masses `30` times. -/
theorem family31_of_r (L : IcoLevel (ZMod 31)) (hr : L.r = 13) :
    ∃ e : L.steps.Cls ≃ Fin 2, (∀ i j, L.family.count i j = fam31.count (e i) (e j)) ∧
      ∀ i, L.family.mass i = 30 * fam31.mass (e i) := by
  obtain ⟨Ψ, hc, hm⟩ := exists_family_equiv_of_r (by decide) level31 L (by rw [hr]; rfl)
  obtain ⟨e, hc', hm'⟩ := family31
  refine ⟨Ψ.symm.trans e, fun i j => ?_, fun i => ?_⟩
  · have h := hc (Ψ.symm i) (Ψ.symm j)
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    rw [← h, hc']
    rfl
  · have h := hm (Ψ.symm i)
    rw [Ψ.apply_symm_apply] at h
    rw [← h, hm']
    rfl

/-- **Every level above `41` with `φ ↦ 7` has the family `fam41`**, whatever its splitting, with masses `40` times. -/
theorem family41_of_r (L : IcoLevel (ZMod 41)) (hr : L.r = 7) :
    ∃ e : L.steps.Cls ≃ Fin 2, (∀ i j, L.family.count i j = fam41.count (e i) (e j)) ∧
      ∀ i, L.family.mass i = 40 * fam41.mass (e i) := by
  obtain ⟨Ψ, hc, hm⟩ := exists_family_equiv_of_r (by decide) level41 L (by rw [hr]; rfl)
  obtain ⟨e, hc', hm'⟩ := family41
  refine ⟨Ψ.symm.trans e, fun i j => ?_, fun i => ?_⟩
  · have h := hc (Ψ.symm i) (Ψ.symm j)
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    rw [← h, hc']
    rfl
  · have h := hm (Ψ.symm i)
    rw [Ψ.apply_symm_apply] at h
    rw [← h, hm']
    rfl

/-- **Every level above `61` with `φ ↦ 18` has the family `fam61`**, whatever its splitting, with masses `60` times. -/
theorem family61_of_r (L : IcoLevel (ZMod 61)) (hr : L.r = 18) :
    ∃ e : L.steps.Cls ≃ Fin 3, (∀ i j, L.family.count i j = fam61.count (e i) (e j)) ∧
      ∀ i, L.family.mass i = 60 * fam61.mass (e i) := by
  obtain ⟨Ψ, hc, hm⟩ := exists_family_equiv_of_r (by decide) level61 L (by rw [hr]; rfl)
  obtain ⟨e, hc', hm'⟩ := family61
  refine ⟨Ψ.symm.trans e, fun i j => ?_, fun i => ?_⟩
  · have h := hc (Ψ.symm i) (Ψ.symm j)
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    rw [← h, hc']
    rfl
  · have h := hm (Ψ.symm i)
    rw [Ψ.apply_symm_apply] at h
    rw [← h, hm']
    rfl

/-- **The bound of Ramanujan at every level above `31` with `φ ↦ 13`**: the named input of `RH.QueensKerr.IcoLevel.gap`,
discharged for every splitting. -/
theorem ramanujan_of_r31 (L : IcoLevel (ZMod 31)) (hr : L.r = 13) : L.family.Ramanujan := by
  obtain ⟨e, hc, hm⟩ := family31_of_r L hr
  exact ramanujan_of_equiv L.family fam31 e rfl hc (by norm_num : (0 : ℝ) < 30) hm ramanujan31

/-- **The bound of Ramanujan at every level above `41` with `φ ↦ 7`.** -/
theorem ramanujan_of_r41 (L : IcoLevel (ZMod 41)) (hr : L.r = 7) : L.family.Ramanujan := by
  obtain ⟨e, hc, hm⟩ := family41_of_r L hr
  exact ramanujan_of_equiv L.family fam41 e rfl hc (by norm_num : (0 : ℝ) < 40) hm ramanujan41

/-- **The bound of Ramanujan at every level above `61` with `φ ↦ 18`.** -/
theorem ramanujan_of_r61 (L : IcoLevel (ZMod 61)) (hr : L.r = 18) : L.family.Ramanujan := by
  obtain ⟨e, hc, hm⟩ := family61_of_r L hr
  exact ramanujan_of_equiv L.family fam61 e rfl hc (by norm_num : (0 : ℝ) < 60) hm ramanujan61

/-- **The levels of `RH.QueensKerr.levels_computed` all have the bound of Ramanujan**: every level above `31`, `41`, `61` with
`φ ↦ 13`, `7`, `18`, in particular the ones `levels_computed` produces. -/
theorem levels_computed_ramanujan :
    (∀ L : IcoLevel (ZMod 31), L.r = 13 → L.family.Ramanujan) ∧
      (∀ L : IcoLevel (ZMod 41), L.r = 7 → L.family.Ramanujan) ∧
      ∀ L : IcoLevel (ZMod 61), L.r = 18 → L.family.Ramanujan :=
  ⟨ramanujan_of_r31, ramanujan_of_r41, ramanujan_of_r61⟩

end RH.IcosianStitch
