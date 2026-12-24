import Vendor.Whole.Dec24.GravityLaw.Linearised.Helicity
import Vendor.Whole.Dec14.DoubleCopy.DoubleCopy

/-!
# The weak gravitational field has spin 2, and it is the square of the photon

The counting `finrank = 2`, the eigenvalues `e^{±2iz}`, the action on the fields themselves (the pullback of the wave under the
rotation of space), the identification of the helicity `±2` classes with squares of helicity `±1` photons, and the traces of the
two rotations, which are the two sides of the identity `RH.DoubleCopy.gravity`.

On the proof path: the kernel `λ² − 2q` that the record calls the double copy is the trace of the rotation on the
gravitational polarisations written in the trace on the photon's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Matrix Calculus

variable {k : Fin 4 → ℝ}

/-- **Two polarisations**: for a null `k ≠ 0` the solutions of the linearised vacuum equations modulo pure gauge have
dimension 2. -/
theorem finrank_graviton (hk : IsNull k) : Module.finrank ℂ (Graviton (toC k)) = 2 := by
  obtain ⟨-, -, -, -, bG, -⟩ := exists_circular hk
  rw [Module.finrank_eq_card_basis bG, Fintype.card_fin]

/-- The photon has two polarisations. -/
theorem finrank_photon (hk : IsNull k) : Module.finrank ℂ (Photon (toC k)) = 2 := by
  obtain ⟨-, -, -, bγ, -, -⟩ := exists_circular hk
  rw [Module.finrank_eq_card_basis bγ, Fintype.card_fin]

/-- The helicity basis: the circular vectors, the bases of both quotients, and the two rotations in them. -/
theorem exists_helicity_basis (hk : IsNull k) :
    ∃ (ε : Fin 2 → Fin 4 → ℂ) (hγ : ∀ i, ε i ∈ photonPolarisations (toC k))
      (hG : ∀ i, vecMulVec (ε i) (ε i) ∈ polarisations (toC k))
      (bγ : Module.Basis (Fin 2) ℂ (Photon (toC k))) (bG : Module.Basis (Fin 2) ℂ (Graviton (toC k))),
      (∀ i, bγ i = Submodule.Quotient.mk ⟨ε i, hγ i⟩) ∧
      (∀ i, bG i = Submodule.Quotient.mk ⟨vecMulVec (ε i) (ε i), hG i⟩) ∧
      (∀ z i, photonRotation hk z (bγ i) = weight z i • bγ i) ∧
      ∀ z i, gravitonRotation hk z (bG i) = weight z i ^ 2 • bG i := by
  obtain ⟨ε, hγ, hG, bγ, bG, h1, h2, h3⟩ := exists_circular hk
  refine ⟨ε, hγ, hG, bγ, bG, h1, h2, fun z i => ?_, fun z i => ?_⟩
  · rw [h1]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk (weight z i • _)
    congr 1
    exact Subtype.ext (h3 z i)
  · rw [h2]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk (weight z i ^ 2 • _)
    congr 1
    refine Subtype.ext ?_
    change conj _ (vecMulVec (ε i) (ε i)) = weight z i ^ 2 • vecMulVec (ε i) (ε i)
    rw [conj_vecMulVec, h3, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, pow_two]

theorem weight_sq (z : ℂ) :
    weight z 0 ^ 2 = Complex.exp (-(2 * Complex.I * z)) ∧ weight z 1 ^ 2 = Complex.exp (2 * Complex.I * z) := by
  constructor <;> simp only [weight, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_nat_mul] <;>
    congr 1 <;> push_cast <;> ring

/-- **Spin 2**: the eigenvalues of the rotation by the angle `α` about the direction of propagation on the gravitational
polarisations are exactly `e^{2iα}` and `e^{−2iα}`. -/
theorem graviton_eigenvalues (hk : IsNull k) (α : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (gravitonRotation hk α) μ ↔
      μ = Complex.exp (2 * Complex.I * α) ∨ μ = Complex.exp (-(2 * Complex.I * α)) := by
  obtain ⟨-, -, -, -, bG, -, -, -, h⟩ := exists_helicity_basis hk
  rw [hasEigenvalue_iff bG _ _ (h α), (weight_sq α).1, (weight_sq α).2, or_comm]

/-- **Spin 1**: on the photon's polarisations the eigenvalues are `e^{iα}` and `e^{−iα}`. -/
theorem photon_eigenvalues (hk : IsNull k) (α : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (photonRotation hk α) μ ↔
      μ = Complex.exp (Complex.I * α) ∨ μ = Complex.exp (-(Complex.I * α)) := by
  obtain ⟨-, -, -, bγ, -, -, -, h, -⟩ := exists_helicity_basis hk
  rw [hasEigenvalue_iff bγ _ _ (h α), or_comm]
  simp [weight, mul_comm]

/-! ## The action on the fields -/

/-- Rodrigues' rotation by a real angle, as a real matrix. -/
def rotationR (n : Fin 3 → ℝ) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (rotation n α).map Complex.re

theorem rotationR_map (n : Fin 3 → ℝ) (α : ℝ) (a b : Fin 4) : ((rotationR n α a b : ℝ) : ℂ) = rotation n α a b := by
  have hc : Complex.cos α = ((Real.cos α : ℝ) : ℂ) := (Complex.ofReal_cos α).symm
  have hs : Complex.sin α = ((Real.sin α : ℝ) : ℂ) := (Complex.ofReal_sin α).symm
  fin_cases a <;> fin_cases b <;> simp [rotationR, rotation, hc, hs, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_add, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem coordPartial_mulVec (M : Matrix (Fin 4) (Fin 4) ℝ) (a i : Fin 4) (p : Coord 4) :
    coordPartial i (fun q => (M *ᵥ q) a) p = M a i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [coordPartial_sum (F := fun c q => M a c * q c) Finset.univ fun c _ => by fun_prop]
  simp [coordPartial_const_mul]

theorem jacobian_mulVec (M : Matrix (Fin 4) (Fin 4) ℝ) (p : Coord 4) : jacobian (fun q => M *ᵥ q) p = M := by
  ext a i; exact coordPartial_mulVec M a i p

theorem rotationR_isOrthogonal (hk : IsNull k) (α : ℝ) :
    rotationR (direction k) α * (rotationR (direction k) α)ᵀ = 1 := by
  have h := (isFrame_rotation hk (α : ℂ)).right
  ext a b
  have h1 := congrFun (congrFun h a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← rotationR_map] at h1 ⊢
  rw [Matrix.one_apply] at h1 ⊢
  split_ifs at h1 ⊢ <;> exact_mod_cast h1

/-- The rotation of space is an isometry of the Minkowski metric. -/
theorem pullback_minkowski (hk : IsNull k) (α : ℝ) :
    pullback (fun q => (rotationR (direction k) α)ᵀ *ᵥ q) (minkowski 4) = minkowski 4 := by
  have h := (isFrame_rotation hk (α : ℂ))
  have h2 : rotation (direction k) α * etaC * (rotation (direction k) α)ᵀ = etaC := by
    rw [h.comm, Matrix.mul_assoc, h.right, Matrix.mul_one]
  have he : ∀ a b, ((eta 4 a b : ℝ) : ℂ) = etaC a b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [eta, etaC]
  funext p
  rw [pullback, jacobian_mulVec, transpose_transpose, minkowski_eq]
  ext a b
  have h1 := congrFun (congrFun h2 a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← rotationR_map, ← he] at h1 ⊢
  exact_mod_cast h1

/-- **The rotation of amplitudes is the rotation of fields**: pulling the plane wave `Re(A e^{i k·x})` back under the inverse
rotation of space about the direction of propagation gives the plane wave with the same `k` and amplitude `Λ A Λᵀ`. -/
theorem pullback_planeWave (hk : IsNull k) (α : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    pullback (fun q => (rotationR (direction k) α)ᵀ *ᵥ q) (planeWave k A) =
      planeWave k (conj (rotation (direction k) α) A) := by
  have hf : rotationR (direction k) α *ᵥ k = k := by
    have h := rotation_mulVec_self hk (α : ℂ)
    funext a
    have h1 := congrFun h a
    simp only [Matrix.mulVec, dotProduct, ← rotationR_map, toC] at h1 ⊢
    exact_mod_cast h1
  funext p
  have hph : phase k ((rotationR (direction k) α)ᵀ *ᵥ p) = phase k p := by
    change k ⬝ᵥ _ = k ⬝ᵥ p
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hf]
  rw [pullback, jacobian_mulVec, transpose_transpose]
  ext a b
  change _ = wave k ((rotation (direction k) α * A * (rotation (direction k) α)ᵀ) a b) p
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← rotationR_map, Finset.sum_mul, wave_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show ((rotationR (direction k) α a d : ℝ) : ℂ) * A d c * ((rotationR (direction k) α b c : ℝ) : ℂ) =
    ((rotationR (direction k) α a d * rotationR (direction k) α b c : ℝ) : ℂ) * A d c by push_cast; ring,
    wave_real_mul]
  simp only [planeWave, Matrix.of_apply, wave, hph]
  ring

/-! ## The square of the photon -/

/-- The class `x` of gravitational amplitudes has helicity `s`: the rotation by `α` multiplies it by `e^{−i s α}`. -/
def GravitonHelicity (hk : IsNull k) (s : ℤ) (x : Graviton (toC k)) : Prop :=
  ∀ α : ℝ, gravitonRotation hk α x = Complex.exp (-(s * (α * Complex.I))) • x

/-- The class `x` of photon amplitudes has helicity `s`. -/
def PhotonHelicity (hk : IsNull k) (s : ℤ) (x : Photon (toC k)) : Prop :=
  ∀ α : ℝ, photonRotation hk α x = Complex.exp (-(s * (α * Complex.I))) • x

theorem exp_quarter : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
  push_cast; exact Complex.exp_pi_div_two_mul_I

/-- **The double copy.** With `s = 1` or `s = −1`: the gravitational polarisations of helicity `2s` are exactly the classes of
`a ⊗ a` for `a` an amplitude of helicity `s` of a photon with the same covector `k`. -/
theorem graviton_eq_photon_squared (hk : IsNull k) {s : ℤ} (hs : s = 1 ∨ s = -1) (x : Graviton (toC k)) :
    GravitonHelicity hk (2 * s) x ↔
      ∃ (a : Fin 4 → ℂ) (ha : a ∈ photonPolarisations (toC k)) (hA : vecMulVec a a ∈ polarisations (toC k)),
        PhotonHelicity hk s (Submodule.Quotient.mk ⟨a, ha⟩) ∧ x = Submodule.Quotient.mk ⟨vecMulVec a a, hA⟩ := by
  obtain ⟨ε, hγ, hG, bγ, bG, h1, h2, h3, h4⟩ := exists_helicity_basis hk
  -- the index of the helicity `s` and the other one
  obtain ⟨i, j, hij, hw, hall⟩ : ∃ i j : Fin 2, i ≠ j ∧
      (∀ α : ℝ, weight α i = Complex.exp (-(s * (α * Complex.I))) ∧ weight α j = Complex.exp (s * (α * Complex.I))) ∧
      ∀ l, l = i ∨ l = j := by
    rcases hs with rfl | rfl
    · exact ⟨0, 1, by decide, fun α => by simp [weight], by decide⟩
    · exact ⟨1, 0, by decide, fun α => by simp [weight], by decide⟩
  have hsum : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (b : Module.Basis (Fin 2) ℂ W) (y : W),
      b.repr y j = 0 → y = b.repr y i • b i := by
    intro W _ _ b y hy
    conv_lhs => rw [← b.sum_repr y]
    refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
    rw [(hall l).resolve_left hl, hy, zero_smul]
  have hsI : ∀ z : ℂ, Complex.exp (2 * z) = Complex.exp z ^ 2 := fun z => by
    rw [← Complex.exp_nat_mul]; norm_num
  have hse : Complex.exp (s * ((Real.pi / 2 : ℝ) * Complex.I)) ^ 2 = -1 := by
    rcases hs with rfl | rfl
    · rw [Int.cast_one, one_mul, exp_quarter, Complex.I_sq]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, Complex.exp_neg, exp_quarter, Complex.inv_I, neg_sq, Complex.I_sq]
  constructor
  · intro h
    -- the coordinate of the other helicity vanishes
    have hj : bG.repr x j = 0 := by
      have e := (eigen_iff bG _ _ (h4 ((Real.pi / 4 : ℝ) : ℂ)) x _).1 (h (Real.pi / 4)) j
      refine (mul_eq_zero.1 e).resolve_right fun h0 => ?_
      rw [(hw _).2, ← hsI] at h0
      have e1 : (2 * (s * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) : ℂ) = s * ((Real.pi / 2 : ℝ) * Complex.I) := by
        push_cast; ring
      have e2 : (-(((2 * s : ℤ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) : ℂ) =
          -(s * ((Real.pi / 2 : ℝ) * Complex.I)) := by
        push_cast; ring
      rw [e1, e2, Complex.exp_neg] at h0
      set u := Complex.exp (s * ((Real.pi / 2 : ℝ) * Complex.I)) with hu
      have hu0 : u ≠ 0 := Complex.exp_ne_zero _
      have : u ^ 2 = 1 := by
        have h5 := sub_eq_zero.1 h0
        rw [pow_two]; nth_rewrite 1 [h5]; exact inv_mul_cancel₀ hu0
      rw [hse] at this; norm_num at this
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (bG.repr x i) (n := 2) (by norm_num)
    have hsq : vecMulVec (r • ε i) (r • ε i) = bG.repr x i • vecMulVec (ε i) (ε i) := by
      rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, ← hr, pow_two]
    refine ⟨r • ε i, Submodule.smul_mem _ _ (hγ i), hsq ▸ Submodule.smul_mem _ _ (hG i), fun α => ?_, ?_⟩
    · have e : (Submodule.Quotient.mk ⟨r • ε i, Submodule.smul_mem _ _ (hγ i)⟩ : Photon (toC k)) = r • bγ i := by
        rw [h1]; rfl
      rw [e, map_smul, h3, (hw α).1, smul_comm]
    · have hx := hsum bG x hj
      rw [h2] at hx
      refine hx.trans ?_
      change Submodule.Quotient.mk (bG.repr x i • _) = _
      congr 1
      exact Subtype.ext hsq.symm
  · rintro ⟨a, ha, hA, hhel, rfl⟩
    set y : Photon (toC k) := Submodule.Quotient.mk ⟨a, ha⟩ with hy
    have hj : bγ.repr y j = 0 := by
      have e := (eigen_iff bγ _ _ (h3 ((Real.pi / 2 : ℝ) : ℂ)) y _).1 (hhel (Real.pi / 2)) j
      refine (mul_eq_zero.1 e).resolve_right fun h0 => ?_
      rw [(hw _).2, Complex.exp_neg] at h0
      set u := Complex.exp (s * ((Real.pi / 2 : ℝ) * Complex.I)) with hu
      have hu0 : u ≠ 0 := Complex.exp_ne_zero _
      have : u ^ 2 = 1 := by
        have h5 := sub_eq_zero.1 h0
        rw [pow_two]; nth_rewrite 1 [h5]; exact inv_mul_cancel₀ hu0
      rw [hse] at this; norm_num at this
    have hy' := hsum bγ y hj
    set d := bγ.repr y i
    rw [h1, hy] at hy'
    have hm : (⟨a, ha⟩ - d • ⟨ε i, hγ i⟩ : photonPolarisations (toC k)) ∈
        (ℂ ∙ toC k).submoduleOf (photonPolarisations (toC k)) := (Submodule.Quotient.eq _).1 hy'
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hm
    have hl' : a = d • ε i + l • toC k := by
      have : l • toC k = a - d • ε i := hl
      rw [this]; abel
    have hx : (Submodule.Quotient.mk ⟨vecMulVec a a, hA⟩ : Graviton (toC k)) = d ^ 2 • bG i := by
      rw [h2]
      change _ = Submodule.Quotient.mk (d ^ 2 • _)
      rw [Submodule.Quotient.eq]
      refine ⟨(d * l) • ε i + (l ^ 2 / 2) • toC k, ?_⟩
      change vecMulVec a a - d ^ 2 • vecMulVec (ε i) (ε i) = _
      ext p q
      rw [hl']
      simp [Matrix.vecMulVec_apply, pureGauge_apply]
      ring
    intro α
    rw [hx, map_smul, h4, (hw α).1, ← hsI, smul_comm]
    congr 3
    push_cast; ring

/-- The square of a photon amplitude changes by a pure gauge amplitude when a gradient is added to the photon:
`(a + l k) ⊗ (a + l k) = a ⊗ a + (k ⊗ ξ + ξ ⊗ k)`. -/
theorem square_gauge (k a : Fin 4 → ℂ) (l : ℂ) :
    vecMulVec (a + l • k) (a + l • k) = vecMulVec a a + pureGauge k (l • a + (l ^ 2 / 2) • k) := by
  ext p q
  simp [Matrix.vecMulVec_apply, pureGauge_apply]
  ring

/-! ## The rapidity doubling of the record is the helicity doubling -/

/-- The trace of the rotation by `z` on the photon's polarisations is `2 cos z`. -/
theorem trace_photonRotation (hk : IsNull k) (z : ℂ) :
    LinearMap.trace ℂ _ (photonRotation hk z) = 2 * Complex.cos z := by
  obtain ⟨-, -, -, bγ, -, -, -, h, -⟩ := exists_helicity_basis hk
  rw [trace_of_diagonal bγ _ _ (h z), Complex.cos]
  simp [weight]; ring

/-- The trace of the rotation by `z` on the gravitational polarisations is `2 cos 2z`. -/
theorem trace_gravitonRotation (hk : IsNull k) (z : ℂ) :
    LinearMap.trace ℂ _ (gravitonRotation hk z) = 2 * Complex.cos (2 * z) := by
  obtain ⟨-, -, -, -, bG, -, -, -, h⟩ := exists_helicity_basis hk
  rw [trace_of_diagonal bG _ _ (h z), Complex.cos]
  simp only [(weight_sq z).1, (weight_sq z).2]
  rw [show -(2 * z) * Complex.I = -(2 * Complex.I * z) by ring, show 2 * z * Complex.I = 2 * Complex.I * z by ring]
  ring

/-- `(tr of the photon)² − 2 = tr of the graviton`, at every complex angle. -/
theorem trace_sq (hk : IsNull k) (z : ℂ) :
    LinearMap.trace ℂ _ (photonRotation hk z) ^ 2 - 2 = LinearMap.trace ℂ _ (gravitonRotation hk z) := by
  rw [trace_photonRotation, trace_gravitonRotation, Complex.cos_two_mul]; ring

/-- **The gravity kernel on matter is the graviton's trace.** For `λ = √q · tr(rotation by θ on the photon)`,
`gravity q λ = λ² − 2q = q · tr(rotation by θ on the graviton)`. -/
theorem gravity_eq_trace (hk : IsNull k) {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) :
    RH.DoubleCopy.gravity q (√q * (LinearMap.trace ℂ _ (photonRotation hk θ)).re) =
      q * (LinearMap.trace ℂ _ (gravitonRotation hk θ)).re := by
  have h1 : (LinearMap.trace ℂ _ (photonRotation hk θ)).re = 2 * Real.cos θ := by
    rw [trace_photonRotation, ← Complex.ofReal_cos]; simp [-Complex.ofReal_cos]
  have h2 : (LinearMap.trace ℂ _ (gravitonRotation hk θ)).re = 2 * Real.cos (2 * θ) := by
    rw [trace_gravitonRotation, show (2 * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    simp [-Complex.ofReal_cos]
  rw [h1, h2, show √q * (2 * Real.cos θ) = 2 * √q * Real.cos θ by ring, RH.DoubleCopy.gravity_matter hq]
  ring

/-- **The gravity kernel on the vacuum is the graviton's trace at the imaginary angle `iη`**, `η = rapidity q`: the step
`q + 1` is `√q` times the photon's trace and `gravity q (q + 1)` is `q` times the graviton's. -/
theorem gravity_vacuum_eq_trace (hk : IsNull k) {q : ℝ} (hq : 0 < q) :
    ((q + 1 : ℝ) : ℂ) = √q * LinearMap.trace ℂ _ (photonRotation hk (RH.BoostRotation.rapidity q * Complex.I)) ∧
      ((RH.DoubleCopy.gravity q (q + 1) : ℝ) : ℂ) =
        q * LinearMap.trace ℂ _ (gravitonRotation hk (RH.BoostRotation.rapidity q * Complex.I)) := by
  constructor
  · rw [trace_photonRotation, Complex.cos_mul_I, RH.BoostRotation.vacuum_eq hq]
    push_cast; ring
  · rw [trace_gravitonRotation, (RH.DoubleCopy.gravity_vacuum hq).2, ← mul_assoc 2 _ Complex.I, Complex.cos_mul_I]
    push_cast; ring

/-- `doubled_rapidity`, `(2 cosh η)² − 2 = 2 cosh 2η`, read as the statement about the two traces at the angle `iη`. -/
theorem doubled_rapidity_eq_trace (hk : IsNull k) (η : ℝ) :
    LinearMap.trace ℂ _ (photonRotation hk (η * Complex.I)) = ((2 * Real.cosh η : ℝ) : ℂ) ∧
      LinearMap.trace ℂ _ (gravitonRotation hk (η * Complex.I)) = (((2 * Real.cosh η) ^ 2 - 2 : ℝ) : ℂ) := by
  constructor
  · rw [trace_photonRotation, Complex.cos_mul_I]; push_cast; ring
  · rw [trace_gravitonRotation, RH.DoubleCopy.doubled_rapidity, ← mul_assoc 2 _ Complex.I, Complex.cos_mul_I]; push_cast; ring

/-- A null covector exists, so none of the statements above is about an empty family. -/
theorem isNull_example : IsNull ![-1, 0, 0, 1] :=
  ⟨by rw [msq_eq]; simp, fun h => by simpa using congrFun h 0⟩

end RH.GravityLaw.Linearised
