import Vendor.Whole.Dec31.SpinningTop.QubitAxes
import Vendor.Whole.Dec24.GravityLaw.Defs

/-!
# What the sign of Weyl's operator can fix: the product of the two signs of a frame, and no more

**In plain words.** A frame has two signs that the metric does not see: which way time runs and which hand space has. A massless spinor obeys `∂ₜψ = −σ·∇ψ`, with a sign. Does the sign fix the two? Turn round any of the four axes of the frame, and ask if the turned equation is the old one in other letters.

* **`carries_iff`**: a fixed change of letters `L` takes every solution of the turned equation to a solution of the old one exactly when `L` passes the matrices with the signs.
* **`linear_iff`**: there is such an `L`, linear over `ℂ`, exactly when the sign of time is the product of the signs of space, `s₀ = s₁s₂s₃`. So turning time and hand together is nothing but new letters, and turning one of them alone is not. The operator fixes the **product** of the two signs.
* **`anti_iff`**: if `L` may also exchange `i` and `−i`, the ones that were left out are allowed too, exactly when `s₀ = −s₁s₂s₃`. So even the product is fixed only together with the choice of `i`, which is the choice of what is called a particle.

Beside it in the tree: `RH.RadiationEntropy.weyl_count`, as many particles as antiparticles at every frequency on the three-sphere, so the list of frequencies cannot tell the sign either.

Used by name: `RH.SpinningTop.Qubit.pauli`. The question is from `Musings.md` of github.com/emad-ii/physics. **Triviality check.** The reason is one line, `σ₁σ₂σ₃ = i`, and it is known. The equation is the one of flat space; in a curved space it is the equation at each point.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneConstant

open Matrix Complex RH.SpinningTop.Qubit RH.GravityLaw

/-- A field of spinors on space-time. -/
abbrev Spinors := Coord 4 → Fin 2 → ℂ

/-- Weyl's equation in a frame whose axes carry the signs `s₀` (time) and `s` (space): `s₀ ∂₀ψ = −Σ sᵢ σᵢ ∂ᵢψ`. -/
def Weyl (s₀ : ℝ) (s : Fin 3 → ℝ) (ψ : Spinors) : Prop := ∀ x, s₀ • coordPartial 0 ψ x = -∑ i : Fin 3, s i • (pauli i *ᵥ coordPartial i.succ ψ x)

/-- The change of letters `L` takes solutions in the turned frame to solutions in the old one. -/
def Carries (L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) (s₀ : ℝ) (s : Fin 3 → ℝ) : Prop := ∀ ψ : Spinors, Differentiable ℝ ψ → Weyl s₀ s ψ → Weyl 1 (fun _ => 1) fun x => L (ψ x)

theorem partial_L (L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) {ψ : Spinors} (h : Differentiable ℝ ψ) (a : Fin 4) (x : Coord 4) : coordPartial a (fun y => L (ψ y)) x = L (coordPartial a ψ x) := by
  have := (L.hasFDerivAt.comp x (h x).hasFDerivAt).fderiv
  unfold coordPartial
  rw [show (fun y => L (ψ y)) = L ∘ ψ from rfl, this]; rfl

/-- The wave used to test: `ψ = x_{i+1} v + x₀ w`. -/
def test (i : Fin 3) (v w : Fin 2 → ℂ) : Spinors := fun x => x i.succ • v + x 0 • w

theorem test_partial (i : Fin 3) (v w : Fin 2 → ℂ) (a : Fin 4) (x : Coord 4) : coordPartial a (test i v w) x = (if a = i.succ then (1 : ℝ) else 0) • v + (if a = 0 then (1 : ℝ) else 0) • w := by
  have h : HasFDerivAt (test i v w) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).smulRight v + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight w) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).smulRight v).hasFDerivAt.add ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight w).hasFDerivAt
  unfold coordPartial
  rw [h.fderiv]
  simp [Pi.single_apply, eq_comm]

theorem sign_sq {t : ℝ} (h : t = 1 ∨ t = -1) : t * t = 1 := by rcases h with rfl | rfl <;> norm_num

/-- **A change of letters works exactly when it passes the matrices with the signs.** -/
theorem carries_iff (L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) {s₀ : ℝ} (h0 : s₀ = 1 ∨ s₀ = -1) (s : Fin 3 → ℝ) :
    Carries L s₀ s ↔ ∀ i v, s i • L (pauli i *ᵥ v) = s₀ • (pauli i *ᵥ L v) := by
  have q := sign_sq h0
  constructor
  · intro h i v
    have hd : Differentiable ℝ (test i v (-(s₀ * s i) • (pauli i *ᵥ v))) := by unfold test; fun_prop
    have hW : Weyl s₀ s (test i v (-(s₀ * s i) • (pauli i *ᵥ v))) := fun x => by
      simp only [test_partial, Fin.succ_inj, Fin.succ_ne_zero, if_false, zero_smul, add_zero, if_true, one_smul, (Fin.succ_ne_zero i).symm, zero_add]
      rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, zero_smul, mulVec_zero, smul_zero]) (by simp), if_pos rfl, one_smul, smul_smul, ← neg_smul]
      congr 1; linear_combination (-s i) * q
    have hx := h _ hd hW 0
    simp only [partial_L L hd, test_partial, Fin.succ_inj, Fin.succ_ne_zero, if_false, zero_smul, add_zero, if_true, one_smul, (Fin.succ_ne_zero i).symm, zero_add] at hx
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, zero_smul, map_zero, mulVec_zero]) (by simp), if_pos rfl, one_smul, map_smul, neg_smul, neg_inj] at hx
    rw [← hx, smul_smul, ← mul_assoc, q, one_mul]
  · intro h ψ hd hW x
    have hx := congrArg (fun w => s₀ • L w) (hW x)
    simp only [map_smul, map_neg, map_sum, smul_smul, q, one_smul] at hx
    simp only [partial_L L hd, one_smul, hx, h, smul_neg, Finset.smul_sum, smul_smul, q]

/-! ## The matrices -/

theorem pauli_three : pauli 0 * (pauli 1 * pauli 2) = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_unit (k : Fin 3) : IsUnit (pauli k).det := by
  have h : (pauli k).det * (pauli k).det = 1 := by rw [← det_mul, pauli_sq, det_one]
  exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h

/-- **A matrix that passes the three with signs exists exactly when `s₀ = s₁s₂s₃`.** -/
theorem passes_iff {s₀ : ℝ} (h0 : s₀ = 1 ∨ s₀ = -1) {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧ ∀ i, (s i : ℂ) • (U * pauli i) = (s₀ : ℂ) • (pauli i * U)) ↔ s₀ = s 0 * s 1 * s 2 := by
  constructor
  · rintro ⟨U, hU, h⟩
    have k : ∀ i, U * pauli i = ((s i * s₀ : ℝ) : ℂ) • (pauli i * U) := fun i => by
      have e := congrArg (fun M => (s i : ℂ) • M) (h i)
      have q : (s i : ℂ) * s i = 1 := by exact_mod_cast sign_sq (hs i)
      simp only [smul_smul, q, one_smul] at e
      rw [e]; push_cast; rfl
    have t : U * (pauli 0 * (pauli 1 * pauli 2)) = ((s 0 * s₀ * (s 1 * s₀) * (s 2 * s₀) : ℝ) : ℂ) • (pauli 0 * (pauli 1 * pauli 2) * U) := by
      rw [← Matrix.mul_assoc, k 0, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, k 1, Matrix.smul_mul, Matrix.mul_assoc (pauli 1), k 2]
      simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; push_cast; ring
    rw [pauli_three, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul] at t
    have hne : U ≠ 0 := by rintro rfl; simp at hU
    have c := smul_left_injective ℂ hne t
    have c' : ((s 0 * s₀ * (s 1 * s₀) * (s 2 * s₀) : ℝ) : ℂ) = 1 := (mul_right_cancel₀ I_ne_zero ((one_mul I).trans c)).symm
    have c'' : s 0 * s₀ * (s 1 * s₀) * (s 2 * s₀) = 1 := by exact_mod_cast c'
    have q := sign_sq h0
    have q0 := sign_sq (hs 0)
    have q1 := sign_sq (hs 1)
    have q2 := sign_sq (hs 2)
    rcases h0 with rfl | rfl <;> linarith
  · intro h
    have u : ∀ k, IsUnit (pauli k).det := pauli_unit
    have fin : ∀ k : Fin 3, (∀ i, s i = if i = k then s₀ else -s₀) → ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧ ∀ i, (s i : ℂ) • (U * pauli i) = (s₀ : ℂ) • (pauli i * U) := fun k hk => by
      refine ⟨pauli k, u k, fun i => ?_⟩
      rw [hk i]
      split_ifs with hi
      · rw [hi]
      · rw [pauli_anticomm (Ne.symm hi)]; push_cast; rw [neg_smul, smul_neg, neg_neg]
    rcases h0 with rfl | rfl <;> rcases hs 0 with a | a <;> rcases hs 1 with b | b <;> rcases hs 2 with c | c <;> rw [a, b, c] at h <;> norm_num at h
    all_goals first
      | (refine ⟨1, by simp, fun i => ?_⟩; fin_cases i <;> simp [a, b, c]; done)
      | (refine fin 0 fun i => ?_; fin_cases i <;> simp [a, b, c]; done)
      | (refine fin 1 fun i => ?_; fin_cases i <;> simp [a, b, c]; done)
      | (refine fin 2 fun i => ?_; fin_cases i <;> simp [a, b, c]; done)

/-! ## The two kinds of letters -/

/-- The change of letters by a matrix. -/
def lin (U : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin U).restrictScalars ℝ)
/-- `ψ ↦ ψ̄`. -/
def bar : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun i => (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i)

theorem lin_apply (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : lin U v = U *ᵥ v := rfl
theorem bar_apply (v : Fin 2 → ℂ) : bar v = fun i => (starRingEnd ℂ) (v i) := rfl
theorem bar_bar (v : Fin 2 → ℂ) : bar (bar v) = v := by funext i; simp [bar_apply]

/-- Exchanging `i` and `−i` turns all three matrices, after a half-turn: `σ₂ \bar{σᵢ v} = −σᵢ σ₂ v̄`. -/
theorem bar_pauli (i : Fin 3) (v : Fin 2 → ℂ) : pauli 1 *ᵥ bar (pauli i *ᵥ v) = -(pauli i *ᵥ (pauli 1 *ᵥ bar v)) := by
  funext a
  fin_cases i <;> fin_cases a <;> simp [pauli, bar_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem smul_real (t : ℝ) (v : Fin 2 → ℂ) : t • v = (t : ℂ) • v := by funext i; simp

theorem lin_passes (U : Matrix (Fin 2) (Fin 2) ℂ) (s₀ t : ℝ) (i : Fin 3) : (∀ v, t • (U *ᵥ (pauli i *ᵥ v)) = s₀ • (pauli i *ᵥ (U *ᵥ v))) ↔ (t : ℂ) • (U * pauli i) = (s₀ : ℂ) • (pauli i * U) := by
  simp only [smul_real]
  simp only [mulVec_mulVec, ← smul_mulVec]
  exact ⟨fun h => Matrix.toLin'.injective (LinearMap.ext h), fun h v => by rw [h]⟩

/-- **Weyl's operator fixes the product of the two signs**: some invertible linear change of letters undoes the turn exactly when `s₀ = s₁s₂s₃`. -/
theorem linear_iff {s₀ : ℝ} (h0 : s₀ = 1 ∨ s₀ = -1) {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) : (∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧ Carries (lin U) s₀ s) ↔ s₀ = s 0 * s 1 * s 2 := by
  rw [← passes_iff h0 hs]
  refine exists_congr fun U => and_congr_right fun _ => ?_
  rw [carries_iff _ h0]
  exact forall_congr' fun i => lin_passes U s₀ (s i) i

/-- **With `i` and `−i` exchanged it is the other half**: exactly when `s₀ = −s₁s₂s₃`. -/
theorem anti_iff {s₀ : ℝ} (h0 : s₀ = 1 ∨ s₀ = -1) {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) : (∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧ Carries ((lin U).comp bar) s₀ s) ↔ s₀ = -(s 0 * s 1 * s 2) := by
  have hs' : ∀ i, -s i = 1 ∨ -s i = -1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  have sq := pauli_sq 1
  have d1 := pauli_unit 1
  rw [show -(s 0 * s 1 * s 2) = (-s 0) * (-s 1) * (-s 2) by ring, ← passes_iff h0 (s := fun i => -s i) hs']
  have key : ∀ W : Matrix (Fin 2) (Fin 2) ℂ, Carries ((lin (W * pauli 1)).comp bar) s₀ s ↔ ∀ i, ((-s i : ℝ) : ℂ) • (W * pauli i) = (s₀ : ℂ) • (pauli i * W) := fun W => by
    rw [carries_iff _ h0]
    refine forall_congr' fun i => ?_
    rw [← lin_passes W s₀ (-s i) i]
    have e : ∀ v, s i • ((lin (W * pauli 1)).comp bar) (pauli i *ᵥ v) = (-s i) • (W *ᵥ (pauli i *ᵥ (pauli 1 *ᵥ bar v))) := fun v => by
      show s i • ((W * pauli 1) *ᵥ bar (pauli i *ᵥ v)) = _
      rw [← mulVec_mulVec, bar_pauli, mulVec_neg, smul_neg, neg_smul]
    have e' : ∀ v, s₀ • (pauli i *ᵥ ((lin (W * pauli 1)).comp bar) v) = s₀ • (pauli i *ᵥ (W *ᵥ (pauli 1 *ᵥ bar v))) := fun v => by
      show s₀ • (pauli i *ᵥ ((W * pauli 1) *ᵥ bar v)) = _
      rw [← mulVec_mulVec]
    simp only [e, e']
    refine ⟨fun h v => ?_, fun h v => h _⟩
    have := h (bar (pauli 1 *ᵥ v))
    rwa [bar_bar, mulVec_mulVec v, sq, one_mulVec] at this
  constructor
  · rintro ⟨U, hU, h⟩
    refine ⟨U * pauli 1, by rw [det_mul]; exact hU.mul d1, (key _).1 ?_⟩
    rwa [Matrix.mul_assoc, sq, Matrix.mul_one]
  · rintro ⟨W, hW, h⟩
    exact ⟨W * pauli 1, by rw [det_mul]; exact hW.mul d1, (key W).2 h⟩

end RH.OneConstant

#print axioms RH.OneConstant.carries_iff
#print axioms RH.OneConstant.linear_iff
#print axioms RH.OneConstant.anti_iff
