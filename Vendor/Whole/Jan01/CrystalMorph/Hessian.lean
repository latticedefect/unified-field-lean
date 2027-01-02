import Vendor.Whole.Jan01.CrystalMorph.SU2End

/-!
# The linearised form is the Hessian of the `SU(2)` crystal at the flux

`SU2End.lean` computes `quadL`, the faces' cost linearised at the flux `W₂`. Here it is the limit of the crystal's own cost over `t²`.

* A link near the flux: `U(t) = √(1 − t² m) W + t W A` with `A² = −m`, `Aᴴ = −A`: it is unitary (`curve_unitary`) and moves with velocity `W A`
  (`der_curve`).
* **`face_hessian`**: along such links the cost of the faces, `Σ_f w_f ‖U_i V_j − ε_f U_j V_i‖²`, over `t²`, tends to `quadL A B`.
* **`frob_face`**: for unitary links `‖X − εY‖² = 4 − 2ε Re tr(Yᴴ X)`: so that cost is Wilson's, `2 − Re tr(face)` on a face without flux and
  `1 + ½ Re tr(face)` on a face with the flux `−1` (the `SU(2)` part of `RH.CrystalMorph.end_face_flux`).

With `su2_colours`, `modes_x`, `modes_z`, `flat_y`: the Hessian of the crystal at the end of the colour morph is two colours on `GaussChain`'s chain
with the strength `4/3`, the rung `q = 2`, and one flat colour.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CrystalMorph

open Matrix Complex Filter Topology

/-- `M` moves with velocity `M'` at `t = 0`, entry by entry. -/
def Der (M : ℝ → M2) (M' : M2) : Prop := ∀ r c, HasDerivAt (fun t => M t r c) (M' r c) 0

theorem der_const (M : M2) : Der (fun _ => M) 0 := fun r c => by simpa using hasDerivAt_const (0 : ℝ) (M r c)

theorem der_mul {X Y : ℝ → M2} {X' Y' : M2} (hX : Der X X') (hY : Der Y Y') :
    Der (fun t => X t * Y t) (X' * Y 0 + X 0 * Y') := fun r c => by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => (hX r k).mul (hY k c)
  have e : (X' * Y 0 + X 0 * Y') r c = ∑ k, (X' r k * Y 0 k c + X 0 r k * Y' k c) := by
    simp [Matrix.mul_apply, Finset.sum_add_distrib]
  rw [e]
  show HasDerivAt (fun t => ∑ k, X t r k * Y t k c) _ 0
  exact h

theorem der_sub {X Y : ℝ → M2} {X' Y' : M2} (hX : Der X X') (hY : Der Y Y') : Der (fun t => X t - Y t) (X' - Y') :=
  fun r c => (hX r c).sub (hY r c)

theorem der_smul (e : ℂ) {X : ℝ → M2} {X' : M2} (hX : Der X X') : Der (fun t => e • X t) (e • X') :=
  fun r c => (hX r c).const_mul e

/-- The scale of a link near the flux, `√(1 − t² m)`. -/
def cs (m t : ℝ) : ℝ := √(1 - t ^ 2 * m)

theorem cs_zero (m : ℝ) : cs m 0 = 1 := by simp [cs]

theorem der_cs (m : ℝ) : HasDerivAt (fun t => ((cs m t : ℝ) : ℂ)) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * m) 0 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const m).const_sub 1
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => √(1 - t ^ 2 * m)) 0 0 := by
    have := h1.sqrt (by norm_num)
    simpa using this
  exact h2.ofReal_comp

/-- A link near the flux: `√(1 − t² m) W + t W A`. -/
def curve (W A : M2) (m t : ℝ) : M2 := ((cs m t : ℝ) : ℂ) • W + (t : ℂ) • (W * A)

theorem curve_zero (W A : M2) (m : ℝ) : curve W A m 0 = W := by simp [curve, cs_zero]

/-- **The link moves with velocity `W A`.** -/
theorem der_curve (W A : M2) (m : ℝ) : Der (curve W A m) (W * A) := fun r c => by
  have h1 : HasDerivAt (fun t => ((cs m t : ℝ) : ℂ) * W r c) (0 * W r c) 0 := (der_cs m).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (W * A) r c) (1 * (W * A) r c) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _
  have e : (W * A) r c = 0 * W r c + 1 * (W * A) r c := by ring
  rw [e]
  show HasDerivAt (fun t => ((cs m t : ℝ) : ℂ) * W r c + (t : ℂ) * (W * A) r c) _ 0
  exact h1.add h2

/-- **It is unitary** when `A² = −m`, `Aᴴ = −A`, `Wᴴ W = 1` and `t² m ≤ 1`. -/
theorem curve_unitary {W A : M2} {m t : ℝ} (hW : Wᴴ * W = 1) (hA : Aᴴ = -A) (hA2 : A * A = -((m : ℂ) • 1)) (ht : t ^ 2 * m ≤ 1) :
    (curve W A m t)ᴴ * curve W A m t = 1 := by
  have hc : ((cs m t : ℝ) : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 * m := by
    rw [← Complex.ofReal_pow, cs, Real.sq_sqrt (by linarith)]; push_cast; ring
  unfold curve
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, hA]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [show Wᴴ * W = 1 from hW, show (-A * Wᴴ) * W = -A by rw [Matrix.mul_assoc, hW, Matrix.mul_one],
    show Wᴴ * (W * A) = A by rw [← Matrix.mul_assoc, hW, Matrix.one_mul],
    show (-A * Wᴴ) * (W * A) = -(A * A) by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, Matrix.neg_mul], hA2]
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> first | linear_combination hc | ring

/-- A face near the flux: `U_i V_j − ε U_j V_i`. -/
def face (U V : Fin 4 → ℝ → M2) (i j : Fin 4) (t : ℝ) : M2 := U i t * V j t - eps i j • (U j t * V i t)

/-- **The faces' first derivative is `lin`.** -/
theorem der_face {A B : Fin 4 → M2} {m n : Fin 4 → ℝ} (i j : Fin 4) :
    Der (face (fun k => curve (W2 k) (A k) (m k)) (fun k => curve (W2 k) (B k) (n k)) i j) (lin A B i j) := by
  have hi := der_mul (der_curve (W2 i) (A i) (m i)) (der_curve (W2 j) (B j) (n j))
  have hj := der_mul (der_curve (W2 j) (A j) (m j)) (der_curve (W2 i) (B i) (n i))
  have h := der_sub hi (der_smul (eps i j) hj)
  rw [curve_zero, curve_zero, curve_zero, curve_zero] at h
  have e : lin A B i j = W2 i * A i * W2 j + W2 i * (W2 j * B j) - eps i j • (W2 j * A j * W2 i + W2 j * (W2 i * B i)) := by
    simp only [lin, Matrix.mul_assoc]
  rw [e]
  exact h

theorem face_zero {A B : Fin 4 → M2} {m n : Fin 4 → ℝ} {i j : Fin 4} (hij : i < j) :
    face (fun k => curve (W2 k) (A k) (m k)) (fun k => curve (W2 k) (B k) (n k)) i j 0 = 0 := by
  simp only [face, curve_zero]; exact flux_zero i j hij

/-- The size over `t²` tends to the size of the velocity. -/
theorem frob_slope {F : ℝ → M2} {L : M2} (hF : Der F L) (h0 : F 0 = 0) :
    Tendsto (fun t => frob (F t) / t ^ 2) (𝓝[≠] 0) (𝓝 (frob L)) := by
  have hs : ∀ r c, Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * F t r c) (𝓝[≠] 0) (𝓝 (L r c)) := fun r c => by
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hF r c))
    refine h.congr fun t => ?_
    rw [zero_add, h0, Matrix.zero_apply, sub_zero, Complex.real_smul, Complex.ofReal_inv]
  have hn : Tendsto (fun t : ℝ => ∑ r, ∑ c, ‖(t : ℂ)⁻¹ * F t r c‖ ^ 2) (𝓝[≠] 0) (𝓝 (frob L)) := by
    unfold frob
    refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun c _ => ?_
    exact ((continuous_norm.tendsto _).comp (hs r c)).pow 2
  refine hn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  unfold frob
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, inv_mul_eq_div]

/-- **The linearised form is the Hessian**: along links near the flux, the faces' cost over `t²` tends to `quadL`. -/
theorem face_hessian (A B : Fin 4 → M2) (m n : Fin 4 → ℝ) :
    Tendsto (fun t => (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
      wt i j * frob (face (fun k => curve (W2 k) (A k) (m k)) (fun k => curve (W2 k) (B k) (n k)) i j t)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (quadL A B)) := by
  unfold quadL
  simp only [Finset.sum_div]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.1 hj).2
  simp only [mul_div_assoc]
  exact (frob_slope (der_face i j) (face_zero hij)).const_mul _

/-- The size of a matrix is `Re tr(Zᴴ Z)`. -/
theorem frob_eq_trace (Z : M2) : frob Z = (trace (Zᴴ * Z)).re := by
  simp only [frob, trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag_apply, Matrix.conjTranspose_apply, norm_sq_eq]
  simp [Complex.mul_re]
  ring

/-- **On unitary links the size of a face is Wilson's**: `‖X − εY‖² = 4 − 2ε Re tr(Yᴴ X)` for `ε = ±1`. -/
theorem frob_face {X Y : M2} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) {e : ℝ} (he : e ^ 2 = 1) :
    frob (X - (e : ℂ) • Y) = 4 - 2 * e * (trace (Yᴴ * X)).re := by
  rw [frob_eq_trace, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hX, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hY]
  have htr : (trace (Xᴴ * Y)).re = (trace (Yᴴ * X)).re := by
    rw [show Xᴴ * Y = (Yᴴ * X)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose], trace_conjTranspose]; simp
  simp only [trace_sub, trace_smul, trace_one, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Fintype.card_fin]
  rw [htr]
  simp [Complex.mul_im]
  linear_combination 2 * he

/-- **The Hessian of the crystal at the end of the morph, in the colours**: along links near the flux the faces' cost over `t²` tends to
`Qx + Qy + Qz`. -/
theorem end_hessian (ax ay az bx by' bz : Fin 3 → ℝ) (m n : Fin 4 → ℝ) :
    Tendsto (fun t => (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
      wt i j * frob (face (fun k => curve (W2 k) (tang ax ay az k) (m k)) (fun k => curve (W2 k) (tang bx by' bz k) (n k)) i j t)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (Qx ax bx + Qy ay by' + Qz az bz)) := by
  rw [← su2_colours]
  exact face_hessian _ _ m n

/-- **The colour morph of the crystal, from end to end.** At `SU(3)` the slow colours move at the rung `q = 3` of the Wick ladder; the held
colour lifts the centre at first order (the flux reaches `1 + √3`, the other phases at most `√5`) and has its own mode, `f + 1/f = 1 + √3`; at
`SU(2)` two colours move at the rung `q = 2`, on `GaussChain`'s chain with the strength `4/3`, and `σ_y` is flat. -/
theorem colour_morph :
    RH.CrystalStep.rr 2 = Real.tan (WickAngle.wickAngle 3 / 2) ^ 2 ∧
    (overlap (fun _ => 0) heldTop = (1 + √3) * ∑ k, ‖heldTop k‖ ^ 2 ∧
      (∀ s : Fin 4 → ℕ, (s 0 + s 1) % 3 ≠ (s 2 + s 3) % 3 → ∀ φ, overlap s φ ≤ √5 * ∑ k, ‖φ k‖ ^ 2) ∧ √5 < 1 + √3) ∧
    stepOf (4 * (√3 - 1)) + 1 / stepOf (4 * (√3 - 1)) = 1 + √3 ∧
    stepOf (4 / 3) = Real.tan (WickAngle.wickAngle 2 / 2) ∧ stepOf (4 / 3) = 3 - 2 * √2 ∧
    (∀ z u, Qx (mXs z) (mYx u) = 2 * (z 2 - u 2) ^ 2 + 3 / 4 * (4 * z 0 ^ 2 + 4 * u 0 ^ 2 - 2 * (4 / 3) * (z 0 * u 0)) +
      3 / 4 * (4 * z 1 ^ 2 + 4 * u 1 ^ 2 - 2 * (4 / 3) * (z 1 * u 1))) ∧
    (∀ a : Fin 3 → ℝ, Qy a (-a) = 0) := by
  refine ⟨?_, centre_lift, held_step.1, su2_step_rung.2.2.2, su2_step_rung.2.1, modes_x, flat_y.2.1⟩
  rw [rr_wick, show RH.CrystalStep.sS 2 = 2 from rfl, rung_two]

end RH.CrystalMorph
