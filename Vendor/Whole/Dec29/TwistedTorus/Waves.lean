import Vendor.Whole.Dec29.TwistedTorus.Limit

/-!
# The test against light: free coloured waves on the twisted torus

Tom, 2026-12-29: "State the doubling with the flux put back, and test it against light first", and of the gap `4/l²` of `bg_gapped`: "I don't think that is the correct picture for the glueballs".

At `β = ∞` and a fixed number `l` of sites, the twisted box is one over the determinants of three coloured Laplacians (`box_limit`): three kinds of light, each turned by the flux at the walls, with no interaction. This file measures them.

* `Am_wave`: the colour `i` has a wave with `2 − 2cos(π/l)`: half a turn round the small torus. So the gap of the coloured waves closes like `π/l`.
* **`coloured_light`**: the purity of their box at the period `t` is at most `tanh(π t / 2l)²`. For `l ≥ 2t` it is at most `5/8` (`coloured_light_short`).
* **`wave_flip`, `one_wave`, `two_waves`**: a flip of the centre round one side of the small torus gives a wave of colour `c` a sign, and no colour has both signs `+`. So one wave carries electric flux round the small torus; it is
  a line that winds, not a glueball. A state of two waves has no flux exactly when the two colours are equal.
* `light_zero`: light that the flux does not turn (the colour `0`) has a constant wave of energy zero, so its determinant is zero: it has no gap at any `l`.
* **`light_flux`, `light_price`**: for light a unit of flux multiplies the weight of every field by one factor, `e^{−2π²β·ta/l²}`; on the box `m × 2m × 2m × 2m` it is `e^{−π²β}`, the same at every size `m`.

Why it is here: a step from `l` to `2l` that the coloured waves satisfy says nothing on a mass. `Doubling.lean` states one that they do not satisfy.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 Matrix Finset RH.OneBox
open scoped Quaternion

variable {t a l : ℕ}

/-! ## One eigenvalue bounds the purity from above -/

theorem one_add_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h1 : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
    have h := cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, cosh_sq] at h
    linarith
  have h2 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
    rw [sq_le_sq]
    rcases le_total 0 (x / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_iff.2 h)]; exact self_le_sinh_iff.2 h
    · rw [abs_of_nonpos h, abs_of_nonpos (sinh_nonpos_iff.2 h)]; exact neg_le_neg (sinh_le_self_iff.2 h)
  rw [h1]; nlinarith

theorem tanh_half (x : ℝ) : (exp x - 1) / (exp x + 1) = tanh (x / 2) := by
  have h1 : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add]; congr 1; ring
  have h2 := exp_pos (x / 2)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, h1]
  field_simp

theorem tanh_le_self' {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have h1 := one_add_sq_le_cosh x
  -- `x cosh x − sinh x` grows from zero
  have h2 : MonotoneOn (fun y : ℝ => y * cosh y - sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn (fun y _ => (((differentiable_id.mul differentiable_cosh).sub differentiable_sinh) y).differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have h3 : HasDerivAt (fun y : ℝ => y * cosh y - sinh y) (1 * cosh y + y * sinh y - cosh y) y := ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
    rw [h3.deriv]
    have := mul_nonneg (le_of_lt hy) (sinh_nonneg_iff.2 (le_of_lt hy))
    linarith
  have h3 := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [zero_mul, sinh_zero, sub_zero] at h3
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos x)]
  linarith

/-- The purity of one oscillator round the circle, with `y > 1`, `y + 1/y = 2 + α`. -/
theorem circ_purity (ht : 0 < t) {α : ℝ} (hα : 0 < α) :
    ∃ y : ℝ, 1 < y ∧ y ^ 2 + 1 = y * (α + 2) ∧ (circ t α).det ^ 2 / (circ (2 * t) α).det = ((y ^ t - 1) / (y ^ t + 1)) ^ 2 := by
  obtain ⟨y, hy, h⟩ := exists_root_y hα
  have hs := sqrt_pos.2 hα
  have hy0 : 0 < y := by linarith
  refine ⟨y, by linarith, h, ?_⟩
  rw [det_circ ht hy0 h, det_circ (by omega) hy0 h, mul_comm 2 t, pow_mul]
  have hQ1 : 1 < y ^ t := one_lt_pow₀ (by linarith) ht.ne'
  set Q := y ^ t
  have h1 : Q - 1 ≠ 0 := by linarith
  have h2 : Q + 1 ≠ 0 := by linarith
  have h3 : Q ≠ 0 := by linarith
  rw [show Q ^ 2 - 1 = (Q - 1) * (Q + 1) by ring]
  field_simp

/-- One oscillator of energy at most `θ` has the purity at most `tanh(tθ/2)²`. -/
theorem circ_purity_le (ht : 0 < t) {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (h : α ≤ θ ^ 2) : (circ t α).det ^ 2 / (circ (2 * t) α).det ≤ tanh (t * θ / 2) ^ 2 := by
  obtain ⟨y, hy1, hy, he⟩ := circ_purity ht hα
  rw [he]
  have hy0 : 0 < y := by linarith
  -- `y ≤ e^θ`
  have h1 : y ≤ exp θ := by
    by_contra hcon
    push Not at hcon
    have hθ1 : 1 ≤ exp θ := one_le_exp hθ
    have h2 := one_add_sq_le_cosh θ
    rw [cosh_eq, exp_neg] at h2
    set z := exp θ with hz
    have hz0 : 0 < z := by linarith
    have h3 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
    -- `z + 1/z ≥ 2 + α = y + 1/y`
    have h4 : z * (α + 2) ≤ z ^ 2 + 1 := by nlinarith
    have h5 : 0 < (y - z) * (y * z - 1) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have hQ : y ^ t ≤ exp (t * θ) := by rw [exp_nat_mul]; exact pow_le_pow_left₀ hy0.le h1 t
  have hQ1 : 1 < y ^ t := one_lt_pow₀ hy1 ht.ne'
  rw [← tanh_half]
  refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ 2
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem circ_purity_le_one (ht : 0 < t) {α : ℝ} (hα : 0 < α) : 0 ≤ (circ t α).det ^ 2 / (circ (2 * t) α).det ∧ (circ t α).det ^ 2 / (circ (2 * t) α).det ≤ 1 := by
  obtain ⟨y, hy1, -, he⟩ := circ_purity ht hα
  have hQ1 : 1 < y ^ t := one_lt_pow₀ hy1 ht.ne'
  rw [he]
  exact ⟨sq_nonneg _, pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))⟩

/-- **One low eigenvalue bounds the purity of the whole box from above.** -/
theorem lap_purity_le {Y : Type*} [Fintype Y] [DecidableEq Y] (ht : 0 < t) {A : Matrix Y Y ℝ} (hA : A.PosDef) :
    0 ≤ (lap t A).det ^ 2 / (lap (2 * t) A).det ∧ (lap t A).det ^ 2 / (lap (2 * t) A).det ≤ 1 ∧
      ∀ (i : Y) (θ : ℝ), 0 ≤ θ → hA.isHermitian.eigenvalues i ≤ θ ^ 2 → (lap t A).det ^ 2 / (lap (2 * t) A).det ≤ tanh (t * θ / 2) ^ 2 := by
  rw [det_lap t hA.isHermitian, det_lap (2 * t) hA.isHermitian, ← prod_pow, ← prod_div_distrib]
  have one := fun i => circ_purity_le_one ht (hA.eigenvalues_pos i)
  refine ⟨prod_nonneg fun i _ => (one i).1, prod_le_one (fun i _ => (one i).1) fun i _ => (one i).2, fun i θ hθ h => ?_⟩
  rw [← mul_prod_erase univ _ (mem_univ i)]
  refine (mul_le_of_le_one_right (one i).1 (prod_le_one (fun j _ => (one j).1) fun j _ => (one j).2)).trans ?_
  exact circ_purity_le ht (hA.eigenvalues_pos i) hθ h

/-! ## The slowest coloured wave -/

theorem Dc_slice (c : Fin 3) (g : Fin a × Fin l × Fin l → ℝ) (x : BX 1 a l) : ((Dc c.succ : Matrix (BX 1 a l) (BX 1 a l) ℝ) *ᵥ fun x => g x.2) x = (Am a l c *ᵥ g) x.2 := by
  rw [Dc_lap]
  unfold lap
  simp only [mulVec, dotProduct, Matrix.add_apply, kroneckerMap_apply, circ_one, Matrix.zero_apply, zero_mul, zero_add]
  rw [Fintype.sum_prod_type]
  have : ∀ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) x.1 i = 1 := fun i => by rw [Subsingleton.elim i x.1, one_apply_eq]
  simp [this]

theorem Dc_mulVec (c : Fin 4) (g : BX t a l → ℝ) (x : BX t a l) :
    (Dc c *ᵥ g) x = ∑ μ, (2 * g x - eps c μ x * g (shf t a l μ x) - eps c μ ((shf t a l μ).symm x) * g ((shf t a l μ).symm x)) := by
  unfold Dc
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun μ _ => ?_
  rw [sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Sm_mulVec, SmT_mulVec, smul_eq_mul]

/-- Half a turn along the last side. -/
def halfTurn (a l : ℕ) (y : Fin a × Fin l × Fin l) : ℝ := cos (π * ((y.2.2 : ℕ) : ℝ) / l)

theorem half_step (hl : 0 < l) (x : BX t a l) : eps 1 3 x * halfTurn a l (shf t a l 3 x).2 = cos (π * ((x.2.2.2 : ℕ) + 1 : ℝ) / l) := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hc : ∀ x : BX t a l, crd x 3 = (x.2.2.2 : ℕ) := fun _ => rfl
  unfold halfTurn
  rw [← hc, ← hc]
  by_cases h : wall 3 x
  · have h1 : crd x 3 + 1 = l := h
    have h2 : ((crd x 3 : ℕ) + 1 : ℝ) = l := by exact_mod_cast h1
    rw [crd_on h, Function.update_self, h2, mul_div_assoc π (l : ℝ), div_self hl', mul_one, cos_pi]
    unfold eps
    rw [if_pos h]
    simp [sJ]
  · rw [crd_off h, Function.update_self]
    unfold eps
    rw [if_neg h, one_mul]
    push_cast; rfl

theorem half_back (hl : 0 < l) (x : BX t a l) :
    eps 1 3 ((shf t a l 3).symm x) * halfTurn a l ((shf t a l 3).symm x).2 = cos (π * ((x.2.2.2 : ℕ) - 1 : ℝ) / l) := by
  obtain ⟨w, rfl⟩ := (shf t a l 3).surjective x
  rw [Equiv.symm_apply_apply]
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hc : ∀ x : BX t a l, crd x 3 = (x.2.2.2 : ℕ) := fun _ => rfl
  unfold halfTurn
  rw [← hc, ← hc]
  by_cases h : wall 3 w
  · have h1 : crd w 3 + 1 = l := h
    have h2 : ((crd w 3 : ℕ) : ℝ) = l - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast h1
    rw [crd_on h, Function.update_self, h2]
    unfold eps
    rw [if_pos h, show π * ((l : ℝ) - 1) / l = π - π / l by field_simp, cos_pi_sub, Nat.cast_zero, zero_sub, show π * (-1 : ℝ) / l = -(π / l) by ring, cos_neg]
    simp [sJ]
  · rw [crd_off h, Function.update_self]
    unfold eps
    rw [if_neg h, one_mul]
    push_cast
    congr 2; ring

/-- **The slowest wave of the colour `i`**: half a turn round the small torus, with `2 − 2cos(π/l)`. -/
theorem Am_wave (hl : 0 < l) : Am a l 0 *ᵥ halfTurn a l = (2 - 2 * cos (π / l)) • halfTurn a l := by
  funext y
  have h := Dc_slice 0 (halfTurn a l) (0, y)
  rw [← h, Dc_mulVec, Fin.sum_univ_four]
  have e1 : ∀ (μ : Fin 4) (x : BX 1 a l), μ ≠ 3 → eps (Fin.succ (0 : Fin 3)) μ x = 1 := fun μ x hμ => by
    unfold eps
    split_ifs
    · fin_cases μ
      · rfl
      · rfl
      · simp [sI]
      · exact absurd rfl hμ
    · rfl
  have e2 : ∀ (μ : Fin 4) (x : BX 1 a l), μ ≠ 3 → halfTurn a l (shf 1 a l μ x).2 = halfTurn a l x.2 := fun μ x hμ => by
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hμ
  have e3 : ∀ (μ : Fin 4) (x : BX 1 a l), μ ≠ 3 → halfTurn a l ((shf 1 a l μ).symm x).2 = halfTurn a l x.2 := fun μ x hμ => by
    rw [← e2 μ _ hμ, Equiv.apply_symm_apply]
  have s1 := half_step (t := 1) (a := a) hl (0, y)
  have s2 := half_back (t := 1) (a := a) hl (0, y)
  rw [e1 0 _ (by decide), e1 1 _ (by decide), e1 2 _ (by decide), e1 0 _ (by decide), e1 1 _ (by decide), e1 2 _ (by decide), e2 0 _ (by decide), e2 1 _ (by decide), e2 2 _ (by decide),
    e3 0 _ (by decide), e3 1 _ (by decide), e3 2 _ (by decide)]
  rw [show (Fin.succ (0 : Fin 3)) = 1 from rfl, s1, s2, Pi.smul_apply, smul_eq_mul]
  have hs : cos (π * ((y.2.2 : ℕ) + 1 : ℝ) / l) + cos (π * ((y.2.2 : ℕ) - 1 : ℝ) / l) = 2 * cos (π / l) * halfTurn a l y := by
    unfold halfTurn
    rw [show π * ((y.2.2 : ℕ) + 1 : ℝ) / l = π * ((y.2.2 : ℕ) : ℝ) / l + π / l by ring, show π * ((y.2.2 : ℕ) - 1 : ℝ) / l = π * ((y.2.2 : ℕ) : ℝ) / l - π / l by ring, cos_add, cos_sub]
    ring
  show 2 * halfTurn a l y - 1 * halfTurn a l y - 1 * halfTurn a l y + (2 * halfTurn a l y - 1 * halfTurn a l y - 1 * halfTurn a l y) + (2 * halfTurn a l y - 1 * halfTurn a l y - 1 * halfTurn a l y) + (2 * halfTurn a l y - _ - _) = _
  linarith

/-- An eigenvector that is not zero belongs to one of the eigenvalues. -/
theorem eigenvalue_of_vec {Y : Type*} [Fintype Y] [DecidableEq Y] {A : Matrix Y Y ℝ} (hA : A.IsHermitian) {g : Y → ℝ} (hg : g ≠ 0) {α : ℝ} (h : A *ᵥ g = α • g) : ∃ i, hA.eigenvalues i = α := by
  have h1 : α ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff]
    intro hu
    have h2 : (algebraMap ℝ (Matrix Y Y ℝ) α - A) *ᵥ g = 0 := by
      rw [sub_mulVec, h, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]
    refine hg ?_
    have h3 := congrArg (fun v => (hu.unit⁻¹ : (Matrix Y Y ℝ)ˣ).val *ᵥ v) h2
    simp only [mulVec_mulVec, mulVec_zero] at h3
    have h4 : (hu.unit⁻¹ : (Matrix Y Y ℝ)ˣ).val * (algebraMap ℝ (Matrix Y Y ℝ) α - A) = 1 := hu.val_inv_mul
    rwa [h4, one_mulVec] at h3
  rw [hA.spectrum_real_eq_range_eigenvalues] at h1
  exact h1

/-- The colour `i` has an energy at most `π/l`. -/
theorem slow_wave [NeZero a] [NeZero l] : ∃ i, (Am_pos (a := a) (l := l) 0).isHermitian.eigenvalues i ≤ (π / l) ^ 2 := by
  have hl := NeZero.pos l
  have hne : halfTurn a l ≠ 0 := fun h => by
    have h1 := congrFun h (0, 0, 0)
    unfold halfTurn at h1
    simp at h1
  obtain ⟨i, hi⟩ := eigenvalue_of_vec (Am_pos (a := a) (l := l) 0).isHermitian hne (Am_wave hl)
  refine ⟨i, ?_⟩
  rw [hi]
  have := one_sub_sq_div_two_le_cos (x := π / l)
  linarith

/-! ## The box of the coloured waves -/

/-- **The coloured waves**: the purity of their box at the period `t` is at most `tanh(π t / 2l)²`, whatever the long side `a`. -/
theorem coloured_light [NeZero t] [NeZero a] [NeZero l] : detB t a l ^ 2 / detB (2 * t) a l ≤ tanh (π * t / (2 * l)) ^ 2 := by
  have ht := NeZero.pos t
  have e : detB t a l ^ 2 / detB (2 * t) a l = ∏ c : Fin 3, (lap t (Am a l c)).det ^ 2 / (lap (2 * t) (Am a l c)).det := by
    unfold detB; rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  have h := fun c => lap_purity_le ht (Am_pos (a := a) (l := l) c)
  obtain ⟨i, hi⟩ := slow_wave (a := a) (l := l)
  have h0 := (h 0).2.2 i (π / l) (by positivity) hi
  rw [e, Fin.prod_univ_three, show π * t / (2 * l) = t * (π / l) / 2 by ring]
  exact (mul_le_of_le_one_right (mul_nonneg (h 0).1 (h 1).1) (h 2).2.1).trans ((mul_le_of_le_one_right (h 0).1 (h 1).2.1).trans h0)

/-- **On a torus at least twice as wide as the period the coloured waves are far from pure.** -/
theorem coloured_light_short [NeZero t] [NeZero a] [NeZero l] (h : 2 * t ≤ l) : detB t a l ^ 2 / detB (2 * t) a l ≤ 5 / 8 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have h1 : (2 * t : ℝ) ≤ l := by exact_mod_cast h
  have h2 : π * t / (2 * l) ≤ π / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have h3 : 0 ≤ π * t / (2 * l) := by positivity
  have h4 := tanh_le_self' h3
  have h5 : 0 ≤ tanh (π * t / (2 * l)) := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 h3) (cosh_pos _).le
  refine coloured_light.trans ((pow_le_pow_left₀ h5 (h4.trans h2) 2).trans ?_)
  nlinarith [pi_lt_d2, pi_pos]

/-! ## One wave winds, and a glueball does not -/

/-- The flip of the centre across the wall of the direction `ν`, on the links. -/
def wallFlip (ν : Fin 4) (μ : Fin 4) (x : BX t a l) : SUN 2 := if μ = ν ∧ wall ν x then negOne else 1

/-- The unit that anticommutes with the turn of the direction `ν`: `j` for the wall of `i`, `i` for the wall of `j`. -/
def other (ν : Fin 4) : SUN 2 := if ν = 2 then eJ else eI

theorem other_turn : eJ * eI * eJ⁻¹ = negOne * eI ∧ eJ * eJ * eJ⁻¹ = eJ ∧ eI * eJ * eI⁻¹ = negOne * eJ ∧ eI * eI * eI⁻¹ = eI := by
  refine ⟨?_, by group, ?_, by group⟩
  · rw [eJ_eI]; group
  · rw [eI_eJ]; group

/-- **A flip across a wall of the small torus is a constant change of gauge with the colours conjugated**: on the wave `X` over the flat twisted field, flipping the wall of `ν` is turning everything by `g = other ν`, with `X` replaced by
`g⁻¹ X g`. -/
theorem wave_flip (X : Fin 4 → BX t a l → SUN 2) {ν : Fin 4} (hν : ν = 2 ∨ ν = 3) (μ : Fin 4) (x : BX t a l) :
    wallFlip ν μ x * (X μ x * bW μ x) = other ν * (((other ν)⁻¹ * X μ x * other ν) * bW μ x) * (other ν)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := other_turn
  have key : wallFlip ν μ x * bW μ x = other ν * bW μ x * (other ν)⁻¹ := by
    unfold wallFlip
    by_cases hw : wall μ x
    · rw [bW_on hw]
      rcases hν with rfl | rfl
      · rw [show other 2 = eJ from rfl]
        fin_cases μ
        · simp [turnW]
        · simp [turnW]
        · rw [if_pos ⟨rfl, hw⟩]; exact h1.symm
        · rw [if_neg (by rintro ⟨h, -⟩; exact absurd h (by decide)), one_mul]; exact h2.symm
      · rw [show other 3 = eI from rfl]
        fin_cases μ
        · simp [turnW]
        · simp [turnW]
        · rw [if_neg (by rintro ⟨h, -⟩; exact absurd h (by decide)), one_mul]; exact h4.symm
        · rw [if_pos ⟨rfl, hw⟩]; exact h3.symm
    · rw [bW_off hw, if_neg (by rintro ⟨rfl, h⟩; exact hw h)]; group
  have hc : ∀ g, wallFlip ν μ x * g = g * wallFlip ν μ x := fun g => by unfold wallFlip; split_ifs <;> simp [negOne_central]
  rw [← mul_assoc, hc, mul_assoc, key]; group

/-- The sign that the flip across the wall of `ν` gives to the colour `c`. -/
def sgn (ν c : Fin 4) : ℝ := if ν = 2 then sJ c else sI c

/-- On the colours the change of gauge of `wave_flip` is a sign. -/
theorem flip_colour {ν : Fin 4} (v : ℍ[ℝ]) (c : Fin 4) : comp (star (qu (other ν)) * v * qu (other ν)) c = sgn ν c * comp v c := by
  unfold other sgn
  split_ifs
  · exact (comp_eJ v c).2
  · exact (comp_eI v c).2

/-- **One wave is not a glueball**: every colour changes sign under a flip round one side of the small torus, so a state of one wave carries electric flux round it. -/
theorem one_wave (c : Fin 3) : sgn 2 c.succ = -1 ∨ sgn 3 c.succ = -1 := by
  fin_cases c <;> simp [sgn, sI, sJ]

/-- **A state of two waves has no flux exactly when the colours are equal.** -/
theorem two_waves (c d : Fin 3) : (sgn 2 c.succ * sgn 2 d.succ = 1 ∧ sgn 3 c.succ * sgn 3 d.succ = 1) ↔ c = d := by
  fin_cases c <;> fin_cases d <;> simp [sgn, sI, sJ] <;> norm_num

/-! ## Light -/

/-- Light, the colour `0`, is not turned by the flux. -/
theorem light_unturned (μ : Fin 4) (x : BX t a l) : eps 0 μ x = 1 := by
  unfold eps
  split_ifs
  · fin_cases μ <;> simp [sI, sJ]
  · rfl

/-- **Light has a wave of energy zero on every twisted box**: the constant one. So its determinant is zero and its box has no limit. -/
theorem light_zero [NeZero t] [NeZero a] [NeZero l] : (Dc 0 : Matrix (BX t a l) (BX t a l) ℝ).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (0, 0, 0, 0)), ?_⟩
  funext x
  rw [Dc_mulVec]
  simp only [light_unturned]
  norm_num

/-- The turn of a field of angles round a face of the plane `(2, 3)`. -/
def curl (A : BX t a l → Fin 4 → ℝ) (x : BX t a l) : ℝ := A x 2 + A (shf t a l 2 x) 3 - A (shf t a l 3 x) 2 - A x 3

/-- **For light the flux is paid by itself**: with `φ` added to every face of the plane `(2, 3)`, the energy of every field grows by the same amount. -/
theorem light_flux (A : BX t a l → Fin 4 → ℝ) (φ : ℝ) : ∑ x, (curl A x + φ) ^ 2 = ∑ x, curl A x ^ 2 + (t * (a * (l * l)) : ℕ) * φ ^ 2 := by
  have h0 : ∑ x, curl A x = 0 := by
    unfold curl
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp (shf t a l 2) fun x => A x 3, Equiv.sum_comp (shf t a l 3) fun x => A x 2]
    ring
  have h1 : ∀ x, (curl A x + φ) ^ 2 = curl A x ^ 2 + 2 * φ * curl A x + φ ^ 2 := fun x => by ring
  simp only [h1]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0, sum_const, card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The price of one unit of flux is the same at every size, for light**: spread over the box `m × 2m × 2m × 2m`, the angle `2π` costs every field the factor `e^{−π²β}`. -/
theorem light_price {m : ℕ} (hm : 0 < m) (β : ℝ) (A : BX m (2 * m) (2 * m) → Fin 4 → ℝ) :
    exp (-(β / 2 * ∑ x, (curl A x + 2 * π / ((2 * m : ℕ) * (2 * m : ℕ) : ℝ)) ^ 2)) = exp (-(π ^ 2 * β)) * exp (-(β / 2 * ∑ x, curl A x ^ 2)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [light_flux, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.coloured_light
#print axioms RH.TwistedTorus.coloured_light_short
#print axioms RH.TwistedTorus.wave_flip
#print axioms RH.TwistedTorus.two_waves
#print axioms RH.TwistedTorus.light_zero
#print axioms RH.TwistedTorus.light_price
