import Vendor.Whole.Dec23.TransferOperator.SliceKernel

/-!
# `SU(N)` is `SU(N+1)` with one colour held

Tom, 2026-12-29: "dude its fucking obvious that SU2 morphs to SU3".

* `colour`: `SU(N) → SU(N+1)`, `g ↦ g ⊕ 1`, a continuous homomorphism.
* **`plaq_colour`**: the plaquette function of `SU(N+1)` on it is `N/(N+1)` times that of `SU(N)`.
* `hold g = Re g_{last,last} − 1 ≤ 0`: how far `g` moves the last colour. `hold_colour_mul`: it does not see `SU(N)`.
* **`hold_eq_zero`**: `hold g = 0` only on the block, so holding the last colour leaves `SU(N)` and nothing else.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourMorph

open StatementsV3 RH.TransferOperator Matrix

variable {N : ℕ}

/-- `A ⊕ 1`. -/
def blk (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))

theorem blk_mul (A B : Matrix (Fin N) (Fin N) ℂ) : blk (A * B) = blk A * blk B := by
  unfold blk
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem blk_one : blk (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  unfold blk; rw [fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem blk_star (A : Matrix (Fin N) (Fin N) ℂ) : star (blk A) = blk (star A) := by
  unfold blk
  rw [star_eq_conjTranspose, conjTranspose_reindex, fromBlocks_conjTranspose]
  simp [star_eq_conjTranspose]

theorem blk_det (A : Matrix (Fin N) (Fin N) ℂ) : (blk A).det = A.det := by
  unfold blk; rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem blk_castSucc (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : blk A i.castSucc j.castSucc = A i j := by
  have h : ∀ i : Fin N, finSumFinEquiv.symm (i.castSucc : Fin (N + 1)) = Sum.inl i := fun i => by rw [Equiv.symm_apply_eq]; rfl
  simp [blk, h]

theorem symm_last : finSumFinEquiv.symm (Fin.last N : Fin (N + 1)) = Sum.inr 0 := by
  rw [Equiv.symm_apply_eq]; ext; simp

theorem blk_last (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin (N + 1)) : blk A (Fin.last N) j = if j = Fin.last N then 1 else 0 := by
  have h : ∀ i : Fin N, finSumFinEquiv.symm (i.castSucc : Fin (N + 1)) = Sum.inl i := fun i => by rw [Equiv.symm_apply_eq]; rfl
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [blk, symm_last]
  · simp [blk, symm_last, h, (Fin.castSucc_lt_last i).ne]

theorem blk_last' (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin (N + 1)) : blk A j (Fin.last N) = if j = Fin.last N then 1 else 0 := by
  have h : ∀ i : Fin N, finSumFinEquiv.symm (i.castSucc : Fin (N + 1)) = Sum.inl i := fun i => by rw [Equiv.symm_apply_eq]; rfl
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [blk, symm_last]
  · simp [blk, symm_last, h, (Fin.castSucc_lt_last i).ne]

theorem blk_trace (A : Matrix (Fin N) (Fin N) ℂ) : (blk A).trace = A.trace + 1 := by
  simp only [trace, diag_apply, Fin.sum_univ_castSucc, blk_castSucc, blk_last, if_pos]

/-- **`SU(N)` in `SU(N+1)`**, the last colour held. -/
def colour : SUN N →* SUN (N + 1) where
  toFun g := ⟨blk g, by
    obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 g.2
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, by rw [blk_det, h2]⟩
    rw [blk_star, ← blk_mul, mem_unitaryGroup_iff.1 h1, blk_one]⟩
  map_one' := Subtype.ext blk_one
  map_mul' a b := Subtype.ext (blk_mul _ _)

theorem coe_colour (g : SUN N) : ((colour g : SUN (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = blk g := rfl

theorem continuous_colour : Continuous (colour : SUN N → SUN (N + 1)) := by
  refine Continuous.subtype_mk ?_ _
  unfold blk
  exact (Continuous.matrix_fromBlocks continuous_subtype_val continuous_const continuous_const continuous_const).matrix_reindex _ _

/-- **The plaquette function on the block.** -/
theorem plaq_colour (g : SUN N) : plaq (N + 1) (colour g) = N / (N + 1) * plaq N g := by
  have h1 : (0 : ℝ) < N + 1 := by positivity
  unfold plaq
  rw [coe_colour, blk_trace, Complex.add_re, Complex.one_re]
  push_cast
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h2 : (0 : ℝ) < N := by exact_mod_cast hN
    field_simp
    ring

/-- How far the last colour is moved. -/
def hold (g : SUN (N + 1)) : ℝ := ((g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N)).re - 1

theorem continuous_hold : Continuous (hold (N := N)) :=
  (Complex.continuous_re.comp (continuous_subtype_val.matrix_elem _ _)).sub continuous_const

theorem row_one (g : SUN (N + 1)) (i : Fin (N + 1)) : ∑ j, ‖(g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 g.2).1) i) i
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∀ j, (g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j * star (g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i =
      ((‖(g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl fun j _ => h2 j] at h
  exact_mod_cast h

theorem col_one (g : SUN (N + 1)) (i : Fin (N + 1)) : ∑ j, ‖(g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i‖ ^ 2 = 1 := by
  have h := row_one g⁻¹ i
  have e : ∀ j, ‖((g⁻¹ : SUN (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ = ‖(g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i‖ := fun j => by
    show ‖star (g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ = _
    rw [star_apply, norm_star]
  simpa only [e] using h

theorem hold_nonpos (g : SUN (N + 1)) : hold g ≤ 0 := by
  have h := Finset.single_le_sum (f := fun j => ‖(g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last N))
  rw [row_one] at h
  have h2 := (Complex.re_le_norm ((g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N)))
  have h3 : ‖(g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N)‖ ≤ 1 := by
    beta_reduce at h
    nlinarith [norm_nonneg ((g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N))]
  unfold hold; linarith

theorem hold_colour (g : SUN N) : hold (colour g) = 0 := by
  unfold hold; rw [coe_colour, blk_last, if_pos rfl]; simp

/-- **Holding the last colour does not see `SU(N)`.** -/
theorem hold_colour_mul (k : SUN N) (g : SUN (N + 1)) : hold (colour k * g) = hold g := by
  unfold hold
  congr 2
  show (blk (k : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) _ _ = _
  rw [mul_apply]
  simp [blk_last]

/-- **What is left when the last colour is held is `SU(N)`.** -/
theorem hold_eq_zero {g : SUN (N + 1)} (h : hold g = 0) : ∃ k : SUN N, colour k = g := by
  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := g.1 with hM
  set l := Fin.last N with hl
  have hre : (M l l).re = 1 := by unfold hold at h; linarith
  have hge : 1 ≤ ‖M l l‖ ^ 2 := by have := Complex.re_le_norm (M l l); rw [hre] at this; nlinarith
  have r0 : ∀ j, j ≠ l → M l j = 0 := fun j hj => by
    have h1 := Finset.add_le_sum (f := fun j => ‖M l j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l) (Finset.mem_univ j) hj.symm
    rw [row_one g l] at h1
    have : ‖M l j‖ ^ 2 ≤ 0 := by beta_reduce at h1; linarith
    simpa using le_antisymm this (sq_nonneg _)
  have c0 : ∀ j, j ≠ l → M j l = 0 := fun j hj => by
    have h1 := Finset.add_le_sum (f := fun j => ‖M j l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l) (Finset.mem_univ j) hj.symm
    rw [col_one g l] at h1
    have : ‖M j l‖ ^ 2 ≤ 0 := by beta_reduce at h1; linarith
    simpa using le_antisymm this (sq_nonneg _)
  have hll : M l l = 1 := by
    have h1 := Finset.single_le_sum (f := fun j => ‖M l j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    rw [row_one g l] at h1
    have h2 := Complex.sq_norm (M l l)
    rw [Complex.normSq_apply, hre] at h2
    refine Complex.ext (by simp [hre]) ?_
    have : (M l l).im * (M l l).im ≤ 0 := by beta_reduce at h1; linarith
    have := mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))
    simp [this]
  set A : Matrix (Fin N) (Fin N) ℂ := fun i j => M i.castSucc j.castSucc with hA
  have eA : blk A = M := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [blk_last]; split_ifs with hj
      · rw [hj, ← hl, hll]
      · rw [← hl, r0 j hj]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [blk_last', if_neg (Fin.castSucc_lt_last i).ne, ← hl, c0 _ (Fin.castSucc_lt_last i).ne]
      · rw [blk_castSucc]
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 g.2
  have inj : ∀ {B C : Matrix (Fin N) (Fin N) ℂ}, blk B = blk C → B = C := fun {B C} hBC => by
    ext i j; rw [← blk_castSucc B, ← blk_castSucc C, hBC]
  refine ⟨⟨A, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 (inj ?_), by rw [← blk_det, eA]; exact h2⟩⟩, Subtype.ext eA⟩
  rw [blk_mul, ← blk_star, eA, blk_one]; exact mem_unitaryGroup_iff.1 h1

/-- On `SU(1)` the plaquette function vanishes. -/
theorem plaq_one_group (g : SUN 1) : plaq 1 g = 0 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2
  rw [Matrix.det_fin_one] at h
  unfold plaq
  rw [Matrix.trace_fin_one, h]; simp

end RH.ColourMorph

end

#print axioms RH.ColourMorph.plaq_colour
#print axioms RH.ColourMorph.hold_eq_zero
