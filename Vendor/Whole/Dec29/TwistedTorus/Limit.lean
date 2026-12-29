import Vendor.Whole.Dec29.TwistedTorus.Spec

/-!
# The twisted box at weak coupling is one over a determinant

* `Am a l c`: the Laplacian of the slice `a × l × l` for the colour `c`, with the signs of the twist. **`Dc_lap`**: on the box of `t` slices it is `lap t (Am a l c)`.
* **`Am_low`**: `⟨g, Am g⟩ ≥ (4/l²) |g|²`, for each of the three colours, whatever `a`: each colour is turned by `i` or by `j`. `Am_pos`, `Am_eig`: so `Am` is positive with every eigenvalue at least `4/l²`.
* **`box_limit`**: `((√β)¹² gam(β)³)^{sites} ∫ e^{−β act} → 2 ((2π)⁶)^{sites} / ∏_c det (lap t (Am a l c))`, `c` over the three colours. The `2` is the electric flux along the long direction, `0` or `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Matrix Filter Topology
open scoped Quaternion

variable {t a l : ℕ}

/-- The imaginary quaternion with one colour. -/
def uc (c : Fin 3) (r : ℝ) : ℍ[ℝ] := (![⟨0, r, 0, 0⟩, ⟨0, 0, r, 0⟩, ⟨0, 0, 0, r⟩] : Fin 3 → ℍ[ℝ]) c

theorem comp_uc (c : Fin 3) (r : ℝ) (d : Fin 4) : comp (uc c r) d = if d = c.succ then r else 0 := by
  fin_cases c <;> fin_cases d <;> simp [uc, comp]

theorem uc_re (c : Fin 3) (r : ℝ) : (uc c r).re = 0 := by fin_cases c <;> rfl

theorem Dc_form (c : Fin 3) (g : BX t a l → ℝ) : g ⬝ᵥ Dc c.succ *ᵥ g = Bg.ip (fun x => uc c (g x)) ((bg t a l).Lap fun x => uc c (g x)) := by
  rw [ip_comp, Finset.sum_eq_single c.succ]
  · have e : (fun z => comp (uc c (g z)) c.succ) = g := funext fun z => by rw [comp_uc, if_pos rfl]
    rw [e]
    congr 1
    funext x
    rw [comp_Lap, e]
  · intro d _ hd
    have e : (fun z => comp (uc c (g z)) d) = 0 := funext fun z => by rw [comp_uc, if_neg hd]; rfl
    rw [e, zero_dotProduct]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Dc_herm (c : Fin 4) : (Dc c : Matrix (BX t a l) (BX t a l) ℝ).IsHermitian := by
  show (Dc c)ᴴ = Dc c
  rw [conjTranspose_eq_transpose_of_trivial]
  unfold Dc
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [transpose_sub, transpose_sub, transpose_smul, transpose_one, transpose_transpose, sub_right_comm]

/-- **The gap of each colour.** -/
theorem Dc_low [NeZero t] [NeZero a] [NeZero l] (c : Fin 3) (g : BX t a l → ℝ) : 4 / (l : ℝ) ^ 2 * (g ⬝ᵥ g) ≤ g ⬝ᵥ Dc c.succ *ᵥ g := by
  have h := bg_gapped (t := t) (a := a) (l := l) (fun x => uc c (g x)) fun x => uc_re c _
  rw [← Bg.ip_Lap, ← Dc_form] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [ip_comp, Finset.sum_eq_single c.succ]
  · have e : (fun z => comp (uc c (g z)) c.succ) = g := funext fun z => by rw [comp_uc, if_pos rfl]
    rw [e]
  · intro d _ hd
    have e : (fun z => comp (uc c (g z)) d) = 0 := funext fun z => by rw [comp_uc, if_neg hd]; rfl
    rw [e, zero_dotProduct]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Time taken out -/

/-- One step of the slice in the direction `i`, for the colour `c`. -/
def Sy (a l : ℕ) (c : Fin 4) (i : Fin 3) : Matrix (Fin a × Fin l × Fin l) (Fin a × Fin l × Fin l) ℝ := fun y z => Sm (t := 1) c i.succ (0, y) (0, z)

/-- **The Laplacian of the slice**, for the colour `c.succ`. -/
def Am (a l : ℕ) (c : Fin 3) : Matrix (Fin a × Fin l × Fin l) (Fin a × Fin l × Fin l) ℝ := ∑ i, ((2 : ℝ) • 1 - Sy a l c.succ i - (Sy a l c.succ i)ᵀ)

theorem Sm_zero (c : Fin 4) (x y : BX t a l) : Sm c 0 x y = step ℝ t x.1 y.1 * (1 : Matrix (Fin a × Fin l × Fin l) (Fin a × Fin l × Fin l) ℝ) x.2 y.2 := by
  have e : eps c 0 x = 1 := by unfold eps; split_ifs <;> rfl
  have h : (y = shf t a l 0 x) ↔ (y.1 = finRotate t x.1 ∧ x.2 = y.2) := by
    rw [Prod.ext_iff]; exact and_congr Iff.rfl eq_comm
  unfold Sm step
  rw [e, one_apply]
  by_cases h1 : y.1 = finRotate t x.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h, h1, h2]

theorem Sm_succ (c : Fin 4) (i : Fin 3) (x y : BX t a l) : Sm c i.succ x y = (1 : Matrix (Fin t) (Fin t) ℝ) x.1 y.1 * Sy a l c i x.2 y.2 := by
  have e : eps c i.succ x = eps (t := 1) c i.succ (0, x.2) := by
    unfold eps
    refine if_congr ?_ rfl rfl
    fin_cases i <;> exact Iff.rfl
  have h : (y = shf t a l i.succ x) ↔ (x.1 = y.1 ∧ ((0, y.2) : BX 1 a l) = shf 1 a l i.succ (0, x.2)) := by
    fin_cases i <;> (simp only [Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩)
    all_goals first
      | exact ⟨h1.symm, rfl, h2⟩
      | exact ⟨h1.symm, h2.2⟩
  unfold Sy Sm
  rw [e, one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : ((0, y.2) : BX 1 a l) = shf 1 a l i.succ (0, x.2) <;> simp [h, h1, h2]

theorem Dc_lap (c : Fin 3) : (Dc c.succ : Matrix (BX t a l) (BX t a l) ℝ) = lap t (Am a l c) := by
  have one : ∀ x y : BX t a l, (1 : Matrix (BX t a l) (BX t a l) ℝ) x y = (1 : Matrix (Fin t) (Fin t) ℝ) x.1 y.1 * (1 : Matrix (Fin a × Fin l × Fin l) (Fin a × Fin l × Fin l) ℝ) x.2 y.2 := fun x y => by
    simp only [one_apply, Prod.ext_iff (x := x) (y := y)]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2]
  have sy1 : ∀ x y : Fin t, (1 : Matrix (Fin t) (Fin t) ℝ) y x = (1 : Matrix (Fin t) (Fin t) ℝ) x y := fun x y => by simp only [one_apply, eq_comm]
  have sy2 : ∀ x y : Fin a × Fin l × Fin l, (1 : Matrix (Fin a × Fin l × Fin l) (Fin a × Fin l × Fin l) ℝ) y x = (1 : Matrix _ _ ℝ) x y := fun x y => by simp only [one_apply, eq_comm]
  ext x y
  unfold Dc lap circ Am
  rw [Fin.sum_univ_succ, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, kroneckerMap_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  congr 1
  · simp only [Matrix.sub_apply, Matrix.smul_apply, transpose_apply, Sm_zero, one, smul_eq_mul, sy2 x.2 y.2]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, transpose_apply, Sm_succ, one, smul_eq_mul, sy1 x.1 y.1]
    ring

theorem circ_one : circ 1 0 = 0 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [circ, step]
  norm_num

theorem Am_low [NeZero a] [NeZero l] (c : Fin 3) (g : Fin a × Fin l × Fin l → ℝ) : 4 / (l : ℝ) ^ 2 * (g ⬝ᵥ g) ≤ g ⬝ᵥ Am a l c *ᵥ g := by
  have h := Dc_low (t := 1) (a := a) (l := l) c fun x => g x.2
  have e1 : (fun x : BX 1 a l => g x.2) ⬝ᵥ (fun x : BX 1 a l => g x.2) = g ⬝ᵥ g := by
    simp only [dotProduct]; rw [Fintype.sum_prod_type]; simp
  have e2 : ∀ x : BX 1 a l, ((Dc c.succ : Matrix (BX 1 a l) (BX 1 a l) ℝ) *ᵥ fun x => g x.2) x = (Am a l c *ᵥ g) x.2 := fun x => by
    rw [Dc_lap]
    unfold lap
    simp only [mulVec, dotProduct, Matrix.add_apply, kroneckerMap_apply, circ_one, Matrix.zero_apply, zero_mul, zero_add]
    rw [Fintype.sum_prod_type]
    have : ∀ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) x.1 i = 1 := fun i => by rw [Subsingleton.elim i x.1, one_apply_eq]
    simp [this]
  have e3 : (fun x : BX 1 a l => g x.2) ⬝ᵥ (Dc c.succ : Matrix (BX 1 a l) (BX 1 a l) ℝ) *ᵥ (fun x => g x.2) = g ⬝ᵥ Am a l c *ᵥ g := by
    rw [show (Dc c.succ : Matrix (BX 1 a l) (BX 1 a l) ℝ) *ᵥ (fun x => g x.2) = fun x => (Am a l c *ᵥ g) x.2 from funext e2]
    simp only [dotProduct]; rw [Fintype.sum_prod_type]; simp
  rwa [e1, e3] at h

theorem Am_herm (c : Fin 3) : (Am a l c).IsHermitian := by
  show (Am a l c)ᴴ = Am a l c
  rw [conjTranspose_eq_transpose_of_trivial]
  unfold Am
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [transpose_sub, transpose_sub, transpose_smul, transpose_one, transpose_transpose, sub_right_comm]

theorem dot_pos {κ : Type*} [Fintype κ] {g : κ → ℝ} (hg : g ≠ 0) : 0 < g ⬝ᵥ g := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨x, Finset.mem_univ x, mul_self_pos.2 hx⟩

theorem Am_pos [NeZero a] [NeZero l] (c : Fin 3) : (Am a l c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Am_herm c) fun g hg => ?_
  rw [star_trivial]
  have hl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast NeZero.pos l
  exact (mul_pos (by positivity) (dot_pos hg)).trans_le (Am_low c g)

/-- **Every eigenvalue of the slice is at least `4/l²`**, whatever the long side `a`. -/
theorem Am_eig [NeZero a] [NeZero l] (c : Fin 3) (i : Fin a × Fin l × Fin l) : 4 / (l : ℝ) ^ 2 ≤ (Am_pos (a := a) (l := l) c).isHermitian.eigenvalues i := by
  set hA := (Am_pos (a := a) (l := l) c).isHermitian
  set v : Fin a × Fin l × Fin l → ℝ := ⇑(hA.eigenvectorBasis i) with hv
  have h1 : Am a l c *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have h2 := Am_low c v
  rw [h1, dotProduct_smul, smul_eq_mul] at h2
  have h3 : v ≠ 0 := fun h => by
    have h4 := hA.eigenvectorBasis.orthonormal.1 i
    have h5 : hA.eigenvectorBasis i = 0 := by ext j; exact congrFun h j
    rw [h5, norm_zero] at h4
    exact zero_ne_one h4
  exact le_of_mul_le_mul_right h2 (dot_pos h3)

/-! ## The limit -/

variable [NeZero t] [NeZero a] [NeZero l]

theorem Dm_pos (c : Fin 4) : (Dm c : Matrix (BX t a l) (BX t a l) ℝ).PosDef := by
  unfold Dm
  refine Fin.cases ?_ (fun c => ?_) c
  · rw [if_pos rfl]; exact Matrix.PosDef.one
  · rw [if_neg (Fin.succ_ne_zero c)]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Dc_herm _) fun g hg => ?_
    rw [star_trivial]
    have hl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast NeZero.pos l
    exact (mul_pos (by positivity) (dot_pos hg)).trans_le (Dc_low c g)

/-- The product of the determinants of the three colours. -/
def detB (t a l : ℕ) : ℝ := ∏ c : Fin 3, (lap t (Am a l c)).det

theorem prod_Dm : ∏ c, (Dm c : Matrix (BX t a l) (BX t a l) ℝ).det = detB t a l := by
  rw [Fin.prod_univ_succ]
  have h0 : (Dm 0 : Matrix (BX t a l) (BX t a l) ℝ) = 1 := if_pos rfl
  rw [h0, det_one, one_mul]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [show (Dm c.succ : Matrix (BX t a l) (BX t a l) ℝ) = Dc c.succ from if_neg (Fin.succ_ne_zero c), Dc_lap]

theorem detB_pos : 0 < detB t a l := Finset.prod_pos fun c _ => det_lap_pos (NeZero.pos t) (Am_pos c)

theorem int_q1 : ∫ h, exp (-(bg t a l).q1 h) = √(2 * π) ^ (Fintype.card (BX t a l) * 16) / detB t a l ^ 2 := by
  have hm := mp_cL (X := BX t a l)
  have h := gauss_blocks (X := BX t a l) (J := Fin 4 × Fin 4) (M := fun j => Dm j.2) fun j => Dm_pos j.2
  have h2 : ∫ y : BX t a l × (Fin 4 × Fin 4) → ℝ, exp (-(1 / 2 * ∑ j : Fin 4 × Fin 4, (fun z => y (z, j)) ⬝ᵥ Dm j.2 *ᵥ fun z => y (z, j))) ∂(volume.map cL) =
      ∫ h : QL (BX t a l), exp (-(1 / 2 * ∑ j : Fin 4 × Fin 4, (fun z => cL h (z, j)) ⬝ᵥ Dm j.2 *ᵥ fun z => cL h (z, j))) := by
    refine integral_map hm.measurable.aemeasurable ?_
    refine Continuous.aestronglyMeasurable ?_
    simp only [dotProduct, mulVec]
    fun_prop
  rw [hm.map_eq, h] at h2
  simp only [q1_blocks]
  rw [← h2]
  have e : ∏ j : Fin 4 × Fin 4, (Dm j.2 : Matrix (BX t a l) (BX t a l) ℝ).det = (detB t a l ^ 2) ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [prod_Dm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have h16 : Fintype.card (Fin 4 × Fin 4) = 16 := rfl
  rw [e, sqrt_sq (sq_nonneg _), h16]

theorem int_q0 : ∫ y, exp (-(bg t a l).q0 y) = √(2 * π) ^ (Fintype.card (BX t a l) * 4) / detB t a l := by
  have hm := mp_cS (X := BX t a l)
  have h := gauss_blocks_sq (X := BX t a l) (J := Fin 4) (M := fun c => Dm c) fun c => Dm_pos c
  have h2 : ∫ y : BX t a l × Fin 4 → ℝ, exp (-(1 / 2 * ∑ x, ∑ c : Fin 4, ((Dm c *ᵥ fun z => y (z, c)) x) ^ 2)) ∂(volume.map cS) =
      ∫ y : QS (BX t a l), exp (-(1 / 2 * ∑ x, ∑ c : Fin 4, ((Dm c *ᵥ fun z => cS y (z, c)) x) ^ 2)) := by
    refine integral_map hm.measurable.aemeasurable ?_
    refine Continuous.aestronglyMeasurable ?_
    simp only [dotProduct, mulVec]
    fun_prop
  rw [hm.map_eq, h] at h2
  simp only [q0_blocks]
  rw [← h2, prod_Dm, Fintype.card_fin]

/-- **The twisted box at weak coupling is one over a determinant.** -/
theorem box_limit : Tendsto (fun β => ((√β) ^ 12 * gam β ^ 3) ^ Fintype.card (BX t a l) * ∫ u, exp (-(β * (bg t a l).act u)) ∂lkHaar (BX t a l)) atTop
    (𝓝 (2 * (√(2 * π) ^ 12) ^ Fintype.card (BX t a l) / detB t a l)) := by
  have hl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast NeZero.pos l
  have h := (bg t a l).weak_limit (m := 4 / (l : ℝ) ^ 2) (by positivity) bg_gapped bg_rigid bg_zeros
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [int_q1, int_q0]
  have hK : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
  have hD := detB_pos (t := t) (a := a) (l := l)
  have hc : Fintype.card (Bool × Bool) = 4 := rfl
  rw [hc]
  set N := Fintype.card (BX t a l)
  have e : √(2 * π) ^ (N * 16) = (√(2 * π) ^ 12) ^ N * √(2 * π) ^ (N * 4) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e]
  have hKN : √(2 * π) ^ (N * 4) ≠ 0 := (pow_pos hK _).ne'
  push_cast
  field_simp
  ring

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.box_limit
