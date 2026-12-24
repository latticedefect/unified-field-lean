import Vendor.Whole.Dec23.RotorGap.Ward

/-!
# The response to a twist, bounded by the cost of a family of functions

The response `resp h h'` of a system of rotors with some spins held fixed to twists about the third axis does not change when the gradient of a function
that vanishes on the fixed sites is added to `h` (`resp_add_grd`), and `resp h (star h)` is at most the mean of the squares of `h`
(`resp_self_le`). For a finite family `f i` of functions that vanish on the fixed sites, put `Q = ∑ i, mid (f i) · grd (star (f i))`.

* `family_bound`: `resp Q (star Q)` is at most `∑_{i, j} resp (mid (f i) grd (f j)) (star …)` plus
  `8 ∑ |T|² + 3 ∑ T(e, e)²`, `T(e, e') = ∑ i, grd (f i) e · star (grd (f i) e')`, times the partition function.

The proof sums `ward_four` over pairs of the family: the leading part is the square `|∑ i, Z i|²`, which is dropped, and each of the
eleven other terms is local in at least one pair of sites.

Why it is here: for a family with many scales the left side grows like the square of the number of scales and the right side like the
number of scales, so the response of an annulus to a rotation of its inner side is small.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang
open Matrix hiding comp
open scoped Matrix.Norms.L2Operator

variable {m k : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-! ## Sums over pairs -/

/-- The sum of a real function over the pairs, with the weights `J / 2`. -/
noncomputable def wS (J : V → V → ℝ) (φ : V → V → ℝ) : ℝ := ∑ x, ∑ y, if x = y then 0 else J x y / 2 * φ x y

/-- The entry of the matrix `N` between the spins at `x` and `y`. -/
noncomputable def ent (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) (x y : V) : ℂ := spin (s x) ⬝ᵥ (N *ᵥ spin (s y))

theorem cur_eq (J : V → V → ℝ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J h N s = ∑ x, ∑ y, if x = y then 0 else ((J x y / 2 : ℝ) : ℂ) * (h x y * ent N s x y) := by
  simp only [cur, bf, ent, smul_mulVec, dotProduct_smul, smul_eq_mul]

variable {J : V → V → ℝ}

theorem wS_mono (hJ : ∀ x y, 0 ≤ J x y) {φ ψ : V → V → ℝ} (h : ∀ x y, φ x y ≤ ψ x y) : wS J φ ≤ wS J ψ := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (h x y) (div_nonneg (hJ x y) two_pos.le)

theorem wS_nonneg (hJ : ∀ x y, 0 ≤ J x y) {φ : V → V → ℝ} (h : ∀ x y, 0 ≤ φ x y) : 0 ≤ wS J φ := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (hJ x y) two_pos.le) (h x y)

theorem wS_add (J : V → V → ℝ) (φ ψ : V → V → ℝ) : wS J (fun x y => φ x y + ψ x y) = wS J φ + wS J ψ := by
  simp only [wS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem wS_mul_left (J : V → V → ℝ) (c : ℝ) (φ : V → V → ℝ) : wS J (fun x y => c * φ x y) = c * wS J φ := by
  simp only [wS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem wS_sum {ι : Type*} (J : V → V → ℝ) (I : Finset ι) (φ : ι → V → V → ℝ) : wS J (fun x y => ∑ i ∈ I, φ i x y) = ∑ i ∈ I, wS J (φ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [wS]
  | insert i I hi ih => simp only [Finset.sum_insert hi]; rw [wS_add, ih]

theorem norm_cur_le (hJ : ∀ x y, 0 ≤ J x y) {h : V → V → ℂ} {N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} {s : V → Rotor m}
    (hN : ∀ x y, ‖ent N s x y‖ ≤ 1) : ‖cur J h N s‖ ≤ wS J fun x y => ‖h x y‖ := by
  rw [cur_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  split_ifs
  · simp
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hJ x y) two_pos.le)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hN x y)) (div_nonneg (hJ x y) two_pos.le)

/-- A double sum of currents times numbers is a current: the numbers are carried into the kernel. -/
theorem sum_cur_mul {ι : Type*} (I : Finset ι) (κ : ι → ι → V → V → ℂ) (G : ι → ι → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (s : V → Rotor m) : ∑ i ∈ I, ∑ j ∈ I, cur J (κ i j) N s * G i j = cur J (fun x y => ∑ i ∈ I, ∑ j ∈ I, κ i j x y * G i j) N s := by
  have e : (fun x y => ∑ i ∈ I, ∑ j ∈ I, κ i j x y * G i j) = ∑ i ∈ I, ∑ j ∈ I, G i j • κ i j := by
    funext x y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, cur_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cur_sum_left]
  exact Finset.sum_congr rfl fun j _ => by rw [cur_smul_left, mul_comm]

/-! ## The matrices are contractions -/

theorem norm_gen_le {i j : Fin (m + 2)} (hij : i ≠ j) : ‖(gen i j : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have e : ∀ l, ((Matrix.toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (gen i j)) v) l = (gen i j *ᵥ v.ofLp) l := fun l => rfl
  have h1 : ∀ l, ‖(gen i j *ᵥ v.ofLp) l‖ ^ 2 = (if l = j then ‖v i‖ ^ 2 else 0) + (if l = i then ‖v j‖ ^ 2 else 0) := by
    intro l
    rw [gen_mulVec]
    by_cases h1 : l = j
    · subst h1; simp [hij.symm]
    · by_cases h2 : l = i
      · subst h2; simp [h1]
      · simp [h1, h2]
  calc ∑ l, ‖(gen i j *ᵥ v.ofLp) l‖ ^ 2 = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ = ∑ l ∈ {i, j}, ‖v l‖ ^ 2 := (Finset.sum_pair (f := fun l => ‖v l‖ ^ 2) hij).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

theorem norm_ac_le {N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hN : ‖N‖ ≤ 1) (hN' : ‖N'‖ ≤ 1) : ‖ac N N'‖ ≤ 1 := by
  have h1 : ‖N * N'‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hN (norm_nonneg _) hN')
  have h2 : ‖N' * N‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hN' (norm_nonneg _) hN)
  rw [ac, norm_smul]
  have h3 := norm_add_le (N * N') (N' * N)
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4]; linarith

theorem norm_mul_le_one {N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hN : ‖N‖ ≤ 1) (hN' : ‖N'‖ ≤ 1) : ‖N * N'‖ ≤ 1 :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hN (norm_nonneg _) hN')

theorem norm_spin_sq (s : Rotor m) : ∑ l, ‖spin s l‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (s : EuclideanSpace ℝ (Fin (m + 2)))
  rw [mem_sphere_zero_iff_norm.1 s.2, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => by rw [spin, Complex.norm_real]

theorem norm_ent_le {N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hN : ‖N‖ ≤ 1) (s : V → Rotor m) (x y : V) : ‖ent N s x y‖ ≤ 1 := by
  have h1 : ∀ t : Rotor m, ‖(WithLp.toLp 2 (spin t) : EuclideanSpace ℂ (Fin (m + 2)))‖ = 1 := fun t => by
    rw [EuclideanSpace.norm_eq]; simp only [norm_spin_sq, Real.sqrt_one]
  have h2 : ent N s x y = inner ℂ (WithLp.toLp 2 (spin (s x)) : EuclideanSpace ℂ (Fin (m + 2))) (WithLp.toLp 2 (N *ᵥ spin (s y))) := by
    rw [ent, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    congr 1
    funext l
    simp [spin]
  rw [h2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h1, one_mul]
  have h3 := Matrix.l2_opNorm_mulVec N (WithLp.toLp 2 (spin (s y)) : EuclideanSpace ℂ (Fin (m + 2)))
  rw [h1, mul_one] at h3
  exact h3.trans hN

/-! ## Reality -/

/-- A matrix with real entries. -/
def IsR (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Prop := ∀ a b, star (N a b) = N a b

theorem isR_gen (i j : Fin (m + 2)) : IsR (gen i j) := fun a b => by
  simp only [gen, Matrix.sub_apply, Matrix.single_apply, star_sub]
  split_ifs <;> simp

theorem isR_gA : IsR (gA : Mat k) := isR_gen 1 2
theorem isR_gB : IsR (gB : Mat k) := isR_gen 2 0
theorem isR_gC : IsR (gC : Mat k) := isR_gen 0 1

theorem IsR.mul {N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : IsR N) (h' : IsR N') : IsR (N * N') := fun a b => by
  simp only [Matrix.mul_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun l _ => by rw [h, h']

theorem IsR.ac {N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : IsR N) (h' : IsR N') : IsR (ac N N') := fun a b => by
  have h1 := h.mul h' a b
  have h2 := h'.mul h a b
  simp only [RotorGap.ac, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_mul', star_add, h1, h2]
  simp

theorem star_ent {N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : IsR N) (s : V → Rotor m) (x y : V) : star (ent N s x y) = ent N s x y := by
  simp only [ent, dotProduct, mulVec, star_sum, star_mul']
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · simp [spin]
  · exact Finset.sum_congr rfl fun b _ => by rw [h]; simp [spin]

theorem star_cur (J : V → V → ℝ) (h : V → V → ℂ) {N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hN : IsR N) (s : V → Rotor m) :
    star (cur J h N s) = cur J (star h) N s := by
  rw [cur_eq, cur_eq, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · rw [star_mul', star_mul', star_ent hN]
    congr 1
    simp

/-! ## The real mean -/

/-- The unnormalised mean of a real function over the spins of `M`, the others held at `p`. -/
noncomputable def mR (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) (F : (V → Rotor m) → ℝ) : ℝ :=
  ∫ s, F (splice M p s) * Real.exp (pairE J (splice M p s)) ∂spins V m

variable (M : Finset V)

theorem mI_ofReal (J : V → V → ℝ) (p : V → Rotor m) (F : (V → Rotor m) → ℝ) : mI J M p (fun s => (F s : ℂ)) = ((mR J M p F : ℝ) : ℂ) := by
  rw [mI, mR, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [wt]; push_cast; ring

theorem integrable_mR (J : V → V → ℝ) (p : V → Rotor m) {F : (V → Rotor m) → ℝ} (hF : Continuous F) :
    Integrable (fun s => F (splice M p s) * Real.exp (pairE J (splice M p s))) (spins V m) :=
  integrable_spinsR ((hF.mul (Real.continuous_exp.comp (continuous_pairE J))).comp (continuous_splice_right M p))

theorem mR_mono (J : V → V → ℝ) (p : V → Rotor m) {F G : (V → Rotor m) → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ∀ s, F s ≤ G s) :
    mR J M p F ≤ mR J M p G :=
  integral_mono (integrable_mR M J p hF) (integrable_mR M J p hG) fun s => mul_le_mul_of_nonneg_right (h _) (Real.exp_nonneg _)

theorem mR_add (J : V → V → ℝ) (p : V → Rotor m) {F G : (V → Rotor m) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    mR J M p (fun s => F s + G s) = mR J M p F + mR J M p G := by
  simp only [mR, add_mul]
  exact integral_add (integrable_mR M J p hF) (integrable_mR M J p hG)

theorem mR_mul_left (J : V → V → ℝ) (p : V → Rotor m) (c : ℝ) (F : (V → Rotor m) → ℝ) : mR J M p (fun s => c * F s) = c * mR J M p F := by
  simp only [mR, mul_assoc]; exact integral_const_mul c _

theorem mR_const (J : V → V → ℝ) (p : V → Rotor m) (c : ℝ) : mR J M p (fun _ => c) = c * mR J M p fun _ => 1 := by
  have := mR_mul_left M J p c fun _ => 1
  simpa using this

theorem mR_sum {ι : Type*} (J : V → V → ℝ) (p : V → Rotor m) (I : Finset ι) {F : ι → (V → Rotor m) → ℝ} (hF : ∀ i ∈ I, Continuous (F i)) :
    mR J M p (fun s => ∑ i ∈ I, F i s) = ∑ i ∈ I, mR J M p (F i) := by
  simp only [mR, Finset.sum_mul]
  exact integral_finset_sum I fun i hi => integrable_mR M J p (hF i hi)

theorem mR_wS (J J' : V → V → ℝ) (p : V → Rotor m) {F : V → V → (V → Rotor m) → ℝ} (hF : ∀ x y, Continuous (F x y)) :
    mR J M p (fun s => wS J' fun x y => F x y s) = wS J' fun x y => mR J M p (F x y) := by
  simp only [wS]
  have hc : ∀ x y, Continuous fun s => if x = y then 0 else J' x y / 2 * F x y s := fun x y => by
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (hF x y)
  rw [mR_sum M J p _ fun x _ => continuous_finset_sum _ fun y _ => hc x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mR_sum M J p _ fun y _ => hc x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [mR_const, zero_mul]
  · exact mR_mul_left M J p _ _

theorem mR_one_pos (J : V → V → ℝ) (p : V → Rotor m) : 0 < mR J M p fun _ => 1 := by
  simp only [mR, one_mul]
  have hc : Continuous fun s => Real.exp (pairE J (splice M p s)) :=
    (Real.continuous_exp.comp (continuous_pairE J)).comp (continuous_splice_right M p)
  refine (integral_pos_iff_support_of_nonneg (fun s => Real.exp_nonneg _) (integrable_spinsR hc)).2 ?_
  have : Function.support (fun s => Real.exp (pairE J (splice M p s))) = Set.univ := Set.eq_univ_of_forall fun s => (Real.exp_pos _).ne'
  rw [this, measure_univ]; exact one_pos

theorem norm_mI_le (J : V → V → ℝ) (p : V → Rotor m) {F : (V → Rotor m) → ℂ} {c : ℝ} (h : ∀ s, ‖F s‖ ≤ c) :
    ‖mI J M p F‖ ≤ c * mR J M p fun _ => 1 := by
  rw [mI, mR, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun s => ?_)
  · simpa using (integrable_mR M J p (F := fun _ => (1 : ℝ)) continuous_const).const_mul c
  · rw [norm_mul, wt, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
    exact mul_le_mul_of_nonneg_right (h _) (Real.exp_nonneg _)

theorem mI_re (J : V → V → ℝ) (p : V → Rotor m) {F : (V → Rotor m) → ℂ} (hF : Continuous F) :
    (mI J M p F).re = mR J M p fun s => (F s).re := by
  have h := (integral_re (𝕜 := ℂ) (integrable_mI J M p hF)).symm
  simp only [RCLike.re_eq_complex_re] at h
  rw [mI, h, mR]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [wt, Complex.re_mul_ofReal]

/-! ## The currents of gradients -/

theorem star_grd (f : V → ℂ) : star (grd f) = grd (star f) := by funext x y; simp [grd]

theorem star_mid (f : V → ℂ) : star (mid f) = mid (star f) := by funext x y; simp [mid]

theorem mul_star_eq (h : V → V → ℂ) (x y : V) : (h * star h) x y = ((‖h x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Pi.mul_apply, Pi.mul_apply, Pi.star_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem wS_norm_mul_star (J : V → V → ℝ) (h : V → V → ℂ) : (wS J fun x y => ‖(h * star h) x y‖) = wS J fun x y => ‖h x y‖ ^ 2 := by
  congr 1; funext x y
  rw [mul_star_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **The mean square of the current of a gradient** is at most the sum of the squares of the gradient. -/
theorem mean_sq_grd_le (hJ : ∀ x y, 0 ≤ J x y) {i j : Fin (m + 2)} (hij : i ≠ j) {f : V → ℂ} (hf : ∀ v ∉ M, f v = 0) (p : V → Rotor m) :
    mR J M p (fun s => ‖cur J (grd f) (gen i j) s‖ ^ 2) ≤ (wS J fun x y => ‖grd f x y‖ ^ 2) * mR J M p fun _ => 1 := by
  have h := ward J hf (dirDer_cur J hij f (star (grd f)) (gen i j)) p
  simp only [sub_self, cur_zero_right, sub_zero] at h
  have h1 : ∀ s : V → Rotor m, cur J (grd f) (gen i j) s * cur J (star (grd f)) (gen i j) s = ((‖cur J (grd f) (gen i j) s‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    rw [← star_cur J _ (isR_gen i j), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mI_add J M p (by fun_prop) (by fun_prop)] at h
  have h2 : mI J M p (fun s => cur J (grd f) (gen i j) s * cur J (star (grd f)) (gen i j) s)
      = ((mR J M p (fun s => ‖cur J (grd f) (gen i j) s‖ ^ 2) : ℝ) : ℂ) := by
    rw [← mI_ofReal, funext h1]
  rw [h2] at h
  have h3 := norm_mI_le M J p (F := cur J (grd f * star (grd f)) (ac (gen i j) (gen i j))) fun s =>
    norm_cur_le hJ (norm_ent_le (norm_ac_le (norm_gen_le hij) (norm_gen_le hij)) s)
  rw [wS_norm_mul_star] at h3
  refine le_trans (le_trans (le_abs_self _) (le_of_eq ?_)) h3
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_real, Real.norm_eq_abs]

/-! ## The response -/

section Resp

variable (J) (p : V → Rotor (k + 1))

theorem resp_comm (h h' : V → V → ℂ) : resp J M p h h' = resp J M p h' h := by
  simp only [resp, mul_comm]

theorem resp_add_left (h₁ h₂ h' : V → V → ℂ) : resp J M p (h₁ + h₂) h' = resp J M p h₁ h' + resp J M p h₂ h' := by
  rw [resp, resp, resp, ← neg_add, ← mI_add J M p (by fun_prop) (by fun_prop)]
  congr 2; funext s
  rw [cur_add_left, add_mul, add_mul, cur_add_left]; ring

theorem resp_smul_left (c : ℂ) (h h' : V → V → ℂ) : resp J M p (c • h) h' = c * resp J M p h h' := by
  rw [resp, resp, mul_neg, ← mI_smul]
  congr 2; funext s
  rw [cur_smul_left, smul_mul_assoc, cur_smul_left]; ring

theorem resp_neg_left (h h' : V → V → ℂ) : resp J M p (-h) h' = -resp J M p h h' := by
  rw [show -h = (-1 : ℂ) • h by simp, resp_smul_left]; ring

theorem resp_sum_left {ι : Type*} (I : Finset ι) (h : ι → V → V → ℂ) (h' : V → V → ℂ) :
    resp J M p (∑ i ∈ I, h i) h' = ∑ i ∈ I, resp J M p (h i) h' := by
  classical
  induction I using Finset.induction_on with
  | empty => have := resp_smul_left J M p 0 0 h'; simpa using this
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, resp_add_left, ih]

theorem resp_sum_right {ι : Type*} (I : Finset ι) (h : V → V → ℂ) (h' : ι → V → V → ℂ) :
    resp J M p h (∑ i ∈ I, h' i) = ∑ i ∈ I, resp J M p h (h' i) := by
  rw [resp_comm, resp_sum_left]; exact Finset.sum_congr rfl fun i _ => resp_comm J M p _ _

theorem resp_grd {f : V → ℂ} (hf : ∀ v ∉ M, f v = 0) (h : V → V → ℂ) : resp J M p (grd f) h = 0 := by
  have h1 := ward J hf (dirDer_cur J ne01 f h (gC : Mat k)) p
  have gc : (gen 0 1 : Mat k) = gC := rfl
  simp only [gc, comm_self, cur_zero_right, sub_zero, ac_self] at h1
  rw [resp, h1, neg_zero]

/-- A gradient of a function that vanishes on the fixed sites does not change the response. -/
theorem resp_add_grd {f : V → ℂ} (hf : ∀ v ∉ M, f v = 0) (h h' : V → V → ℂ) : resp J M p (h + grd f) h' = resp J M p h h' := by
  rw [resp_add_left, resp_grd J M p hf, add_zero]

variable {J}

theorem norm_gC_le : ‖(gC : Mat k)‖ ≤ 1 := norm_gen_le ne01
theorem norm_gA_le : ‖(gA : Mat k)‖ ≤ 1 := norm_gen_le ne12
theorem norm_gB_le : ‖(gB : Mat k)‖ ≤ 1 := norm_gen_le ne20

theorem resp_self_eq (h : V → V → ℂ) : (resp J M p h (star h)).re
    = -mR J M p (fun s => ‖cur J h gC s‖ ^ 2) - (mI J M p (cur J (h * star h) (gC * gC))).re := by
  rw [resp, mI_add J M p (by fun_prop) (by fun_prop)]
  have h1 : ∀ s, cur J h gC s * cur J (star h) gC s = ((‖cur J h (gC : Mat k) s‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    rw [← star_cur J _ isR_gC, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [funext h1, mI_ofReal, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  ring

theorem abs_mI_cur_le (hJ : ∀ x y, 0 ≤ J x y) (h : V → V → ℂ) {N : Mat k} (hN : ‖N‖ ≤ 1) :
    ‖mI J M p (cur J h N)‖ ≤ (wS J fun x y => ‖h x y‖) * mR J M p fun _ => 1 :=
  norm_mI_le M J p fun s => norm_cur_le hJ (norm_ent_le hN s)

/-- **The response of a twist to itself** is at most the sum of the squares of the twist. -/
theorem resp_self_le (hJ : ∀ x y, 0 ≤ J x y) (h : V → V → ℂ) :
    (resp J M p h (star h)).re ≤ (wS J fun x y => ‖h x y‖ ^ 2) * mR J M p fun _ => 1 := by
  rw [resp_self_eq]
  have h1 := abs_mI_cur_le M p hJ (h * star h) (norm_mul_le_one norm_gC_le (norm_gC_le (k := k)))
  rw [wS_norm_mul_star] at h1
  have h2 := (abs_le.1 (Complex.abs_re_le_norm (mI J M p (cur J (h * star h) (gC * gC : Mat k))))).1
  have h3 : 0 ≤ mR J M p (fun s => ‖cur J h (gC : Mat k) s‖ ^ 2) :=
    integral_nonneg fun s => mul_nonneg (by positivity) (Real.exp_nonneg _)
  linarith

end Resp

/-! ## The family -/

section Family

variable {ι : Type*} (I : Finset ι) (f : ι → V → ℂ)

/-- The commutator form of the family. -/
noncomputable def Qf : V → V → ℂ := ∑ i ∈ I, mid (f i) * grd (star (f i))

/-- The matrix of the gradients of the family between the pairs `(x, y)` and `(z, w)`. -/
noncomputable def Tf (x y : V) : V → V → ℂ := fun z w => ∑ i ∈ I, grd (f i) x y * star (grd (f i) z w)

theorem star_Qf : star (Qf I f) = ∑ j ∈ I, mid (star (f j)) * grd (f j) := by
  rw [Qf, star_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [star_mul', star_mid, star_grd, star_star]

theorem grd_mul (f g : V → ℂ) : grd (f * g) = mid f * grd g + mid g * grd f := by
  funext x y; simp only [grd, mid, Pi.mul_apply, Pi.add_apply]; ring

variable (J) (p : V → Rotor (k + 1))

/-- Exchanging the two functions of a cross term. -/
theorem resp_exchange {a b : V → ℂ} (ha : ∀ v ∉ M, a v = 0) :
    resp J M p (mid a * grd b) (star (mid a * grd b)) = resp J M p (mid b * grd a) (star (mid b * grd a)) := by
  have h0 : ∀ v ∉ M, (a * b) v = 0 := fun v hv => by rw [Pi.mul_apply, ha v hv, zero_mul]
  have h0' : ∀ v ∉ M, (star a * star b) v = 0 := fun v hv => by rw [Pi.mul_apply, Pi.star_apply, ha v hv, star_zero, zero_mul]
  have e1 : mid a * grd b = -(mid b * grd a) + grd (a * b) := by rw [grd_mul]; ring
  have e2 : star (mid a * grd b) = -star (mid b * grd a) + grd (star a * star b) := by
    rw [star_mul', star_mul', star_mid, star_mid, star_grd, star_grd, grd_mul]; ring
  rw [e2, e1, resp_add_grd J M p h0, resp_comm, resp_add_grd J M p h0', resp_neg_left, resp_comm, resp_neg_left, neg_neg]

/-- `ward_four` summed over the pairs of the family. -/
theorem sum_quart (hf : ∀ i, ∀ v ∉ M, f i v = 0) :
    ∑ i ∈ I, ∑ j ∈ I, mI J M p (quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)))
      = -resp J M p (Qf I f) (star (Qf I f)) + ∑ i ∈ I, ∑ j ∈ I, resp J M p (mid (f i) * grd (f j)) (star (mid (f i) * grd (f j))) := by
  have hs : ∀ i, ∀ v ∉ M, (star (f i)) v = 0 := fun i v hv => by rw [Pi.star_apply, hf i v hv, star_zero]
  have h : ∀ i j, mI J M p (quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)))
      = -resp J M p (mid (f i) * grd (star (f i))) (mid (star (f j)) * grd (f j))
        + resp J M p (mid (f i) * grd (f j)) (star (mid (f i) * grd (f j))) := by
    intro i j
    have h1 := ward_four J M p (hf i) (hs i) (hs j) (hf j)
    rw [star_grd, star_grd, h1]
    have h0 : ∀ v ∉ M, (star (f i) * star (f j)) v = 0 := fun v hv => by rw [Pi.mul_apply, hs i v hv, zero_mul]
    have e2 : mid (star (f j)) * grd (star (f i)) = -star (mid (f i) * grd (f j)) + grd (star (f i) * star (f j)) := by
      rw [star_mul', star_mid, star_grd, grd_mul]; ring
    rw [e2, resp_comm J M p (mid (f i) * grd (f j)), resp_add_grd J M p h0, resp_neg_left, resp_comm J M p (star _)]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 2
  rw [star_Qf, Qf, resp_sum_left]
  exact Finset.sum_congr rfl fun i _ => (resp_sum_right J M p I _ _).symm

variable {J}

/-- The bound of the local terms of `quart` at one configuration. -/
noncomputable def locB (J : V → V → ℝ) (s : V → Rotor (k + 1)) : ℝ :=
  wS J fun x y => 3 * ‖cur J (Tf I f x y) gA s‖ ^ 2 + 3 * ‖cur J (Tf I f x y) gB s‖ ^ 2
    + (3 * ‖Tf I f x y x y‖ ^ 2 + 2 * wS J fun z w => ‖Tf I f x y z w‖ ^ 2)

theorem cur_Tf (N : Mat k) (hN : IsR N) (s : V → Rotor (k + 1)) (x y : V) :
    cur J (Tf I f x y) N s = ∑ i ∈ I, grd (f i) x y * star (cur J (grd (f i)) N s) := by
  have e : Tf I f x y = ∑ i ∈ I, grd (f i) x y • star (grd (f i)) := by
    funext z w; simp [Tf, Finset.sum_apply]
  rw [e, cur_sum_left]
  exact Finset.sum_congr rfl fun i _ => by rw [cur_smul_left, star_cur J _ hN]

theorem quart_lower (hJ : ∀ x y, 0 ≤ J x y) (s : V → Rotor (k + 1)) :
    -locB I f J s ≤ (∑ i ∈ I, ∑ j ∈ I, quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)) s).re := by
  let u : ι → V → V → ℂ := fun i => grd (f i)
  let A : ι → ℂ := fun i => cur J (u i) gA s
  let B : ι → ℂ := fun i => cur J (u i) gB s
  let H : ι → ℂ := fun i => cur J (u i * star (u i)) (ac gA gB) s
  have nA := norm_gA_le (k := k)
  have nB := norm_gB_le (k := k)
  have nAB := norm_ac_le nA nB
  have hA' : ∀ i, cur J (star (u i)) gA s = star (A i) := fun i => (star_cur J _ isR_gA s).symm
  have hB' : ∀ i, cur J (star (u i)) gB s = star (B i) := fun i => (star_cur J _ isR_gB s).symm
  -- the eleven local terms, summed over the pairs of the family
  let YA : V → V → ℂ := fun x y => cur J (Tf I f x y) gA s
  let YB : V → V → ℂ := fun x y => cur J (Tf I f x y) gB s
  let τ : V → V → ℂ := fun x y => Tf I f x y x y
  have hYA : ∀ x y, ∑ i ∈ I, u i x y * star (A i) = YA x y := fun x y => (cur_Tf I f gA isR_gA s x y).symm
  have hYB : ∀ x y, ∑ i ∈ I, u i x y * star (B i) = YB x y := fun x y => (cur_Tf I f gB isR_gB s x y).symm
  have hYA' : ∀ x y, ∑ i ∈ I, star (u i x y) * A i = star (YA x y) := fun x y => by
    rw [← hYA, star_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star]
  have hYB' : ∀ x y, ∑ i ∈ I, star (u i x y) * B i = star (YB x y) := fun x y => by
    rw [← hYB, star_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star]
  have hτ : ∀ x y, ∑ i ∈ I, u i x y * star (u i x y) = τ x y := fun x y => rfl
  have bound : ∀ (κ : ι → ι → V → V → ℂ) (G : ι → ι → ℂ) (N : Mat k) (φ : V → V → ℝ), ‖N‖ ≤ 1 →
      (∀ x y, ‖∑ i ∈ I, ∑ j ∈ I, κ i j x y * G i j‖ ≤ φ x y) → ‖∑ i ∈ I, ∑ j ∈ I, cur J (κ i j) N s * G i j‖ ≤ wS J φ := by
    intro κ G N φ hN hφ
    rw [sum_cur_mul]
    exact (norm_cur_le hJ (norm_ent_le hN s)).trans (wS_mono hJ hφ)
  have pr : ∀ (κ : ι → ι → ℂ) (a b : ι → ℂ) (ca cb : ℂ), ∑ i ∈ I, a i = ca → ∑ j ∈ I, b j = cb → (∀ i j, κ i j = a i * b j) →
      ‖∑ i ∈ I, ∑ j ∈ I, κ i j‖ = ‖ca‖ * ‖cb‖ := by
    intro κ a b ca cb ha hb h
    simp only [h]
    rw [← Finset.sum_mul_sum, ha, hb, norm_mul]
  have b1 := bound (fun i j => u i * star (u j)) (fun i j => star (B i) * B j) (gA * gA) (fun x y => ‖YB x y‖ * ‖star (YB x y)‖)
    (norm_mul_le_one nA nA) fun x y => (pr _ (fun i => u i x y * star (B i)) (fun j => star (u j x y) * B j) _ _ (hYB x y) (hYB' x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have b2 := bound (fun i j => u i * u j) (fun i j => star (B i) * star (A j)) (ac gA gB) (fun x y => ‖YB x y‖ * ‖YA x y‖)
    nAB fun x y => (pr _ (fun i => u i x y * star (B i)) (fun j => u j x y * star (A j)) _ _ (hYB x y) (hYA x y)
      fun i j => by simp only [Pi.mul_apply]; ring).le
  have b3 := bound (fun i j => star (u i) * star (u j)) (fun i j => A i * B j) (ac gA gB) (fun x y => ‖star (YA x y)‖ * ‖star (YB x y)‖)
    nAB fun x y => (pr _ (fun i => star (u i x y) * A i) (fun j => star (u j x y) * B j) _ _ (hYA' x y) (hYB' x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have b4 := bound (fun i j => star (u i) * u j) (fun i j => A i * star (A j)) (gB * gB) (fun x y => ‖star (YA x y)‖ * ‖YA x y‖)
    (norm_mul_le_one nB nB) fun x y => (pr _ (fun i => star (u i x y) * A i) (fun j => u j x y * star (A j)) _ _ (hYA' x y) (hYA x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have hT' : ∀ x y z w, ∑ j ∈ I, star (u j x y) * u j z w = star (Tf I f x y z w) := fun x y z w => by
    rw [Tf, star_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star]
  have b5 := bound (fun i j => u i * star (u j)) (fun i j => cur J (star (u i) * u j) (gB * gB) s) (gA * gA)
    (fun x y => wS J fun z w => ‖Tf I f x y z w‖ ^ 2) (norm_mul_le_one nA nA) fun x y => by
      have h := bound (fun i j => star (u i) * u j) (fun i j => (u i * star (u j)) x y) (gB * gB) (fun z w => ‖Tf I f x y z w‖ ^ 2)
        (norm_mul_le_one nB nB) fun z w => (by
          rw [pr _ (fun i => u i x y * star (u i z w)) (fun j => star (u j x y) * u j z w) (Tf I f x y z w) _ rfl (hT' x y z w)
            fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring, norm_star, sq])
      simpa only [mul_comm] using h
  have b6 := bound (fun i j => u i * u j) (fun i j => cur J (star (u i) * star (u j)) (ac gA gB) s) (ac gA gB)
    (fun x y => wS J fun z w => ‖Tf I f x y z w‖ ^ 2) nAB fun x y => by
      have h := bound (fun i j => star (u i) * star (u j)) (fun i j => (u i * u j) x y) (ac gA gB) (fun z w => ‖Tf I f x y z w‖ ^ 2)
        nAB fun z w => (by
          rw [pr _ (fun i => u i x y * star (u i z w)) (fun j => u j x y * star (u j z w)) (Tf I f x y z w) (Tf I f x y z w) rfl rfl
            fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring, sq])
      have e : ∀ i j, (u i * u j) x y * cur J (star (u i) * star (u j)) (ac gA gB) s = cur J (star (u i) * star (u j)) (ac gA gB) s * (u i * u j) x y :=
        fun i j => mul_comm _ _
      simp only [e]; exact h
  have hτ' : ∀ x y, ∑ i ∈ I, star (u i x y) * u i x y = τ x y := fun x y => by
    rw [← hτ]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have b7 := bound (fun i j => u i * (star (u i) * star (u j))) (fun _ j => B j) (ac gA (ac gA gB)) (fun x y => ‖τ x y‖ * ‖star (YB x y)‖)
    (norm_ac_le nA nAB) fun x y => (pr _ (fun i => u i x y * star (u i x y)) (fun j => star (u j x y) * B j) _ _ (hτ x y) (hYB' x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have b8 := bound (fun i j => u i * (star (u i) * u j)) (fun _ j => star (A j)) (ac gA (gB * gB)) (fun x y => ‖τ x y‖ * ‖YA x y‖)
    (norm_ac_le nA (norm_mul_le_one nB nB)) fun x y => (pr _ (fun i => u i x y * star (u i x y)) (fun j => u j x y * star (A j)) _ _ (hτ x y) (hYA x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have b9 := bound (fun i j => u i * (star (u j) * u j)) (fun i _ => star (B i)) (ac gA (ac gA gB)) (fun x y => ‖YB x y‖ * ‖τ x y‖)
    (norm_ac_le nA nAB) fun x y => (pr _ (fun i => u i x y * star (B i)) (fun j => star (u j x y) * u j x y) _ _ (hYB x y) (hτ' x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have b10 := bound (fun i j => star (u i) * star (u j) * u j) (fun i _ => A i) (ac gA (gB * gB)) (fun x y => ‖star (YA x y)‖ * ‖τ x y‖)
    (norm_ac_le nA (norm_mul_le_one nB nB)) fun x y => (pr _ (fun i => star (u i x y) * A i) (fun j => star (u j x y) * u j x y) _ _ (hYA' x y) (hτ' x y)
      fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  have b11 := bound (fun i j => u i * (star (u i) * star (u j) * u j)) (fun _ _ => 1) (ac gA (ac gA (gB * gB))) (fun x y => ‖τ x y‖ * ‖τ x y‖)
    (norm_ac_le nA (norm_ac_le nA (norm_mul_le_one nB nB))) fun x y => (pr _ (fun i => u i x y * star (u i x y)) (fun j => star (u j x y) * u j x y) _ _
      (hτ x y) (hτ' x y) fun i j => by simp only [Pi.mul_apply, Pi.star_apply]; ring).le
  simp only [norm_star] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  -- the square
  let Z : ι → ℂ := fun i => A i * star (B i) + H i
  have hH : ∀ j, cur J (star (u j) * u j) (ac gA gB) s = star (H j) := fun j => by
    simp only [H]; rw [star_cur J _ (isR_gA.ac isR_gB), star_mul', star_star]
  have hsq : ∑ i ∈ I, ∑ j ∈ I, Z i * star (Z j) = ((‖∑ i ∈ I, Z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_mul_sum, ← star_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : ∑ i ∈ I, ∑ j ∈ I, quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)) s
      = ∑ i ∈ I, ∑ j ∈ I, Z i * star (Z j)
        + (∑ i ∈ I, ∑ j ∈ I, cur J (u i * star (u j)) (gA * gA) s * (star (B i) * B j)
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * u j) (ac gA gB) s * (star (B i) * star (A j))
          + ∑ i ∈ I, ∑ j ∈ I, cur J (star (u i) * star (u j)) (ac gA gB) s * (A i * B j)
          + ∑ i ∈ I, ∑ j ∈ I, cur J (star (u i) * u j) (gB * gB) s * (A i * star (A j))
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * star (u j)) (gA * gA) s * cur J (star (u i) * u j) (gB * gB) s
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * u j) (ac gA gB) s * cur J (star (u i) * star (u j)) (ac gA gB) s
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * (star (u i) * star (u j))) (ac gA (ac gA gB)) s * B j
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * (star (u i) * u j)) (ac gA (gB * gB)) s * star (A j)
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * (star (u j) * u j)) (ac gA (ac gA gB)) s * star (B i)
          + ∑ i ∈ I, ∑ j ∈ I, cur J (star (u i) * star (u j) * u j) (ac gA (gB * gB)) s * A i
          + ∑ i ∈ I, ∑ j ∈ I, cur J (u i * (star (u i) * star (u j) * u j)) (ac gA (ac gA (gB * gB))) s * 1) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : quart J (u i) (star (u i)) (star (u j)) (u j) s = quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)) s := rfl
    rw [← e]
    simp only [quart, hA', hB', hH, Z, star_add, star_mul', star_star]
    ring
  have hR := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le b1 b2) b3) b4) b5) b6) b7) b8) b9) b10) b11
  have hloc : wS J (fun x y => ‖YB x y‖ * ‖YB x y‖) + wS J (fun x y => ‖YB x y‖ * ‖YA x y‖) + wS J (fun x y => ‖YA x y‖ * ‖YB x y‖)
      + wS J (fun x y => ‖YA x y‖ * ‖YA x y‖) + wS J (fun x y => wS J fun z w => ‖Tf I f x y z w‖ ^ 2)
      + wS J (fun x y => wS J fun z w => ‖Tf I f x y z w‖ ^ 2) + wS J (fun x y => ‖τ x y‖ * ‖YB x y‖) + wS J (fun x y => ‖τ x y‖ * ‖YA x y‖)
      + wS J (fun x y => ‖YB x y‖ * ‖τ x y‖) + wS J (fun x y => ‖YA x y‖ * ‖τ x y‖) + wS J (fun x y => ‖τ x y‖ * ‖τ x y‖) ≤ locB I f J s := by
    simp only [← wS_add]
    refine wS_mono hJ fun x y => ?_
    have e1 : ‖cur J (Tf I f x y) gA s‖ = ‖YA x y‖ := rfl
    have e2 : ‖cur J (Tf I f x y) gB s‖ = ‖YB x y‖ := rfl
    have e3 : ‖Tf I f x y x y‖ = ‖τ x y‖ := rfl
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (‖YA x y‖ - ‖YB x y‖), sq_nonneg (‖YA x y‖ - ‖τ x y‖), sq_nonneg (‖YB x y‖ - ‖τ x y‖)]
  have hre := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hR.trans hloc))
  rw [key, hsq, Complex.add_re, Complex.ofReal_re]
  have : 0 ≤ ‖∑ i ∈ I, Z i‖ ^ 2 := by positivity
  linarith

/-- The cost of the family: the local terms. -/
noncomputable def costT (J : V → V → ℝ) : ℝ := wS J fun x y => 8 * (wS J fun z w => ‖Tf I f x y z w‖ ^ 2) + 3 * ‖Tf I f x y x y‖ ^ 2

theorem Tf_eq_grd (x y : V) : Tf I f x y = grd (∑ i ∈ I, grd (f i) x y • star (f i)) := by
  funext z w
  simp only [Tf, grd, Finset.sum_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, ← Finset.sum_sub_distrib, star_sub, mul_sub]

theorem mR_locB (hJ : ∀ x y, 0 ≤ J x y) (hf : ∀ i, ∀ v ∉ M, f i v = 0) (p : V → Rotor (k + 1)) :
    mR J M p (locB I f J) ≤ costT I f J * mR J M p fun _ => 1 := by
  set Z := mR J M p fun _ => 1 with hZ
  have hF : ∀ x y, ∀ v ∉ M, (∑ i ∈ I, grd (f i) x y • star (f i)) v = 0 := fun x y v hv => by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [Pi.smul_apply, Pi.star_apply, hf i v hv, star_zero, smul_zero]
  have hA : ∀ x y, mR J M p (fun s => ‖cur J (Tf I f x y) gA s‖ ^ 2) ≤ (wS J fun z w => ‖Tf I f x y z w‖ ^ 2) * Z := fun x y => by
    have h := mean_sq_grd_le M hJ (ne12 (k := k)) (hF x y) p
    rw [← Tf_eq_grd] at h; exact h
  have hB : ∀ x y, mR J M p (fun s => ‖cur J (Tf I f x y) gB s‖ ^ 2) ≤ (wS J fun z w => ‖Tf I f x y z w‖ ^ 2) * Z := fun x y => by
    have h := mean_sq_grd_le M hJ (ne20 (k := k)) (hF x y) p
    rw [← Tf_eq_grd] at h; exact h
  have cA : ∀ x y, Continuous fun s : V → Rotor (k + 1) => 3 * ‖cur J (Tf I f x y) gA s‖ ^ 2 := fun x y => by fun_prop
  have cB : ∀ x y, Continuous fun s : V → Rotor (k + 1) => 3 * ‖cur J (Tf I f x y) gB s‖ ^ 2 := fun x y => by fun_prop
  unfold locB
  refine (le_of_eq (mR_wS (F := fun x y s => 3 * ‖cur J (Tf I f x y) gA s‖ ^ 2 + 3 * ‖cur J (Tf I f x y) gB s‖ ^ 2
    + (3 * ‖Tf I f x y x y‖ ^ 2 + 2 * wS J fun z w => ‖Tf I f x y z w‖ ^ 2)) M J J p
    fun x y => ((cA x y).add (cB x y)).add continuous_const)).trans ?_
  rw [costT, mul_comm, ← wS_mul_left]
  refine wS_mono hJ fun x y => ?_
  have e1 := mR_add M J p ((cA x y).add (cB x y)) (continuous_const (y := 3 * ‖Tf I f x y x y‖ ^ 2 + 2 * wS J fun z w => ‖Tf I f x y z w‖ ^ 2))
  have e2 := mR_add M J p (cA x y) (cB x y)
  have e3 := mR_const M J p (3 * ‖Tf I f x y x y‖ ^ 2 + 2 * wS J fun z w => ‖Tf I f x y z w‖ ^ 2)
  have e4 := mR_mul_left M J p 3 fun s => ‖cur J (Tf I f x y) gA s‖ ^ 2
  have e5 := mR_mul_left M J p 3 fun s => ‖cur J (Tf I f x y) gB s‖ ^ 2
  refine (le_of_eq e1).trans ?_
  have hA' := hA x y
  have hB' := hB x y
  rw [e3, ← hZ]
  have e6 : mR J M p (fun s => 3 * ‖cur J (Tf I f x y) gA s‖ ^ 2 + 3 * ‖cur J (Tf I f x y) gB s‖ ^ 2)
      ≤ 6 * ((wS J fun z w => ‖Tf I f x y z w‖ ^ 2) * Z) := by
    refine (le_of_eq e2).trans ?_
    rw [e4, e5]; linarith
  calc _ ≤ 6 * ((wS J fun z w => ‖Tf I f x y z w‖ ^ 2) * Z) + (3 * ‖Tf I f x y x y‖ ^ 2 + 2 * wS J fun z w => ‖Tf I f x y z w‖ ^ 2) * Z :=
        add_le_add e6 le_rfl
    _ = _ := by ring

/-- **The response to the commutator form of a family** is at most the cost of the family. -/
theorem family_bound (hJ : ∀ x y, 0 ≤ J x y) (hf : ∀ i, ∀ v ∉ M, f i v = 0) (p : V → Rotor (k + 1)) {c : ι → ι → ℝ}
    (hc : ∀ i ∈ I, ∀ j ∈ I, (resp J M p (mid (f i) * grd (f j)) (star (mid (f i) * grd (f j)))).re ≤ c i j * mR J M p fun _ => 1) :
    (resp J M p (Qf I f) (star (Qf I f))).re ≤ (∑ i ∈ I, ∑ j ∈ I, c i j + costT I f J) * mR J M p fun _ => 1 := by
  have h := congrArg Complex.re (sum_quart J M I f p hf)
  have hq : ∀ i j, Continuous (quart (k := k) J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j))) := fun i j => continuous_quart J _ _ _ _
  have h1 : ∑ i ∈ I, ∑ j ∈ I, mI J M p (quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)))
      = mI J M p fun s => ∑ i ∈ I, ∑ j ∈ I, quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)) s := by
    rw [mI_sum J M p I fun i _ => continuous_finset_sum _ fun j _ => hq i j]
    exact Finset.sum_congr rfl fun i _ => (mI_sum J M p I fun j _ => hq i j).symm
  have hcont : Continuous fun s : V → Rotor (k + 1) => ∑ i ∈ I, ∑ j ∈ I, quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)) s :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => hq i j
  have hlocc : Continuous (locB (k := k) I f J) := by
    unfold locB wS
    refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
    split_ifs
    · exact continuous_const
    · fun_prop
  rw [h1, mI_re M J p hcont, Complex.add_re, Complex.neg_re, Complex.re_sum] at h
  have h2 : -(costT I f J * mR J M p fun _ => 1) ≤ mR J M p fun s => (∑ i ∈ I, ∑ j ∈ I, quart J (grd (f i)) (star (grd (f i))) (star (grd (f j))) (grd (f j)) s).re := by
    have h3 := mR_mono M J p (F := fun s => (-1) * locB I f J s) (continuous_const.mul hlocc) (Complex.continuous_re.comp hcont)
      fun s => by have := quart_lower I f hJ s; simp only [Function.comp]; linarith
    rw [mR_mul_left] at h3
    have h4 := mR_locB M I f hJ hf p
    refine le_trans ?_ h3
    linarith
  have h5 : ∑ i ∈ I, (∑ j ∈ I, resp J M p (mid (f i) * grd (f j)) (star (mid (f i) * grd (f j)))).re
      ≤ (∑ i ∈ I, ∑ j ∈ I, c i j) * mR J M p fun _ => 1 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Complex.re_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => hc i hi j hj
  rw [add_mul]
  linarith

end Family

end RH.RotorGap
