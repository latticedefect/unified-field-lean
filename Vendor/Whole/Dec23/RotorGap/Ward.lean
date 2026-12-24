import Vendor.Whole.Dec23.RotorGap.Splice

/-!
# The fourth-order Ward identity of rotors with three components or more

For a kernel `h x y` on pairs of sites and a matrix `N`, `cur J h N s = ½ ∑_{x ≠ y} J x y h x y (s x · N s y)` is a current of the
rotors. `gA`, `gB`, `gC` are the generators of the rotations in the planes of the coordinates `(1, 2)`, `(2, 0)`, `(0, 1)`:
`[gA, gB] = gC` and `[gA, gC] = -gB`. For a function `f` on the sites, `grd f x y = f y - f x` and `mid f x y = (f x + f y) / 2`.

* `dirDer_cur`: the derivative of `cur J h N` along the rotations of speed `f` with generator `g` is
  `cur (grd f · h) ½{g, N} - cur (mid f · h) [g, N]`.
* `ward`: the integral of the derivative of a function plus the function times `cur (grd f) g` vanishes, for `f = 0` off `M`.
* `ward_four`: for `f₁, …, f₄` zero off `M`, the fourth-order mean `quart` of the four gradients along `gA, gB, gA, gB` equals
  `- resp (mid f₁ grd f₂) (mid f₃ grd f₄) - resp (mid f₁ grd f₄) (mid f₃ grd f₂)`, where `resp h k` is the response of the system with the spins off `M` held fixed
  to twists `h`, `k` about the third axis.

Why it is here: the left side is a square plus local terms, so the identity bounds the response to a twist about one axis by the
gradients of rotations about two others. This needs three components.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang
open Matrix hiding comp

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-! ## Currents -/

/-- The bilinear form of the pairs with matrices `w x y`. -/
noncomputable def bf (J : V → V → ℝ) (w : V → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) : ℂ :=
  ∑ x, ∑ y, if x = y then 0 else ((J x y / 2 : ℝ) : ℂ) * (spin (s x) ⬝ᵥ (w x y *ᵥ spin (s y)))

/-- The current with kernel `h` and matrix `N`. -/
noncomputable def cur (J : V → V → ℝ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : (V → Rotor m) → ℂ :=
  bf J fun x y => h x y • N

theorem continuous_spin_at (x : V) : Continuous fun s : V → Rotor m => spin (s x) := continuous_spin.comp (continuous_apply x)

theorem continuous_bf (J : V → V → ℝ) (w : V → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Continuous (bf J w) := by
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  by_cases hxy : x = y
  · simp only [if_pos hxy]; exact continuous_const
  · simp only [if_neg hxy]
    exact continuous_const.mul ((continuous_spin_at x).dotProduct (continuous_const.matrix_mulVec (continuous_spin_at y)))

@[fun_prop]
theorem continuous_cur (J : V → V → ℝ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Continuous (cur J h N) :=
  continuous_bf J _

theorem cur_add_left (J : V → V → ℝ) (h h' : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J (h + h') N s = cur J h N s + cur J h' N s := by
  simp only [cur, bf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · simp only [Pi.add_apply, add_smul, add_mulVec, dotProduct_add]; ring

theorem cur_smul_left (J : V → V → ℝ) (c : ℂ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J (c • h) N s = c * cur J h N s := by
  simp only [cur, bf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, smul_mulVec, dotProduct_smul]; ring

theorem cur_neg_left (J : V → V → ℝ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J (-h) N s = -cur J h N s := by
  rw [show -h = (-1 : ℂ) • h by simp, cur_smul_left]; ring

theorem cur_sub_left (J : V → V → ℝ) (h h' : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J (h - h') N s = cur J h N s - cur J h' N s := by
  rw [sub_eq_add_neg, cur_add_left, cur_neg_left]; ring

theorem cur_sum_left {ι : Type*} (J : V → V → ℝ) (I : Finset ι) (h : ι → V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (s : V → Rotor m) : cur J (∑ i ∈ I, h i) N s = ∑ i ∈ I, cur J (h i) N s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have := cur_smul_left J 0 (0 : V → V → ℂ) N s
    simpa using this
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cur_add_left, ih]

theorem cur_add_right (J : V → V → ℝ) (h : V → V → ℂ) (N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J h (N + N') s = cur J h N s + cur J h N' s := by
  simp only [cur, bf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · simp only [smul_add, add_mulVec, dotProduct_add]; ring

theorem cur_smul_right (J : V → V → ℝ) (c : ℂ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J h (c • N) s = c * cur J h N s := by
  rw [← cur_smul_left]
  simp only [cur]
  congr 1; funext x y
  rw [smul_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem cur_sub_right (J : V → V → ℝ) (h : V → V → ℂ) (N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (s : V → Rotor m) :
    cur J h (N - N') s = cur J h N s - cur J h N' s := by
  rw [show N - N' = N + (-1 : ℂ) • N' by simp [sub_eq_add_neg], cur_add_right, cur_smul_right]; ring

theorem cur_zero_right (J : V → V → ℝ) (h : V → V → ℂ) (s : V → Rotor m) :
    cur J h (0 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) s = 0 := by
  have := cur_smul_right J 0 h (0 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) s
  simpa using this

/-! ## Derivatives along rotations -/

/-- The generator of the rotations in the plane of the coordinates `i`, `j`. -/
def gen (i j : Fin (m + 2)) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := single j i 1 - single i j 1

theorem gen_transpose (i j : Fin (m + 2)) : (gen i j)ᵀ = -gen i j := by
  rw [gen, transpose_sub, transpose_single, transpose_single, neg_sub]

theorem gen_mulVec (i j : Fin (m + 2)) (v : Fin (m + 2) → ℂ) (k : Fin (m + 2)) :
    (gen i j *ᵥ v) k = (if k = j then v i else 0) - (if k = i then v j else 0) := by
  rw [gen, sub_mulVec, Pi.sub_apply, single_mulVec, single_mulVec]
  simp only [one_mul]
  congr 1
  · by_cases h : k = j <;> simp [h, Function.update_apply]
  · by_cases h : k = i <;> simp [h, Function.update_apply]

/-- The matrices of the derivative of `bf J w` along the rotations of speed `f` with generator `g`. -/
def dw (g : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (f : V → ℂ) (w : V → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    V → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun x y => f y • (w x y * g) - f x • (g * w x y)

theorem hasDerivAt_form {n : ℕ} {u v : ℝ → Fin n → ℂ} {u' v' : Fin n → ℂ} {t : ℝ} (hu : ∀ k, HasDerivAt (fun t => u t k) (u' k) t)
    (hv : ∀ k, HasDerivAt (fun t => v t k) (v' k) t) (N : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t => u t ⬝ᵥ (N *ᵥ v t)) (u' ⬝ᵥ (N *ᵥ v t) + u t ⬝ᵥ (N *ᵥ v')) t := by
  have h : ∀ k ∈ Finset.univ, HasDerivAt (fun t => u t k * (N *ᵥ v t) k) (u' k * (N *ᵥ v t) k + u t k * (N *ᵥ v') k) t := by
    intro k _
    have h1 : HasDerivAt (fun t => (N *ᵥ v t) k) ((N *ᵥ v') k) t := by
      simp only [mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun l _ => (hv l).const_mul (N k l)
    exact (hu k).mul h1
  have := HasDerivAt.fun_sum h
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact this

theorem hasDerivAt_spin_turn {i j : Fin (m + 2)} (hij : i ≠ j) (a t : ℝ) (s : Rotor m) (k : Fin (m + 2)) :
    HasDerivAt (fun t : ℝ => spin (turn hij (t * a) s) k) ((((a : ℂ) • (gen i j *ᵥ spin (turn hij (t * a) s))) : Fin (m + 2) → ℂ) k) t := by
  have h := (hasDerivAt_comp_turn hij a t s k).ofReal_comp
  refine h.congr_deriv ?_
  rw [Pi.smul_apply, gen_mulVec, smul_eq_mul]
  push_cast
  congr 2 <;> split_ifs <;> first | rfl | simp

theorem form_dw (g N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hg : gᵀ = -g) (a b : ℂ) (u v : Fin (m + 2) → ℂ) :
    (a • (g *ᵥ u)) ⬝ᵥ (N *ᵥ v) + u ⬝ᵥ (N *ᵥ (b • (g *ᵥ v))) = u ⬝ᵥ ((b • (N * g) - a • (g * N)) *ᵥ v) := by
  have h1 : (g *ᵥ u) ⬝ᵥ (N *ᵥ v) = -(u ⬝ᵥ ((g * N) *ᵥ v)) := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, hg, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  rw [smul_dotProduct, h1, mulVec_smul, dotProduct_smul, mulVec_mulVec, sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]; ring

theorem hasDerivAt_bf (J : V → V → ℝ) {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (w : V → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (s : V → Rotor m) (t : ℝ) : HasDerivAt (fun t => bf J w (twist hij a t s)) (bf J (dw (gen i j) (fun x => (a x : ℂ)) w) (twist hij a t s)) t := by
  unfold bf
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
  by_cases hxy : x = y
  · simp only [if_pos hxy]; exact hasDerivAt_const _ _
  · simp only [if_neg hxy]
    have h := (hasDerivAt_form (hasDerivAt_spin_turn hij (a x) t (s x)) (hasDerivAt_spin_turn hij (a y) t (s y)) (w x y)).const_mul
      ((J x y / 2 : ℝ) : ℂ)
    refine h.congr_deriv ?_
    rw [form_dw _ _ (gen_transpose i j)]; rfl

/-! ## The mean with some spins held fixed -/

/-- The Boltzmann weight. -/
noncomputable def wt (J : V → V → ℝ) (s : V → Rotor m) : ℂ := ((Real.exp (pairE J s) : ℝ) : ℂ)

theorem continuous_pairE (J : V → V → ℝ) : Continuous (pairE (m := m) J) := by
  have e : totE (m := m) J 0 = pairE J := funext fun s => by simp [totE]
  rw [← e]; exact continuous_totE J 0

@[fun_prop]
theorem continuous_wt (J : V → V → ℝ) : Continuous (wt (m := m) J) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_pairE J))

theorem bf_one (J : V → V → ℝ) (s : V → Rotor m) : bf J (fun _ _ => 1) s = (pairE J s : ℂ) := by
  rw [bf, pairE, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · rw [one_mulVec, spin_dot]; push_cast; ring

theorem wt_eq (J : V → V → ℝ) (s : V → Rotor m) : wt J s = Complex.exp (bf J (fun _ _ => 1) s) := by
  rw [bf_one, wt, Complex.ofReal_exp]

/-- The unnormalised mean over the spins of `M`, the others held at `p`. -/
noncomputable def mI (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) (F : (V → Rotor m) → ℂ) : ℂ :=
  ∫ s, F (splice M p s) * wt J (splice M p s) ∂spins V m

theorem integrable_mI (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) {F : (V → Rotor m) → ℂ} (hF : Continuous F) :
    Integrable (fun s => F (splice M p s) * wt J (splice M p s)) (spins V m) :=
  integrable_spins ((hF.mul (continuous_wt J)).comp (continuous_splice_right M p))

theorem mI_add (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) {F G : (V → Rotor m) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    mI J M p (fun s => F s + G s) = mI J M p F + mI J M p G := by
  simp only [mI, add_mul]
  exact integral_add (integrable_mI J M p hF) (integrable_mI J M p hG)

theorem mI_sub (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) {F G : (V → Rotor m) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    mI J M p (fun s => F s - G s) = mI J M p F - mI J M p G := by
  simp only [mI, sub_mul]
  exact integral_sub (integrable_mI J M p hF) (integrable_mI J M p hG)

theorem mI_smul (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) (c : ℂ) (F : (V → Rotor m) → ℂ) :
    mI J M p (fun s => c * F s) = c * mI J M p F := by
  simp only [mI, mul_assoc]
  exact integral_const_mul c _

theorem mI_sum {ι : Type*} (J : V → V → ℝ) (M : Finset V) (p : V → Rotor m) (I : Finset ι) {F : ι → (V → Rotor m) → ℂ}
    (hF : ∀ i ∈ I, Continuous (F i)) : mI J M p (fun s => ∑ i ∈ I, F i s) = ∑ i ∈ I, mI J M p (F i) := by
  simp only [mI, Finset.sum_mul]
  exact integral_finset_sum I fun i hi => integrable_mI J M p (hF i hi)

/-! ## The Ward identity -/

/-- `F'` is the derivative of `F` along the rotations of real speed `a` in the plane of `i`, `j`. -/
structure RDer {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (F F' : (V → Rotor m) → ℂ) : Prop where
  cont : Continuous F
  cont' : Continuous F'
  der : ∀ s t, HasDerivAt (fun t => F (twist hij a t s)) (F' (twist hij a t s)) t

/-- `F'` is the derivative of `F` along the rotations of complex speed `f` in the plane of `i`, `j`, by linearity in the speed. -/
def CDer {i j : Fin (m + 2)} (hij : i ≠ j) (f : V → ℂ) (F F' : (V → Rotor m) → ℂ) : Prop :=
  ∃ F₁ F₂, RDer hij (fun x => (f x).re) F F₁ ∧ RDer hij (fun x => (f x).im) F F₂ ∧ ∀ s, F' s = F₁ s + Complex.I * F₂ s

theorem CDer.cont {i j : Fin (m + 2)} {hij : i ≠ j} {f : V → ℂ} {F F' : (V → Rotor m) → ℂ} (h : CDer hij f F F') : Continuous F := by
  obtain ⟨_, _, h1, _, _⟩ := h; exact h1.cont

theorem CDer.cont' {i j : Fin (m + 2)} {hij : i ≠ j} {f : V → ℂ} {F F' : (V → Rotor m) → ℂ} (h : CDer hij f F F') : Continuous F' := by
  obtain ⟨_, _, h1, h2, h3⟩ := h
  rw [funext h3]; exact h1.cont'.add (continuous_const.mul h2.cont')

theorem CDer.congr {i j : Fin (m + 2)} {hij : i ≠ j} {f : V → ℂ} {F F' G' : (V → Rotor m) → ℂ} (h : CDer hij f F F')
    (e : ∀ s, G' s = F' s) : CDer hij f F G' := by rw [funext e]; exact h

theorem CDer.add {i j : Fin (m + 2)} {hij : i ≠ j} {f : V → ℂ} {F F' G G' : (V → Rotor m) → ℂ} (hF : CDer hij f F F')
    (hG : CDer hij f G G') : CDer hij f (fun s => F s + G s) fun s => F' s + G' s := by
  obtain ⟨F₁, F₂, a1, a2, a3⟩ := hF
  obtain ⟨G₁, G₂, b1, b2, b3⟩ := hG
  exact ⟨fun s => F₁ s + G₁ s, fun s => F₂ s + G₂ s, ⟨a1.cont.add b1.cont, a1.cont'.add b1.cont', fun s t => (a1.der s t).add (b1.der s t)⟩,
    ⟨a2.cont.add b2.cont, a2.cont'.add b2.cont', fun s t => (a2.der s t).add (b2.der s t)⟩, fun s => by dsimp only; rw [a3, b3]; ring⟩

theorem CDer.mul {i j : Fin (m + 2)} {hij : i ≠ j} {f : V → ℂ} {F F' G G' : (V → Rotor m) → ℂ} (hF : CDer hij f F F')
    (hG : CDer hij f G G') : CDer hij f (fun s => F s * G s) fun s => F' s * G s + F s * G' s := by
  obtain ⟨F₁, F₂, a1, a2, a3⟩ := hF
  obtain ⟨G₁, G₂, b1, b2, b3⟩ := hG
  exact ⟨fun s => F₁ s * G s + F s * G₁ s, fun s => F₂ s * G s + F s * G₂ s,
    ⟨a1.cont.mul b1.cont, (a1.cont'.mul b1.cont).add (a1.cont.mul b1.cont'), fun s t => (a1.der s t).mul (b1.der s t)⟩,
    ⟨a2.cont.mul b2.cont, (a2.cont'.mul b2.cont).add (a2.cont.mul b2.cont'), fun s t => (a2.der s t).mul (b2.der s t)⟩,
    fun s => by dsimp only; rw [a3, b3]; ring⟩

theorem cder_bf (J : V → V → ℝ) {i j : Fin (m + 2)} (hij : i ≠ j) (f : V → ℂ) (w : V → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    CDer hij f (bf J w) (bf J (dw (gen i j) f w)) := by
  refine ⟨_, _, ⟨continuous_bf J w, continuous_bf J _, fun s t => hasDerivAt_bf J hij _ w s t⟩,
    ⟨continuous_bf J w, continuous_bf J _, fun s t => hasDerivAt_bf J hij _ w s t⟩, fun s => ?_⟩
  simp only [bf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · have e : ∀ x, f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) := fun x => by rw [mul_comm]; exact (Complex.re_add_im _).symm
    simp only [dw, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [e x, e y]; simp; ring

/-- The gradient of a function on the sites. -/
def grd (f : V → ℂ) : V → V → ℂ := fun x y => f y - f x

/-- The mean of a function on the two sites of a pair. -/
noncomputable def mid (f : V → ℂ) : V → V → ℂ := fun x y => (f x + f y) / 2

/-- Half the anticommutator. -/
noncomputable def ac (N N' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := (1 / 2 : ℂ) • (N * N' + N' * N)

/-- **The derivative of a current along rotations.** -/
theorem dirDer_cur (J : V → V → ℝ) {i j : Fin (m + 2)} (hij : i ≠ j) (f : V → ℂ) (h : V → V → ℂ) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    CDer hij f (cur J h N) fun s => cur J (grd f * h) (ac (gen i j) N) s - cur J (mid f * h) (gen i j * N - N * gen i j) s := by
  refine (cder_bf J hij f _).congr fun s => ?_
  simp only [cur, bf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · simp only [dw, ac, grd, mid, Pi.mul_apply, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec,
      dotProduct_add, Matrix.smul_mul, Matrix.mul_smul]
    ring

/-- **The Ward identity**: with `f = 0` off `M`, the mean of the derivative of `F` plus `F` times the current of `grd f` vanishes. -/
theorem ward (J : V → V → ℝ) {i j : Fin (m + 2)} {hij : i ≠ j} {M : Finset V} {f : V → ℂ} (hf : ∀ v ∉ M, f v = 0)
    {F F' : (V → Rotor m) → ℂ} (h : CDer hij f F F') (p : V → Rotor m) :
    mI J M p (fun s => cur J (grd f) (gen i j) s * F s + F' s) = 0 := by
  have key : ∀ {a : V → ℝ} {G G' : (V → Rotor m) → ℂ}, (∀ v ∉ M, a v = 0) → RDer hij a G G' →
      ∫ s, (G' (splice M p s) + G (splice M p s) * bf J (dw (gen i j) (fun x => (a x : ℂ)) fun _ _ => 1) (splice M p s)) * wt J (splice M p s) ∂spins V m = 0 := by
    intro a G G' ha hG
    refine ibp hij ha (F := fun s => G s * wt J s)
      (F' := fun s => (G' s + G s * bf J (dw (gen i j) (fun x => (a x : ℂ)) fun _ _ => 1) s) * wt J s) (hG.cont.mul (continuous_wt J))
      ((hG.cont'.add (hG.cont.mul (continuous_bf J _))).mul (continuous_wt J)) (fun s t => ?_) p
    have h1 := (hasDerivAt_bf J hij a (fun _ _ => 1) s t).cexp
    simp only [← wt_eq] at h1
    exact ((hG.der s t).mul h1).congr_deriv (by ring)
  obtain ⟨F₁, F₂, h1, h2, h3⟩ := h
  have k1 := key (fun v hv => by rw [hf v hv]; rfl) h1
  have k2 := key (fun v hv => by rw [hf v hv]; rfl) h2
  have c1 : Continuous fun s => (F₁ s + F s * bf J (dw (gen i j) (fun x => ((f x).re : ℂ)) fun _ _ => 1) s) :=
    h1.cont'.add (h1.cont.mul (continuous_bf J _))
  have c2 : Continuous fun s => (F₂ s + F s * bf J (dw (gen i j) (fun x => ((f x).im : ℂ)) fun _ _ => 1) s) :=
    h2.cont'.add (h2.cont.mul (continuous_bf J _))
  have e : ∀ s, cur J (grd f) (gen i j) s * F s + F' s = (F₁ s + F s * bf J (dw (gen i j) (fun x => ((f x).re : ℂ)) fun _ _ => 1) s)
      + Complex.I * (F₂ s + F s * bf J (dw (gen i j) (fun x => ((f x).im : ℂ)) fun _ _ => 1) s) := by
    intro s
    have e1 : cur J (grd f) (gen i j) s = bf J (dw (gen i j) (fun x => ((f x).re : ℂ)) fun _ _ => 1) s
        + Complex.I * bf J (dw (gen i j) (fun x => ((f x).im : ℂ)) fun _ _ => 1) s := by
      simp only [cur, bf, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · simp
      · have e : ∀ x, f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) := fun x => by rw [mul_comm]; exact (Complex.re_add_im _).symm
        simp only [dw, grd, one_mul, mul_one, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [e x, e y]; simp; ring
    rw [e1, h3]; ring
  have k1' : mI J M p (fun s => F₁ s + F s * bf J (dw (gen i j) (fun x => ((f x).re : ℂ)) fun _ _ => 1) s) = 0 := k1
  have k2' : mI J M p (fun s => F₂ s + F s * bf J (dw (gen i j) (fun x => ((f x).im : ℂ)) fun _ _ => 1) s) = 0 := k2
  rw [funext e]
  refine (mI_add J M p c1 (continuous_const.mul c2)).trans ?_
  rw [k1', zero_add]
  refine (mI_smul J M p Complex.I _).trans ?_
  rw [k2', mul_zero]

/-! ## The fourth-order identity -/

section Four

variable {k : ℕ}

/-- The matrices of a spin with three components or more. -/
abbrev Mat (k : ℕ) : Type := Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ

/-- The generator of the rotations in the plane of the coordinates `1`, `2`. -/
def gA : Mat k := gen 1 2

/-- The generator of the rotations in the plane of the coordinates `2`, `0`. -/
def gB : Mat k := gen 2 0

/-- The generator of the rotations in the plane of the coordinates `0`, `1`. -/
def gC : Mat k := gen 0 1

theorem ne12 : (1 : Fin (k + 1 + 2)) ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat, Nat.mod_eq_of_lt] at this

theorem ne20 : (2 : Fin (k + 1 + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat, Nat.mod_eq_of_lt] at this

theorem ne01 : (0 : Fin (k + 1 + 2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat, Nat.mod_eq_of_lt] at this

theorem comm_AB : (gA * gB - gB * gA : Mat k) = gC := by
  have h12 := ne12 (k := k); have h20 := ne20 (k := k); have h01 := ne01 (k := k)
  simp only [gA, gB, gC, gen, sub_mul, mul_sub]
  simp [single_mul_single_same, single_mul_single_of_ne, h12, h20, h01, h12.symm, h20.symm, h01.symm]

theorem comm_AC : (gA * gC - gC * gA : Mat k) = -gB := by
  have h12 := ne12 (k := k); have h20 := ne20 (k := k); have h01 := ne01 (k := k)
  simp only [gA, gB, gC, gen, sub_mul, mul_sub]
  simp [single_mul_single_same, single_mul_single_of_ne, h12, h20, h01, h12.symm, h20.symm, h01.symm]

variable (J : V → V → ℝ) (M : Finset V) (p : V → Rotor (k + 1))

/-- The response of the system with the spins off `M` held fixed to twists `h`, `h'` about the third axis. -/
noncomputable def resp (h h' : V → V → ℂ) : ℂ :=
  -mI J M p fun s => cur J h gC s * cur J h' gC s + cur J (h * h') (gC * gC) s

/-- The third-order mean that appears after one integration by parts. -/
noncomputable def third (h u v : V → V → ℂ) (s : V → Rotor (k + 1)) : ℂ :=
  cur J h gC s * cur J u gA s * cur J v gB s + cur J (h * u) (ac gA gC) s * cur J v gB s + cur J (h * v) (ac gC gB) s * cur J u gA s
    + cur J (u * v) (ac gA gB) s * cur J h gC s + cur J (h * u * v) (ac gA (ac gC gB)) s

/-- The fourth-order mean of the kernels `u₁, u₂, u₃, u₄` along `gA, gB, gA, gB`: a product of two like factors and local terms. -/
noncomputable def quart (u₁ u₂ u₃ u₄ : V → V → ℂ) (s : V → Rotor (k + 1)) : ℂ :=
  (cur J u₁ gA s * cur J u₂ gB s + cur J (u₁ * u₂) (ac gA gB) s) * (cur J u₃ gA s * cur J u₄ gB s + cur J (u₃ * u₄) (ac gA gB) s)
    + cur J (u₁ * u₃) (gA * gA) s * (cur J u₂ gB s * cur J u₄ gB s) + cur J (u₁ * u₄) (ac gA gB) s * (cur J u₂ gB s * cur J u₃ gA s)
    + cur J (u₂ * u₃) (ac gA gB) s * (cur J u₁ gA s * cur J u₄ gB s) + cur J (u₂ * u₄) (gB * gB) s * (cur J u₁ gA s * cur J u₃ gA s)
    + cur J (u₁ * u₃) (gA * gA) s * cur J (u₂ * u₄) (gB * gB) s + cur J (u₁ * u₄) (ac gA gB) s * cur J (u₂ * u₃) (ac gA gB) s
    + cur J (u₁ * (u₂ * u₃)) (ac gA (ac gA gB)) s * cur J u₄ gB s + cur J (u₁ * (u₂ * u₄)) (ac gA (gB * gB)) s * cur J u₃ gA s
    + cur J (u₁ * (u₃ * u₄)) (ac gA (ac gA gB)) s * cur J u₂ gB s + cur J (u₂ * u₃ * u₄) (ac gA (gB * gB)) s * cur J u₁ gA s
    + cur J (u₁ * (u₂ * u₃ * u₄)) (ac gA (ac gA (gB * gB))) s

theorem continuous_third (h u v : V → V → ℂ) : Continuous (third (k := k) J h u v) := by unfold third; fun_prop

theorem continuous_quart (u₁ u₂ u₃ u₄ : V → V → ℂ) : Continuous (quart (k := k) J u₁ u₂ u₃ u₄) := by unfold quart; fun_prop

theorem ac_self (N : Mat k) : ac N N = N * N := by
  rw [ac, ← two_smul ℂ (N * N), smul_smul]; norm_num

/-- `[gA, ½{N, N'}]` from `[gA, N]` and `[gA, N']`. -/
theorem comm_ac {g N N' : Mat k} : g * ac N N' - ac N N' * g = ac (g * N - N * g) N' + ac N (g * N' - N' * g) := by
  rw [ac, ac, ac, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add]
  congr 1; noncomm_ring

theorem comm_self (g : Mat k) : g * g - g * g = 0 := sub_self _

theorem ac_neg_left (N N' : Mat k) : ac (-N) N' = -ac N N' := by
  simp only [ac, neg_mul, mul_neg, ← neg_add, smul_neg]

theorem ac_comm (N N' : Mat k) : ac N N' = ac N' N := by simp only [ac, add_comm]

theorem ac_zero_left (N : Mat k) : ac 0 N = 0 := by simp [ac]

theorem ac_zero_right (N : Mat k) : ac N 0 = 0 := by simp [ac]

theorem ac_add_right (N N' N'' : Mat k) : ac N (N' + N'') = ac N N' + ac N N'' := by
  simp only [ac, mul_add, add_mul, ← smul_add]; congr 1; abel

/-- The first integration by parts. -/
theorem ward_step_one {f₁ : V → ℂ} (hf₁ : ∀ v ∉ M, f₁ v = 0) (u₂ u₃ u₄ : V → V → ℂ) :
    mI J M p (quart J (grd f₁) u₂ u₃ u₄) = mI J M p (third J (mid f₁ * u₂) u₃ u₄) + mI J M p (third J (mid f₁ * u₄) u₃ u₂) := by
  have d : ∀ (h : V → V → ℂ) (N : Mat k), CDer ne12 f₁ (cur J h N) fun s => cur J (grd f₁ * h) (ac gA N) s - cur J (mid f₁ * h) (gA * N - N * gA) s :=
    fun h N => dirDer_cur J ne12 f₁ h N
  have hF := ((((d u₂ gB).mul ((d u₃ gA).mul (d u₄ gB))).add ((d (u₂ * u₃) (ac gA gB)).mul (d u₄ gB))).add
    (((d (u₂ * u₄) (gB * gB)).mul (d u₃ gA)).add ((d (u₃ * u₄) (ac gA gB)).mul (d u₂ gB)))).add (d (u₂ * u₃ * u₄) (ac gA (gB * gB)))
  have h := ward J hf₁ hF p
  have cBB : gA * (gB * gB) - gB * gB * gA = (2 : ℂ) • (ac gC gB : Mat k) := by
    rw [← ac_self gB, comm_ac, comm_AB, ac_comm gB gC, two_smul]
  have cAB : gA * ac gA gB - ac gA gB * gA = (ac gA gC : Mat k) := by
    rw [comm_ac, comm_AB, comm_self, ac_zero_left, zero_add]
  have cABB : gA * ac gA (gB * gB) - ac gA (gB * gB) * gA = (2 : ℂ) • (ac gA (ac gC gB) : Mat k) := by
    rw [comm_ac, comm_self, ac_zero_left, zero_add, cBB, two_smul, two_smul, ac_add_right]
  have ct1 := continuous_third (k := k) J (mid f₁ * u₂) u₃ u₄
  have ct2 := continuous_third (k := k) J (mid f₁ * u₄) u₃ u₂
  have k2 := mI_sub J M p (G := fun s => third J (mid f₁ * u₂) u₃ u₄ s + third J (mid f₁ * u₄) u₃ u₂ s)
    (continuous_quart (k := k) J (grd f₁) u₂ u₃ u₄) (ct1.add ct2)
  have k3 := mI_add J M p ct1 ct2
  suffices key : mI J M p (fun s => quart J (grd f₁) u₂ u₃ u₄ s - (third J (mid f₁ * u₂) u₃ u₄ s + third J (mid f₁ * u₄) u₃ u₂ s)) = 0 by
    linear_combination key - k2 + k3
  rw [← h]
  congr 1
  funext s
  have ga : (gen 1 2 : Mat k) = gA := rfl
  simp only [cBB, cAB, cABB, comm_AB, comm_self, cur_zero_right, cur_smul_right, ac_self, ga]
  simp only [quart, third]
  rw [show mid f₁ * u₂ * u₃ = mid f₁ * (u₂ * u₃) by ring, show mid f₁ * u₂ * u₄ = mid f₁ * (u₂ * u₄) by ring,
    show mid f₁ * u₄ * u₃ = mid f₁ * (u₃ * u₄) by ring, show mid f₁ * u₄ * u₂ = mid f₁ * (u₂ * u₄) by ring,
    show mid f₁ * (u₂ * u₃) * u₄ = mid f₁ * (u₂ * u₃ * u₄) by ring, show mid f₁ * (u₃ * u₄) * u₂ = mid f₁ * (u₂ * u₃ * u₄) by ring,
    show u₃ * u₂ = u₂ * u₃ by ring]
  ring

/-- The second and the third integration by parts. -/
theorem ward_step_two {f₃ f₄ : V → ℂ} (hf₃ : ∀ v ∉ M, f₃ v = 0) (hf₄ : ∀ v ∉ M, f₄ v = 0) (h : V → V → ℂ) :
    mI J M p (third J h (grd f₃) (grd f₄)) = -resp J M p h (mid f₃ * grd f₄) := by
  have d : ∀ (h : V → V → ℂ) (N : Mat k), CDer ne12 f₃ (cur J h N) fun s => cur J (grd f₃ * h) (ac gA N) s - cur J (mid f₃ * h) (gA * N - N * gA) s :=
    fun h N => dirDer_cur J ne12 f₃ h N
  have h1 := ward J hf₃ (((d h gC).mul (d (grd f₄) gB)).add (d (h * grd f₄) (ac gC gB))) p
  have d' : CDer ne20 f₄ (cur J (mid f₃ * h) gB) fun s => cur J (grd f₄ * (mid f₃ * h)) (ac gB gB) s - cur J (mid f₄ * (mid f₃ * h)) (gB * gB - gB * gB : Mat k) s :=
    dirDer_cur J ne20 f₄ _ gB
  have h2 := ward J hf₄ d' p
  have cCB : gA * ac gC gB - ac gC gB * gA = (gC * gC - gB * gB : Mat k) := by
    rw [comm_ac, comm_AC, comm_AB, ac_neg_left, ac_self, ac_self]; abel
  rw [resp, neg_neg, ← sub_eq_zero, ← mI_sub J M p (continuous_third J _ _ _) (by fun_prop)]
  have h3 : mI J M p (fun s => (cur J (grd f₃) gA s * (cur J h gC s * cur J (grd f₄) gB s + cur J (h * grd f₄) (ac gC gB) s) +
      ((cur J (grd f₃ * h) (ac gA gC) s - cur J (mid f₃ * h) (-gB) s) * cur J (grd f₄) gB s
        + cur J h gC s * (cur J (grd f₃ * grd f₄) (ac gA gB) s - cur J (mid f₃ * grd f₄) gC s)
        + (cur J (grd f₃ * (h * grd f₄)) (ac gA (ac gC gB)) s - cur J (mid f₃ * (h * grd f₄)) (gC * gC - gB * gB : Mat k) s)))
      - (cur J (grd f₄) gB s * cur J (mid f₃ * h) gB s + cur J (grd f₄ * (mid f₃ * h)) (gB * gB) s)) = 0 := by
    rw [mI_sub J M p (by fun_prop) (by fun_prop)]
    have ga : (gen 1 2 : Mat k) = gA := rfl
    have gb : (gen 2 0 : Mat k) = gB := rfl
    simp only [comm_AC, comm_AB, cCB, ga] at h1
    simp only [comm_self, cur_zero_right, ac_self, sub_zero, gb] at h2
    rw [h1, h2, sub_zero]
  rw [← h3]
  congr 1
  funext s
  have e : cur J (mid f₃ * h) (-gB : Mat k) s = -cur J (mid f₃ * h) gB s := by
    have := cur_smul_right J (-1) (mid f₃ * h) (gB : Mat k) s
    simpa using this
  simp only [e, third, cur_sub_right]
  rw [show grd f₃ * h = h * grd f₃ by ring, show grd f₃ * (h * grd f₄) = h * grd f₃ * grd f₄ by ring,
    show h * (mid f₃ * grd f₄) = mid f₃ * (h * grd f₄) by ring, show grd f₄ * (mid f₃ * h) = mid f₃ * (h * grd f₄) by ring]
  ring

/-- **The fourth-order Ward identity.** -/
theorem ward_four {f₁ f₂ f₃ f₄ : V → ℂ} (hf₁ : ∀ v ∉ M, f₁ v = 0) (hf₂ : ∀ v ∉ M, f₂ v = 0) (hf₃ : ∀ v ∉ M, f₃ v = 0)
    (hf₄ : ∀ v ∉ M, f₄ v = 0) :
    mI J M p (quart J (grd f₁) (grd f₂) (grd f₃) (grd f₄))
      = -resp J M p (mid f₁ * grd f₂) (mid f₃ * grd f₄) - resp J M p (mid f₁ * grd f₄) (mid f₃ * grd f₂) := by
  rw [ward_step_one J M p hf₁, ward_step_two J M p hf₃ hf₄, ward_step_two J M p hf₃ hf₂]; ring

end Four

end RH.RotorGap
