import Vendor.Whole.Jan01.FoldedLight.Fold

/-!
# The product of folded light, place by place

The waves of `Waves.lean` with their own phase put in, `ew (a, b) = ω^{ab} C^a S^b`, multiply by a phase that turns over when they change places: `ew c · ew d = ω^(d ∧ c) ew (c + d)` (`ew_mul`), and
`ew c` turned over is `ew (−c)` (`ew_star`). With them the fold `lay` takes the conjugate of the light to the adjoint of the matrix (`lay_conj`).

* **`mst`**: the product of two fields of light, place by place: `(1/9) ∑_{y,z} ω^(y ∧ z) f (x + y) g (x + z)`, over the nine places `y` and the nine places `z` that are folded on one.
* **`lay_mul`**: it is the product of the matrices. `mst_parts`: the same by waves. `part_mst`: each wave of the product.
* **`mst_sum`**: over the nine places it adds up as the plain product does.
* `lay_smear`, `smear_lay`: nothing is lost. **`unitary_iff`**: the matrices are unitary exactly if `mst f f̄ = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FoldedLight

open Finset Matrix RH.CrystalStep RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

/-! ## The waves with their own phase -/

/-- The phase of a wave. -/
def sy (c : F9) : ℂ := om ^ (c.re.val * c.im.val)

/-- The wave `ω^{ab} C^a S^b`. -/
def ew (c : F9) : M3 := sy c • gl c

theorem om_unit : conj om * om = 1 := by
  have h : om * conj om = 1 := RH.ColourLattice.centreSU3_mul_star
  rw [mul_comm]; exact h

theorem sy_unit (c : F9) : conj (sy c) * sy c = 1 := by
  unfold sy; rw [map_pow, ← mul_pow, om_unit, one_pow]

theorem sy_zero : sy 0 = 1 := by unfold sy; simp

theorem ew_zero : ew 0 = 1 := by unfold ew; rw [sy_zero, gl_zero, one_smul]

theorem sy_phase : ∀ c d : F9, (c.re.val * c.im.val + d.re.val * d.im.val + 2 * d.re.val * c.im.val) % 3 = ((wedge d c).val + (c + d).re.val * (c + d).im.val) % 3 := by decide

/-- **Two waves multiply with a third of a turn that turns over when they change places.** -/
theorem ew_mul (c d : F9) : ew c * ew d = wave c d • ew (c + d) := by
  unfold ew
  rw [Matrix.smul_mul, Matrix.mul_smul, gl_mul, smul_smul, smul_smul, smul_smul]
  congr 1
  unfold sy ph
  rw [wave_apply, ← pow_add, ← pow_add, ← pow_add, pow_eq_pow_mod _ om_cube, sy_phase, ← pow_eq_pow_mod _ om_cube]

theorem wave_self (c : F9) : wave c (-c) = 1 := by
  rw [wave_apply]
  have : wedge (-c) c = 0 := by simp only [wedge, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring
  rw [this]; simp

theorem wave_opp (c y : F9) : wave (-c) y = wave c (-y) := by
  rw [wave_apply, wave_apply]
  congr 2
  simp only [wedge, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

theorem ew_unit (c : F9) : (ew c)ᴴ * ew c = 1 := by
  unfold ew
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gl_star_mul]
  have h : Star.star (sy c) * sy c = 1 := sy_unit c
  rw [h, one_smul]

/-- **A wave turned over is the wave with the opposite turn.** -/
theorem ew_star (c : F9) : (ew c)ᴴ = ew (-c) := by
  have h : ew c * ew (-c) = 1 := by rw [ew_mul, wave_self, one_smul, add_neg_cancel, ew_zero]
  calc (ew c)ᴴ = (ew c)ᴴ * (ew c * ew (-c)) := by rw [h, Matrix.mul_one]
    _ = ew (-c) := by rw [← Matrix.mul_assoc, ew_unit, Matrix.one_mul]

theorem trace_ew (c : F9) : Matrix.trace (ew c) = if c = 0 then 3 else 0 := by
  unfold ew
  rw [trace_smul, trace_gl, smul_eq_mul]
  by_cases h : c = 0
  · subst h; simp [sy_zero]
  · simp [h]

/-! ## The fold -/

variable {A : Type*} [AddCommGroup A] (u v : A)

/-- The fold, with the waves `ew`. -/
def lay (f : A → ℂ) (x : A) : M3 := ∑ c, part u v c f x • ew c

/-- The light that a matrix field is the fold of. -/
def smear (X : A → M3) (x : A) : ℂ := ∑ c, conj (sy c) * E9.symm (X x) c

/-- **The product of two fields of light as gluons multiply them**: over the nine places `y` of the one and the nine places `z` of the other, with the third of a turn `ω^(y ∧ z)`. -/
def mst (f g : A → ℂ) (x : A) : ℂ := (1 / 9) * ∑ y, ∑ z, wave z y * (f (x + tr u v y) * g (x + tr u v z))

variable {u v}

theorem lay_E9 (f : A → ℂ) (x : A) : lay u v f x = E9 fun c => part u v c f x * sy c := by
  unfold lay ew; rw [E9_apply]; exact sum_congr rfl fun c _ => smul_smul _ _ _

theorem places {f : A → ℂ} (h : IsLight u v f) (x : A) (y : F9) : f (x + tr u v y) = ∑ c, wave c y * part u v c f x := by
  rw [← sum_part (u := u) (v := v) f]; exact sum_congr rfl fun c _ => part_tr h c y x

/-- A field that turns as the wave `c` has only that part. -/
theorem part_turn {h : A → ℂ} {c : F9} {x : A} (hc : ∀ z, h (x + tr u v z) = wave c z * h x) (e : F9) : part u v e h x = if c = e then h x else 0 := by
  unfold part
  have h1 : ∀ y, wave e (-y) * h (x + tr u v y) = wave (c - e) y * h x := fun y => by rw [hc, ← wave_sub]; ring
  simp only [h1]
  rw [← sum_mul, wave_sum]
  by_cases hh : c = e
  · rw [if_pos hh, if_pos (sub_eq_zero.2 hh)]; ring
  · rw [if_neg hh, if_neg (sub_ne_zero.2 hh)]; ring

theorem part_sum {ι : Type*} (s : Finset ι) (h : ι → A → ℂ) (e : F9) (x : A) : part u v e (fun x => ∑ i ∈ s, h i x) x = ∑ i ∈ s, part u v e (h i) x := by
  unfold part
  rw [← mul_sum, sum_comm]; congr 1
  exact sum_congr rfl fun y _ => mul_sum _ _ _

theorem part_smul (k : ℂ) (h : A → ℂ) (e : F9) (x : A) : part u v e (fun x => k * h x) x = k * part u v e h x := by
  unfold part
  rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring

theorem wave_both (d y z : F9) : wave z y * wave d z = wave (d - y) z := by
  rw [wave_apply, wave_apply, wave_apply, ← om_val]
  congr 2
  simp only [wedge, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]; ring

/-- **The product by waves**: each two parts with their third of a turn. -/
theorem mst_parts {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (x : A) : mst u v f g x = ∑ c, ∑ d, wave c d * (part u v c f x * part u v d g x) := by
  have inner : ∀ y, ∑ z, wave z y * g (x + tr u v z) = 9 * part u v y g x := fun y => by
    have h1 : ∀ z, wave z y * g (x + tr u v z) = ∑ d, wave (d - y) z * part u v d g x := fun z => by
      rw [places hg, mul_sum]; exact sum_congr rfl fun d _ => by rw [← wave_both]; ring
    simp only [h1]
    rw [sum_comm]
    simp only [← sum_mul, wave_sum, sub_eq_zero, ite_mul, zero_mul]
    rw [sum_ite_eq' univ y, if_pos (mem_univ y)]
  unfold mst
  have h2 : ∀ y, ∑ z, wave z y * (f (x + tr u v y) * g (x + tr u v z)) = ∑ c, 9 * (wave c y * (part u v c f x * part u v y g x)) := fun y => by
    have h3 : ∀ z, wave z y * (f (x + tr u v y) * g (x + tr u v z)) = f (x + tr u v y) * (wave z y * g (x + tr u v z)) := fun z => by ring
    simp only [h3]
    rw [← mul_sum, inner, places hf, sum_mul]
    exact sum_congr rfl fun c _ => by ring
  simp only [h2]
  rw [sum_comm]
  simp only [← mul_sum]
  ring

/-- The product of two parts turns as the wave `c + d`. -/
theorem parts_turn {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (c d z : F9) (x : A) :
    part u v c f (x + tr u v z) * part u v d g (x + tr u v z) = wave (c + d) z * (part u v c f x * part u v d g x) := by
  rw [part_tr hf, part_tr hg]
  have : wave (c + d) z = wave c z * wave d z := by
    rw [wave_apply, wave_apply, wave_apply, ← om_val]; congr 2
    simp only [wedge, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
  rw [this]; ring

/-- **Each wave of the product.** -/
theorem part_mst {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (e : F9) (x : A) :
    part u v e (mst u v f g) x = ∑ c, ∑ d, if c + d = e then wave c d * (part u v c f x * part u v d g x) else 0 := by
  have h0 : mst u v f g = fun x => ∑ c, ∑ d, wave c d * (part u v c f x * part u v d g x) := funext fun x => mst_parts hf hg x
  rw [h0, part_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [part_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [part_smul, part_turn (c := c + d) (fun z => parts_turn hf hg c d z x), mul_ite, mul_zero]

/-- **The product of the matrices is the fold of the product over the nine places.** -/
theorem lay_mul {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (x : A) : lay u v f x * lay u v g x = lay u v (mst u v f g) x := by
  have h1 : lay u v (mst u v f g) x = ∑ c, ∑ d, (wave c d * (part u v c f x * part u v d g x)) • ew (c + d) := by
    unfold lay
    simp only [part_mst hf hg, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp only [ite_smul, zero_smul]
    rw [sum_ite_eq univ (c + d), if_pos (mem_univ _)]
  rw [h1]
  unfold lay
  rw [sum_mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ew_mul, smul_smul, smul_smul]
  congr 1; ring

/-! ## Turning over, and the sum over the nine places -/

theorem part_conj (f : A → ℂ) (c : F9) (x : A) : part u v c (fun x => conj (f x)) x = conj (part u v (-c) f x) := by
  unfold part
  rw [map_mul, map_sum]
  congr 1
  · rw [map_div₀, map_one, map_ofNat]
  · refine sum_congr rfl fun y _ => ?_
    rw [map_mul, wave_opp, neg_neg, wave_neg]

/-- **The conjugate of the light folds to the adjoint of the matrix.** -/
theorem lay_conj (f : A → ℂ) (x : A) : lay u v (fun x => conj (f x)) x = (lay u v f x)ᴴ := by
  unfold lay
  rw [conjTranspose_sum, ← Equiv.sum_comp (Equiv.neg F9)]
  refine sum_congr rfl fun c _ => ?_
  rw [Equiv.neg_apply, part_conj, neg_neg, conjTranspose_smul, ew_star]; rfl

theorem lay_trace (f : A → ℂ) (x : A) : Matrix.trace (lay u v f x) = 1 / 3 * ∑ y, f (x + tr u v y) := by
  unfold lay
  rw [trace_sum]
  simp only [trace_smul, trace_ew, smul_eq_mul, mul_ite, mul_zero]
  rw [sum_ite_eq' univ (0 : F9), if_pos (mem_univ _)]
  unfold part
  have : ∀ y, wave 0 (-y) = 1 := fun y => by rw [wave_apply]; simp [wedge]
  simp only [this, one_mul]; ring

theorem nine_sum {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (k : F9 → F9 → ℂ) (x : A) :
    ∑ y, ∑ c, ∑ d, k c d * (part u v c f (x + tr u v y) * part u v d g (x + tr u v y)) = 9 * ∑ c, k c (-c) * (part u v c f x * part u v (-c) g x) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  have h1 : ∀ d, ∑ y, k c d * (part u v c f (x + tr u v y) * part u v d g (x + tr u v y)) = if d = -c then 9 * (k c d * (part u v c f x * part u v d g x)) else 0 := fun d => by
    simp only [parts_turn hf hg]
    rw [← mul_sum, ← sum_mul, wave_sum]
    by_cases h : d = -c
    · rw [if_pos h, if_pos (by rw [h, add_neg_cancel])]; ring
    · rw [if_neg h, if_neg (fun h2 => h (eq_neg_of_add_eq_zero_right h2))]; ring
  simp only [h1]
  rw [sum_ite_eq' univ (-c), if_pos (mem_univ _)]

/-- **Over the nine places the two products add up to the same.** -/
theorem mst_sum {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (x : A) : ∑ y, mst u v f g (x + tr u v y) = ∑ y, f (x + tr u v y) * g (x + tr u v y) := by
  simp only [mst_parts hf hg, fun y => plain_mul (u := u) (v := v) f g (x + tr u v y)]
  have h1 := nine_sum hf hg (fun c d => wave c d) x
  have h2 := nine_sum hf hg (fun _ _ => 1) x
  simp only [wave_self, one_mul] at h1 h2
  rw [h1, h2]

theorem conj_light {f : A → ℂ} (h : IsLight u v f) : IsLight u v fun x => conj (f x) := ⟨fun x => congrArg conj (h.1 x), fun x => congrArg conj (h.2 x)⟩

/-- **The size of the matrix is a third of that of the light over the nine places.** -/
theorem lay_size {f : A → ℂ} (h : IsLight u v f) (x : A) : Matrix.trace ((lay u v f x)ᴴ * lay u v f x) = 1 / 3 * ∑ y, conj (f (x + tr u v y)) * f (x + tr u v y) := by
  have hc := conj_light h
  rw [← lay_conj, lay_mul hc h, lay_trace, mst_sum hc h]

/-! ## Nothing is lost -/

theorem step_light {f : A → ℂ} (h : IsLight u v f) (a : A) : IsLight u v fun x => f (x + a) :=
  ⟨fun x => by show f (x + 3 • u + a) = f (x + a); rw [add_right_comm, h.1], fun x => by show f (x + 3 • v + a) = f (x + a); rw [add_right_comm, h.2]⟩

theorem mst_light {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) : IsLight u v (mst u v f g) := by
  have k : ∀ w : A, (∀ x, f (x + 3 • w) = f x) → (∀ x, g (x + 3 • w) = g x) → ∀ x, mst u v f g (x + 3 • w) = mst u v f g x := fun w h1 h2 x => by
    unfold mst
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [add_right_comm, h1, add_right_comm, h2]
  exact ⟨k u hf.1 hg.1, k v hf.2 hg.2⟩

/-- **The fold commutes with every step of the lattice.** -/
theorem lay_step (f : A → ℂ) (a x : A) : lay u v (fun x => f (x + a)) x = lay u v f (x + a) := by
  unfold lay part
  refine sum_congr rfl fun c _ => ?_
  congr 2
  exact sum_congr rfl fun y _ => by rw [add_right_comm]

theorem lay_sub (f g : A → ℂ) (x : A) : lay u v (fun x => f x - g x) x = lay u v f x - lay u v g x := by
  unfold lay part
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sub_smul, ← mul_sub, ← sum_sub_distrib]
  congr 2
  exact sum_congr rfl fun y _ => mul_sub _ _ _

theorem smear_lay (f : A → ℂ) : smear (lay u v f) = f := funext fun x => by
  unfold smear
  rw [lay_E9, LinearEquiv.symm_apply_apply]
  have h : ∀ c, conj (sy c) * (part u v c f x * sy c) = part u v c f x := fun c => by linear_combination part u v c f x * sy_unit c
  simp only [h]
  exact sum_part f x

theorem smear_light {X : A → M3} (h : IsGlue u v X) : IsLight u v (smear X) := by
  have cube : ∀ c i, wave c (mv i) ^ 3 = 1 := fun c i => by rw [wave_apply, ← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
  have h0 : ∀ x, X (x + u) = Wm 0 * X x * (Wm 0)ᴴ := h.1
  have h2 : ∀ x, X (x + v) = Wm 2 * X x * (Wm 2)ᴴ := h.2
  refine ⟨fun x => sum_congr rfl fun c _ => ?_, fun x => sum_congr rfl fun c _ => ?_⟩
  · rw [glue_steps h0, cube, one_mul]
  · rw [glue_steps h2, cube, one_mul]

theorem part_smear {X : A → M3} (h : IsGlue u v X) (c : F9) (x : A) : part u v c (smear X) x = conj (sy c) * E9.symm (X x) c := by
  have h0 : smear X = fun x => ∑ d, conj (sy d) * E9.symm (X x) d := rfl
  rw [h0, part_sum]
  have h1 : ∀ d, part u v c (fun x => conj (sy d) * E9.symm (X x) d) x = if d = c then conj (sy d) * E9.symm (X x) d else 0 := fun d => by
    rw [part_smul, part_turn (h := fun x => E9.symm (X x) d) (c := d) (fun z => glue_tr h z d x), mul_ite, mul_zero]
  simp only [h1]
  rw [sum_ite_eq' univ c, if_pos (mem_univ c)]

/-- **Every matrix field with flux is the fold of its light.** -/
theorem lay_smear {X : A → M3} (h : IsGlue u v X) : lay u v (smear X) = X := funext fun x => by
  rw [lay_E9]
  have h1 : (fun c => part u v c (smear X) x * sy c) = E9.symm (X x) := funext fun c => by
    rw [part_smear h]; linear_combination E9.symm (X x) c * sy_unit c
  rw [h1, LinearEquiv.apply_symm_apply]

theorem lay_inj {f g : A → ℂ} (h : lay u v f = lay u v g) : f = g := by rw [← smear_lay (u := u) (v := v) f, h, smear_lay]

theorem lay_glue {f : A → ℂ} (hf : IsLight u v f) : IsGlue u v (lay u v f) := by
  have key : ∀ i x, lay u v f (x + tr u v (mv i)) = Wm i * lay u v f x * (Wm i)ᴴ := fun i x => by
    rw [lay_E9, lay_E9, E9_apply, E9_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [part_tr hf, Matrix.mul_smul, Matrix.smul_mul, link_gl, smul_smul]; congr 1; ring
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := key 0 x; rwa [tr_u] at this
  · have := key 2 x; rwa [tr_v] at this

theorem lay_one (x : A) : lay u v (fun _ => 1) x = 1 := by
  have h1 : ∀ c, part u v c (fun _ : A => (1 : ℂ)) x = if 0 = c then 1 else 0 := fun c =>
    part_turn (h := fun _ : A => (1 : ℂ)) (c := 0) (fun z => by rw [wave_apply]; simp [wedge]) c
  unfold lay
  simp only [h1, ite_smul, zero_smul, one_smul]
  rw [sum_ite_eq univ (0 : F9), if_pos (mem_univ _), ew_zero]

/-- **The matrices are unitary exactly if the light times its conjugate is one, in the product of the gluons.** -/
theorem unitary_iff {f : A → ℂ} (hf : IsLight u v f) : (∀ x, lay u v f x * (lay u v f x)ᴴ = 1) ↔ mst u v f (fun x => conj (f x)) = fun _ => 1 := by
  have h1 : ∀ x, lay u v f x * (lay u v f x)ᴴ = lay u v (mst u v f fun x => conj (f x)) x := fun x => by rw [← lay_conj, lay_mul hf (conj_light hf)]
  constructor
  · intro h
    refine lay_inj (u := u) (v := v) (funext fun x => ?_)
    rw [← h1, h, lay_one]
  · intro h x
    rw [h1, h, lay_one]

end RH.FoldedLight
