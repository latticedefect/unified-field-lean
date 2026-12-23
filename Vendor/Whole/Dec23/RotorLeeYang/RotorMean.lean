import Vendor.Whole.Dec23.RotorLeeYang.RotorTube
import Vendor.Whole.Dec23.RotorLeeYang.DecayInterp

/-!
# Means of rotors at complex fields, bounded uniformly in the volume

* `tube_ne_zero`: the partition function in the fields `α_v` along the first component and `β_v` along another does not vanish when
  `|β_v| < ⅔ Re α_v`;
* `mean_re_nonneg`: there the mean of `s₀ + i u · s_⊥` at any site has non-negative real part, `u` real, `|u| ≤ 1`;
* `deriv_mean_le`: in the uniform field `z` in the disc of centre `c` and radius `c - δ`, the derivative of the mean of a component at `x` in
  the field at `y` is at most `24 (m + 2) c / δ²`, whatever the finite set of sites and the couplings.

Why it is here: that derivative is the truncated correlation of two spins; this is its bound at complex fields.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Filter Topology MeasureTheory

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

theorem gform_zero (s : Rotor m) : gform 0 s = comp 0 s := by simp [gform]

theorem gform_single (k : Fin (m + 1)) (c : ℝ) (s : Rotor m) : gform (Pi.single k c) s = comp 0 s + Complex.I * (c * comp k.succ s) := by
  rw [gform, Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]

theorem norm_gform_le {u : Fin (m + 1) → ℝ} (hu : ∀ k, |u k| ≤ 1) (s : Rotor m) : ‖gform u s‖ ≤ m + 2 := by
  unfold gform
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h : ‖∑ k : Fin (m + 1), (u k : ℂ) * (comp k.succ s : ℂ)‖ ≤ ∑ _k : Fin (m + 1), (1 : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ 1 * 1 := mul_le_mul (hu k) (abs_comp_le _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have := abs_comp_le 0 s
  push_cast at h; linarith

theorem int_lin (a b : ℂ) {f φ ψ : (V → Rotor m) → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ s, f s = a * φ s + b * ψ s) :
    ∫ s, f s ∂spins V m = a * ∫ s, φ s ∂spins V m + b * ∫ s, ψ s ∂spins V m := by
  simp only [h]
  rw [integral_add ((integrable_spins hφ).const_mul a) ((integrable_spins hψ).const_mul b), integral_const_mul, integral_const_mul]

/-! ## Fields along two components -/

/-- The energy in the fields `α_v` along the first component and `β_v` along the component `k + 1`. -/
noncomputable def fieldE (J : V → V → ℝ) (k : Fin (m + 1)) (α β : V → ℂ) (s : V → Rotor m) : ℂ :=
  pairE J s + ∑ v, (α v * comp 0 (s v) + β v * comp k.succ (s v))

/-- The three directions at a site. -/
noncomputable def U3 (k : Fin (m + 1)) (l : V × Fin 3) : Fin (m + 1) → ℝ := ![0, Pi.single k 1, Pi.single k (-1)] l.2

/-- The three coefficients at a site. -/
noncomputable def z3 (α β : V → ℂ) (l : V × Fin 3) : ℂ :=
  ![α l.1 / 3, α l.1 / 3 - Complex.I * β l.1 / 2, α l.1 / 3 + Complex.I * β l.1 / 2] l.2

theorem U3_sq (k : Fin (m + 1)) (l : V × Fin 3) : ∑ j, U3 k l j ^ 2 ≤ 1 := by
  obtain ⟨v, i⟩ := l
  have h : ∀ c : ℝ, c ^ 2 = 1 → ∑ j, (Pi.single k c : Fin (m + 1) → ℝ) j ^ 2 ≤ 1 := fun c hc => by
    rw [Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply, hc]
  fin_cases i
  · simp [U3]
  · simpa [U3] using h 1 (by norm_num)
  · simpa [U3] using h (-1) (by norm_num)

theorem z3_re {α β : V → ℂ} (h : ∀ v, ‖β v‖ < 2 / 3 * (α v).re) (l : V × Fin 3) : 0 ≤ (z3 α β l).re := by
  obtain ⟨v, i⟩ := l
  have h1 := h v
  have h2 := norm_nonneg (β v)
  have h3 := abs_le.1 (Complex.abs_im_le_norm (β v))
  have e1 : (α v / 3).re = (α v).re / 3 := by simp
  have e2 : (Complex.I * β v / 2).re = -(β v).im / 2 := by simp
  fin_cases i
  · simp only [z3, Fin.zero_eta, Matrix.cons_val_zero, e1]; linarith
  · simp only [z3, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.sub_re, e1, e2]; linarith [h3.1, h3.2]
  · simp only [z3, Fin.reduceFinMk, Matrix.cons_val, Complex.add_re, e1, e2]; linarith [h3.1, h3.2]

theorem famB_fieldE (J : V → V → ℝ) (k : Fin (m + 1)) (u : Fin (m + 1) → ℝ) (x₀ : V) (α β : V → ℂ) (a : ℂ) (s : V → Rotor m) :
    famB J Prod.fst (U3 k) u x₀ (z3 α β) a s = Complex.exp (fieldE J k α β s) * (1 + a * gform u (s x₀)) := by
  rw [famB, fieldE]
  congr 3
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_three]
  simp only [z3, U3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, gform_zero, gform_single]
  push_cast
  linear_combination (-(β v) * comp k.succ (s v)) * Complex.I_sq

/-- **Lee–Yang in the tube of fields.** -/
theorem tube_ne_zero {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (x₀ : V) (k : Fin (m + 1)) {α β : V → ℂ}
    (h : ∀ v, ‖β v‖ < 2 / 3 * (α v).re) : ∫ s, Complex.exp (fieldE J k α β s) ∂spins V m ≠ 0 := by
  let A : ℂ → V → ℂ := fun p v => 1 - p + p * α v
  let B : ℂ → V → ℂ := fun p v => p * β v
  let P : Set ℂ := {p | ∀ v, ‖B p v‖ < 2 / 3 * (A p v).re}
  have hP : IsOpen P := by
    have : P = ⋂ v, {p | ‖B p v‖ < 2 / 3 * (A p v).re} := by ext p; simp [P]
    rw [this]
    refine isOpen_iInter_of_finite fun v => isOpen_lt ?_ ?_
    · simp only [B]; fun_prop
    · simp only [A]; fun_prop
  have hconv : Convex ℝ P := by
    intro p hp q hq a b ha hb hab v
    have e1 : B (a • p + b • q) v = a • B p v + b • B q v := by simp only [B, Complex.real_smul]; ring
    have e2 : (A (a • p + b • q) v).re = a * (A p v).re + b * (A q v).re := by
      have : A (a • p + b • q) v = (a : ℂ) * A p v + (b : ℂ) * A q v := by
        have h1 : (a : ℂ) + b = 1 := by exact_mod_cast hab
        simp only [A, Complex.real_smul]; linear_combination -h1
      rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [e1, e2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 := hp v
    have h2 := hq v
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · have h3 := mul_lt_mul_of_pos_left h1 ha'
      have h4 := mul_le_mul_of_nonneg_left h2.le hb
      linarith
  have h0P : (0 : ℂ) ∈ P := fun v => by simp [A, B]
  have h1P : (1 : ℂ) ∈ P := fun v => by simpa [A, B] using h v
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ P := fun t ht => by
    have := hconv h0P h1P (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa using this
  have hz3 : ∀ l, Differentiable ℂ fun p => z3 (A p) (B p) l := by
    rintro ⟨v, i⟩
    fin_cases i <;> simp only [z3, A, B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  have hmain := limit_ne_zero (m := m) (J := J) (w := Prod.fst) (U := U3 k) (u := 0) (x₀ := x₀) hJ (U3_sq k) (by simp) hP hconv.isPreconnected
    (ζ := fun p => z3 (A p) (B p)) (a := fun _ => 0) hz3 (differentiable_const _) (fun p hp l => z3_re hp l) (fun _ _ => by simp)
    (t₁ := 0) (t₂ := 1) one_pos hseg (z₁ := 0) h0P (by
      refine integral_pos_ne_zero (g := fun s => Real.exp (pairE J s + ∑ v, comp 0 (s v))) ?_ (fun s => Real.exp_pos _) fun s => ?_
      · refine Real.continuous_exp.comp ((continuous_pairE J).add (continuous_finset_sum _ fun v _ => ?_))
        exact (continuous_comp 0).comp (continuous_apply v)
      · rw [famB_fieldE, fieldE]; simp [A, B]) 1 h1P
  simpa [famB_fieldE, A, B] using hmain

theorem continuous_fieldE (J : V → V → ℝ) (k : Fin (m + 1)) (α β : V → ℂ) : Continuous (fieldE J k α β) := by
  have h : ∀ i v, Continuous fun s : V → Rotor m => comp i (s v) := fun i v => (continuous_comp i).comp (continuous_apply v)
  have h2 := continuous_pairE (m := m) J
  unfold fieldE; fun_prop

/-- **The mean of `s₀ + i u · s_⊥` has non-negative real part in the tube.** -/
theorem mean_re_nonneg {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (x : V) (k : Fin (m + 1)) {α β : V → ℂ} (h : ∀ v, ‖β v‖ < 2 / 3 * (α v).re)
    {u : Fin (m + 1) → ℝ} (hu : ∑ j, u j ^ 2 ≤ 1) :
    0 ≤ ((∫ s, gform u (s x) * Complex.exp (fieldE J k α β s) ∂spins V m) / ∫ s, Complex.exp (fieldE J k α β s) ∂spins V m).re := by
  set Z := ∫ s, Complex.exp (fieldE J k α β s) ∂spins V m with hZ
  set W := ∫ s, gform u (s x) * Complex.exp (fieldE J k α β s) ∂spins V m with hW
  have hZ0 : Z ≠ 0 := tube_ne_zero hJ x k h
  have hE : Continuous fun s => Complex.exp (fieldE J k α β s) := Complex.continuous_exp.comp (continuous_fieldE J k α β)
  have hg : Continuous fun s : V → Rotor m => gform u (s x) := (continuous_gform u).comp (continuous_apply x)
  have hval : ∀ a : ℂ, ∫ s, famB J Prod.fst (U3 k) u x (z3 α β) a s ∂spins V m = Z + a * W := by
    intro a
    rw [show Z + a * W = 1 * Z + a * W by ring]
    exact int_lin 1 a hE (hg.mul hE) fun s => by rw [famB_fieldE]; ring
  -- a small positive `a` where the integral is not zero
  obtain ⟨a₁, ha₁, hne₁⟩ : ∃ a₁ : ℝ, 0 < a₁ ∧ Z + a₁ * W ≠ 0 := by
    have hc : Continuous fun a : ℝ => Z + a * W := by fun_prop
    have h1 : ∀ᶠ a : ℝ in 𝓝 0, Z + a * W ≠ 0 := hc.continuousAt.eventually_ne (by simpa using hZ0)
    obtain ⟨a, ha, ha'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioi 0)).exists
    exact ⟨a, ha', ha⟩
  have hU : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ a : ℂ, 0 < a.re → Z + a * W ≠ 0 := by
    intro a ha
    rw [← hval]
    exact limit_ne_zero (m := m) (J := J) (w := Prod.fst) (U := U3 k) (u := u) (x₀ := x) hJ (U3_sq k) hu hU (convex_halfSpace_re_gt 0).isPreconnected
      (ζ := fun _ => z3 α β) (a := fun a => a) (fun _ => differentiable_const _) differentiable_id (fun _ _ l => z3_re h l) (fun _ ha => le_of_lt ha)
      (t₁ := 1) (t₂ := 2) one_lt_two (fun t ht => by simpa using lt_of_lt_of_le one_pos ht.1) (z₁ := (a₁ : ℂ)) (by simpa using ha₁)
      (by rw [hval]; exact hne₁) a ha
  by_contra hcon
  push Not at hcon
  set M := W / Z with hM
  have hM0 : M ≠ 0 := by rintro h0; rw [h0] at hcon; simp at hcon
  refine hne (-M⁻¹) ?_ ?_
  · rw [Complex.neg_re, Complex.inv_re, ← neg_div]
    exact div_pos (by linarith) (Complex.normSq_pos.2 hM0)
  · have : W = M * Z := by rw [hM]; field_simp
    rw [this]; field_simp; ring

/-! ## The uniform field, with a field at one more site -/

/-- The energy in the uniform field `z` along the first component and the field `t` along the component `j` at `y`. -/
noncomputable def uniE (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (z t : ℂ) (s : V → Rotor m) : ℂ :=
  pairE J s + z * ∑ v, (comp 0 (s v) : ℂ) + t * comp j (s y)

theorem uniE_eq (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) {z t : ℂ} (h : ‖t‖ < z.re / 2) :
    ∃ (k : Fin (m + 1)) (α β : V → ℂ), (∀ v, ‖β v‖ < 2 / 3 * (α v).re) ∧ ∀ s : V → Rotor m, uniE J y j z t s = fieldE J k α β s := by
  have hz : 0 < z.re := by linarith [norm_nonneg t]
  refine Fin.cases ?_ (fun k => ?_) j
  · refine ⟨0, fun v => z + if v = y then t else 0, fun _ => 0, fun v => ?_, fun s => ?_⟩
    · have h1 := (abs_le.1 (Complex.abs_re_le_norm t)).1
      rw [norm_zero, Complex.add_re]
      by_cases hv : v = y
      · rw [if_pos hv]; linarith
      · rw [if_neg hv]; simp; linarith
    · simp only [uniE, fieldE, add_mul, zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]; ring
  · refine ⟨k, fun _ => z, fun v => if v = y then t else 0, fun v => ?_, fun s => ?_⟩
    · by_cases hv : v = y
      · simp only [if_pos hv]; linarith
      · simp only [if_neg hv, norm_zero]; linarith
    · simp only [uniE, fieldE, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring

theorem continuous_uniE {X : Type*} [TopologicalSpace X] (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) {z t : X → ℂ} {s : X → V → Rotor m}
    (hz : Continuous z) (ht : Continuous t) (hs : Continuous s) : Continuous fun p => uniE J y j (z p) (t p) (s p) := by
  have h1 : ∀ i v, Continuous fun p => comp i (s p v) := fun i v => (continuous_comp i).comp ((continuous_apply v).comp hs)
  have h2 : Continuous fun p => pairE J (s p) := (continuous_pairE J).comp hs
  unfold uniE; fun_prop

/-- The integral of `f` against the weight in these fields. -/
noncomputable def uI (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (f : (V → Rotor m) → ℂ) (z t : ℂ) : ℂ :=
  ∫ s, f s * Complex.exp (uniE J y j z t s) ∂spins V m

theorem uI_diff_z (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) {f : (V → Rotor m) → ℂ} (hf : Continuous f) (t : ℂ) :
    Differentiable ℂ fun z => uI J y j f z t := by
  refine differentiable_integral (K := fun s z => f s * Complex.exp (uniE J y j z t s)) ?_ fun s => ?_
  · exact (hf.comp continuous_fst).mul (Complex.continuous_exp.comp (continuous_uniE J y j continuous_snd continuous_const continuous_fst))
  · unfold uniE; fun_prop

theorem uI_diff_t (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) {f : (V → Rotor m) → ℂ} (hf : Continuous f) (z : ℂ) :
    Differentiable ℂ fun t => uI J y j f z t := by
  refine differentiable_integral (K := fun s t => f s * Complex.exp (uniE J y j z t s)) ?_ fun s => ?_
  · exact (hf.comp continuous_fst).mul (Complex.continuous_exp.comp (continuous_uniE J y j continuous_const continuous_snd continuous_fst))
  · unfold uniE; fun_prop

/-- The partition function in these fields. -/
noncomputable def uZ (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (z t : ℂ) : ℂ := uI (m := m) J y j (fun _ => 1) z t

theorem uZ_ne_zero {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (y : V) (j : Fin (m + 2)) {z t : ℂ} (h : ‖t‖ < z.re / 2) : uZ J y j z t ≠ 0 := by
  obtain ⟨k, α, β, h1, h2⟩ := uniE_eq (m := m) J y j h
  have := tube_ne_zero (m := m) hJ y k h1
  simpa only [uZ, uI, h2, one_mul] using this

/-- The mean of `s₀ + i u · s_⊥` at `x`. -/
noncomputable def gM (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (x : V) (u : Fin (m + 1) → ℝ) (z t : ℂ) : ℂ :=
  uI J y j (fun s => gform u (s x)) z t / uZ J y j z t

theorem continuous_gform_at (u : Fin (m + 1) → ℝ) (x : V) : Continuous fun s : V → Rotor m => gform u (s x) :=
  (continuous_gform u).comp (continuous_apply x)

theorem gM_re {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (y : V) (j : Fin (m + 2)) (x : V) {u : Fin (m + 1) → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) {z t : ℂ}
    (h : ‖t‖ < z.re / 2) : 0 ≤ (gM J y j x u z t).re := by
  obtain ⟨k, α, β, h1, h2⟩ := uniE_eq (m := m) J y j h
  have := mean_re_nonneg (m := m) hJ x k h1 hu
  simpa only [gM, uZ, uI, h2, one_mul] using this

/-- At a real field the mean is bounded. -/
theorem gM_real_le (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (x : V) {u : Fin (m + 1) → ℝ} (hu : ∀ k, |u k| ≤ 1) (h : ℝ) :
    ‖gM J y j x u (h : ℂ) 0‖ ≤ m + 2 := by
  have hreal : ∀ s : V → Rotor m, Complex.exp (uniE J y j (h : ℂ) 0 s) = ((Real.exp (pairE J s + h * ∑ v, comp 0 (s v)) : ℝ) : ℂ) := fun s => by
    rw [uniE, Complex.ofReal_exp]; push_cast; ring_nf
  have hc : Continuous fun s : V → Rotor m => Real.exp (pairE J s + h * ∑ v, comp 0 (s v)) :=
    Real.continuous_exp.comp ((continuous_pairE J).add (continuous_const.mul (continuous_finset_sum _ fun v _ => (continuous_comp 0).comp (continuous_apply v))))
  have hZ : uZ (m := m) J y j (h : ℂ) 0 = ((∫ s : V → Rotor m, Real.exp (pairE J s + h * ∑ v, comp 0 (s v)) ∂spins V m : ℝ) : ℂ) := by
    simp only [uZ, uI, one_mul, hreal]; exact integral_complex_ofReal
  set R := ∫ s : V → Rotor m, Real.exp (pairE J s + h * ∑ v, comp 0 (s v)) ∂spins V m with hR
  have hR0 : 0 ≤ R := integral_nonneg fun s => Real.exp_nonneg _
  have hnum : ‖uI J y j (fun s => gform u (s x)) (h : ℂ) 0‖ ≤ (m + 2) * R := by
    unfold uI
    rw [hR, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_spinsR hc).const_mul _) (Eventually.of_forall fun s => ?_)
    rw [hreal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (norm_gform_le hu _) (Real.exp_nonneg _)
  rw [gM, norm_div, hZ, Complex.norm_real, Real.norm_of_nonneg hR0]
  exact div_le_of_le_mul₀ hR0 (by positivity) hnum

/-- **The derivative of the mean in the field at another site, bounded uniformly in the volume.** -/
theorem deriv_gM_le {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (y : V) (j : Fin (m + 2)) (x : V) {u : Fin (m + 1) → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) {c δ : ℝ}
    (hδ : 0 < δ) (hδc : δ < c) {z : ℂ} (hz : z ∈ Metric.closedBall (c : ℂ) (c - δ)) :
    ‖deriv (fun t => gM J y j x u z t) 0‖ ≤ 24 * (m + 2) * c / δ ^ 2 := by
  have hu1 : ∀ k, |u k| ≤ 1 := fun k => by
    have := (Finset.single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans hu
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hc : 0 < c := hδ.trans hδc
  have hz' : ‖z - c‖ ≤ c - δ := by simpa [dist_eq_norm] using hz
  have hpos : ∀ w ∈ Metric.ball (c : ℂ) c, 0 < w.re := fun w hw => by
    have h1 : ‖w - c‖ < c := by simpa [dist_eq_norm] using hw
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (w - c))).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2; linarith
  have hzre : δ ≤ z.re := by
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (z - c))).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2; linarith
  -- the mean at `z`
  have h1 : ‖gM J y j x u z 0‖ ≤ (m + 2) * (2 * c) / δ := by
    have hd : DifferentiableOn ℂ (fun w => gM J y j x u w 0) (Metric.ball (c : ℂ) c) := fun w hw =>
      ((uI_diff_z J y j (continuous_gform_at u x) 0 w).div (uI_diff_z J y j continuous_const 0 w)
        (uZ_ne_zero hJ y j (by simpa using hpos w hw))).differentiableWithinAt
    have h2 := norm_le_of_re_nonneg hc hd (fun w hw => gM_re hJ y j x hu (by simpa using hpos w hw)) (z := z)
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have h3 := gM_real_le (m := m) J y j x hu1 c
    refine h2.trans ?_
    have h4 : 0 < c - ‖z - c‖ := by linarith
    rw [div_le_div_iff₀ h4 hδ]
    have h5 : ‖gM J y j x u (c : ℂ) 0‖ * (c + ‖z - c‖) ≤ (m + 2) * (2 * c) :=
      mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    have h6 : 0 ≤ ‖gM J y j x u (c : ℂ) 0‖ * (c + ‖z - c‖) := by positivity
    exact mul_le_mul h5 (by linarith) hδ.le (by positivity)
  -- the derivative in `t`
  have hd : DifferentiableOn ℂ (fun t => gM J y j x u z t) (Metric.ball (0 : ℂ) (δ / 2)) := fun t ht =>
    ((uI_diff_t J y j (continuous_gform_at u x) z t).div (uI_diff_t J y j continuous_const z t)
      (uZ_ne_zero hJ y j (by have : ‖t‖ < δ / 2 := by simpa using ht
                             linarith))).differentiableWithinAt
  have h2 := norm_deriv_le_of_re_nonneg (by positivity) hd (fun t ht => gM_re hJ y j x hu (by
    have : ‖t‖ < δ / 2 := by simpa using ht
    linarith))
  refine h2.trans ?_
  calc 6 * ‖gM J y j x u z 0‖ / (δ / 2) ≤ 6 * ((m + 2) * (2 * c) / δ) / (δ / 2) := by gcongr
    _ = _ := by field_simp; ring

/-- The mean of a component at `x`. -/
noncomputable def cM (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (x : V) (i : Fin (m + 2)) (z t : ℂ) : ℂ :=
  uI J y j (fun s => comp i (s x)) z t / uZ J y j z t

/-- **The derivative of the mean of a component**, bounded uniformly in the volume. -/
theorem deriv_mean_le {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (y : V) (j : Fin (m + 2)) (x : V) (i : Fin (m + 2)) {c δ : ℝ}
    (hδ : 0 < δ) (hδc : δ < c) {z : ℂ} (hz : z ∈ Metric.closedBall (c : ℂ) (c - δ)) :
    ‖deriv (fun t => cM J y j x i z t) 0‖ ≤ 24 * (m + 2) * c / δ ^ 2 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · have e : (fun t => cM J y j x 0 z t) = fun t => gM J y j x 0 z t := by funext t; simp only [cM, gM, gform_zero]
    rw [e]; exact deriv_gM_le hJ y j x (by simp) hδ hδc hz
  · have hs : ∀ e : ℝ, e ^ 2 = 1 → ∑ l, (Pi.single k e : Fin (m + 1) → ℝ) l ^ 2 ≤ 1 := fun e he => by
      rw [Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply, he]
    have h1 := deriv_gM_le hJ y j x (hs 1 (by norm_num)) hδ hδc hz
    have h2 := deriv_gM_le hJ y j x (hs (-1) (by norm_num)) hδ hδc hz
    have hzre : 0 < z.re := by
      have hz' : ‖z - c‖ ≤ c - δ := by simpa [dist_eq_norm] using hz
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (z - c))).1
      rw [Complex.sub_re, Complex.ofReal_re] at h2; linarith
    have hZ0 : uZ (m := m) J y j z 0 ≠ 0 := uZ_ne_zero hJ y j (by simpa using hzre)
    have hda : ∀ u : Fin (m + 1) → ℝ, DifferentiableAt ℂ (fun t => gM J y j x u z t) 0 := fun u =>
      (uI_diff_t J y j (continuous_gform_at u x) z 0).div (uI_diff_t J y j continuous_const z 0) hZ0
    have e : (fun t => cM J y j x k.succ z t) = fun t => (gM J y j x (Pi.single k 1) z t - gM J y j x (Pi.single k (-1)) z t) * (2 * Complex.I)⁻¹ := by
      funext t
      have hEc : Continuous fun s : V → Rotor m => Complex.exp (uniE J y j z t s) :=
        Complex.continuous_exp.comp (continuous_uniE J y j continuous_const continuous_const continuous_id)
      have h3 : uI J y j (fun s : V → Rotor m => (comp k.succ (s x) : ℂ)) z t
          = (uI J y j (fun s : V → Rotor m => gform (Pi.single k 1) (s x)) z t - uI J y j (fun s : V → Rotor m => gform (Pi.single k (-1)) (s x)) z t) * (2 * Complex.I)⁻¹ := by
        have h4 := int_lin (f := fun s : V → Rotor m => (comp k.succ (s x) : ℂ) * Complex.exp (uniE J y j z t s))
          (φ := fun s => gform (Pi.single k 1) (s x) * Complex.exp (uniE J y j z t s))
          (ψ := fun s => gform (Pi.single k (-1)) (s x) * Complex.exp (uniE J y j z t s)) (2 * Complex.I)⁻¹ (-(2 * Complex.I)⁻¹)
          ((continuous_gform_at (Pi.single k 1) x).mul hEc) ((continuous_gform_at (Pi.single k (-1)) x).mul hEc)
          (fun s => by simp only [gform_single]; push_cast; field_simp; ring)
        unfold uI
        exact h4.trans (by ring)
      simp only [cM, gM, h3]; ring
    have hdv := (((hda (Pi.single k 1)).hasDerivAt.fun_sub (hda (Pi.single k (-1))).hasDerivAt).mul_const (2 * Complex.I)⁻¹).deriv
    rw [e, hdv, norm_mul, norm_inv, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    have h3 := norm_sub_le (deriv (fun t => gM J y j x (Pi.single k 1) z t) 0) (deriv (fun t => gM J y j x (Pi.single k (-1)) z t) 0)
    calc _ ≤ (24 * (m + 2) * c / δ ^ 2 + 24 * (m + 2) * c / δ ^ 2) * (2 * 1)⁻¹ := by gcongr; linarith
      _ = _ := by ring

end RH.RotorLeeYang
