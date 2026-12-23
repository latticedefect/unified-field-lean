import Vendor.Whole.Dec23.RotorLeeYang.Jets

/-!
# The wave operator at a boundary zero of a polynomial on the flat tube

The flat tube over the forward cone is `Tube v`: `Im v₀ > |Im v_⊥|`, `v ∈ ℂ^{m+1}`. Let the polynomial `G` have no zero in it,
and a zero at the boundary point `v* = i y`, `y` real, null and future-directed or zero, with `dG(v*) ≠ 0`.

`flat_sign`: then `∂₀G(v*) ≠ 0`, `dG(v*)[v*] = 0`, and `Im (□G(v*) / ∂₀G(v*)) ≥ 0`, where `□ = -∂₀² + ∑ ∂ⱼ²`.

Why it is here: in a chart where the tube of the complex sphere is flat, `□` is the Laplacian of the sphere at the zero, and
this sign says that the heat flow moves a boundary zero outwards.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology

variable {m : ℕ}

/-- The flat tube: `Im v₀ > |Im v_⊥|`. -/
def Tube (v : Fin (m + 1) → ℂ) : Prop := 0 < (v 0).im ∧ ∑ j : Fin m, (v j.succ).im ^ 2 < (v 0).im ^ 2

/-- A real vector as a complex one. -/
def cvec (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℂ := fun i => (x i : ℂ)

/-- The time unit vector. -/
def e0 : Fin (m + 1) → ℂ := Pi.single 0 1

@[simp] theorem e0_zero : (e0 : Fin (m + 1) → ℂ) 0 = 1 := by simp [e0]
@[simp] theorem e0_succ (j : Fin m) : (e0 : Fin (m + 1) → ℂ) j.succ = 0 := by simp [e0]
@[simp] theorem cvec_apply (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : cvec x i = (x i : ℂ) := rfl

/-- `□G(v) = -∂₀²G(v) + ∑ ∂ⱼ²G(v)`. -/
noncomputable def box (G : MvPolynomial (Fin (m + 1)) ℂ) (v : Fin (m + 1) → ℂ) : ℂ :=
  -jet2 G v e0 e0 + ∑ j : Fin m, jet2 G v (Pi.single j.succ 1) (Pi.single j.succ 1)

theorem jet1_e0 (G : MvPolynomial (Fin (m + 1)) ℂ) (v : Fin (m + 1) → ℂ) : jet1 G v e0 = eval v (pderiv 0 G) := by
  rw [jet1_apply, Finset.sum_eq_single 0] <;> simp +contextual [e0]

/-- Adding to a point of the closed cone a point of the open cone gives a point of the open cone. -/
theorem cone_add {n : ℕ} {a c : ℝ} {x y : Fin n → ℝ} (ha : 0 ≤ a) (hx : ∑ j, x j ^ 2 ≤ a ^ 2) (hc : 0 < c)
    (hy : ∑ j, y j ^ 2 < c ^ 2) : ∑ j, (x j + y j) ^ 2 < (a + c) ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h2 : ∑ j, x j * y j ≤ a * c := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    exact h1.trans (mul_le_mul hx hy.le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h3 : ∑ j, (x j + y j) ^ 2 = ∑ j, x j ^ 2 + ∑ j, y j ^ 2 + 2 * ∑ j, x j * y j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]; nlinarith

/-- The quadratic form step: if a real symmetric form is `≤ 0` on the forward cone and `≥ 0` on the hyperplane `x₀ = u·x`,
`|u| ≤ 1`, then its trace is `≥` its value at the time vector. `B` is given by its values `β = B(e₀, e₀)`, `γ j = B(e₀, eⱼ)`,
`δ j k = B(eⱼ, e_k)`. -/
theorem trace_ge {n : ℕ} {β : ℝ} {γ u : Fin n → ℝ} {δ : Fin n → Fin n → ℝ} (hu : ∑ j, u j ^ 2 ≤ 1)
    (h1 : ∀ s : ℝ, ∀ x : Fin n → ℝ, 0 < s → ∑ j, x j ^ 2 < s ^ 2 →
      s ^ 2 * β + 2 * s * ∑ j, x j * γ j + ∑ j, ∑ k, x j * x k * δ j k ≤ 0)
    (h2 : ∀ x : Fin n → ℝ, (∑ j, u j * x j) ^ 2 * β + 2 * (∑ j, u j * x j) * ∑ j, x j * γ j
      + ∑ j, ∑ k, x j * x k * δ j k ≥ 0) : β ≤ ∑ j, δ j j := by
  classical
  set r2 := ∑ j, u j ^ 2 with hr2
  set g := ∑ j, u j * γ j with hg
  set d := ∑ j, ∑ k, u j * u k * δ j k with hd
  have hr0 : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the diagonal, from the vectors `(u j ; e j)`
  have hdiag : ∀ j, 0 ≤ u j ^ 2 * β + 2 * u j * γ j + δ j j := by
    intro j
    have := h2 (Pi.single j 1)
    simpa [Pi.single_apply, Finset.sum_ite_eq, ite_mul, mul_ite] using this
  have hsum : 0 ≤ r2 * β + 2 * g + ∑ j, δ j j := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hdiag j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at this
    have e : ∑ j, 2 * u j * γ j = 2 * g := by
      rw [hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at this; exact this
  -- the vector `(|u|² ; u)`
  have hU : 0 ≤ r2 ^ 2 * β + 2 * r2 * g + d := by
    have := h2 u
    have e : ∑ j, u j * u j = r2 := Finset.sum_congr rfl fun j _ => by ring
    rw [e] at this; exact this
  -- the cone vectors `(1 ; s u)`, `|s| < 1`
  have hC : ∀ s : ℝ, |s| < 1 → β + 2 * s * g + s ^ 2 * d ≤ 0 := by
    intro s hs
    have hs2 : s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have := h1 1 (fun j => s * u j) one_pos (by
      simp only [mul_pow, ← Finset.mul_sum]; nlinarith)
    have e1 : ∑ j, s * u j * γ j = s * g := by rw [hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, ∑ k, s * u j * (s * u k) * δ j k = s ^ 2 * d := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2] at this; linarith
  have hC1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → β + 2 * s * g + s ^ 2 * d ≤ 0 := by
    intro s hs0 hs1
    have hcont : Continuous fun s : ℝ => β + 2 * s * g + s ^ 2 * d := by fun_prop
    have : s ∈ closure (Set.Ioo (-1 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact ⟨by linarith, hs1⟩
    exact closure_minimal (fun x hx => hC x (abs_lt.2 hx)) (isClosed_le hcont continuous_const) this
  suffices h : (1 + r2) * β + 2 * g ≤ 0 by linarith
  have hA := hC1 1 zero_le_one le_rfl
  rcases lt_or_eq_of_le hu with hlt | heq
  · -- `(1 - r2) ((1 + r2) β + 2 g) ≤ 0`
    have : (1 - r2) * ((1 + r2) * β + 2 * g) ≤ 0 := by nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hlt) hcon]
  · rw [heq] at hU ⊢
    have h0 : β + 2 * g + d = 0 := by linarith
    have hgd : 0 ≤ g + d := by
      by_contra hcon
      push Not at hcon
      -- take `s = 1 - t` with small `t`
      have hk : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (t * d - 2 * (g + d)) ≤ 0 := by
        intro t ht0 ht1
        have := hC1 (1 - t) (by linarith) (by linarith)
        nlinarith
      set t := min 1 (-(g + d) / (|d| + 1)) with ht
      have hdp : 0 < |d| + 1 := by positivity
      have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) hdp)
      have ht1 : t ≤ 1 := min_le_left _ _
      have ht2 : t * (|d| + 1) ≤ -(g + d) := (le_div_iff₀ hdp).1 (min_le_right _ _)
      have h5 := hk t ht0.le ht1
      have h6 : 0 < t * d - 2 * (g + d) := by nlinarith [neg_abs_le d]
      nlinarith [mul_pos ht0 h6]
    linarith

section Sign

variable {G : MvPolynomial (Fin (m + 1)) ℂ} (hG : ∀ v, Tube v → eval v G ≠ 0) {y : Fin (m + 1) → ℝ} (hy0 : 0 ≤ y 0)
  (hy : ∑ j : Fin m, y j.succ ^ 2 = y 0 ^ 2)

include hG hy0 hy

omit hG in
theorem tube_near {w : Fin (m + 1) → ℂ} (hw : Tube w) : Tube (Complex.I • cvec y + w) := by
  refine ⟨?_, ?_⟩
  · simp; linarith [hw.1]
  · have := cone_add (x := fun j => y j.succ) (y := fun j => (w j.succ).im) hy0 hy.le hw.1 hw.2
    simpa using this

omit hG hy0 hy in
theorem tube_smul {w : Fin (m + 1) → ℂ} (hw : Tube w) {t : ℝ} (ht : 0 < t) : Tube ((t : ℂ) • w) := by
  refine ⟨by simpa using mul_pos ht hw.1, ?_⟩
  have : ∀ j : Fin (m + 1), (((t : ℂ) • w) j).im = t * (w j).im := fun j => by simp
  simp only [this, mul_pow, ← Finset.mul_sum]
  exact mul_lt_mul_of_pos_left hw.2 (by positivity)

omit hG hy0 hy in
theorem isOpen_tube : IsOpen {v : Fin (m + 1) → ℂ | Tube v} :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))).inter
    (isOpen_lt (continuous_finset_sum _ fun j _ => (Complex.continuous_im.comp (continuous_apply _)).pow 2)
      ((Complex.continuous_im.comp (continuous_apply 0)).pow 2))

omit hG hy0 hy in
theorem tube_I_e0 : Tube (Complex.I • (e0 : Fin (m + 1) → ℂ)) := by
  refine ⟨by simp, ?_⟩; simp

/-- **First-order step.** If `G(v*) = 0`, the derivative at `v*` is not zero in the directions of the tube. -/
theorem jet1_ne_zero (h0 : eval (Complex.I • cvec y) G = 0) (hd : jet1 G (Complex.I • cvec y) ≠ 0)
    {w : Fin (m + 1) → ℂ} (hw : Tube w) : jet1 G (Complex.I • cvec y) w ≠ 0 := by
  obtain ⟨ρ, hρ, h1, -⟩ := exists_jet G
  obtain ⟨w', hw'⟩ : ∃ w', jet1 G (Complex.I • cvec y) w' ≠ 0 := by
    by_contra h; push Not at h; exact hd (LinearMap.ext h)
  set v := Complex.I • cvec y
  -- the ball of parameters `b` with `w + b w'` in the tube
  have hcont : Continuous fun b : ℂ => w + b • w' := by fun_prop
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 (isOpen_tube.preimage hcont) 0 (by simpa using hw)
  let K : ℝ → ℂ → ℂ := fun t b => jet1 G v (w + b • w') + t * ρ (v, w + b • w', t)
  have hK : Continuous (Function.uncurry K) := by
    have : Continuous fun b : ℂ => jet1 G v (w + b • w') := by simp only [map_add, map_smul]; fun_prop
    simp only [K, Function.uncurry_def]; fun_prop
  have hKe : ∀ (t : ℝ) (b : ℂ), (t : ℂ) * K t b = eval (v + (t : ℂ) • (w + b • w')) G := fun t b => by
    rw [h1, h0]; simp only [K]; ring
  have hdiff : ∀ t, Differentiable ℂ (K t) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [K, map_add, map_smul, Complex.ofReal_zero, zero_mul, add_zero]; fun_prop
    · have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      have : K t = fun b => (t : ℂ)⁻¹ * eval (v + (t : ℂ) • (w + b • w')) G := by
        funext b; rw [← hKe]; field_simp
      rw [this]
      refine Differentiable.const_mul ?_ _
      exact (show Differentiable ℂ fun b : ℂ => eval (v + (t : ℂ) • (w + b • w')) G from by
        simp only [MvPolynomial.eval_eq]; fun_prop)
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ∈ Metric.ball (0 : ℂ) r, K t b ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht b hb h
    refine hG _ (tube_near hy0 hy (tube_smul (hrT hb) ht)) ?_
    rw [← hKe, h, mul_zero]
  intro hzero
  -- a point of the ball where the limit is not zero
  have hz1 : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  refine hurwitz_param hK hdiff nhdsWithin_le_nhds Metric.isOpen_ball (convex_ball _ _).isPreconnected hne hz1 ?_ 0
    (Metric.mem_ball_self hr) ?_
  · simp only [K, map_add, map_smul, hzero, zero_add, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (by positivity : r / 2 ≠ 0)) hw'
  · simp [K, hzero]

/-- The derivative at the boundary zero is `A (w₀ - u · w_⊥)` with `A = ∂₀G(v*) ≠ 0`, `u` real and `|u| ≤ 1`. -/
theorem jet1_form (h0 : eval (Complex.I • cvec y) G = 0) (hd : jet1 G (Complex.I • cvec y) ≠ 0) :
    jet1 G (Complex.I • cvec y) e0 ≠ 0 ∧ ∃ u : Fin m → ℝ, ∑ j, u j ^ 2 ≤ 1 ∧
      ∀ w : Fin (m + 1) → ℂ, jet1 G (Complex.I • cvec y) w
        = jet1 G (Complex.I • cvec y) e0 * (w 0 - ∑ j : Fin m, u j * w j.succ) := by
  have key := fun w hw => jet1_ne_zero hG hy0 hy h0 hd (w := w) hw
  set ℓ := jet1 G (Complex.I • cvec y)
  have hA : ℓ e0 ≠ 0 := by
    have := key _ tube_I_e0
    rw [map_smul] at this
    exact fun h => this (by rw [h, smul_zero])
  refine ⟨hA, ?_⟩
  set A := ℓ e0
  let c : Fin m → ℂ := fun j => -ℓ (Pi.single j.succ 1) / A
  have hform : ∀ w : Fin (m + 1) → ℂ, ℓ w = A * (w 0 - ∑ j : Fin m, c j * w j.succ) := by
    intro w
    have hw : w = w 0 • e0 + ∑ j : Fin m, w j.succ • (Pi.single j.succ 1 : Fin (m + 1) → ℂ) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [Finset.sum_apply, (Fin.succ_ne_zero _).symm]
      · simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_sum, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [A, mul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]; simp only [c]; field_simp
  have hreal : ∀ x : Fin m → ℝ, (∑ j, c j * (x j : ℂ)).im ≤ 0 := by
    intro x
    by_contra hcon
    push Not at hcon
    refine key (Fin.cons (∑ j, c j * (x j : ℂ)) fun j => (x j : ℂ)) ⟨by simpa using hcon, ?_⟩ ?_
    · have := pow_pos hcon 2; simpa using this
    · rw [hform]; simp
  have hc : ∀ j, (c j).im = 0 := by
    intro j
    have h1 := hreal (Pi.single j 1)
    have h2 := hreal (Pi.single j (-1))
    simp [Pi.single_apply] at h1 h2
    linarith
  have hcr : ∀ j, c j = ((c j).re : ℂ) := fun j => Complex.ext rfl (by simp [hc j])
  refine ⟨fun j => (c j).re, ?_, fun w => ?_⟩
  · by_contra hcon
    push Not at hcon
    set r2 := ∑ j, (c j).re ^ 2 with hr2
    refine key (Complex.I • Fin.cons (r2 : ℂ) fun j => c j) ⟨by simp; linarith, ?_⟩ ?_
    · have : ∀ j : Fin m, ((Complex.I • (Fin.cons (r2 : ℂ) fun j => c j : Fin (m + 1) → ℂ)) j.succ).im = (c j).re := by
        intro j; simp
      simp only [this]
      simp; nlinarith
    · rw [hform]
      have : ∑ j : Fin m, c j * (Complex.I • (Fin.cons (r2 : ℂ) fun j => c j : Fin (m + 1) → ℂ)) j.succ = Complex.I * r2 := by
        rw [hr2]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
        rw [← hcr j]; ring
      rw [this]; simp
  · rw [hform]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [← hcr j]

/-- **Second-order step.** For real `x` with `dG(v*)[x] = 0`: `Im (G''(v*)[x, x] / ∂₀G(v*)) ≥ 0`. -/
theorem jet2_nonneg (h0 : eval (Complex.I • cvec y) G = 0) (hA : jet1 G (Complex.I • cvec y) e0 ≠ 0)
    {x : Fin (m + 1) → ℝ} (hx : jet1 G (Complex.I • cvec y) (cvec x) = 0) :
    0 ≤ (jet2 G (Complex.I • cvec y) (cvec x) (cvec x) / jet1 G (Complex.I • cvec y) e0).im := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_jet G
  set v := Complex.I • cvec y
  set A := jet1 G v e0
  let K : ℝ → ℂ → ℂ := fun t b => b * A + ρ (v, cvec x + ((t : ℂ) * b) • e0, t)
  have hK : Continuous (Function.uncurry K) := by simp only [K, Function.uncurry_def]; fun_prop
  have hKe : ∀ (t : ℝ) (b : ℂ), (t : ℂ) ^ 2 * K t b = eval (v + (t : ℂ) • (cvec x + ((t : ℂ) * b) • e0)) G := fun t b => by
    rw [h1, h0, map_add, map_smul, hx]; simp only [K, A, smul_eq_mul]; ring
  have hdiff : ∀ t, Differentiable ℂ (K t) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [K, Complex.ofReal_zero, zero_mul, zero_smul, add_zero]; fun_prop
    · have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      have : K t = fun b => ((t : ℂ) ^ 2)⁻¹ * eval (v + (t : ℂ) • (cvec x + ((t : ℂ) * b) • e0)) G := by
        funext b; rw [← hKe]; field_simp
      rw [this]
      refine Differentiable.const_mul ?_ _
      simp only [MvPolynomial.eval_eq]; fun_prop
  have hU : IsOpen {b : ℂ | 0 < b.im} := isOpen_lt continuous_const Complex.continuous_im
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ∈ {b : ℂ | 0 < b.im}, K t b ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht b hb h
    have ht : 0 < t := ht
    have hb : 0 < b.im := hb
    have hT : Tube (v + (t : ℂ) • (cvec x + ((t : ℂ) * b) • e0)) := by
      have := tube_near hy0 hy (tube_smul (tube_I_e0 (m := m)) (show 0 < t ^ 2 * b.im by positivity))
      have e2 : ∀ i, ((v + (t : ℂ) • (cvec x + ((t : ℂ) * b) • e0) : Fin (m + 1) → ℂ) i).im
          = ((Complex.I • cvec y + ((t ^ 2 * b.im : ℝ) : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) i).im := by
        intro i
        have hr : (e0 : Fin (m + 1) → ℂ) i = (((e0 : Fin (m + 1) → ℂ) i).re : ℂ) := by
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        have hvi : (v i).im = y i := by simp [v]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cvec_apply]
        rw [hr]
        simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.im_mul_ofReal, Complex.ofReal_im, Complex.I_im, hvi]
        ring
      refine ⟨by rw [e2]; exact this.1, ?_⟩
      simp only [e2]; exact this.2
    refine hG _ hT ?_
    rw [← hKe, h, mul_zero]
  have hK0 : ∀ b, K 0 b = b * A + 1 / 2 * jet2 G v (cvec x) (cvec x) := by
    intro b; simp only [K, Complex.ofReal_zero, zero_mul, zero_smul, add_zero, h2]
  -- a point of the half-plane where the limit is not zero
  obtain ⟨b₁, hb₁, hKb⟩ : ∃ b₁ : ℂ, 0 < b₁.im ∧ K 0 b₁ ≠ 0 := by
    by_cases h : K 0 Complex.I = 0
    · refine ⟨2 * Complex.I, by simp, fun h' => hA ?_⟩
      rw [hK0] at h h'
      have : Complex.I * A = 0 := by linear_combination h' - h
      simpa using this
    · exact ⟨Complex.I, by simp, h⟩
  have hz := hurwitz_param hK hdiff nhdsWithin_le_nhds hU (convex_halfSpace_im_gt 0).isPreconnected hne hb₁ hKb
  by_contra hcon
  push Not at hcon
  refine hz (-(1 / 2) * (jet2 G v (cvec x) (cvec x) / A)) ?_ ?_
  · show 0 < (-(1 / 2) * (jet2 G v (cvec x) (cvec x) / A)).im
    have : (-(1 / 2) * (jet2 G v (cvec x) (cvec x) / A)).im = -(1 / 2) * (jet2 G v (cvec x) (cvec x) / A).im := by
      rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
    rw [this]; linarith
  · rw [hK0]; field_simp; ring

/-- A polynomial restricted to the line `ζ ↦ ζ x`. -/
noncomputable def line (G : MvPolynomial (Fin (m + 1)) ℂ) (x : Fin (m + 1) → ℂ) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (x i) * Polynomial.X) G

omit hG hy0 hy in
theorem eval_line (G : MvPolynomial (Fin (m + 1)) ℂ) (x : Fin (m + 1) → ℂ) (ζ : ℂ) :
    (line G x).eval ζ = eval (ζ • x) G := by
  have : (Polynomial.evalRingHom ζ).comp (aeval fun i => Polynomial.C (x i) * Polynomial.X :
      MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom = eval (ζ • x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp; ring
  exact congrArg (fun f : MvPolynomial (Fin (m + 1)) ℂ →+* ℂ => f G) this

omit hG hy0 hy in
theorem eval_derivative_line (G : MvPolynomial (Fin (m + 1)) ℂ) (x : Fin (m + 1) → ℂ) (ζ : ℂ) :
    (line G x).derivative.eval ζ = jet1 G (ζ • x) x := by
  obtain ⟨ρ, hρ, h1, -⟩ := exists_jet G
  have hd : HasDerivAt (fun z => (line G x).eval z) (jet1 G (ζ • x) x) ζ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Tendsto (fun t : ℂ => jet1 G (ζ • x) x + t * ρ (ζ • x, x, t)) (𝓝[≠] (0 : ℂ))
        (𝓝 (jet1 G (ζ • x) x + 0 * ρ (ζ • x, x, 0))) := by
      refine (Continuous.tendsto ?_ (0 : ℂ)).mono_left nhdsWithin_le_nhds
      fun_prop
    rw [zero_mul, add_zero] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    rw [eval_line, eval_line, add_smul, h1, smul_eq_mul]; field_simp; ring
  exact ((line G x).hasDerivAt ζ).unique hd

/-- **The sign of the wave operator at a boundary zero.** -/
theorem flat_sign (h0 : eval (Complex.I • cvec y) G = 0) (hd : jet1 G (Complex.I • cvec y) ≠ 0) :
    jet1 G (Complex.I • cvec y) e0 ≠ 0 ∧ jet1 G (Complex.I • cvec y) (cvec y) = 0 ∧
      0 ≤ (box G (Complex.I • cvec y) / jet1 G (Complex.I • cvec y) e0).im := by
  obtain ⟨hA, u, hu, hform⟩ := jet1_form hG hy0 hy h0 hd
  set v := Complex.I • cvec y with hv
  set A := jet1 G v e0 with hAdef
  have hU : IsOpen {b : ℂ | 0 < b.im} := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected {b : ℂ | 0 < b.im} := (convex_halfSpace_im_gt 0).isPreconnected
  rcases eq_or_lt_of_le hy0 with hy00 | hypos
  · -- the vertex `y = 0`
    have hyz : y = 0 := by
      rw [← hy00] at hy
      have h1 : ∀ j ∈ Finset.univ, y (Fin.succ j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (by simpa using hy)
      funext i
      refine Fin.cases hy00.symm (fun j => ?_) i
      simpa using h1 j (Finset.mem_univ j)
    have hv0 : v = 0 := by rw [hv, hyz]; funext i; simp
    refine ⟨hA, by rw [hyz]; exact (congrArg _ (by funext i; simp)).trans (map_zero _), ?_⟩
    -- the real symmetric form `B x x' = Im (G''(0)[x, x'] / A)`
    have hexp : ∀ x : Fin (m + 1) → ℝ, (jet2 G v (cvec x) (cvec x) / A).im
        = x 0 ^ 2 * (jet2 G v e0 e0 / A).im
          + 2 * x 0 * ∑ j : Fin m, x j.succ * (jet2 G v e0 (Pi.single j.succ 1) / A).im
          + ∑ j : Fin m, ∑ k : Fin m, x j.succ * x k.succ * (jet2 G v (Pi.single j.succ 1) (Pi.single k.succ 1) / A).im := by
      intro x
      have hx : cvec x = (x 0 : ℂ) • e0 + ∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [Finset.sum_apply, (Fin.succ_ne_zero _).symm]
        · simp [Finset.sum_apply, Pi.single_apply]
      have e : jet2 G v (cvec x) (cvec x) / A = ((x 0 ^ 2 : ℝ) : ℂ) * (jet2 G v e0 e0 / A)
          + ((2 * x 0 : ℝ) : ℂ) * ∑ j : Fin m, ((x j.succ : ℝ) : ℂ) * (jet2 G v e0 (Pi.single j.succ 1) / A)
          + ∑ j : Fin m, ∑ k : Fin m, ((x j.succ * x k.succ : ℝ) : ℂ) * (jet2 G v (Pi.single j.succ 1) (Pi.single k.succ 1) / A) := by
        have hs : jet2 G v (∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ)) e0
            = jet2 G v e0 (∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ)) := jet2_symm _ _ _ _
        have hS0 : jet2 G v e0 (∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ))
            = ∑ j : Fin m, (x j.succ : ℂ) * jet2 G v e0 (Pi.single j.succ 1) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        have hSS : jet2 G v (∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ))
              (∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ))
            = ∑ j : Fin m, (x j.succ : ℂ) * ∑ k : Fin m, (x k.succ : ℂ) * jet2 G v (Pi.single j.succ 1) (Pi.single k.succ 1) := by
          rw [map_sum (jet2 G v), LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
        rw [hx]
        generalize hSdef : (∑ j : Fin m, (x j.succ : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ)) = S at hs hS0 hSS ⊢
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs, hS0, hSS]
        have s1 : ∑ j : Fin m, ((x j.succ : ℝ) : ℂ) * (jet2 G v e0 (Pi.single j.succ 1) / A)
            = (∑ j : Fin m, (x j.succ : ℂ) * jet2 G v e0 (Pi.single j.succ 1)) / A := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
        have s2 : ∑ j : Fin m, ∑ k : Fin m, ((x j.succ * x k.succ : ℝ) : ℂ) * (jet2 G v (Pi.single j.succ 1) (Pi.single k.succ 1) / A)
            = (∑ j : Fin m, (x j.succ : ℂ) * ∑ k : Fin m, (x k.succ : ℂ) * jet2 G v (Pi.single j.succ 1) (Pi.single k.succ 1)) / A := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [s1, s2]; push_cast; ring
      rw [e]
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum]
    have hle : ∀ x : Fin (m + 1) → ℝ, 0 < x 0 → ∑ j : Fin m, x j.succ ^ 2 < x 0 ^ 2 →
        (jet2 G v (cvec x) (cvec x) / A).im ≤ 0 := by
      intro x hx0 hx
      -- `ζ ↦ G(ζ x)` has a simple zero at `0` and no zero in the upper half-plane
      have hroot : (line G (cvec x)).eval 0 = 0 := by rw [eval_line, zero_smul, ← hv0]; exact h0
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.2 hroot
      rw [Polynomial.C_0, sub_zero] at hR
      have hRne : ∀ z : ℂ, 0 < z.im → R.eval z ≠ 0 := by
        intro z hz h
        have hT : Tube (z • cvec x) := by
          have e : ∀ i, ((z • cvec x) i).im = z.im * x i := fun i => by simp
          refine ⟨by rw [e]; positivity, ?_⟩
          simp only [e, mul_pow, ← Finset.mul_sum]
          exact mul_lt_mul_of_pos_left hx (by positivity)
        refine hG _ hT ?_
        rw [← eval_line, hR, Polynomial.eval_mul, h, mul_zero]
      obtain ⟨ρ, hρ, h1, h2⟩ := exists_jet G
      have hlinpos : jet1 G v (cvec x) = A * ((x 0 - ∑ j : Fin m, u j * x j.succ : ℝ) : ℂ) := by
        rw [hform]; simp
      have hpos : 0 < x 0 - ∑ j : Fin m, u j * x j.succ := by
        have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u fun j : Fin m => x j.succ
        have : (∑ j : Fin m, u j * x j.succ) ^ 2 < x 0 ^ 2 := by
          refine hc.trans_lt ?_
          have : 0 ≤ ∑ j : Fin m, x j.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
        linarith [(abs_lt_of_sq_lt_sq' this hx0.le).2]
      have hun := jet_unique (a := 0) (b := R.eval 0) (r := fun t => (R.divX).eval t) (a' := 0) (b' := jet1 G v (cvec x))
        (r' := fun t => ρ (v, cvec x, t)) (R.divX.continuous.continuousAt)
        (Continuous.continuousAt (by fun_prop)) (fun t => by
          have h3 := h1 v (cvec x) t
          rw [h0] at h3
          rw [← h3]
          simp only [hv0, zero_add]
          rw [← eval_line, hR, Polynomial.eval_mul, Polynomial.eval_X]
          conv_rhs => rw [← Polynomial.divX_mul_X_add R]
          simp [Polynomial.coeff_zero_eq_eval_zero]; ring)
      have hR0 : R.eval 0 = A * ((x 0 - ∑ j : Fin m, u j * x j.succ : ℝ) : ℂ) := hun.2.1.trans hlinpos
      have hR0ne : R.eval 0 ≠ 0 := by
        rw [hR0]; exact mul_ne_zero hA (by exact_mod_cast hpos.ne')
      have hlog := im_logDeriv_nonpos hRne (z := 0) (by simp) hR0ne
      have hder : R.derivative.eval 0 = 1 / 2 * jet2 G v (cvec x) (cvec x) := by
        rw [← h2, ← hun.2.2]
        conv_lhs => rw [← Polynomial.divX_mul_X_add R]
        simp
      rw [hder, hR0] at hlog
      have e : 1 / 2 * jet2 G v (cvec x) (cvec x) / (A * ((x 0 - ∑ j : Fin m, u j * x j.succ : ℝ) : ℂ))
          = ((1 / 2 / (x 0 - ∑ j : Fin m, u j * x j.succ) : ℝ) : ℂ) * (jet2 G v (cvec x) (cvec x) / A) := by
        have : ((x 0 - ∑ j : Fin m, u j * x j.succ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        rw [Complex.ofReal_div]; field_simp; push_cast; ring
      rw [e, Complex.im_ofReal_mul] at hlog
      by_contra hcon
      push Not at hcon
      have : 0 < 1 / 2 / (x 0 - ∑ j : Fin m, u j * x j.succ) := by positivity
      nlinarith [mul_pos this hcon]
    have htr := trace_ge (β := (jet2 G v e0 e0 / A).im) (γ := fun j => (jet2 G v e0 (Pi.single j.succ 1) / A).im)
      (δ := fun j k => (jet2 G v (Pi.single j.succ 1) (Pi.single k.succ 1) / A).im) hu
      (fun s x hs hx => by
        have := hle (Fin.cons s x) (by simpa using hs) (by simpa using hx)
        rw [hexp] at this; simpa using this)
      (fun x => by
        have := jet2_nonneg hG hy0 hy h0 hA (x := Fin.cons (∑ j, u j * x j) x) (by
          rw [hform]; simp)
        rw [← hv, ← hAdef, hexp] at this; simpa using this)
    have e : (box G v / A).im = -(jet2 G v e0 e0 / A).im
        + ∑ j : Fin m, (jet2 G v (Pi.single j.succ 1) (Pi.single j.succ 1) / A).im := by
      rw [box, add_div, Complex.add_im, neg_div, Complex.neg_im, Finset.sum_div, Complex.im_sum]
    rw [e]; linarith
  · -- the smooth part of the boundary, `y₀ > 0`
    set n : Fin m → ℝ := fun j => y j.succ / y 0 with hn
    set ν : Fin (m + 1) → ℝ := Fin.cons 1 n with hν
    have hn1 : ∑ j, n j ^ 2 = 1 := by
      simp only [hn, div_pow, ← Finset.sum_div, hy]; field_simp
    have hyν : cvec y = (y 0 : ℂ) • cvec ν := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hν]
      · simp only [cvec_apply, Pi.smul_apply, hν, Fin.cons_succ, hn, smul_eq_mul]; push_cast
        have : (y 0 : ℂ) ≠ 0 := by exact_mod_cast hypos.ne'
        field_simp
    have hvν : v = (Complex.I * y 0) • cvec ν := by rw [hv, hyν, smul_smul]
    have hνz : ∀ ζ : ℂ, 0 < ζ.im → ∀ s : ℝ, 0 < s → Tube (ζ • cvec ν + (s : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) := by
      intro ζ hζ s hs
      have h1 : ∀ i, ((ζ • cvec ν + (s : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) i).im
          = ((Complex.I • cvec (fun i => ζ.im * ν i) + (s : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) i).im := by
        intro i; simp
      have h2 := tube_near (y := fun i => ζ.im * ν i) (by simp [hν]; exact hζ.le)
        (by simp only [hν, Fin.cons_succ, Fin.cons_zero, mul_pow, ← Finset.mul_sum, hn1]; ring)
        (tube_smul (tube_I_e0 (m := m)) hs)
      exact ⟨by rw [h1]; exact h2.1, by simp only [h1]; exact h2.2⟩
    have hI : 0 < (Complex.I * y 0).im := by simpa using hypos
    -- `G` vanishes on the line of `ν`
    have hlineU : ∀ z : ℂ, 0 < z.im → (line G (cvec ν)).eval z = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨z₁, hz₁, hne₁⟩ := hcon
      let K : ℝ → ℂ → ℂ := fun s z => eval (z • cvec ν + (s : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) G
      have hK : Continuous (Function.uncurry K) := (MvPolynomial.continuous_eval G).comp (by fun_prop)
      have hdiff : ∀ s, Differentiable ℂ (K s) := fun s => by
        simp only [K, MvPolynomial.eval_eq]; fun_prop
      have hK0 : ∀ z, K 0 z = (line G (cvec ν)).eval z := fun z => by rw [eval_line]; simp [K]
      refine hurwitz_param (l := 𝓝[>] (0 : ℝ)) hK hdiff nhdsWithin_le_nhds hU hUc ?_ hz₁ (by rw [hK0]; exact hne₁)
        (Complex.I * y 0) hI (by rw [hK0, eval_line, ← hvν]; exact h0)
      filter_upwards [self_mem_nhdsWithin] with s hs z hz
      exact hG _ (hνz z hz s hs)
    have hline : line G (cvec ν) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (s := Set.range fun k : ℕ => ((k + 1 : ℕ) : ℂ) * Complex.I)
        ?_ (Set.infinite_range_of_injective ?_))
      · rintro _ ⟨k, rfl⟩
        exact hlineU _ (by simp; positivity)
      · intro a b hab
        have := mul_right_cancel₀ Complex.I_ne_zero hab
        exact_mod_cast Nat.succ_injective (by exact_mod_cast this)
    have hdν : ∀ ζ : ℂ, jet1 G (ζ • cvec ν) (cvec ν) = 0 := fun ζ => by rw [← eval_derivative_line, hline]; simp
    have hdy : jet1 G v (cvec y) = 0 := by rw [hyν, map_smul, hvν, hdν, smul_zero]
    -- the derivative is `A` times the null form of `ν`
    have hun : ∑ j, u j * n j = 1 := by
      have h1 := hdν (Complex.I * y 0)
      rw [← hvν, hform] at h1
      have h2 : (1 : ℂ) - ∑ j : Fin m, (u j : ℂ) * (n j : ℂ) = 0 := by
        have := (mul_eq_zero.1 h1).resolve_left hA
        simpa [hν] using this
      have : ((∑ j, u j * n j : ℝ) : ℂ) = 1 := by push_cast; linear_combination -h2
      exact_mod_cast this
    have hueq : u = n := by
      have h1 : ∑ j, (u j - n j) ^ 2 = ∑ j, u j ^ 2 + ∑ j, n j ^ 2 - 2 * ∑ j, u j * n j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j, (u j - n j) ^ 2 = 0 := le_antisymm (by rw [h1, hun, hn1]; linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 j (Finset.mem_univ j)
      nlinarith
    -- `ζ ↦ ∂₀G(ζ ν)` has no zero in the upper half-plane
    have hder : ∀ z : ℂ, 0 < z.im → (line (pderiv 0 G) (cvec ν)).eval z ≠ 0 := by
      obtain ⟨ρ, hρ, h1, -⟩ := exists_jet G
      let K : ℝ → ℂ → ℂ := fun s z => Complex.I * (line (pderiv 0 G) (cvec ν)).eval z
        + s * ρ (z • cvec ν, Complex.I • e0, s)
      have hK : Continuous (Function.uncurry K) := by
        have : Continuous fun z : ℂ => (line (pderiv 0 G) (cvec ν)).eval z := Polynomial.continuous _
        simp only [K, Function.uncurry_def]; fun_prop
      have hKe : ∀ (s : ℝ) (z : ℂ), (s : ℂ) * K s z = eval (z • cvec ν + (s : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) G := by
        intro s z
        rw [h1, ← eval_line, hline, map_smul, jet1_e0, ← eval_line]; simp only [K, Polynomial.eval_zero, smul_eq_mul]; ring
      have hdiff : ∀ s, Differentiable ℂ (K s) := by
        intro s
        by_cases hs : s = 0
        · subst hs
          simp only [K, Complex.ofReal_zero, zero_mul, add_zero]
          exact (Polynomial.differentiable _).const_mul _
        · have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
          have : K s = fun z => (s : ℂ)⁻¹ * eval (z • cvec ν + (s : ℂ) • (Complex.I • (e0 : Fin (m + 1) → ℂ))) G := by
            funext z; rw [← hKe]; field_simp
          rw [this]
          refine Differentiable.const_mul ?_ _
          simp only [MvPolynomial.eval_eq]; fun_prop
      have hK0 : ∀ z, K 0 z = Complex.I * (line (pderiv 0 G) (cvec ν)).eval z := fun z => by simp [K]
      have h2 := hurwitz_param (l := 𝓝[>] (0 : ℝ)) hK hdiff nhdsWithin_le_nhds hU hUc (by
        filter_upwards [self_mem_nhdsWithin] with s hs z hz h
        refine hG _ (hνz z hz s hs) ?_
        rw [← hKe, h, mul_zero]) hI (by
          rw [hK0, eval_line, ← hvν, ← jet1_e0]; exact mul_ne_zero Complex.I_ne_zero hA)
      intro z hz h
      exact h2 z hz (by rw [hK0, h, mul_zero])
    have hAeval : (line (pderiv 0 G) (cvec ν)).eval (Complex.I * y 0) = A := by rw [eval_line, ← hvν, ← jet1_e0]
    have h3 := im_logDeriv_nonpos hder hI.le (by rw [hAeval]; exact hA)
    rw [hAeval, eval_derivative_line, ← hvν] at h3
    -- `G''[x_j, x_j]` for `x_j = e_j + n_j e₀`
    have h4 : ∀ j : Fin m, 0 ≤ (jet2 G v (cvec (Fin.cons (n j) (Pi.single j 1))) (cvec (Fin.cons (n j) (Pi.single j 1))) / A).im := by
      intro j
      refine jet2_nonneg hG hy0 hy h0 hA ?_
      have e : ∑ k : Fin m, (n k : ℂ) * ((Pi.single j 1 : Fin m → ℝ) k : ℂ) = n j := by
        rw [Finset.sum_eq_single j] <;> simp +contextual
      rw [hform, hueq]
      simp only [cvec_apply, Fin.cons_zero, Fin.cons_succ, e, sub_self, mul_zero]
    have hmix : jet1 (pderiv 0 G) v (cvec ν) = jet2 G v e0 e0 + ∑ j : Fin m, (n j : ℂ) * jet2 G v e0 (Pi.single j.succ 1) := by
      have hx : cvec ν = e0 + ∑ j : Fin m, (n j : ℂ) • (Pi.single j.succ 1 : Fin (m + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [hν, Finset.sum_apply, (Fin.succ_ne_zero _).symm]
        · simp [hν, Finset.sum_apply, Pi.single_apply]
      have h5 : ∀ w, jet1 (pderiv 0 G) v w = jet2 G v e0 w := by
        intro w
        rw [jet2]
        simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single 0] <;> simp +contextual [e0]
      rw [h5, hx, map_add, map_sum]; simp only [map_smul, smul_eq_mul]
    have h6 : ∑ j : Fin m, jet2 G v (cvec (Fin.cons (n j) (Pi.single j 1))) (cvec (Fin.cons (n j) (Pi.single j 1)))
        = box G v + 2 * jet1 (pderiv 0 G) v (cvec ν) := by
      have hx : ∀ j : Fin m, cvec (Fin.cons (n j) (Pi.single j 1)) = (n j : ℂ) • e0 + (Pi.single j.succ 1 : Fin (m + 1) → ℂ) := by
        intro j; funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [(Fin.succ_ne_zero _).symm]
        · by_cases hjk : k = j
          · subst hjk; simp
          · simp [Pi.single_apply, hjk]
      have hterm : ∀ j : Fin m, jet2 G v (cvec (Fin.cons (n j) (Pi.single j 1))) (cvec (Fin.cons (n j) (Pi.single j 1)))
          = (n j : ℂ) ^ 2 * jet2 G v e0 e0 + 2 * ((n j : ℂ) * jet2 G v e0 (Pi.single j.succ 1))
            + jet2 G v (Pi.single j.succ 1) (Pi.single j.succ 1) := by
        intro j
        have hs : jet2 G v (Pi.single j.succ 1) e0 = jet2 G v e0 (Pi.single j.succ 1) := jet2_symm _ _ _ _
        rw [hx]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs]; ring
      have hnc : ∑ j : Fin m, (n j : ℂ) ^ 2 = 1 := by exact_mod_cast hn1
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hnc]
      rw [hmix, box]; ring
    refine ⟨hA, hdy, ?_⟩
    have h7 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h4 j
    rw [← Complex.im_sum, ← Finset.sum_div, h6, add_div, Complex.add_im, mul_div_assoc] at h7
    have : (2 * (jet1 (pderiv 0 G) v (cvec ν) / A)).im = 2 * (jet1 (pderiv 0 G) v (cvec ν) / A).im := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    rw [this] at h7; linarith

end Sign

end RH.RotorLeeYang
