import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Curves with a speed, and how far their traces bend

* `Speed a g`: a curve bounded by `1`, first derivative at most `a`, second at most `a²`. **`Speed.mul`**: speeds add under products.
* `Bend K f`: a real curve with second derivative at most `K`. **`Bend.tangent`**: it is its tangent up to `K t²/2`.
* **`Speed.bend`**: the normalised trace of a curve of matrices with speed `a` bends by at most `a²`, for every `N`.

Used in `Lattice`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CarriedColour

open scoped Matrix.Norms.L2Operator

/-! ## Curves with a speed -/

/-- A curve in a normed algebra, bounded by `1`, with first derivative at most `a` and second at most `a²`. -/
def Speed {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (a : ℝ) (g : ℝ → 𝔸) : Prop :=
  ∃ g' g'' : ℝ → 𝔸, (∀ t, HasDerivAt g (g' t) t) ∧ (∀ t, HasDerivAt g' (g'' t) t) ∧ ∀ t, ‖g t‖ ≤ 1 ∧ ‖g' t‖ ≤ a ∧ ‖g'' t‖ ≤ a ^ 2

section speed

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem Speed.const {A : 𝔸} (h : ‖A‖ ≤ 1) : Speed 0 fun _ : ℝ => A :=
  ⟨fun _ => 0, fun _ => 0, fun t => hasDerivAt_const t A, fun t => hasDerivAt_const t 0, fun _ => ⟨h, by simp, by simp⟩⟩

/-- **Speeds add.** -/
theorem Speed.mul {a b : ℝ} {g h : ℝ → 𝔸} (hg : Speed a g) (hh : Speed b h) : Speed (a + b) fun t => g t * h t := by
  obtain ⟨g', g'', g1, g2, g3⟩ := hg
  obtain ⟨h', h'', h1, h2, h3⟩ := hh
  refine ⟨fun t => g' t * h t + g t * h' t, fun t => (g'' t * h t + g' t * h' t) + (g' t * h' t + g t * h'' t), fun t => (g1 t).mul (h1 t),
    fun t => ((g2 t).mul (h1 t)).add ((g1 t).mul (h2 t)), fun t => ?_⟩
  obtain ⟨x0, x1, x2⟩ := g3 t
  obtain ⟨y0, y1, y2⟩ := h3 t
  have a0 : 0 ≤ a := (norm_nonneg _).trans x1
  have b0 : 0 ≤ b := (norm_nonneg _).trans y1
  have m : ∀ {x y : 𝔸} {p q : ℝ}, 0 ≤ p → ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hp hx hy =>
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hp)
  refine ⟨by simpa using m zero_le_one x0 y0, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    have := m a0 x1 y0; have := m zero_le_one x0 y1; linarith
  · refine (norm_add_le _ _).trans ?_
    have e1 := norm_add_le (g'' t * h t) (g' t * h' t)
    have e2 := norm_add_le (g' t * h' t) (g t * h'' t)
    have := m (sq_nonneg a) x2 y0; have := m a0 x1 y1; have := m zero_le_one x0 y2
    nlinarith

end speed

/-- **A real curve with second derivative at most `K` is its tangent up to `K t²/2`.** -/
theorem tangent_bound {f f' f'' : ℝ → ℝ} {K : ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t) (h3 : ∀ t, |f'' t| ≤ K) (t : ℝ) :
    |f t - f 0 - t * f' 0| ≤ K * t ^ 2 / 2 := by
  have hd : ∀ s, |f' s - f' 0| ≤ K * |s| := fun s => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (C := K) (s := Set.univ) (x := 0) (y := s)
      (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => h3 x) convex_univ trivial trivial
    simpa using this
  -- one side at a time, for a sign `e`
  have side : ∀ e : ℝ, |e| = 1 → 0 ≤ K * t ^ 2 / 2 - e * (f t - f 0 - t * f' 0) := fun e he => by
    set g : ℝ → ℝ := fun s => K * s ^ 2 / 2 - e * (f s - f 0 - s * f' 0) with hg
    have dg : ∀ s, HasDerivAt g (K * s - e * (f' s - f' 0)) s := fun s => by
      have a1 := ((hasDerivAt_pow 2 s).const_mul K).div_const 2
      have a2 := (((h1 s).sub_const (f 0)).sub ((hasDerivAt_id s).mul_const (f' 0))).const_mul e
      refine HasDerivAt.congr_deriv (f := g) (a1.sub a2) ?_
      norm_num; ring
    have g0 : g 0 = 0 := by simp [hg]
    have hs : ∀ s, |e * (f' s - f' 0)| ≤ K * |s| := fun s => by rw [abs_mul, he, one_mul]; exact hd s
    rcases le_total 0 t with h | h
    · have hm : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (dg s).continuousAt.continuousWithinAt)
        (fun s _ => (dg s).differentiableAt.differentiableWithinAt) fun s hs' => by
          rw [interior_Ici, Set.mem_Ioi] at hs'
          rw [(dg s).deriv]; have := (abs_le.1 (hs s)).2; rw [abs_of_pos hs'] at this; linarith
      have := hm Set.self_mem_Ici h h; rw [g0] at this; exact this
    · have hm : AntitoneOn g (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0) (fun s _ => (dg s).continuousAt.continuousWithinAt)
        (fun s _ => (dg s).differentiableAt.differentiableWithinAt) fun s hs' => by
          rw [interior_Iic, Set.mem_Iio] at hs'
          rw [(dg s).deriv]; have := (abs_le.1 (hs s)).1; rw [abs_of_neg hs'] at this; linarith
      have := hm h Set.self_mem_Iic h; rw [g0] at this; exact this
  have p1 := side 1 (by simp)
  have p2 := side (-1) (by simp)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Real curves with a bounded second derivative -/

/-- A real curve with second derivative at most `K`. -/
def Bend (K : ℝ) (f : ℝ → ℝ) : Prop := ∃ f' f'' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) ∧ (∀ t, HasDerivAt f' (f'' t) t) ∧ ∀ t, |f'' t| ≤ K

theorem Bend.const (a : ℝ) : Bend 0 fun _ => a := ⟨fun _ => 0, fun _ => 0, fun t => hasDerivAt_const t a, fun t => hasDerivAt_const t 0, fun _ => by simp⟩

theorem Bend.add {K M : ℝ} {f g : ℝ → ℝ} (hf : Bend K f) (hg : Bend M g) : Bend (K + M) fun t => f t + g t := by
  obtain ⟨f', f'', f1, f2, f3⟩ := hf
  obtain ⟨g', g'', g1, g2, g3⟩ := hg
  exact ⟨fun t => f' t + g' t, fun t => f'' t + g'' t, fun t => (f1 t).add (g1 t), fun t => (f2 t).add (g2 t), fun t => (abs_add_le _ _).trans (add_le_add (f3 t) (g3 t))⟩

theorem Bend.const_sub {K : ℝ} {f : ℝ → ℝ} (hf : Bend K f) (a : ℝ) : Bend K fun t => a - f t := by
  obtain ⟨f', f'', f1, f2, f3⟩ := hf
  exact ⟨fun t => -f' t, fun t => -f'' t, fun t => (f1 t).const_sub a, fun t => (f2 t).neg, fun t => by rw [abs_neg]; exact f3 t⟩

theorem Bend.sum {ι : Type*} {s : Finset ι} {K : ι → ℝ} {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, Bend (K i) (f i)) : Bend (∑ i ∈ s, K i) fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bend.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- **Such a curve is its tangent up to `K t²/2`.** -/
theorem Bend.tangent {K : ℝ} {f : ℝ → ℝ} (h : Bend K f) (t : ℝ) : |f t - f 0 - t * deriv f 0| ≤ K * t ^ 2 / 2 := by
  obtain ⟨f', f'', f1, f2, f3⟩ := h
  rw [(f1 0).deriv]
  exact tangent_bound f1 f2 f3 t

/-! ## The normalised trace -/

variable {N : ℕ}

/-- An entry is at most the operator norm. -/
theorem entry_le (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖M i j‖ ≤ ‖M‖ := by
  have h := M.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ ((PiLp.norm_apply_le _ i).trans h)
  simp

/-- The normalised real trace, as a linear form. -/
def trL (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (Matrix.trace M).re / N
      map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re, add_div]
      map_smul' := fun r A => by
        have : Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
          rw [show r • A = (r : ℂ) • A from (Complex.coe_smul r A).symm, Matrix.trace_smul, smul_eq_mul]
        rw [this, Complex.re_ofReal_mul, mul_div_assoc]; rfl }

theorem trL_apply (M : Matrix (Fin N) (Fin N) ℂ) : trL N M = (Matrix.trace M).re / N := rfl

theorem abs_trL_le [NeZero N] (M : Matrix (Fin N) (Fin N) ℂ) : |trL N M| ≤ ‖M‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [trL_apply, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  have h : |(Matrix.trace M).re| ≤ ∑ _i : Fin N, ‖M‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    exact entry_le M i i
  simpa [mul_comm] using h

/-- **The trace of a curve with a speed bends by at most the speed squared.** -/
theorem Speed.bend [NeZero N] {a : ℝ} {H : ℝ → Matrix (Fin N) (Fin N) ℂ} (h : Speed a H) : Bend (a ^ 2) fun t => trL N (H t) := by
  obtain ⟨H', H'', h1, h2, h3⟩ := h
  exact ⟨fun t => trL N (H' t), fun t => trL N (H'' t), fun t => (trL N).hasFDerivAt.comp_hasDerivAt t (h1 t), fun t => (trL N).hasFDerivAt.comp_hasDerivAt t (h2 t),
    fun t => (abs_trL_le _).trans (h3 t).2.2⟩

end RH.CarriedColour

end

#print axioms RH.CarriedColour.Speed.bend
#print axioms RH.CarriedColour.Bend.tangent
