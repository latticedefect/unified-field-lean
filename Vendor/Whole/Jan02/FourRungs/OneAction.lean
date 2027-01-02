import Vendor.Whole.Jan02.FourRungs.Boost

/-!
# One action: a prime moves a body of the crystal and its point of the mass shell together

Tom, 2027-01-02: "Chase the one action".

**What the tree had**, used by name. A displacement `x` of the crystal of light is a form `worth x u v = a u² + b uv + c v²`, and a whole matrix moves it by substitution, `lor M` (`RH.NightLight.CrystalMotion`); every interval goes by `det²` (`interval_lor`). Hecke's `p + 1` matrices move the crystal by a boost, a shear and a scale (`hecke_is_boost`), and the same matrices act on the upper half plane, where their sum gives back the pattern of a code of length 8 (`RH.FourRungs.boost_link`, join 1128). Two actions of the same matrices, with nothing between them.

`form x z w` is the same form on complex numbers. The interval is `4ac − b²` (`interval_eq`). `Future x`: the interval is positive and `a > 0`, a massive displacement going forward.

* `worth_pos`: such a form is positive at every pair of whole numbers but `(0, 0)`.
* **`mass_shell`**: every future massive displacement has exactly one root in the upper half plane. The upper half plane is the shell of the crystal's masses.
* **`form_moves`**: `form (lor M x) z 1 = (cz + d)² · form x (Mz) 1`. **`one_action`**: for `det M > 0`, moving a future massive displacement by `M` keeps it future and massive, and `M` sends the root of the moved one to the root of the first. On the crystal and on the upper half plane it is one action.
* `back_shear`, `back_scale`: the step back, `(p −j; 0 1)` and `(1 0; 0 p)`, undoes Hecke's step up to the scale `p²`.
* **`hecke_one_action`**: so for every prime and every future massive displacement `y` with root `τ`, each point `Mτ` at which Hecke's sum reads a function is the root of `y` moved one step back along `M`.
* **`one_action_pattern`**: with `theta_boost`: for every code of length 8, the pattern read at the roots of the `p + 1` displacements one step back from `y`, with Hecke's weights, is `1 + p³` times the pattern at the root of `y`.

**What it teaches.** A body of the crystal and a point of the upper half plane are one thing seen twice: the point is the body's root, and light, with interval zero, sits on the edge. A prime moves the body by its boosts and the point by the same matrices. The pattern of eight, read over the bodies a prime's steps come from, is the pattern at the body itself, times light's value.

**Triviality check.** That a positive definite binary form has one root in the upper half plane and that substitution moves it by the Möbius map is classical (Gauss, Dirichlet); `mob_im` is the formula for `Im(Mτ)`. New is the join of the tree's crystal, Hecke's boosts and the code's pattern by it.

**What it is not.** The steps back are not the matrices of `hecke_is_boost`: each is a boost backward, times `p²`. That the body is a particle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Matrix Complex RH.ColourStack RH.NightLight.CrystalMotion RH.PlaneJoins

/-- A displacement as a form on two complex numbers. -/
def form (x : Disp) (z w : ℂ) : ℂ := (x 1 : ℂ) * z ^ 2 + ((x 0 : ℂ) - x 1 - x 2) * z * w + (x 2 : ℂ) * w ^ 2

theorem form_lor (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) (z w : ℂ) :
    form (lor M x) z w = form x ((M 0 0 : ℂ) * z + M 0 1 * w) ((M 1 0 : ℂ) * z + M 1 1 * w) := by
  simp only [form, lor, worth, cons_val_zero, cons_val_one, cons_val]; push_cast; ring

theorem form_smul (c : ℤ) (x : Disp) (z w : ℂ) : form (c • x) z w = c * form x z w := by
  simp only [form, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem interval_eq (x : Disp) : interval x = 4 * x 1 * x 2 - (x 0 - x 1 - x 2) ^ 2 := by unfold interval; ring

/-- A massive displacement going forward. -/
def Future (x : Disp) : Prop := 0 < interval x ∧ 0 < x 1

theorem worth_pos {x : Disp} (hx : Future x) {u v : ℤ} (h : (u, v) ≠ (0, 0)) : 0 < worth x u v := by
  obtain ⟨h1, h2⟩ := hx
  have key : 4 * x 1 * worth x u v = (2 * x 1 * u + (x 0 - x 1 - x 2) * v) ^ 2 + interval x * v ^ 2 := by
    rw [interval_eq]; unfold worth; ring
  rcases eq_or_ne v 0 with rfl | hv
  · have hu : u ≠ 0 := fun hu => h (by simp [hu])
    have e : worth x u 0 = x 1 * (u * u) := by unfold worth; ring
    rw [e]; exact mul_pos h2 (mul_self_pos.2 hu)
  · have : 0 < interval x * (v * v) := mul_pos h1 (mul_self_pos.2 hv)
    nlinarith [sq_nonneg (2 * x 1 * u + (x 0 - x 1 - x 2) * v)]

/-- **Two roots in the upper half plane are one.** -/
theorem root_unique {x : Disp} (hx : Future x) {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (h1 : form x τ 1 = 0) (h2 : form x σ 1 = 0) : τ = σ := by
  by_contra hne
  have e : form x τ 1 - form x σ 1 = (τ - σ) * ((x 1 : ℂ) * (τ + σ) + ((x 0 : ℂ) - x 1 - x 2)) := by simp only [form]; ring
  rw [h1, h2, sub_zero] at e
  have h3 := (mul_eq_zero.1 e.symm).resolve_left (sub_ne_zero.2 hne)
  have h4 := congrArg Complex.im h3
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero, Complex.zero_im] at h4
  have ha : (0 : ℝ) < x 1 := by exact_mod_cast hx.2
  nlinarith [mul_pos ha hτ, mul_pos ha hσ]

/-- **The mass shell**: every future massive displacement has exactly one root in the upper half plane. -/
theorem mass_shell {x : Disp} (hx : Future x) : ∃! τ : ℂ, 0 < τ.im ∧ form x τ 1 = 0 := by
  have ha : (0 : ℝ) < x 1 := by exact_mod_cast hx.2
  have hD : (0 : ℝ) < interval x := by exact_mod_cast hx.1
  have hDe : (interval x : ℝ) = 4 * x 1 * x 2 - ((x 0 : ℝ) - x 1 - x 2) ^ 2 := by exact_mod_cast interval_eq x
  have hs := Real.sq_sqrt hD.le
  refine ⟨⟨-((x 0 : ℝ) - x 1 - x 2) / (2 * x 1), √(interval x : ℝ) / (2 * x 1)⟩, ⟨div_pos (Real.sqrt_pos.2 hD) (by linarith), ?_⟩,
    fun σ hσ => root_unique hx hσ.1 (div_pos (Real.sqrt_pos.2 hD) (by linarith)) hσ.2 ?_⟩
  all_goals
    apply Complex.ext <;> simp only [form, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> field_simp <;>
      first | ring1 | linear_combination (-(x 1 : ℝ)) * hs - (x 1 : ℝ) * hDe

/-- The denominator of a matrix of positive determinant does not vanish on the upper half plane. -/
theorem denom_ne (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) {τ : ℂ} (hτ : 0 < τ.im) : (M 1 0 : ℂ) * τ + M 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at him
  have hc : M 1 0 = 0 := by
    have : (M 1 0 : ℝ) = 0 := (mul_eq_zero.1 him).resolve_right hτ.ne'
    exact_mod_cast this
  rw [hc] at h
  have hd : M 1 1 = 0 := by simpa using h
  rw [det_fin_two, hc, hd] at hM; simp at hM

theorem mob_im (M : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℂ) :
    (mob M τ).im = (M.det : ℝ) * τ.im / Complex.normSq ((M 1 0 : ℂ) * τ + M 1 1) := by
  rw [mob, Complex.div_im, det_fin_two]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [div_sub_div_same]; congr 1; ring

theorem mob_im_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (mob M τ).im := by
  rw [mob_im]
  exact div_pos (mul_pos (by exact_mod_cast hM) hτ) (Complex.normSq_pos.2 (denom_ne M hM hτ))

/-- **The form moves with its root.** -/
theorem form_moves (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) {z : ℂ} (hz : (M 1 0 : ℂ) * z + M 1 1 ≠ 0) :
    form (lor M x) z 1 = ((M 1 0 : ℂ) * z + M 1 1) ^ 2 * form x (mob M z) 1 := by
  have e : (M 0 0 : ℂ) * z + M 0 1 * 1 = ((M 1 0 : ℂ) * z + M 1 1) * mob M z := by rw [mob, mul_one, mul_div_assoc', eq_div_iff hz]; ring
  rw [form_lor, e, show (M 1 0 : ℂ) * z + M 1 1 * 1 = ((M 1 0 : ℂ) * z + M 1 1) * 1 by ring]
  simp only [form]; ring

theorem future_lor {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {x : Disp} (hx : Future x) : Future (lor M x) := by
  refine ⟨by rw [interval_lor]; exact mul_pos (pow_pos hM 2) hx.1, ?_⟩
  show 0 < worth x (M 0 0) (M 1 0)
  refine worth_pos hx fun h => ?_
  have h0 : M 0 0 = 0 := congrArg Prod.fst h
  have h1 : M 1 0 = 0 := congrArg Prod.snd h
  rw [det_fin_two, h0, h1] at hM; simp at hM

/-- **One action**: a matrix of positive determinant moves a future massive displacement, and sends the root of the moved one to the root of the first. -/
theorem one_action {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {x : Disp} (hx : Future x) :
    Future (lor M x) ∧ ∀ τ' : ℂ, 0 < τ'.im → form (lor M x) τ' 1 = 0 → 0 < (mob M τ').im ∧ form x (mob M τ') 1 = 0 := by
  refine ⟨future_lor hM hx, fun τ' h' hr => ⟨mob_im_pos hM h', ?_⟩⟩
  have hd := denom_ne M hM h'
  have h := form_moves M x hd
  rw [hr] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 2 hd)

/-! ## Hecke's steps -/

/-- The step back along a shear undoes it, up to `p²`. -/
theorem back_shear (p j : ℤ) (y : Disp) : lor !![1, j; 0, p] (lor !![p, -j; 0, 1] y) = (p ^ 2) • y := by
  ext i; fin_cases i <;> simp [lor, worth] <;> ring

/-- The step back along the scale undoes it, up to `p²`. -/
theorem back_scale (p : ℤ) (y : Disp) : lor !![p, 0; 0, 1] (lor !![1, 0; 0, p] y) = (p ^ 2) • y := by
  ext i; fin_cases i <;> simp [lor, worth] <;> ring

theorem step_read {M N : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) (hN : 0 < N.det) {c : ℤ} (hc : ∀ y, lor M (lor N y) = c • y)
    {y : Disp} (hy : Future y) {τ : ℂ} (hτ : 0 < τ.im) (hr : form y τ 1 = 0) :
    Future (lor N y) ∧ 0 < (mob M τ).im ∧ form (lor N y) (mob M τ) 1 = 0 := by
  have hx := future_lor hN hy
  refine ⟨hx, (one_action hM hx).2 τ hτ ?_⟩
  rw [hc, form_smul, hr, mul_zero]

/-- **Each point where Hecke's sum reads a function is the root of the body one step back.** -/
theorem hecke_one_action {p : ℕ} (hp : p.Prime) {y : Disp} (hy : Future y) {τ : ℂ} (hτ : 0 < τ.im) (hr : form y τ 1 = 0) :
    (∀ j : ℤ, Future (lor !![(p : ℤ), -j; 0, 1] y) ∧ 0 < (mob !![1, j; 0, (p : ℤ)] τ).im ∧ form (lor !![(p : ℤ), -j; 0, 1] y) (mob !![1, j; 0, (p : ℤ)] τ) 1 = 0) ∧
      Future (lor !![1, 0; 0, (p : ℤ)] y) ∧ 0 < (mob !![(p : ℤ), 0; 0, 1] τ).im ∧ form (lor !![1, 0; 0, (p : ℤ)] y) (mob !![(p : ℤ), 0; 0, 1] τ) 1 = 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  refine ⟨fun j => step_read (by rw [Matrix.det_fin_two_of]; linarith) (by rw [Matrix.det_fin_two_of]; linarith) (back_shear p j) hy hτ hr,
    step_read (by rw [Matrix.det_fin_two_of]; linarith) (by rw [Matrix.det_fin_two_of]; linarith) (back_scale p) hy hτ hr⟩

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

/-- **The pattern over the bodies one step back**: read at their roots with Hecke's weights, it is `1 + p³` times the pattern at the root of the body. -/
theorem one_action_pattern (h : TypeII gen 1) {p : ℕ} (hp : p.Prime) {y : Disp} (hy : Future y) {τ : ℂ} (hτ : 0 < τ.im) (hr : form y τ 1 = 0) :
    ((∀ j : ℤ, Future (lor !![(p : ℤ), -j; 0, 1] y) ∧ 0 < (mob !![1, j; 0, (p : ℤ)] τ).im ∧ form (lor !![(p : ℤ), -j; 0, 1] y) (mob !![1, j; 0, (p : ℤ)] τ) 1 = 0) ∧
      Future (lor !![1, 0; 0, (p : ℤ)] y) ∧ 0 < (mob !![(p : ℤ), 0; 0, 1] τ).im ∧ form (lor !![1, 0; 0, (p : ℤ)] y) (mob !![(p : ℤ), 0; 0, 1] τ) 1 = 0) ∧
    heckeSum (thetaA gen) 4 p τ = (1 + (p : ℂ) ^ 3) * thetaA gen τ :=
  ⟨hecke_one_action hp hy hτ hr, theta_boost h hp hτ⟩

end RH.FourRungs

#print axioms RH.FourRungs.mass_shell
#print axioms RH.FourRungs.form_moves
#print axioms RH.FourRungs.one_action
#print axioms RH.FourRungs.hecke_one_action
#print axioms RH.FourRungs.one_action_pattern
