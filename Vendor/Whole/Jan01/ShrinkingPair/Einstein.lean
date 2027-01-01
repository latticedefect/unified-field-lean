import Vendor.Whole.Jan01.ShrinkingPair.Energy
import Vendor.Whole.Dec24.GravityLaw.Linearised.Newton
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins

/-!
# The force of the N-body problem is the one Einstein's equations give, and Kepler's third law

Tom, 2027-01-01: "we have the newtons power laws and stuff". The tree derived Newton's law on 24 December (`RH.GravityLaw.Linearised`: `einstein_dust_iff_poisson`, `newton_acceleration`, `laplacian_pointMass`, `inverse_square_law`), for one mass at the origin. The N-body theorems of this folder and of `RH.SixBodies` start from `RH.ColeyProblems.accel`. Here the two are one.

* **`pull_is_gradient`**: the acceleration of body `i` is minus the gradient, at its place, of the potential `others` of the other bodies, each with the tree's `pointMass`.
* **`others_vacuum`**: away from the other bodies that field solves Einstein's vacuum equations to first order. **`einstein_gives_the_pull`**: a slow free fall in it has, to first order, the acceleration `accel` of the N-body problem. No hypothesis but that no two bodies are at one place.
* **`kepler_third`**: two bodies go round each other on a circle of radius `r` with the turning rate `Ω`, for ever, exactly when `Ω² r³ = m₀ + m₁`. **`kepler_four_nine`**: for total mass `1` the orbits at `4` and at `9` turn at `1/8` and `1/27`; this is thesis chapter 4's `kepler_4`, `4³ = 8²`, and `kepler_9`, `9³ = 27²`.

**What it teaches.** The six-body flight uses the law that Einstein's equations give for slow bodies in weak fields, and it ends where neither word is true (`leaves_newton`).

**Triviality check.** `others` is a sum, and both the gradient and the equations are linear in it at first order. `kepler_third` is one line of algebra once the circle is differentiated.

**Not here.** That several bodies together move so by Einstein's equations (the other bodies are held at their places at that instant: a test body in their field). Ellipses.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology RH.ColeyProblems RH.SixBodies RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised

variable {N : ℕ}

/-! ## 1. The field of the other bodies -/

/-- The place of a body, in the coordinates of `RH.GravityLaw`. -/
def place (v : E3) : Coord 3 := fun k => v k

/-- The potential of all the bodies but `i`. -/
def others (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) : Coord 3 → ℝ := fun y => ∑ j, if j = i then 0 else pointMass (m j) (y - place (x j))

theorem coordPartial_shift (f : Coord 3 → ℝ) (a y : Coord 3) (k : Fin 3) : coordPartial k (fun y => f (y - a)) y = coordPartial k f (y - a) := by
  unfold coordPartial; rw [fderiv_comp_sub]

theorem laplacian_shift (f : Coord 3 → ℝ) (a y : Coord 3) : laplacian (fun y => f (y - a)) y = laplacian f (y - a) := by
  unfold laplacian
  refine Finset.sum_congr rfl fun k _ => ?_
  have : coordPartial k (fun y => f (y - a)) = fun y => coordPartial k f (y - a) := funext fun y => coordPartial_shift f a y k
  rw [this, coordPartial_shift]

theorem laplacian_sum {ι : Type*} (s : Finset ι) {F : ι → Coord 3 → ℝ} {y : Coord 3} (hF : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) y) : laplacian (fun y => ∑ j ∈ s, F j y) y = ∑ j ∈ s, laplacian (F j) y := by
  unfold laplacian
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hev : coordPartial k (fun y => ∑ j ∈ s, F j y) =ᶠ[𝓝 y] fun y => ∑ j ∈ s, coordPartial k (F j) y := by
    have : ∀ᶠ z in 𝓝 y, ∀ j ∈ s, DifferentiableAt ℝ (F j) z := (Filter.eventually_all_finset s).2 fun j hj => eventually_differentiableAt (hF j hj)
    filter_upwards [this] with z hz using coordPartial_sum s (fun j hj => hz j hj) k
  rw [coordPartial_congr hev, coordPartial_sum s (fun j hj => differentiableAt_coordPartial (hF j hj) k) k]

theorem shift_ne {a b : E3} (h : a ≠ b) : place a - place b ≠ 0 := fun h0 => h (by ext k; exact sub_eq_zero.1 (congrFun h0 k))

theorem radius_place (a b : E3) : radius (place a - place b) = ‖b - a‖ := by
  rw [norm_sub_rev, EuclideanSpace.norm_eq, Fin.sum_univ_three, radius]
  simp [place, sq_abs]

theorem contDiffAt_term {M : ℝ} {a y : Coord 3} (h : y - a ≠ 0) : ContDiffAt ℝ 2 (fun y => pointMass M (y - a)) y :=
  ContDiffAt.comp (g := pointMass M) (f := fun y => y - a) y (contDiffAt_pointMass h M) (contDiff_id.sub contDiff_const).contDiffAt

/-- Away from the other bodies their field is smooth. -/
theorem contDiffAt_others (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) {y : Coord 3} (hy : ∀ j, j ≠ i → y - place (x j) ≠ 0) : ContDiffAt ℝ 2 (others m x i) y := by
  unfold others
  refine ContDiffAt.sum fun j _ => ?_
  by_cases h : j = i
  · simp only [h, if_true]; exact contDiffAt_const
  · simp only [h, if_false]; exact contDiffAt_term (hy j h)

/-- **Between the bodies the field is a vacuum**: the sum of their potentials is harmonic. -/
theorem laplacian_others (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) {y : Coord 3} (hy : ∀ j, j ≠ i → y - place (x j) ≠ 0) : laplacian (others m x i) y = 0 := by
  unfold others
  rw [laplacian_sum Finset.univ fun j _ => ?_]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : j = i
    · simp only [h, if_true]
      have h0 : ∀ k : Fin 3, coordPartial k (fun _ : Coord 3 => (0 : ℝ)) = fun _ => 0 := fun k => funext fun q => coordPartial_const k 0 q
      simp [laplacian, h0]
    · simp only [h, if_false]; rw [laplacian_shift, laplacian_pointMass (hy j h)]
  · by_cases h : j = i
    · simp only [h, if_true]; exact contDiffAt_const
    · simp only [h, if_false]; exact contDiffAt_term (hy j h)

/-- **The pull of the N-body problem is minus the gradient of that field.** -/
theorem pull_is_gradient (m : Fin N → ℝ) {x : Fin N → E3} (hx : ∀ i j, i ≠ j → x i ≠ x j) (i : Fin N) (k : Fin 3) : -coordPartial k (others m x i) (place (x i)) = accel m x i k := by
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin N)), DifferentiableAt ℝ (fun y : Coord 3 => if j = i then (0 : ℝ) else pointMass (m j) (y - place (x j))) (place (x i)) := fun j _ => by
    by_cases h : j = i
    · simp only [h, if_true]; exact differentiableAt_const _
    · simp only [h, if_false]; exact (contDiffAt_term (shift_ne (hx i j (Ne.symm h)))).differentiableAt (by norm_num)
  have ha : accel m x i k = ∑ j, if j = i then 0 else m j * ‖x j - x i‖⁻¹ ^ 3 * (x j k - x i k) := by
    have h := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) (fun j => if j = i then (0 : E3) else (m j * ‖x j - x i‖⁻¹ ^ 3) • (x j - x i)) Finset.univ
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs <;> simp
  unfold others
  rw [coordPartial_sum Finset.univ hd, ha, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp only [h, if_true]; simp
  · simp only [h, if_false]
    rw [coordPartial_shift, coordPartial_pointMass (shift_ne (hx i j (Ne.symm h))), radius_place]
    simp only [place, Pi.sub_apply]
    rw [inv_pow, div_eq_mul_inv]; ring

/-! ## 2. Einstein -/

/-- **The field of the other bodies solves Einstein's vacuum equations to first order**, everywhere but at the bodies. -/
theorem others_vacuum (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) {p : Coord 4} (hp : ∀ j, j ≠ i → space p - place (x j) ≠ 0) (a b : Fin 4) :
    HasDerivAt (fun ε => einsteinTensor (newtonMetric (others m x i) ε) a b p) 0 0 := by
  have h := hasDerivAt_einstein_newton (contDiffAt_others m x i hp) a b
  rwa [laplacian_others m x i hp, mul_zero, ite_self] at h

/-- **Einstein's equations give the pull of the N-body problem**: a slow free fall in the field of the other bodies, at the place of body `i`, has to first order the acceleration `accel m x i`. -/
theorem einstein_gives_the_pull (m : Fin N → ℝ) {x : Fin N → E3} (hx : ∀ i j, i ≠ j → x i ≠ x j) (i : Fin N) {p : Coord 4} (hp : space p = place (x i)) {γ : ℝ → ℝ → Coord 4} {t : ℝ}
    (hγ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k, Covariance.geodesicResidual (newtonMetric (others m x i) ε) (γ ε) t k = 0) (hγx : Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 p))
    (hv : ∀ k, Tendsto (fun ε => deriv (fun s => γ ε s k) t) (𝓝[≠] 0) (𝓝 (atRest k))) (k : Fin 3) :
    Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s k.succ) u) t / ε) (𝓝[≠] 0) (𝓝 (accel m x i k)) := by
  have hs : ContDiffAt ℝ 2 (others m x i) (space p) := contDiffAt_others m x i fun j hj => by rw [hp]; exact shift_ne (hx i j (Ne.symm hj))
  rw [← pull_is_gradient m hx i k, ← hp]
  exact newton_acceleration hs hγ hγx hv k

/-! ## 3. Kepler's third law -/

/-- The direction that turns at the rate `Ω`. -/
def dir (Ω t : ℝ) : E3 := Real.cos (Ω * t) • EuclideanSpace.single 0 1 + Real.sin (Ω * t) • EuclideanSpace.single 1 1

/-- Its velocity. -/
def dir' (Ω t : ℝ) : E3 := (-(Ω * Real.sin (Ω * t))) • EuclideanSpace.single 0 1 + (Ω * Real.cos (Ω * t)) • EuclideanSpace.single 1 1

theorem hasDerivAt_dir (Ω t : ℝ) : HasDerivAt (dir Ω) (dir' Ω t) t := by
  have h : HasDerivAt (fun t : ℝ => Ω * t) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  refine ((h.cos.smul_const _).add (h.sin.smul_const _)).congr_deriv ?_
  unfold dir'; congr 2 <;> ring

theorem hasDerivAt_dir' (Ω t : ℝ) : HasDerivAt (dir' Ω) (-(Ω ^ 2) • dir Ω t) t := by
  have h : HasDerivAt (fun t : ℝ => Ω * t) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  refine ((((h.sin.const_mul Ω).neg).smul_const _).add ((h.cos.const_mul Ω).smul_const _)).congr_deriv ?_
  unfold dir; rw [smul_add, smul_smul, smul_smul]; congr 2 <;> ring

theorem norm_dir (Ω t : ℝ) : ‖dir Ω t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [dir]

/-- How far from the centre of mass, and on which side, each of the two is. -/
def arm (m : Fin 2 → ℝ) (r : ℝ) : Fin 2 → ℝ := ![m 1 / (m 0 + m 1) * r, -(m 0 / (m 0 + m 1) * r)]

theorem arm_sub {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (r : ℝ) : arm m r 1 - arm m r 0 = -r := by
  have : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  simp only [arm, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring

/-- On the circle the pull is towards the centre, with strength `(m₀ + m₁)/r³` times the arm. -/
theorem accel_circle {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t : ℝ) (i : Fin 2) : accel m (fun i => arm m r i • dir Ω t) i = (-((m 0 + m 1) / r ^ 3) * arm m r i) • dir Ω t := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have h1 := arm_sub hm r
  have h2 : arm m r 0 - arm m r 1 = r := by linarith
  unfold accel
  rw [Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.zero_eta, if_true, Fin.isValue, one_ne_zero, if_false, zero_add]
    rw [← sub_smul, h1, norm_smul, norm_dir, norm_neg, Real.norm_of_nonneg hr.le, mul_one, smul_smul]
    congr 1
    simp only [arm, Matrix.cons_val_zero]; field_simp
  · simp only [Fin.mk_one, Fin.isValue, zero_ne_one, if_false, if_true, add_zero]
    rw [← sub_smul, h2, norm_smul, norm_dir, Real.norm_of_nonneg hr.le, mul_one, smul_smul]
    congr 1
    simp only [arm, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp

/-- **Kepler's third law**: two bodies go round each other on a circle of radius `r`, for ever, exactly when `Ω² r³ = m₀ + m₁`. -/
theorem kepler_third {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω : ℝ) :
    (∀ T, IsNBodySolution m T (fun i => arm m r i • dir Ω 0) (fun i => arm m r i • dir' Ω 0) (fun t i => arm m r i • dir Ω t) fun t i => arm m r i • dir' Ω t) ↔ Ω ^ 2 * r ^ 3 = m 0 + m 1 := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  have hv : ∀ t i, HasDerivAt (fun t => arm m r i • dir' Ω t) (arm m r i • (-(Ω ^ 2) • dir Ω t)) t := fun t i => (hasDerivAt_dir' Ω t).fun_const_smul _
  constructor
  · intro h
    have h1 := hasDerivWithinAt_pi.1 ((h 2).2.2 1 ⟨zero_le_one, one_lt_two⟩).2.2 0
    have h2 := (h1.hasDerivAt (Ici_mem_nhds one_pos)).unique (hv 1 0)
    rw [accel_circle hm hr, smul_smul] at h2
    have h3 : dir Ω 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir]; exact one_ne_zero)
    have h4 := smul_left_injective ℝ h3 h2
    have h5 : arm m r 0 ≠ 0 := by
      simp only [arm, Matrix.cons_val_zero]; exact (mul_pos (div_pos (hm 1) hM) hr).ne'
    have h6 : (m 0 + m 1) / r ^ 3 = Ω ^ 2 := mul_right_cancel₀ h5 (by linarith)
    rw [← h6, div_mul_cancel₀ _ hr3]
  · intro h T
    refine ⟨rfl, rfl, fun t _ => ⟨fun i j hij he => hij ?_, hasDerivWithinAt_pi.2 fun i => ((hasDerivAt_dir Ω t).fun_const_smul _).hasDerivWithinAt, hasDerivWithinAt_pi.2 fun i => ?_⟩⟩
    · have h3 : dir Ω t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir]; exact one_ne_zero)
      have h4 := smul_left_injective ℝ h3 he
      have h1 := arm_sub hm r
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h4; linarith)
    · refine ((hv t i).hasDerivWithinAt).congr_deriv ?_
      rw [accel_circle hm hr, smul_smul]
      congr 1
      rw [← h]; field_simp

/-- **Thesis chapter 4's two orbits**: for total mass `1`, the circles at `4` and at `9` turn at the rates `1/8` and `1/27`, because `4³ = 8²` and `9³ = 27²`. -/
theorem kepler_four_nine {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (h1 : m 0 + m 1 = 1) :
    (∀ T, IsNBodySolution m T (fun i => arm m 4 i • dir (1 / 8) 0) (fun i => arm m 4 i • dir' (1 / 8) 0) (fun t i => arm m 4 i • dir (1 / 8) t) fun t i => arm m 4 i • dir' (1 / 8) t) ∧
      ∀ T, IsNBodySolution m T (fun i => arm m 9 i • dir (1 / 27) 0) (fun i => arm m 9 i • dir' (1 / 27) 0) (fun t i => arm m 9 i • dir (1 / 27) t) fun t i => arm m 9 i • dir' (1 / 27) t := by
  have h4 : (4 : ℝ) ^ 3 = 8 ^ 2 := by exact_mod_cast RH.Thesis.Framework.Substrate.Ch4.kepler_4
  have h9 : (9 : ℝ) ^ 3 = 27 ^ 2 := by exact_mod_cast RH.Thesis.Framework.Substrate.Ch4.kepler_9
  exact ⟨(kepler_third hm (by norm_num) _).2 (by rw [h4, h1]; norm_num), (kepler_third hm (by norm_num) _).2 (by rw [h9, h1]; norm_num)⟩

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.pull_is_gradient
#print axioms RH.ShrinkingPair.others_vacuum
#print axioms RH.ShrinkingPair.einstein_gives_the_pull
#print axioms RH.ShrinkingPair.kepler_third
#print axioms RH.ShrinkingPair.kepler_four_nine
