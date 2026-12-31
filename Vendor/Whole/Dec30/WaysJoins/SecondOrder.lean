import Vendor.Whole.Dec30.WaysJoins.Regge

/-!
# The angles of a simplex to second order

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

* `Jet f a b c`: `f t = a + b t + c t² + o(t²)`, over the real or the complex numbers. Sums, products, `Jet.comp` with a function that has two derivatives, and `Jet.unique`.
* `inv_jet`: the inverse of `E + t K + t² M`. `normals_jet`: the products of the normals of a simplex on the path `flat + t ψ + t² χ`.
* **`angle_jet`**: what an angle has lost against the flat one, to second order.

First of the seven files of `LongWaveLoad.lean`: `SecondOrder`, `SecondRegge`, `OneNumber`, `WaveTable`, `WaveForm`, `WaveLoad`, `LongWaveLoad`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology Asymptotics RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Functions known to second order at 0 -/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `f t = a + b t + c t² + o(t²)`, over the real or the complex numbers. -/
def Jet (f : 𝕜 → 𝕜) (a b c : 𝕜) : Prop := (fun t : 𝕜 => f t - (a + b * t + c * t ^ 2)) =o[𝓝 0] fun t : 𝕜 => t ^ 2

namespace Jet
variable {f g : 𝕜 → 𝕜} {a b c a' b' c' : 𝕜}

theorem const (a : 𝕜) : Jet (fun _ => a) a 0 0 := by
  unfold Jet; simp

theorem line (a b : 𝕜) : Jet (fun t => a + t * b) a b 0 := by
  have : (fun t : 𝕜 => a + t * b - (a + b * t + 0 * t ^ 2)) = fun _ => (0 : 𝕜) := by funext t; ring
  unfold Jet; rw [this]; exact isLittleO_zero _ _

theorem add (h : Jet f a b c) (k : Jet g a' b' c') : Jet (fun t => f t + g t) (a + a') (b + b') (c + c') :=
  (IsLittleO.add h k).congr_left fun t => by ring

theorem const_mul (r : 𝕜) (h : Jet f a b c) : Jet (fun t => r * f t) (r * a) (r * b) (r * c) :=
  (IsLittleO.const_mul_left h r).congr_left fun t => by ring

theorem neg (h : Jet f a b c) : Jet (fun t => -f t) (-a) (-b) (-c) := (IsLittleO.neg_left h).congr_left fun t => by ring

theorem sub (h : Jet f a b c) (k : Jet g a' b' c') : Jet (fun t => f t - g t) (a - a') (b - b') (c - c') :=
  (IsLittleO.sub h k).congr_left fun t => by ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → 𝕜 → 𝕜} {A B C : ι → 𝕜} (h : ∀ i ∈ s, Jet (F i) (A i) (B i) (C i)) : Jet (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) :=
  (IsLittleO.sum h).congr_left fun t => by simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]

theorem congr (h : Jet f a b c) (e : ∀ᶠ t in 𝓝 0, f t = g t) (ha : a = a') (hb : b = b') (hc : c = c') : Jet g a' b' c' := by
  subst ha hb hc
  exact IsLittleO.congr' h (e.mono fun t ht => by simp only [ht]) EventuallyEq.rfl

/-- What is left after the constant is of the first order. -/
theorem first (h : Jet f a b c) : (fun t => f t - a) =O[𝓝 0] fun t : 𝕜 => t := by
  have p : (fun t : 𝕜 => t ^ 2) =O[𝓝 0] fun t : 𝕜 => t := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) one_pos] with t ht
    have : ‖t‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
    rw [norm_pow, one_mul]; nlinarith [norm_nonneg t]
  have q : (fun t : 𝕜 => b * t + c * t ^ 2) =O[𝓝 0] fun t : 𝕜 => t := ((isBigO_refl (fun t : 𝕜 => t) (𝓝 0)).const_mul_left b).add (p.const_mul_left c)
  exact ((IsLittleO.isBigO h).trans p |>.add q).congr_left fun t => by ring

theorem tends (h : Jet f a b c) : Tendsto f (𝓝 0) (𝓝 a) := by
  have := h.first.trans_tendsto (tendsto_id (α := 𝕜) (x := 𝓝 0))
  simpa using this.add_const a

theorem mul (h : Jet f a b c) (k : Jet g a' b' c') : Jet (fun t => f t * g t) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  have ch : (fun t : 𝕜 => a + b * t + c * t ^ 2) =O[𝓝 0] fun _ => (1 : 𝕜) := by
    have : Continuous fun t : 𝕜 => a + b * t + c * t ^ 2 := by fun_prop
    exact (this.tendsto 0).isBigO_one 𝕜
  have e1 := ((ch.mul_isLittleO k).congr_right fun t => one_mul _)
  have e2 := ((k.tends.isBigO_one 𝕜).mul_isLittleO h).congr_right fun t => one_mul (t ^ 2)
  have e3 : (fun t : 𝕜 => t ^ 2 * (t * (b * c' + c * b' + c * c' * t))) =o[𝓝 0] fun t : 𝕜 => t ^ 2 := by
    have z : Tendsto (fun t : 𝕜 => t * (b * c' + c * b' + c * c' * t)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : 𝕜 => t * (b * c' + c * b' + c * c' * t) := by fun_prop
      simpa using this.tendsto 0
    exact ((isBigO_refl (fun t : 𝕜 => t ^ 2) (𝓝 0)).mul_isLittleO ((isLittleO_one_iff 𝕜).2 z)).congr_right fun t => mul_one _
  exact ((e1.add e2).add e3).congr_left fun t => by ring

/-- A product with a factor that is 0 at 0 needs the other factor to first order only. -/
theorem mul_first {P g : ℝ → ℝ} {p b' c' : ℝ} (hP : HasDerivAt P p 0) (k : Jet g 0 b' c') : Jet (fun t => P t * g t) 0 (P 0 * b') (P 0 * c' + p * b') := by
  have d : (fun t : ℝ => P t - P 0 - t * p) =o[𝓝 0] fun t : ℝ => t := by simpa [hasDerivAt_iff_isLittleO] using hP
  have e1 := (d.mul_isBigO k.first).congr_right fun t => (sq t).symm
  have e2 : (fun t : ℝ => (P 0 + t * p) * (g t - (0 + b' * t + c' * t ^ 2))) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
    have : Continuous fun t : ℝ => P 0 + t * p := by fun_prop
    exact (((this.tendsto 0).isBigO_one ℝ).mul_isLittleO k).congr_right fun t => one_mul _
  have e3 : (fun t : ℝ => t ^ 2 * (t * (p * c'))) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
    have z : Tendsto (fun t : ℝ => t * (p * c')) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t * (p * c') := by fun_prop
      simpa using this.tendsto 0
    exact ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).mul_isLittleO ((isLittleO_one_iff ℝ).2 z)).congr_right fun t => mul_one _
  exact ((e1.add e2).add e3).congr_left fun t => by ring

/-- A function with a second derivative at `a`, to second order. -/
theorem taylor {φ φ' : 𝕜 → 𝕜} {a r : 𝕜} (h1 : ∀ᶠ y in 𝓝 a, HasDerivAt φ (φ' y) y) (h2 : HasDerivAt φ' r a) : (fun y => φ y - (φ a + φ' a * (y - a) + r / 2 * (y - a) ^ 2)) =o[𝓝 a] fun y => (y - a) ^ 2 := by
  have d : (fun y : 𝕜 => φ' y - φ' a - (y - a) * r) =o[𝓝 a] fun y : 𝕜 => y - a := by simpa [hasDerivAt_iff_isLittleO] using h2
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (d.bound hε))
  filter_upwards [Metric.ball_mem_nhds a δ0] with y hy
  let F : 𝕜 → 𝕜 := fun y => φ y - (φ a + φ' a * (y - a) + r / 2 * (y - a) ^ 2)
  have dF : ∀ z ∈ Metric.closedBall a ‖y - a‖, HasDerivWithinAt F (φ' z - φ' a - (z - a) * r) (Metric.closedBall a ‖y - a‖) z := fun z hz => by
    have hz' : z ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; rw [Metric.mem_closedBall, dist_eq_norm] at hz; exact hz.trans_lt hy
    have q : HasDerivAt (fun y : 𝕜 => φ a + φ' a * (y - a) + r / 2 * (y - a) ^ 2) (φ' a + (z - a) * r) z := by
      have l : HasDerivAt (fun y : 𝕜 => y - a) 1 z := (hasDerivAt_id z).sub_const a
      exact (((l.const_mul (φ' a)).const_add (φ a)).add ((l.fun_pow 2).const_mul (r / 2))).congr_deriv (by norm_num; ring)
    exact (((hδ z hz').1.sub q).congr_deriv (by ring)).hasDerivWithinAt
  have b : ∀ z ∈ Metric.closedBall a ‖y - a‖, ‖φ' z - φ' a - (z - a) * r‖ ≤ ε * ‖y - a‖ := fun z hz => by
    have hz' : z ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; rw [Metric.mem_closedBall, dist_eq_norm] at hz; exact hz.trans_lt hy
    refine (hδ z hz').2.trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact mul_le_mul_of_nonneg_left hz hε.le
  have m := (convex_closedBall a ‖y - a‖).norm_image_sub_le_of_norm_hasDerivWithin_le dF b (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  have F0 : F a = 0 := by simp [F]
  rw [F0, sub_zero] at m
  refine m.trans (le_of_eq ?_)
  rw [norm_pow]; ring

theorem comp {φ φ' : 𝕜 → 𝕜} {r : 𝕜} (h : Jet f a b c) (h1 : ∀ᶠ y in 𝓝 a, HasDerivAt φ (φ' y) y) (h2 : HasDerivAt φ' r a) : Jet (fun t => φ (f t)) (φ a) (φ' a * b) (φ' a * c + r / 2 * b ^ 2) := by
  have T := ((taylor h1 h2).comp_tendsto h.tends).trans_isBigO ((h.first.pow 2))
  have s := (h.sub (const a)).mul (h.sub (const a))
  have e := (IsLittleO.const_mul_left h (φ' a)).add (IsLittleO.const_mul_left s (r / 2))
  exact (T.add e).congr_left fun t => by simp only [Function.comp]; ring

theorem at_zero (h : Jet f a b c) : f 0 = a := tendsto_nhds_unique (h.tends.mono_left (pure_le_nhds 0)) (tendsto_pure_nhds f 0) |>.symm

theorem deriv (h : Jet f a b c) : HasDerivAt f b 0 := by
  have p : (fun t : 𝕜 => t ^ 2) =o[𝓝 0] fun t : 𝕜 => t := by
    have := (isBigO_refl (fun t : 𝕜 => t) (𝓝 0)).mul_isLittleO ((isLittleO_one_iff 𝕜).2 (tendsto_id (α := 𝕜) (x := 𝓝 0)))
    exact (this.congr_left fun t => (sq t).symm).congr_right fun t => mul_one _
  rw [hasDerivAt_iff_isLittleO]
  simp only [h.at_zero, sub_zero, smul_eq_mul]
  exact ((IsLittleO.trans h p).add (p.const_mul_left c)).congr_left fun t => by ring

/-- The three numbers are determined. -/
theorem unique (h : Jet f a b c) (k : Jet f a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have ha : a = a' := h.at_zero.symm.trans k.at_zero
  have hb : b = b' := h.deriv.unique k.deriv
  refine ⟨ha, hb, ?_⟩
  subst ha hb
  have d : (fun t : 𝕜 => (c' - c) * t ^ 2) =o[𝓝 0] fun t : 𝕜 => t ^ 2 := (IsLittleO.sub h k).congr_left fun t => by ring
  have e : (fun t : 𝕜 => (c' - c) * t ^ 2) =o[𝓝[≠] 0] fun t : 𝕜 => t ^ 2 := d.mono nhdsWithin_le_nhds
  have l := e.tendsto_div_nhds_zero
  have m : Tendsto (fun t : 𝕜 => (c' - c) * t ^ 2 / t ^ 2) (𝓝[≠] 0) (𝓝 (c' - c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mul_div_assoc, div_self (pow_ne_zero 2 ht), mul_one]
  exact (sub_eq_zero.1 (tendsto_nhds_unique m l)).symm

end Jet

/-! ## 2. The products of the normals -/

/-- The inverse of a matrix that moves. -/
theorem inv_tends {E : Matrix (Fin 4) (Fin 4) ℝ} (hE : E.det ≠ 0) {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ} (hA : Continuous A) (A0 : A 0 = E) : (∀ᶠ t in 𝓝 0, (A t).det ≠ 0) ∧ ∀ a b, Tendsto (fun t => (A t)⁻¹ a b) (𝓝 0) (𝓝 (E⁻¹ a b)) := by
  have d0 : Tendsto (fun t => (A t).det) (𝓝 0) (𝓝 E.det) := by have := hA.matrix_det.tendsto 0; rwa [A0] at this
  refine ⟨d0.eventually_ne hE, fun a b => ?_⟩
  have e : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M⁻¹ a b = M.det⁻¹ * M.adjugate a b := fun M => by rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have ad : Tendsto (fun t => (A t).adjugate a b) (𝓝 0) (𝓝 (E.adjugate a b)) := by have := (hA.matrix_adjugate.matrix_elem a b).tendsto 0; rwa [A0] at this
  simp only [e]; exact (d0.inv₀ hE).mul ad

/-- An inverse to second order, on the path `E + t K + t² M`. -/
theorem inv_jet {E : Matrix (Fin 4) (Fin 4) ℝ} (K M : Matrix (Fin 4) (Fin 4) ℝ) (hE : E.det ≠ 0) (a b : Fin 4) : Jet (fun t : ℝ => (E + t • (K + t • M))⁻¹ a b) (E⁻¹ a b) (-(E⁻¹ * K * E⁻¹) a b) ((E⁻¹ * K * E⁻¹ * K * E⁻¹) a b - (E⁻¹ * M * E⁻¹) a b) := by
  have cK : Continuous fun t : ℝ => K + t • M := by fun_prop
  have cA : Continuous fun t : ℝ => E + t • (K + t • M) := by fun_prop
  obtain ⟨ev, ct⟩ := inv_tends hE cA (by simp)
  set I := E⁻¹ with hI
  have one : ∀ᶠ t in 𝓝 (0 : ℝ), (E + t • (K + t • M))⁻¹ = I - t • (I * (K + t • M) * (E + t • (K + t • M))⁻¹) := ev.mono fun t ht => by
    generalize K + t • M = L at ht ⊢
    have u : IsUnit (E + t • L).det := isUnit_iff_ne_zero.2 ht
    have q : I * ((E + t • L) * (E + t • L)⁻¹) = (E + t • L)⁻¹ + t • (I * L * (E + t • L)⁻¹) := by
      rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hE), Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ u, Matrix.mul_one] at q; exact eq_sub_of_add_eq q.symm
  have two : ∀ᶠ t in 𝓝 (0 : ℝ), (E + t • (K + t • M))⁻¹ a b - (I a b + -(I * K * I) a b * t + ((I * K * I * K * I) a b - (I * M * I) a b) * t ^ 2)
      = t ^ 2 * ((I * (K + t • M) * I * (K + t • M) * (E + t • (K + t • M))⁻¹) a b - (I * K * I * K * I) a b) := one.mono fun t ht => by
    have : (E + t • (K + t • M))⁻¹ = I - t • (I * K * I) - t ^ 2 • (I * M * I) + t ^ 2 • (I * (K + t • M) * I * (K + t • M) * (E + t • (K + t • M))⁻¹) := by
      have r : t • (I * (K + t • M) * I) = t • (I * K * I) + t ^ 2 • (I * M * I) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, sq]
      rw [sub_sub, ← r]; generalize K + t • M = L at ht ⊢
      conv_lhs => rw [ht]
      conv_lhs => rw [ht]
      simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, ← Matrix.mul_assoc]; rw [sq]; abel
    have e := congrFun (congrFun this a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
    linear_combination e
  have z : Tendsto (fun t : ℝ => (I * (K + t • M) * I * (K + t • M) * (E + t • (K + t • M))⁻¹) a b - (I * K * I * K * I) a b) (𝓝 0) (𝓝 0) := by
    have cL : Continuous fun t : ℝ => I * (K + t • M) * I * (K + t • M) := ((continuous_const.matrix_mul cK).matrix_mul continuous_const).matrix_mul cK
    have : Tendsto (fun t : ℝ => ∑ c, (I * (K + t • M) * I * (K + t • M)) a c * (E + t • (K + t • M))⁻¹ c b) (𝓝 0) (𝓝 (∑ c, (I * K * I * K) a c * I c b)) := tendsto_finsetSum _ fun c _ => by
      have w := (cL.matrix_elem a c).tendsto 0; simp only [zero_smul, add_zero] at w; exact w.mul (ct c b)
    have := this.sub_const ((I * K * I * K * I) a b)
    simpa only [← Matrix.mul_apply, sub_self] using this
  exact (((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).mul_isLittleO ((isLittleO_one_iff ℝ).2 z)).congr_right fun t => mul_one _).congr' (two.mono fun t ht => ht.symm) EventuallyEq.rfl

/-- The matrix of the products of the flat normals. -/
def flatN : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => (normZ i j : ℝ) / 2

theorem flatN_eq : bary * flatInv * baryᵀ = flatN := by
  ext i j; have := flat_normals i j; rw [normals, flat_inv] at this; exact this

theorem gram_bary {ψ : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) : gramOf ψ = (-1 / 2 : ℝ) • (baryᵀ * Matrix.of ψ * bary) := by
  ext a b
  simp only [gramOf, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [bary, h0] <;> (first | (rw [hs 1 0]; ring) | (rw [hs 2 0]; ring) | (rw [hs 3 0]; ring) | (rw [hs 4 0]; ring))

/-- The second change of the products of the normals. -/
def normTwo (X : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : ℝ := ∑ p, ∑ q, ∑ r, ∑ s, (normZ m p : ℝ) * normZ q r * normZ s n * (X p q * X r s) / 32

/-- The path of the ten squares: `flat + t ψ + t² χ`. -/
def path (ψ χ : Fin 5 → Fin 5 → ℝ) (t : ℝ) (p q : Fin 5) : ℝ := flatS p q + t * (ψ p q + t * χ p q)

theorem path_zero (ψ χ : Fin 5 → Fin 5 → ℝ) : path ψ χ 0 = flatS := by funext p q; simp [path]

variable {ψ χ : Fin 5 → Fin 5 → ℝ}

theorem normals_jet (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) (k0 : ∀ i, χ i i = 0) (ks : ∀ i j, χ i j = χ j i) (m n : Fin 5) : Jet (fun t : ℝ => normals (path ψ χ t) m n) ((normZ m n : ℝ) / 2) (normRate ψ m n) (normTwo ψ m n + normRate χ m n) := by
  have g : ∀ t : ℝ, gramOf (path ψ χ t) = gramOf flatS + t • (gramOf ψ + t • gramOf χ) := fun t => by
    ext a b; simp [gramOf, path]; ring
  have w : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, ∑ b, ∑ a, (bary m a * bary n b) * M a b = (bary * M * baryᵀ) m n := fun M => by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  have rate : ∀ {ξ : Fin 5 → Fin 5 → ℝ}, (∀ i, ξ i i = 0) → (∀ i j, ξ i j = ξ j i) → -(bary * (flatInv * gramOf ξ * flatInv) * baryᵀ) m n = normRate ξ m n := fun {ξ} a b => by
    rw [← normals_algebra a b, ← w, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have two : (bary * (flatInv * gramOf ψ * flatInv * gramOf ψ * flatInv) * baryᵀ) m n = normTwo ψ m n := by
    have r : bary * (flatInv * gramOf ψ * flatInv * gramOf ψ * flatInv) * baryᵀ = (1 / 4 : ℝ) • (flatN * Matrix.of ψ * flatN * Matrix.of ψ * flatN) := by
      rw [gram_bary h0 hs, ← flatN_eq]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; norm_num
    rw [r, normTwo]
    simp only [Matrix.smul_apply, Matrix.mul_apply, flatN, Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have e : ∀ t : ℝ, normals (path ψ χ t) m n = ∑ b, ∑ a, (bary m a * bary n b) * (gramOf flatS + t • (gramOf ψ + t • gramOf χ))⁻¹ a b := fun t => by rw [normals, g, w]
  simp only [e]
  refine (Jet.sum _ fun b _ => Jet.sum _ fun a _ => (inv_jet (gramOf ψ) (gramOf χ) flat_det a b).const_mul (bary m a * bary n b)).congr (Eventually.of_forall fun t => rfl) ?_ ?_ ?_
  · rw [w, ← flat_normals]; rfl
  · rw [flat_inv, ← rate h0 hs, ← w, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  · rw [flat_inv, ← rate k0 ks, ← two, ← w, ← w, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring

/-! ## 3. The angles -/

/-- The first change of minus the cosine's sign: of `cos` of the angle opposite to the edge from `m` to `n`. -/
def cosOne (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : ℝ := -(normRate ψ m n - (normZ m n : ℝ) / 4 * (normRate ψ m m + normRate ψ n n))

/-- Its second change. -/
def cosTwo (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : ℝ := -(normTwo ψ m n - normRate ψ m n * (normRate ψ m m + normRate ψ n n) / 2 + (normZ m n : ℝ) / 2 * (-(normTwo ψ m m + normTwo ψ n n) / 2 - normRate ψ m m * normRate ψ n n / 2 + 3 / 8 * (normRate ψ m m + normRate ψ n n) ^ 2))

theorem root_jet {f : ℝ → ℝ} {b c : ℝ} (h : Jet f 1 b c) : Jet (fun t => (√(f t))⁻¹) 1 (-b / 2) (-c / 2 + 3 / 8 * b ^ 2) := by
  have d : ∀ y : ℝ, 0 < y → HasDerivAt (fun x : ℝ => (√x)⁻¹) (-(1 / 2) * ((√y)⁻¹) ^ 3) y := fun y hy => by
    have s := (Real.sqrt_pos.2 hy).ne'
    refine ((Real.hasDerivAt_sqrt hy.ne').fun_inv s).congr_deriv ?_
    field_simp
  have d2 : HasDerivAt (fun y : ℝ => -(1 / 2) * ((√y)⁻¹) ^ 3) (3 / 4) 1 := by
    refine (((d 1 one_pos).fun_pow 3).const_mul (-(1 / 2) : ℝ)).congr_deriv ?_
    norm_num
  refine (h.comp ((lt_mem_nhds one_pos).mono d) d2).congr (Eventually.of_forall fun t => rfl) ?_ ?_ ?_ <;> norm_num
  · ring
  · ring

theorem arccos_jet {f : ℝ → ℝ} {a b c : ℝ} (h : Jet f a b c) (a1 : a ^ 2 < 1) : Jet (fun t => Real.arccos (f t)) (Real.arccos a) (-(b / √(1 - a ^ 2))) (-(c / √(1 - a ^ 2) + a * b ^ 2 / (2 * √(1 - a ^ 2) ^ 3))) := by
  have p : 0 < 1 - a ^ 2 := by linarith
  have s := (Real.sqrt_pos.2 p).ne'
  have near : ∀ᶠ y in 𝓝 a, y ^ 2 < 1 := (continuous_pow 2).continuousAt.eventually_lt continuousAt_const a1
  have d : ∀ᶠ y in 𝓝 a, HasDerivAt Real.arccos (-(1 / √(1 - y ^ 2))) y := near.mono fun y hy => Real.hasDerivAt_arccos (by rintro rfl; norm_num at hy) (by rintro rfl; norm_num at hy)
  have d2 : HasDerivAt (fun y : ℝ => -(1 / √(1 - y ^ 2))) (-(a / √(1 - a ^ 2) ^ 3)) a := by
    have q : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * a)) a := by simpa using ((hasDerivAt_id a).fun_pow 2).const_sub 1
    simp only [one_div]
    refine ((q.sqrt p.ne').fun_inv s).fun_neg.congr_deriv ?_
    field_simp
  exact (h.comp d d2).congr (Eventually.of_forall fun t => rfl) rfl (by ring) (by field_simp; ring)

/-- What an angle has lost against the flat one, to second order. -/
theorem angle_jet (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) (k0 : ∀ i, χ i i = 0) (ks : ∀ i j, χ i j = χ j i) {m n : Fin 5} (m2 : normZ m m = 2) (n2 : normZ n n = 2) (c1 : ((normZ m n : ℝ) / 2) ^ 2 < 1) :
    Jet (fun t : ℝ => dihedral flatS m n - dihedral (path ψ χ t) m n) 0 (cosOne ψ m n / √(1 - ((normZ m n : ℝ) / 2) ^ 2))
      ((cosTwo ψ m n + cosOne χ m n) / √(1 - ((normZ m n : ℝ) / 2) ^ 2) - (normZ m n : ℝ) / 2 * cosOne ψ m n ^ 2 / (2 * √(1 - ((normZ m n : ℝ) / 2) ^ 2) ^ 3)) := by
  have jm := (normals_jet h0 hs k0 ks m m).congr (Eventually.of_forall fun t => rfl) (a' := 1) (by rw [m2]; norm_num) rfl rfl
  have jn := (normals_jet h0 hs k0 ks n n).congr (Eventually.of_forall fun t => rfl) (a' := 1) (by rw [n2]; norm_num) rfl rfl
  have r := root_jet ((jm.mul jn).congr (Eventually.of_forall fun t => rfl) (one_mul 1) rfl rfl)
  have c := (normals_jet h0 hs k0 ks m n).neg.mul r
  have c' : Jet (fun t : ℝ => -normals (path ψ χ t) m n / √(normals (path ψ χ t) m m * normals (path ψ χ t) n n)) (-((normZ m n : ℝ) / 2)) (cosOne ψ m n) (cosTwo ψ m n + cosOne χ m n) :=
    c.congr (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm) (by ring) (by rw [cosOne]; ring) (by rw [cosOne, cosTwo]; ring)
  have A := arccos_jet c' (by rwa [neg_sq])
  have z : Real.arccos (-((normZ m n : ℝ) / 2)) = dihedral flatS m n := by
    have := A.at_zero; simp only [path_zero] at this; rw [← this]; rfl
  exact ((Jet.const (dihedral flatS m n)).sub A).congr (Eventually.of_forall fun t => rfl) (by rw [z, sub_self]) (by rw [neg_sq]; ring) (by rw [neg_sq]; ring)

end RH.WaysJoins
