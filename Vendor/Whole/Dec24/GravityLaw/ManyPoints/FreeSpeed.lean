import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeModel

/-!
# The free field travels with speed one, and the clauses hold together

* `comm_exponent`: for the free field of `RH.GravityLaw.ManyPoints.FreeModel` the commutator of `e^{iΦ(h)}` with `e^{iΦ(f)}` moved by the
  real time `τ` is governed by the number `∫_0^L h(x) (f'(x − τ) − f'(x + τ)) dx`, d'Alembert's formula.
* `freeK_speed`: the clause `SpeedOne`.
* `freeK_free`: the clause `FreeSpectrum`, so this field is refused by `Interacting`.
* `clauses_consistent`: on every circle there is a kernel with all the clauses of `KernelAxioms` and all those of
  `RemainingClauses` except `Interacting`: they do not contradict each other.

On the proof path: the clauses that a limit of the lattice theories must have are those of a relativistic field on the circle, and
the clause `Interacting` separates the wave map from the free one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Set Filter MeasureTheory

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal

variable {L : ℝ} [hL : Fact (0 < L)]

/-! ## 1. The commutator -/

/-- `∫_0^L h(x) (f'(x − τ) − f'(x + τ)) dx`. -/
def comm (h f : Test L) (τ : ℝ) : ℝ := br h (Test.shift τ (Test.D f)) - br h (Test.shift (-τ) (Test.D f))

theorem freeG_summable (u v : Mom) (τ : ℝ) :
    Summable fun k => conj (u k) * v k * Complex.exp (-((τ : ℂ) * Complex.I * (om L k : ℂ))) := by
  refine Summable.of_norm ((mom_summable u v).congr fun k => ?_)
  rw [norm_mul (conj (u k) * v k), show (-((τ : ℂ) * Complex.I * (om L k : ℂ))) = ((-(τ * om L k) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **The commutator of two free fields at real time separation `τ`.** -/
theorem comm_exponent (h f : Test L) (τ : ℝ) : freeG (L := L) (quant f) (quant h) (τ * Complex.I) -
    freeG (L := L) (quant h) (quant f) ((-τ : ℝ) * Complex.I) = (comm h f τ : ℂ) / (2 * π * Complex.I) := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.out.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have s1 := freeG_summable (L := L) (quant f) (quant h) τ
  have s2 := freeG_summable (L := L) (quant h) (quant f) (-τ)
  have h1 := ((parseval h (Test.shift τ (Test.D f))).sub (parseval h (Test.shift (-τ) (Test.D f)))).mul_left
    ((L : ℂ) / (2 * π * Complex.I))
  have h2 : (L : ℂ) / (2 * π * Complex.I) * (((br h (Test.shift τ (Test.D f)) / L : ℝ) : ℂ) -
      ((br h (Test.shift (-τ) (Test.D f)) / L : ℝ) : ℂ)) = (comm h f τ : ℂ) / (2 * π * Complex.I) := by
    rw [comm]; push_cast
    field_simp
  rw [← h2, ← h1.tsum_eq]
  have e0 := ((Equiv.neg ℤ).summable_iff.2 s1).tsum_sub s2
  refine (congrArg₂ (· - ·) ((Equiv.neg ℤ).tsum_eq fun k => conj (quant f k) * quant h k *
    Complex.exp (-((τ : ℂ) * Complex.I * (om L k : ℂ)))).symm rfl).trans (e0.symm.trans (tsum_congr fun k => ?_))
  rw [Function.comp_apply, Equiv.neg_apply, quant_term, quant_term, ← fc_conj h k, ← fc_conj f k, Complex.conj_conj, fc_shift,
    fc_shift, fc_deriv, om, om]
  push_cast
  rw [abs_neg]
  have e1 : ∀ x : ℂ, L / (2 * π * Complex.I) * (conj (fc h k) * (x * (2 * π * Complex.I * k / L * fc f k))) =
      k * (conj (fc h k) * fc f k) * x := fun x => by
    field_simp
  rw [mul_sub, e1, e1]
  rcases abs_choice (k : ℝ) with hk | hk <;> rw [hk]
  · rw [show (-(τ * Complex.I * (2 * π * ((k : ℝ) : ℂ) / L)) : ℂ) = -(2 * π * Complex.I * k * τ / L) by push_cast; ring,
      show (-(-τ * Complex.I * (2 * π * ((k : ℝ) : ℂ) / L)) : ℂ) = -(2 * π * Complex.I * k * -τ / L) by push_cast; ring]
    push_cast
    ring
  · rw [show (-(τ * Complex.I * (2 * π * ((-(k : ℝ) : ℝ) : ℂ) / L)) : ℂ) = -(2 * π * Complex.I * k * -τ / L) by push_cast; ring,
      show (-(-τ * Complex.I * (2 * π * ((-(k : ℝ) : ℝ) : ℂ) / L)) : ℂ) = -(2 * π * Complex.I * k * τ / L) by push_cast; ring]
    push_cast
    ring

theorem freeS_one (v : ℕ) (h : Test L) :
    freeS [Letter.weyl v h] = (((Real.exp (-(‖quant h‖ ^ 2 / 2)) : ℝ) : ℂ), quant h) := by
  refine Prod.ext ?_ (zero_add _)
  show 1 * Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (0 : Mom)⟫_ℂ) = _
  rw [inner_zero_right, sub_zero, one_mul]
  push_cast
  rfl

theorem freeG_neg (u v : Mom) (ζ : ℂ) : freeG (L := L) (-u) v ζ = -freeG (L := L) u v ζ := by
  rw [freeG, freeG, ← tsum_neg]
  refine tsum_congr fun k => ?_
  rw [lp.coeFn_neg, Pi.neg_apply, map_neg]; ring

/-- The real-time correlations of the two orders. -/
theorem freeK_orders (v u : ℕ) (h f : Test L) : ∃ (Φ Ψ : ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
    RealTime (freeK L) [Letter.weyl v (-h)] [Letter.weyl u f] Φ ∧ RealTime (freeK L) [Letter.weyl u (-f)] [Letter.weyl v h] Ψ ∧
    (∀ ζ, Φ ζ = c * Complex.exp (-freeG (L := L) (quant h) (quant f) ζ)) ∧
    ∀ ζ, Ψ ζ = c * Complex.exp (-freeG (L := L) (quant f) (quant h) ζ) := by
  refine ⟨_, _, ((Real.exp (-(‖quant h‖ ^ 2 / 2)) : ℝ) : ℂ) * ((Real.exp (-(‖quant f‖ ^ 2 / 2)) : ℝ) : ℂ), ?_,
    freeK_realTime _ _, freeK_realTime _ _, fun ζ => ?_, fun ζ => ?_⟩
  · exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (by exact_mod_cast (Real.exp_pos _).ne')
  · simp only [freeS_one, quant_neg, freeG_neg, norm_neg, Complex.conj_ofReal]
  · simp only [freeS_one, quant_neg, freeG_neg, norm_neg, Complex.conj_ofReal]
    ring

theorem freeK_commute {v u : ℕ} {h f : Test L} {τ : ℝ} (H : comm h f τ = 0) : VacCommute (freeK L) v u h f τ := by
  obtain ⟨Φ, Ψ, c, -, h1, h2, h3, h4⟩ := freeK_orders v u h f
  refine ⟨Φ, Ψ, h1, h2, ?_⟩
  have := comm_exponent h f τ
  rw [H, Complex.ofReal_zero, zero_div, sub_eq_zero] at this
  rw [h3, h4, this]

theorem freeK_not_commute {v u : ℕ} {h f : Test L} {τ : ℝ} (H : comm h f τ = 1) : VacNotCommute (freeK L) v u h f τ := by
  obtain ⟨Φ, Ψ, c, hc, h1, h2, h3, h4⟩ := freeK_orders v u h f
  refine ⟨Φ, Ψ, h1, h2, fun e => ?_⟩
  have h5 := comm_exponent h f τ
  rw [h3, h4] at e
  have h6 := mul_left_cancel₀ hc e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h6
  have h7 : ((comm h f τ : ℝ) : ℂ) / (2 * π * Complex.I) = n * (2 * π * Complex.I) := by linear_combination hn - h5
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [H, div_eq_iff (by simp [hpi])] at h7
  have h8 : (1 : ℝ) = -(n * (2 * π) ^ 2) := by
    have : ((1 : ℝ) : ℂ) = ((-(n * (2 * π) ^ 2) : ℝ) : ℂ) := by
      push_cast at h7 ⊢
      linear_combination h7 + (n : ℂ) * (2 * π) ^ 2 * Complex.I_sq
    exact_mod_cast this
  have h9 : (n : ℝ) < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ (n : ℝ) * (2 * π) ^ 2 := by positivity
    linarith
  have h10 : (n : ℝ) ≤ -1 := by
    have : n ≤ -1 := by have : n < 0 := by exact_mod_cast h9
                        omega
    exact_mod_cast this
  nlinarith [Real.pi_gt_three]

/-! ## 2. Speed one -/

/-- Where a function and a derivative meet, the function and the other function meet nearby. -/
theorem exists_near {h f : Test L} {x a : ℝ} (h1 : h.1 x ≠ 0) (h2 : (Test.shift a (Test.D f)).1 x ≠ 0) :
    ∃ y, f.1 y ≠ 0 ∧ h.1 (y + a) ≠ 0 := by
  have h3 : ∃ᶠ y in 𝓝 (x - a), f.1 y ≠ 0 := by
    intro hc
    refine h2 ?_
    have e : f.1 =ᶠ[𝓝 (x - a)] fun _ => 0 := by
      filter_upwards [hc] with y hy
      exact not_not.1 hy
    show deriv f.1 (x - a) = 0
    rw [e.deriv_eq]; simp
  have h4 : ∀ᶠ y in 𝓝 (x - a), h.1 (y + a) ≠ 0 := by
    have hc : ContinuousAt (fun y => h.1 (y + a)) (x - a) :=
      (h.2.1.continuous.comp (continuous_id.add continuous_const)).continuousAt
    exact hc.eventually_ne (by show h.1 (x - a + a) ≠ 0; rwa [sub_add_cancel])
  exact (h3.and_eventually h4).exists

theorem br_zero {h f : Test L} (H : ∀ x, h.1 x ≠ 0 → f.1 x ≠ 0 → False) : br h f = 0 := by
  rw [br, intervalIntegral.integral_congr (g := fun _ => 0) fun x _ => ?_, intervalIntegral.integral_zero]
  by_cases h1 : h.1 x = 0
  · simp only [h1, zero_mul]
  · have h2 : f.1 x = 0 := by by_contra h2; exact H x h1 h2
    simp only [h2, mul_zero]

/-- **No signal faster than one**: the commutator vanishes when the time is less than the distance of the supports. -/
theorem comm_apart {h f : Test L} {τ : ℝ} (H : Apart h f |τ|) : comm h f τ = 0 := by
  have k : ∀ a : ℝ, |a| = |τ| → br h (Test.shift a (Test.D f)) = 0 := fun a ha => br_zero fun x h1 h2 => by
    obtain ⟨y, h3, h4⟩ := exists_near h1 h2
    have h5 := H _ _ h4 h3
    have h6 := circDist_le_abs (L := L) (y + a) y
    rw [add_sub_cancel_left, ha] at h6
    exact absurd h5 (not_lt.2 h6)
  rw [comm, k τ rfl, k (-τ) (abs_neg τ), sub_zero]

theorem D_smul (s : ℝ) (f : Test L) : Test.D (s • f) = s • Test.D f :=
  Subtype.ext (funext fun x => ((Test.hasDerivAt f x).const_mul s).deriv)

theorem br_smul (s a : ℝ) (h f : Test L) : br h (Test.shift a (s • f)) = s * br h (Test.shift a f) := by
  rw [br, br, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  show h.1 x * (s * f.1 (x - a)) = s * (h.1 x * f.1 (x - a))
  ring

theorem comm_smul (s : ℝ) (h f : Test L) (τ : ℝ) : comm h (s • f) τ = s * comm h f τ := by
  rw [comm, comm, D_smul, br_smul, br_smul]; ring

theorem circDist_eq {x y : ℝ} (h : |x - y| ≤ L / 2) : circDist L x y = |x - y| := by
  have hL0 := hL.out
  exact (AddCircle.norm_coe_eq_abs_iff L hL0.ne').2 (by rwa [abs_of_pos hL0])

/-- **Signals as fast as every speed below one.** -/
theorem exists_signal {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ (h f : Test L) (τ : ℝ), Apart h f (c * |τ|) ∧ comm h f τ = 1 := by
  have hL0 := hL.out
  set r : ℝ := (1 - c) * L / 8 with hr
  have hr0 : 0 < r := by have : 0 < 1 - c := by linarith
                         positivity
  have hrL : r < L / 8 := by rw [hr]; nlinarith
  let f : Test L := bump hL0 (3 * L / 4) r
  have hf := bump_pos_iff hL0 (3 * L / 4) hr0.le (by linarith : r ≤ L / 2)
  -- a point where the second function increases
  have f1 : f.1 (3 * L / 4 - r) = 0 := by
    by_contra h0
    have := (hf _).1 h0
    rw [circDist_eq (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr0]; linarith), sub_sub_cancel_left, abs_neg,
      abs_of_pos hr0] at this
    exact lt_irrefl _ this
  have f2 : 0 < f.1 (3 * L / 4) := by
    refine lt_of_le_of_ne (bump_nonneg _ _ _ _) (Ne.symm ((hf _).2 ?_))
    rw [circDist, sub_self, AddCircle.coe_zero, norm_zero]; exact hr0
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := exists_deriv_eq_slope f.1 (by linarith : 3 * L / 4 - r < 3 * L / 4)
    f.2.1.continuous.continuousOn (f.2.1.differentiable (by simp)).differentiableOn
  have p4 : 0 < (Test.D f).1 p := by
    show 0 < deriv f.1 p
    rw [p3, f1, sub_zero]
    exact div_pos f2 (by linarith)
  obtain ⟨ρ₀, hρ₀, hρ⟩ := Metric.eventually_nhds_iff.1
    ((Test.D f).2.1.continuous.continuousAt.eventually (lt_mem_nhds p4))
  set ρ := min ρ₀ r with hρdef
  have ρ1 : 0 < ρ := lt_min hρ₀ hr0
  have ρ2 : ρ ≤ r := min_le_right _ _
  let h : Test L := bump hL0 (L / 2) ρ
  have hh := bump_pos_iff hL0 (L / 2) ρ1.le (by linarith : ρ ≤ L / 2)
  set τ := p - L / 2 with hτ
  have τ0 : 0 < τ := by rw [hτ]; linarith
  have τ1 : τ < L / 4 := by rw [hτ]; linarith
  -- one of the two waves does not meet the first function
  have z1 : br h (Test.shift τ (Test.D f)) = 0 := br_zero fun x h1 h2 => by
    obtain ⟨y, h3, h4⟩ := exists_near h1 h2
    have h5 := (hf y).1 h3
    have h6 := (hh _).1 h4
    have h7 : circDist L (L - p) y < ρ := by
      have : circDist L (y + τ) (L / 2) = circDist L y (L - p) := by
        rw [circDist, circDist]; congr 2; rw [hτ]; ring
      rw [circDist_comm, ← this]; exact h6
    have h8 := circDist_triangle (L := L) (L - p) y (3 * L / 4)
    have h9 : circDist L (L - p) (3 * L / 4) = p - L / 4 := by
      have : L - p - 3 * L / 4 = -(p - L / 4) := by ring
      rw [circDist_eq (by rw [this, abs_neg, abs_of_pos (by linarith)]; linarith), this, abs_neg, abs_of_pos (by linarith)]
    linarith
  -- the other one does
  have z2 : 0 < br h (Test.shift (-τ) (Test.D f)) := by
    have hc : Continuous fun x => h.1 x * (Test.shift (-τ) (Test.D f)).1 x :=
      h.2.1.continuous.mul (Test.shift (-τ) (Test.D f)).2.1.continuous
    have key : ∀ x ∈ Icc 0 L, h.1 x ≠ 0 → 0 < (Test.shift (-τ) (Test.D f)).1 x := fun x hx h1 => by
      have h2 := (hh x).1 h1
      rw [circDist_eq (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)] at h2
      refine hρ (y := x - -τ) ?_
      rw [Real.dist_eq, show x - -τ - p = x - L / 2 by rw [hτ]; ring]
      exact h2.trans_le (min_le_left _ _)
    refine intervalIntegral.integral_pos hL0 hc.continuousOn (fun x hx => ?_) ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · by_cases h1 : h.1 x = 0
      · rw [h1, zero_mul]
      · exact mul_nonneg (bump_nonneg _ _ _ _) (key x ⟨hx.1.le, hx.2⟩ h1).le
    · have h1 : h.1 (L / 2) ≠ 0 := (hh _).2 (by rw [circDist, sub_self, AddCircle.coe_zero, norm_zero]; exact ρ1)
      exact mul_pos (lt_of_le_of_ne (bump_nonneg _ _ _ _) h1.symm) (key _ ⟨by linarith, by linarith⟩ h1)
  have z3 : comm h f τ ≠ 0 := by rw [comm, z1]; linarith
  refine ⟨h, (comm h f τ)⁻¹ • f, τ, fun x y h1 h2 => ?_, by rw [comm_smul, inv_mul_cancel₀ z3]⟩
  have h3 : f.1 y ≠ 0 := fun h0 => h2 (by show (comm h f τ)⁻¹ * f.1 y = 0; rw [h0, mul_zero])
  have h4 := (hh x).1 h1
  have h5 := (hf y).1 h3
  have h6 := circDist_triangle (L := L) (L / 2) x (3 * L / 4)
  have h7 := circDist_triangle (L := L) x y (3 * L / 4)
  have h8 : circDist L (L / 2) (3 * L / 4) = L / 4 := by
    have : L / 2 - 3 * L / 4 = -(L / 4) := by ring
    rw [circDist_eq (by rw [this, abs_neg, abs_of_pos (by linarith)]; linarith), this, abs_neg, abs_of_pos (by linarith)]
  rw [circDist_comm] at h4
  rw [abs_of_pos τ0]
  have h9 : c * τ < c * (L / 4) := mul_lt_mul_of_pos_left τ1 hc0
  have h10 : 2 * r = L / 4 - c * (L / 4) := by rw [hr]; ring
  linarith

/-- **The free field satisfies the clause of speed one.** -/
theorem freeK_speed : SpeedOne (freeK L) :=
  ⟨fun _ _ _ _ _ H => freeK_commute (comm_apart H), fun c hc0 hc1 => by
    obtain ⟨h, f, τ, h1, h2⟩ := exists_signal (L := L) hc0 hc1
    exact ⟨0, 0, h, f, τ, h1, freeK_not_commute h2⟩⟩

/-! ## 3. The spectrum -/

/-- The power of an absolutely convergent sum is the sum over tuples. -/
theorem hasSum_tuples {ι : Type*} {x : ι → ℂ} (hx : Summable fun i => ‖x i‖) (n : ℕ) :
    (Summable fun s : Fin n → ι => ‖∏ i, x (s i)‖) ∧ HasSum (fun s : Fin n → ι => ∏ i, x (s i)) ((∑' i, x i) ^ n) := by
  induction n with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp
  | succ n ih =>
    have e : ∀ q : ι × (Fin n → ι), ∏ i, x (Fin.consEquiv (fun _ : Fin (n + 1) => ι) q i) = x q.1 * ∏ i, x (q.2 i) := fun q => by
      rw [Fin.prod_univ_succ]; rfl
    have s1 : Summable fun q : ι × (Fin n → ι) => ‖x q.1 * ∏ i, x (q.2 i)‖ := by
      simp only [norm_mul]
      exact hx.mul_of_nonneg ih.1 (fun _ => norm_nonneg _) fun _ => norm_nonneg _
    constructor
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).summable_iff]
      refine s1.congr fun q => ?_
      rw [Function.comp_apply, e]
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).hasSum_iff, pow_succ']
      refine (hx.of_norm.hasSum.mul ih.2 s1.of_norm).congr_fun fun q => ?_
      rw [Function.comp_apply, e]

theorem hasSum_exp_pow (S : ℂ) : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * S ^ n) (Complex.exp S) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) S
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h.congr_fun fun n => by rw [div_eq_inv_mul]

theorem tsum_tuples_norm {ι : Type*} {x : ι → ℂ} (hx : Summable fun i => ‖x i‖) (n : ℕ) :
    ∑' s : Fin n → ι, ‖((n.factorial : ℂ))⁻¹ * ∏ i, x (s i)‖ = (∑' i, ‖x i‖) ^ n / n.factorial := by
  have hx' : Summable fun i => ‖((‖x i‖ : ℝ) : ℂ)‖ := by simpa using hx
  have h2 := (hasSum_tuples hx' n).2
  have h3 : HasSum (fun s : Fin n → ι => ‖∏ i, x (s i)‖) ((∑' i, ‖x i‖) ^ n) := by
    rw [← Complex.hasSum_ofReal]
    push_cast [norm_prod]
    exact h2
  simp only [norm_mul]
  rw [tsum_mul_left, h3.tsum_eq, norm_inv, Complex.norm_natCast, div_eq_inv_mul]

/-- The terms of the exponential, by the length of the tuple and the tuple. -/
def tupleTerm {ι : Type*} (x : ι → ℂ) (s : Σ n : ℕ, (Fin n → ι)) : ℂ := ((s.1.factorial : ℂ))⁻¹ * ∏ i, x (s.2 i)

theorem summable_tupleTerm {ι : Type*} {x : ι → ℂ} (hx : Summable fun i => ‖x i‖) : Summable fun s => ‖tupleTerm x s‖ := by
  refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun n => ?_, ?_⟩
  · have h := (hasSum_tuples hx n).1.mul_left ‖((n.factorial : ℂ))⁻¹‖
    exact h.congr fun s => (norm_mul _ _).symm
  · exact (Real.summable_pow_div_factorial (∑' i, ‖x i‖)).congr fun n => (tsum_tuples_norm hx n).symm

/-- The exponential of an absolutely convergent sum is a sum over tuples of all lengths. -/
theorem hasSum_exp_tuples {ι : Type*} {x : ι → ℂ} (hx : Summable fun i => ‖x i‖) :
    HasSum (tupleTerm x) (Complex.exp (∑' i, x i)) := by
  have h2 : ∀ n : ℕ, HasSum (fun s : Fin n → ι => tupleTerm x ⟨n, s⟩) (((n.factorial : ℂ))⁻¹ * (∑' i, x i) ^ n) := fun n => by
    have h := HasSum.mul_left ((n.factorial : ℂ))⁻¹ (hasSum_tuples hx n).2
    exact h
  have h3 : Summable (tupleTerm x) := (summable_tupleTerm hx).of_norm
  have h4 := h3.hasSum.sigma h2
  rw [← h4.unique (hasSum_exp_pow _)]
  exact h3.hasSum

theorem prod_exp_eq {n : ℕ} (y : ℤ → ℂ) (o : ℤ → ℝ) (t : ℝ) (s : Fin n → ℤ) :
    ∏ i, (y (s i) * Complex.exp (-((t : ℂ) * (o (s i) : ℂ)))) =
      (∏ i, y (s i)) * ((Real.exp (-(t * ∑ i, o (s i))) : ℝ) : ℂ) := by
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.mul_sum]
  push_cast
  rw [Finset.sum_neg_distrib]

/-- **The energies of the free field are those of one massless field**: the clause `Interacting` refuses it. -/
theorem freeK_free : FreeSpectrum (freeK L) := by
  have hL0 := hL.out
  refine ⟨1, 0, fun _ => 0, 0, fun _ => le_rfl, posDef_empty, fun w w' => ⟨Σ n : ℕ, (Fin n → ℤ),
    fun s => ∑ i, om L (s.2 i), fun s => conj (freeS w).1 * (freeS w').1 * (((s.1.factorial : ℂ))⁻¹ *
      ∏ i, (conj ((freeS w).2 (s.2 i)) * (freeS w').2 (s.2 i))), fun s => ⟨Fin.elim0, ∑ i, om L (s.2 i), ?_, ?_⟩, fun t ht => ?_⟩⟩
  · refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure ⟨(0, s.2 i), ?_⟩
    show quantum L 0 (s.2 i) = om L (s.2 i)
    rw [quantum, om, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos hL0,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  · simp
  · let z : ℤ → ℂ := fun k => conj ((freeS w).2 k) * (freeS w').2 k * Complex.exp (-(((t : ℝ) : ℂ) * (om L k : ℂ)))
    have hz : Summable fun k => ‖z k‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (mom_summable (freeS w).2 (freeS w').2)
      rw [norm_mul (conj ((freeS w).2 k) * (freeS w').2 k)]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have := norm_exp_om_le (L := L) t k
      push_cast at this
      exact this
    have h1 := (hasSum_exp_tuples hz).mul_left (conj (freeS w).1 * (freeS w').1)
    have h2 : freeK L w (Letter.evolve t :: w') = conj (freeS w).1 * (freeS w').1 * Complex.exp (∑' k, z k) := by
      show conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪(freeS w).2, evoV L t (freeS w').2⟫_ℂ = _
      rw [freeG_real]; rfl
    rw [h2]
    refine h1.congr_fun fun s => ?_
    have h3 := prod_exp_eq (fun k => conj ((freeS w).2 k) * (freeS w').2 k) (om L) t s.2
    show _ = conj (freeS w).1 * (freeS w').1 * (((s.1.factorial : ℂ))⁻¹ * ∏ i, z (s.2 i))
    rw [show ∏ i, z (s.2 i) = _ from h3]
    ring

/-- **The clauses do not contradict each other**: on every circle there is a kernel with all the clauses of `KernelAxioms` and all
those of `RemainingClauses` except `Interacting`. -/
theorem clauses_consistent {L : ℝ} (hL : 0 < L) : ∃ K : List (Letter L) → List (Letter L) → ℂ, KernelAxioms L K ∧
    TimeContinuous K ∧ FieldContinuous K ∧ TranslationInvariant K ∧ SpeedOne K ∧ Clustering K ∧ FreeSpectrum K :=
  haveI : Fact (0 < L) := ⟨hL⟩
  ⟨freeK L, freeK_axioms, freeK_time, freeK_field, freeK_translation, freeK_speed, freeK_clustering, freeK_free⟩

end RH.GravityLaw.ManyPoints
