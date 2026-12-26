import Vendor.Whole.Dec26.DiracTwistor.ShortWaves
import Vendor.Whole.Dec26.DiracTwistor.SlowTwo

/-!
# The electron's short waves around the hole are slow in a whole region

Tom, 2026-12-26: "push it and chase". The third of the three open things: that the short waves of a body stay slow away from the body's place.

In `short_waves` (`ShortWaves.lean`) the phase was linear and the amplitude was controlled at one point. Here the phase is the body's action `W`, and the control is in a whole box.

* **`slow_waves`**: take a body around the hole that is moving in `r` and in `θ`. There are a box around its place and a function `W` on it with `∂_t W = −E`, `∂_φ W = L`, `(Δ ∂_r W)² = (E(r² + a²) − aL)² − Δ(K + μ²r²)` and
  `(∂_θ W)² = K − (aE sin θ − L/sin θ)² − μ²a² cos²θ` in the whole box: at every place of the box the gradient of `W` is the momentum there of a body with the same energy, angular momentum, Carter constant and rest mass. For every `λ`
  there is an exact solution `e^{iλW} Ψ_λ` of Dirac's equation in the box with the constant `λ l₀`; and in the whole box, for all `λ ≥ 1` at once, `Ψ_λ` and what Dirac's operator and the twistor's operator make of it are bounded by one
  number.

**What it teaches.** The electron's wave carries a whole family of paths, not one: every place in the region has its body, all with the same three constants, and the wave's fast part is their common action. The condition is that the body
moves in both directions; where it turns round, `Δ ∂_r W` or `∂_θ W` is zero, the two frequencies `±` meet, and this argument stops.

**Triviality check.** The bound does not depend on `λ`; the equation alone would allow `λ` times it. The solutions are exact. `W` is built from the tree's radial and polar equations.

What is not here: the turning points; the limit of `Ψ_λ`, only that it is bounded and slow; packets.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology Set RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.KerrWave

variable {M a : ℝ} {γ : ℝ → Coord 4} {t : ℝ}

/-- `(Δ p_r)²` as a function of `r`, for given constants. -/
def radQ (M a E L K m2 r : ℝ) : ℝ := (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 - Del M a r * (K + m2 * r ^ 2)
/-- `p_θ²` as a function of `θ`, for given constants. -/
def polQ (a E L K m2 θ : ℝ) : ℝ := K - (a * E * Real.sin θ - L / Real.sin θ) ^ 2 - m2 * a ^ 2 * Real.cos θ ^ 2

theorem exists_primitive {q : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ) (hq : ContinuousOn q (Icc (c - 2 * δ) (c + 2 * δ))) : ∃ Θ : ℝ → ℝ, Θ c = 0 ∧ ∀ r ∈ Icc (c - δ) (c + δ), HasDerivAt Θ (q r) r := by
  let cl : ℝ → ℝ := fun r => max (c - 2 * δ) (min (c + 2 * δ) r)
  have hcl : Continuous cl := by fun_prop
  have hmem : ∀ r, cl r ∈ Icc (c - 2 * δ) (c + 2 * δ) := fun r => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc : Continuous fun r => q (cl r) := hq.comp_continuous hcl hmem
  refine ⟨fun r => ∫ s in c..r, q (cl s), by simp, fun r hr => ?_⟩
  have h := (hc.integral_hasStrictDerivAt c r).hasDerivAt
  have e : cl r = r := by
    simp only [cl]
    rw [min_eq_right (by linarith [hr.2]), max_eq_right (by linarith [hr.1])]
  rwa [e] at h

/-- Taking a phase off a function whose fast part is that phase. -/
theorem phase_off {Θ : ℝ → ℝ} {f : ℝ → ℂ} {q lam r : ℝ} {f' : ℂ} (hΘ : HasDerivAt Θ q r) (hf : HasDerivAt f f' r) :
    HasDerivAt (fun r => Complex.exp (-(Complex.I * lam * Θ r)) * f r) (Complex.exp (-(Complex.I * lam * Θ r)) * (f' - Complex.I * lam * q * f r)) r := by
  refine (((hΘ.ofReal_comp.const_mul (Complex.I * lam)).fun_neg.cexp).fun_mul hf).congr_deriv ?_
  ring

theorem phase_norm (lam x : ℝ) (z : ℂ) : ‖Complex.exp (-(Complex.I * lam * x)) * z‖ = ‖z‖ := by
  rw [norm_mul, show -(Complex.I * lam * x) = ((-(lam * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A small interval around a point of an open set, with twice its length inside. -/
theorem exists_double {U : Set ℝ} (hU : IsOpen U) {c : ℝ} (hc : c ∈ U) : ∃ δ > 0, Icc (c - 2 * δ) (c + 2 * δ) ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU c hc
  refine ⟨ε / 4, by positivity, fun x hx => hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- The closed box. -/
def boxAt (p : Coord 4) (δ : ℝ) : Set (Coord 4) := {q | q 1 ∈ Icc (p 1 - δ) (p 1 + δ) ∧ q 2 ∈ Icc (p 2 - δ) (p 2 + δ)}

theorem size_num {K C₁ C₂ : ℝ} (hK : 0 ≤ K) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) : C₁ ≤ (1 + 2 * K) * (C₁ + C₂) ∧ C₂ ≤ (1 + 2 * K) * (C₁ + C₂) ∧ K * C₁ + K * C₁ ≤ (1 + 2 * K) * (C₁ + C₂) ∧ C₂ + K * C₂ ≤ (1 + 2 * K) * (C₁ + C₂) := by
  have a := mul_nonneg hK h1
  have b := mul_nonneg hK h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The four ordinary operators on the amplitude, from the sizes of the amplitude and its derivatives. -/
theorem four_bound {q : Coord 4} {K C₁ C₂ : ℝ} (hK : 0 ≤ K) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) {rm rp sm sp : ℝ → ℂ} (z4 : ‖((Del M a (q 1) : ℝ) : ℂ)‖ ≤ K) (z5 : ‖((q 1 : ℝ) : ℂ) - M‖ ≤ K)
    (z7 : ‖-((Real.cos (q 2) / (2 * Real.sin (q 2)) : ℝ) : ℂ)‖ ≤ K) (u2 : ‖rp (q 1)‖ ≤ C₁) (u3 : ‖sm (q 2)‖ ≤ C₂) (u4 : ‖sp (q 2)‖ ≤ C₂) (v1 : ‖deriv rm (q 1)‖ ≤ C₁) (v2 : ‖deriv rp (q 1)‖ ≤ C₁)
    (v3 : ‖deriv sm (q 2)‖ ≤ C₂) (v4 : ‖deriv sp (q 2)‖ ≤ C₂) :
    ‖rad0 M a 0 0 rm (q 1)‖ ≤ (1 + 2 * K) * (C₁ + C₂) ∧ ‖rad1 M a 0 0 rp (q 1)‖ ≤ (1 + 2 * K) * (C₁ + C₂) ∧ ‖angM a 0 0 sp (q 2)‖ ≤ (1 + 2 * K) * (C₁ + C₂) ∧ ‖angP a 0 0 sm (q 2)‖ ≤ (1 + 2 * K) * (C₁ + C₂) := by
  obtain ⟨n1, n2, n3, n4⟩ := size_num hK h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show rad0 M a 0 0 rm (q 1) = deriv rm (q 1) by rw [rad0]; ring]; exact v1.trans n1
  · rw [show rad1 M a 0 0 rp (q 1) = (Del M a (q 1) : ℝ) * deriv rp (q 1) + ((q 1 : ℝ) - M) * rp (q 1) by rw [rad1]; ring]
    refine ((norm_add_le _ _).trans ?_).trans n3
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul z4 v2 (norm_nonneg _) hK) (mul_le_mul z5 u2 (norm_nonneg _) hK)
  · rw [show angM a 0 0 sp (q 2) = deriv sp (q 2) - -((Real.cos (q 2) / (2 * Real.sin (q 2)) : ℝ) : ℂ) * sp (q 2) by rw [angM]; push_cast; ring]
    refine ((norm_sub_le _ _).trans ?_).trans n4
    rw [norm_mul]
    exact add_le_add v4 (mul_le_mul z7 u4 (norm_nonneg _) hK)
  · rw [show angP a 0 0 sm (q 2) = deriv sm (q 2) - -((Real.cos (q 2) / (2 * Real.sin (q 2)) : ℝ) : ℂ) * sm (q 2) by rw [angP]; push_cast; ring]
    refine ((norm_sub_le _ _).trans ?_).trans n4
    rw [norm_mul]
    exact add_le_add v3 (mul_le_mul z7 u3 (norm_nonneg _) hK)

/-- **The size of the separated spinor and of what the two operators make of it**, from the sizes of its four factors, of the four ordinary operators on them, and of the coefficients at the point. -/
theorem amp_bound {q : Coord 4} (b3 : q ∈ kerrDomain M a) {K T : ℝ} (hK1 : 1 ≤ K) (hT0 : 0 ≤ T) {rm rp sm sp : ℝ → ℂ} (z1 : ‖(rhoC a q)⁻¹‖ ≤ K) (z2 : ‖(rhoB a q)⁻¹‖ ≤ K)
    (z3 : ‖(((Sig a (q 1) (q 2) : ℝ)) : ℂ)⁻¹‖ ≤ K) (z6 : ‖((q 1 : ℝ) : ℂ)‖ ≤ K) (z8 : ‖Complex.I * a * ((Real.cos (q 2) : ℝ) : ℂ)‖ ≤ K) (o1 : ‖rm (q 1)‖ ≤ T) (o2 : ‖rp (q 1)‖ ≤ T) (o3 : ‖sm (q 2)‖ ≤ T) (o4 : ‖sp (q 2)‖ ≤ T)
    (t3 : ‖rad0 M a 0 0 rm (q 1)‖ ≤ T) (t4 : ‖rad1 M a 0 0 rp (q 1)‖ ≤ T) (t5 : ‖angM a 0 0 sp (q 2)‖ ≤ T) (t6 : ‖angP a 0 0 sm (q 2)‖ ≤ T)
    (e1 : DifferentiableAt ℝ rm (q 1)) (e2 : DifferentiableAt ℝ rp (q 1)) (e3 : DifferentiableAt ℝ sm (q 2)) (e4 : DifferentiableAt ℝ sp (q 2)) :
    ∀ s, ‖kerrSpinor a 0 0 rm rp sm sp q s‖ ≤ 2 * K ^ 2 * T ^ 2 ∧ ‖dirac (kerrBL M a) (kerrFrame M a) gam4 (kerrSpinor a 0 0 rm rp sm sp) q s‖ ≤ 2 * K ^ 2 * T ^ 2 ∧ ‖holeOp M a (kerrSpinor a 0 0 rm rp sm sp) q s‖ ≤ 2 * K ^ 2 * T ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hph : phase 0 0 q = 1 := by simp [phase]
  -- products of two bounded factors, with a bounded coefficient
  have two : ∀ {x y : ℂ}, ‖x‖ ≤ T → ‖y‖ ≤ T → ‖x * y‖ ≤ T ^ 2 := fun {x y} hx hy => by rw [norm_mul, sq]; exact mul_le_mul hx hy (norm_nonneg _) hT0
  have K2 : K ≤ K ^ 2 := by nlinarith
  have T2' : 0 ≤ T ^ 2 := sq_nonneg T
  have one' : ∀ {k x : ℂ}, ‖k‖ ≤ K → ‖x‖ ≤ T ^ 2 → ‖k * x‖ ≤ 2 * K ^ 2 * T ^ 2 := fun {k x} hk hx => by
    rw [norm_mul]
    have := mul_le_mul hk hx (norm_nonneg _) hK0
    nlinarith [mul_le_mul_of_nonneg_right K2 T2', mul_nonneg (sq_nonneg K) T2']
  have sum' : ∀ {k x y : ℂ}, ‖k‖ ≤ K → ‖x‖ ≤ T ^ 2 → ‖y‖ ≤ T ^ 2 → ‖k * (x + y)‖ ≤ 2 * K ^ 2 * T ^ 2 := fun {k x y} hk hx hy => by
    rw [norm_mul]
    have := mul_le_mul hk ((norm_add_le x y).trans (add_le_add hx hy)) (norm_nonneg _) hK0
    nlinarith [mul_le_mul_of_nonneg_right K2 T2']
  have sum2 : ∀ {k m n x y : ℂ}, ‖k‖ ≤ K → ‖m‖ ≤ K → ‖n‖ ≤ K → ‖x‖ ≤ T ^ 2 → ‖y‖ ≤ T ^ 2 → ‖k * (m * x + n * y)‖ ≤ 2 * K ^ 2 * T ^ 2 := fun {k m n x y} hk hm hn hx hy => by
    have h3 : ‖m * x + n * y‖ ≤ 2 * (K * T ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      linarith [mul_le_mul hm hx (norm_nonneg _) hK0, mul_le_mul hn hy (norm_nonneg _) hK0]
    rw [norm_mul]
    have := mul_le_mul hk h3 (norm_nonneg _) hK0
    nlinarith
  have neg' : ∀ {x : ℂ} {b : ℝ}, ‖x‖ ≤ b → ‖-x‖ ≤ b := fun h => by rwa [norm_neg]
  have I' : ∀ {x : ℂ} {b : ℝ}, ‖x‖ ≤ b → ‖Complex.I * x‖ ≤ b := fun h => by rwa [norm_mul, Complex.norm_I, one_mul]
  have dd := dirac_kerrSpinor (w := 0) (k := 0) b3 e1 e2 e3 e4
  have hh := holeOp_kerrSpinor (w := 0) (k := 0) b3 e1 e2 e3 e4
  have g : ∀ s, ‖kerrSpinor a 0 0 rm rp sm sp q s‖ ≤ 2 * K ^ 2 * T ^ 2 := by
    have hmode : ∀ R S : ℝ → ℂ, mode 0 0 R S q = R (q 1) * S (q 2) := fun R S => by simp [mode]
    refine all4 ?_ ?_ ?_ ?_
    · show ‖mode 0 0 rm sm q / rhoC a q‖ ≤ _
      rw [hmode, div_eq_inv_mul]; exact one' z1 (two o1 o3)
    · show ‖mode 0 0 rp sp q‖ ≤ _
      rw [hmode, ← one_mul (rp (q 1) * _)]; exact one' (by rw [norm_one]; exact hK1) (two o2 o4)
    · show ‖mode 0 0 rp sm q‖ ≤ _
      rw [hmode, ← one_mul (rp (q 1) * _)]; exact one' (by rw [norm_one]; exact hK1) (two o2 o3)
    · show ‖-mode 0 0 rm sp q / rhoB a q‖ ≤ _
      rw [hmode, div_eq_inv_mul]; exact one' z2 (neg' (two o1 o4))
  intro s
  refine ⟨g s, ?_, ?_⟩
  · show ‖dirac (kerrBL M a) (kerrFrame M a) gam4 (kerrSpinor a 0 0 rm rp sm sp) q s‖ ≤ _
    rw [dd, hph]
    revert s
    refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, one_mul, one_div]
    · rw [sub_eq_add_neg]; exact sum' z3 (two t4 o3) (neg' (two o1 t5))
    · exact sum' z2 (two t3 o4) (two o2 t6)
    · exact sum' z1 (two t3 o3) (two o2 t5)
    · exact sum' z3 (neg' (two t4 o4)) (two o1 t6)
  · show ‖holeOp M a (kerrSpinor a 0 0 rm rp sm sp) q s‖ ≤ _
    rw [hh, hph]
    revert s
    refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, one_mul, div_eq_mul_inv]
    · have := sum2 (neg' (I' z3)) (neg' z8) (neg' z6) (two t4 o3) (two o1 t5)
      refine le_trans (le_of_eq (congrArg _ ?_)) this; ring
    · have := sum2 (I' z2) (neg' z8) z6 (two t3 o4) (two o2 t6)
      refine le_trans (le_of_eq (congrArg _ ?_)) this; ring
    · have := sum2 (I' z1) z8 z6 (two t3 o3) (two o2 t5)
      refine le_trans (le_of_eq (congrArg _ ?_)) this; ring
    · have := sum2 (neg' (I' z3)) (neg' z8) z6 (two t4 o4) (two o1 t6)
      refine le_trans (le_of_eq (congrArg _ ?_)) this; ring


set_option maxHeartbeats 1600000 in
/-- **The short waves of a body are slow in a whole box**, and their phase is the body's action. -/
theorem slow_waves (hp : γ t ∈ kerrDomain M a) {μ₀ l₀ : ℝ} (hμ : μ₀ ^ 2 = massSq M a γ t) (hl : l₀ ^ 2 = carter M a γ t) (h1 : mom (kerrBL M a) γ t 1 ≠ 0) (h2 : mom (kerrBL M a) γ t 2 ≠ 0) :
    ∃ δ > 0, ∃ (W : Coord 4 → ℝ) (C : ℝ) (u : Fin 4 → ℂ) (Ψ : ℝ → Coord 4 → Fin 4 → ℂ), u ≠ 0 ∧ (∀ m, coordPartial m W (γ t) = mom (kerrBL M a) γ t m) ∧
      (∀ q ∈ boxAt (γ t) δ, q ∈ kerrDomain M a ∧ DifferentiableAt ℝ W q ∧ coordPartial 0 W q = -energy M a γ t ∧ coordPartial 3 W q = angMomZ M a γ t ∧
        (Del M a (q 1) * coordPartial 1 W q) ^ 2 = radQ M a (energy M a γ t) (angMomZ M a γ t) (carter M a γ t) (massSq M a γ t) (q 1) ∧
        coordPartial 2 W q ^ 2 = polQ a (energy M a γ t) (angMomZ M a γ t) (carter M a γ t) (massSq M a γ t) (q 2)) ∧
      ∀ lam : ℝ, Ψ lam (γ t) = u ∧ (∀ q ∈ boxAt (γ t) δ,
        dirac (kerrBL M a) (kerrFrame M a) gam4 (fun q => Complex.exp (Complex.I * lam * W q) • Ψ lam q) q = ((lam : ℂ) * μ₀) • (Complex.exp (Complex.I * lam * W q) • Ψ lam q) ∧
        holeOp M a (fun q => Complex.exp (Complex.I * lam * W q) • Ψ lam q) q = ((lam : ℂ) * l₀) • (Complex.exp (Complex.I * lam * W q) • Ψ lam q)) ∧
        (1 ≤ lam → ∀ q ∈ boxAt (γ t) δ, ∀ s, ‖Ψ lam q s‖ ≤ C ∧ ‖dirac (kerrBL M a) (kerrFrame M a) gam4 (Ψ lam) q s‖ ≤ C ∧ ‖holeOp M a (Ψ lam) q s‖ ≤ C) := by
  have L := letters hp
  obtain ⟨hS, hD, hs⟩ := id hp
  have er := radial_equation hp
  have eθ := polar_equation (M := M) hS
  have e0 := energy_eq_mom M a γ t
  have e3 := angMomZ_eq_mom M a γ t
  have m1 : Del M a (γ t 1) * mom (kerrBL M a) γ t 1 = Sig a (γ t 1) (γ t 2) * vel γ t 1 := by
    rw [mom, mom_BL hS]
    show Del M a (γ t 1) * (Sig a (γ t 1) (γ t 2) / Del M a (γ t 1) * vel γ t 1) = _
    field_simp
  have m2 : mom (kerrBL M a) γ t 2 = Sig a (γ t 1) (γ t 2) * vel γ t 2 := mom_two hS
  rw [← m1, ← hl, ← hμ] at er
  rw [← m2, ← hl, ← hμ] at eθ
  rw [← hl, ← hμ]
  obtain ⟨p₁, hp1⟩ : ∃ p, p = mom (kerrBL M a) γ t 1 := ⟨_, rfl⟩
  obtain ⟨p₂, hp2⟩ : ∃ p, p = mom (kerrBL M a) γ t 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ e, e = energy M a γ t := ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ e, e = angMomZ M a γ t := ⟨_, rfl⟩
  rw [← hp1] at er h1
  rw [← hp2] at eθ h2
  rw [← hE, ← hLz] at er eθ ⊢
  obtain ⟨r₀, hr0⟩ : ∃ r, r = γ t 1 := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ0⟩ : ∃ r, r = γ t 2 := ⟨_, rfl⟩
  rw [← hr0] at er hD
  rw [← hθ0] at eθ hs
  -- the two frequencies
  have radpos : 0 < radQ M a E Lz (l₀ ^ 2) (μ₀ ^ 2) r₀ := by rw [radQ, ← er]; positivity
  have polpos : 0 < polQ a E Lz (l₀ ^ 2) (μ₀ ^ 2) θ₀ := by rw [polQ, ← eθ]; positivity
  have csq : ∀ {X p : ℝ}, 0 < X → p ^ 2 = X → ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * √X = p := fun {X p} hX h => by
    have h3 : √X ≠ 0 := (Real.sqrt_pos.2 hX).ne'
    exact ⟨p / √X, by rw [div_pow, Real.sq_sqrt hX.le, h, div_self hX.ne'], div_mul_cancel₀ _ h3⟩
  obtain ⟨σ₁, hσ1, hσ1'⟩ := csq radpos er
  obtain ⟨σ₂, hσ2, hσ2'⟩ := csq polpos eθ
  have s1 : σ₁ ≠ 0 := fun h => by rw [h] at hσ1; norm_num at hσ1
  have s2 : σ₂ ≠ 0 := fun h => by rw [h] at hσ2; norm_num at hσ2
  let q₁ : ℝ → ℝ := fun r => σ₁ * √(radQ M a E Lz (l₀ ^ 2) (μ₀ ^ 2) r) / Del M a r
  let q₂ : ℝ → ℝ := fun θ => σ₂ * √(polQ a E Lz (l₀ ^ 2) (μ₀ ^ 2) θ)
  have q10 : q₁ r₀ = p₁ := by show σ₁ * √_ / _ = p₁; rw [hσ1']; field_simp
  have q20 : q₂ θ₀ = p₂ := hσ2'
  let U₁ : Set ℝ := {r | Del M a r ≠ 0} ∩ {r | 0 < radQ M a E Lz (l₀ ^ 2) (μ₀ ^ 2) r}
  let U₂ : Set ℝ := {θ | Real.sin θ ≠ 0} ∩ (({θ | Real.sin θ ≠ 0}) ∩ {θ | 0 < polQ a E Lz (l₀ ^ 2) (μ₀ ^ 2) θ})
  have cD : ContDiff ℝ 2 fun r => Del M a r := by unfold Del; fun_prop
  have cR : ContDiff ℝ 2 fun r => radQ M a E Lz (l₀ ^ 2) (μ₀ ^ 2) r := by unfold radQ Del; fun_prop
  have oS : IsOpen {θ : ℝ | Real.sin θ ≠ 0} := isOpen_ne_fun Real.continuous_sin continuous_const
  have cP : ContDiffOn ℝ 2 (fun θ => polQ a E Lz (l₀ ^ 2) (μ₀ ^ 2) θ) {θ | Real.sin θ ≠ 0} := by
    have h3 : ContDiffOn ℝ 2 (fun θ : ℝ => Lz / Real.sin θ) {θ | Real.sin θ ≠ 0} := contDiffOn_const.div Real.contDiff_sin.contDiffOn fun _ h => h
    exact (contDiffOn_const.sub (((by fun_prop : ContDiff ℝ 2 fun θ : ℝ => a * E * Real.sin θ).contDiffOn.sub h3).pow 2)).sub (by fun_prop : ContDiff ℝ 2 fun θ : ℝ => μ₀ ^ 2 * a ^ 2 * Real.cos θ ^ 2).contDiffOn
  have oU₁ : IsOpen U₁ := (isOpen_ne_fun cD.continuous continuous_const).inter (isOpen_lt continuous_const cR.continuous)
  have oU₂ : IsOpen U₂ := oS.inter (cP.continuousOn.isOpen_inter_preimage oS isOpen_Ioi)
  have r0U : r₀ ∈ U₁ := ⟨hD, radpos⟩
  have θ0U : θ₀ ∈ U₂ := ⟨hs, hs, polpos⟩
  have dU₁ : ∀ r ∈ U₁, Del M a r ≠ 0 := fun r h => h.1
  have dU₂ : ∀ θ ∈ U₂, Real.sin θ ≠ 0 := fun θ h => h.1
  have cq₁ : ContDiffOn ℝ 2 q₁ U₁ := (contDiffOn_const.mul (cR.contDiffOn.sqrt fun r h => h.2.ne')).div cD.contDiffOn dU₁
  have cq₂ : ContDiffOn ℝ 2 q₂ U₂ := contDiffOn_const.mul ((cP.mono fun θ h => h.1).sqrt fun θ h => h.2.2.ne')
  have nq₁ : ∀ r ∈ U₁, q₁ r ≠ 0 := fun r h => div_ne_zero (mul_ne_zero s1 (Real.sqrt_pos.2 h.2).ne') h.1
  have nq₂ : ∀ θ ∈ U₂, q₂ θ ≠ 0 := fun θ h => mul_ne_zero s2 (Real.sqrt_pos.2 h.2.2).ne'
  have sq₁ : ∀ r ∈ U₁, (Del M a r * q₁ r) ^ 2 = radQ M a E Lz (l₀ ^ 2) (μ₀ ^ 2) r := fun r h => by
    show (Del M a r * (σ₁ * √_ / Del M a r)) ^ 2 = _
    rw [mul_div_cancel₀ _ h.1, mul_pow, hσ1, one_mul, Real.sq_sqrt h.2.le]
  have sq₂ : ∀ θ ∈ U₂, q₂ θ ^ 2 = polQ a E Lz (l₀ ^ 2) (μ₀ ^ 2) θ := fun θ h => by
    show (σ₂ * √_) ^ 2 = _
    rw [mul_pow, hσ2, one_mul, Real.sq_sqrt h.2.2.le]
  -- the coefficients
  let A₁ : ℝ → ℂ := fun r => (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * E - a * Lz) / (Del M a r : ℝ)
  let A₂ : ℝ → ℂ := fun r => -Complex.I * (μ₀ * r + Complex.I * l₀)
  let A₃ : ℝ → ℂ := fun r => -Complex.I * (μ₀ * r - Complex.I * l₀) / (Del M a r : ℝ)
  let b₂ : ℝ → ℂ := fun r => -((r - M) / (Del M a r : ℝ))
  let D₁ : ℝ → ℂ := fun θ => Complex.I * ((a * E * Real.sin θ - Lz / Real.sin θ : ℝ) : ℂ)
  let D₂ : ℝ → ℂ := fun θ => -(l₀ - μ₀ * a * (Real.cos θ : ℝ))
  let D₃ : ℝ → ℂ := fun θ => -(l₀ + μ₀ * a * (Real.cos θ : ℝ))
  let d₁ : ℝ → ℂ := fun θ => -((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ)
  have oC : ∀ {n : WithTop ℕ∞} {f : ℝ → ℝ} {U : Set ℝ}, ContDiffOn ℝ n f U → ContDiffOn ℝ n (fun x => ((f x : ℝ) : ℂ)) U := fun h => Complex.ofRealCLM.contDiff.comp_contDiffOn h
  have idC : ContDiff ℝ 2 fun r : ℝ => (r : ℂ) := Complex.ofRealCLM.contDiff
  have nDC : ∀ r ∈ U₁, ((Del M a r : ℝ) : ℂ) ≠ 0 := fun r h => by exact_mod_cast h.1
  have nsC : ∀ θ ∈ U₂, ((Real.sin θ : ℝ) : ℂ) ≠ 0 := fun θ h => by exact_mod_cast h.1
  have dv : ∀ {f g : ℝ → ℂ} {U : Set ℝ}, ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 g U → (∀ x ∈ U, g x ≠ 0) → ContDiffOn ℝ 2 (fun x => f x / g x) U := fun hf hg h0 => (hf.mul (hg.inv h0)).congr fun x _ => div_eq_mul_inv _ _
  have cA₁ : ContDiffOn ℝ 2 A₁ U₁ := dv ((((idC.pow 2).add contDiff_const).mul contDiff_const).sub contDiff_const).contDiffOn (oC cD.contDiffOn) nDC
  have cA₂ : ContDiffOn ℝ 2 A₂ U₁ := (contDiff_const.mul ((contDiff_const.mul idC).add contDiff_const)).contDiffOn
  have cA₃ : ContDiffOn ℝ 2 A₃ U₁ := dv (contDiff_const.mul ((contDiff_const.mul idC).sub contDiff_const)).contDiffOn (oC cD.contDiffOn) nDC
  have cb₂ : ContDiffOn ℝ 2 b₂ U₁ := (dv (idC.sub contDiff_const).contDiffOn (oC cD.contDiffOn) nDC).neg
  have cD₁ : ContDiffOn ℝ 2 D₁ U₂ := contDiffOn_const.mul (oC ((by fun_prop : ContDiff ℝ 2 fun θ : ℝ => a * E * Real.sin θ).contDiffOn.sub (contDiffOn_const.div Real.contDiff_sin.contDiffOn dU₂)))
  have cC : ContDiffOn ℝ 2 (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) U₂ := oC Real.contDiff_cos.contDiffOn
  have cD₂ : ContDiffOn ℝ 2 D₂ U₂ := (contDiffOn_const.sub (contDiffOn_const.mul cC)).neg
  have cD₃ : ContDiffOn ℝ 2 D₃ U₂ := (contDiffOn_const.add (contDiffOn_const.mul cC)).neg
  have cd₁ : ContDiffOn ℝ 2 d₁ U₂ := (oC (Real.contDiff_cos.contDiffOn.div (contDiff_const.mul Real.contDiff_sin).contDiffOn fun θ h => mul_ne_zero two_ne_zero (dU₂ θ h))).neg
  have hA : ∀ r ∈ U₁, A₁ r ^ 2 + A₂ r * A₃ r = (q₁ r : ℂ) ^ 2 := fun r h => by
    have h0 := nDC r h
    have h3 : (((Del M a r : ℝ) : ℂ) * (q₁ r : ℂ)) ^ 2 = ((r ^ 2 + a ^ 2) * E - a * Lz) ^ 2 - (Del M a r : ℝ) * (l₀ ^ 2 + μ₀ ^ 2 * r ^ 2) := by
      have := sq₁ r h
      rw [radQ] at this
      exact_mod_cast (by rw [this]; ring : (Del M a r * q₁ r) ^ 2 = ((r ^ 2 + a ^ 2) * E - a * Lz) ^ 2 - Del M a r * (l₀ ^ 2 + μ₀ ^ 2 * r ^ 2))
    have h4 : (q₁ r : ℂ) ^ 2 = (((r ^ 2 + a ^ 2) * E - a * Lz) ^ 2 - (Del M a r : ℝ) * (l₀ ^ 2 + μ₀ ^ 2 * r ^ 2)) / ((Del M a r : ℝ) : ℂ) ^ 2 := by rw [← h3]; field_simp
    rw [h4]
    have hI := Complex.I_sq
    simp only [A₁, A₂, A₃]
    field_simp
    ring_nf
    simp only [hI, show Complex.I ^ 4 = 1 from Complex.I_pow_four]
    ring
  have hB : ∀ θ ∈ U₂, D₁ θ ^ 2 + D₂ θ * D₃ θ = (q₂ θ : ℂ) ^ 2 := fun θ h => by
    have h3 : (q₂ θ : ℂ) ^ 2 = ((polQ a E Lz (l₀ ^ 2) (μ₀ ^ 2) θ : ℝ) : ℂ) := by exact_mod_cast sq₂ θ h
    rw [h3, polQ]
    simp only [D₁, D₂, D₃]
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  -- the starting directions
  obtain ⟨xm, xp, hx, kx1, kx2⟩ := exists_kernel (α := A₁ r₀ - q₁ r₀) (β := A₂ r₀) (γ' := A₃ r₀) (δ := -A₁ r₀ - q₁ r₀) (by linear_combination -(hA r₀ r0U))
  obtain ⟨ym, yp, hy, ky1, ky2⟩ := exists_kernel (α := D₁ θ₀ - q₂ θ₀) (β := D₂ θ₀) (γ' := D₃ θ₀) (δ := -D₁ θ₀ - q₂ θ₀) (by linear_combination -(hB θ₀ θ0U))
  -- the box
  obtain ⟨δ₀, hδ0, hbox⟩ := exists_box hp
  obtain ⟨δ₁, hδ1, hI1⟩ := exists_double oU₁ r0U
  obtain ⟨δ₂, hδ2, hI2⟩ := exists_double oU₂ θ0U
  obtain ⟨δ, hδ, e₀, e₁, e₂⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ := ⟨min δ₀ (min δ₁ δ₂), lt_min hδ0 (lt_min hδ1 hδ2), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have J1 : Icc (r₀ - 2 * δ) (r₀ + 2 * δ) ⊆ U₁ := fun x hx => hI1 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have J2 : Icc (θ₀ - 2 * δ) (θ₀ + 2 * δ) ⊆ U₂ := fun x hx => hI2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have i1 : Icc (r₀ - δ) (r₀ + δ) ⊆ Ioo (r₀ - 2 * δ) (r₀ + 2 * δ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have i2 : Icc (θ₀ - δ) (θ₀ + δ) ⊆ Ioo (θ₀ - 2 * δ) (θ₀ + 2 * δ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have I1 : Icc (r₀ - δ) (r₀ + δ) ⊆ U₁ := fun x hx => J1 (Ioo_subset_Icc_self (i1 hx))
  have I2 : Icc (θ₀ - δ) (θ₀ + δ) ⊆ U₂ := fun x hx => J2 (Ioo_subset_Icc_self (i2 hx))
  have c1 : r₀ ∈ Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have c2 : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have inbox : ∀ q ∈ boxAt (γ t) δ, q 1 ∈ Icc (r₀ - δ) (r₀ + δ) ∧ q 2 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ q ∈ kerrDomain M a := fun q hq => by
    rw [boxAt, mem_setOf_eq] at hq
    refine ⟨by rw [hr0]; exact hq.1, by rw [hθ0]; exact hq.2, hbox q ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  obtain ⟨Θ₁, T10, T1⟩ := exists_primitive hδ (cq₁.continuousOn.mono J1)
  obtain ⟨Θ₂, T20, T2⟩ := exists_primitive hδ (cq₂.continuousOn.mono J2)
  -- the solutions
  have mk : ∀ {f : ℝ → ℂ} {U V : Set ℝ}, ContDiffOn ℝ 2 f U → V ⊆ U → ContinuousOn f V := fun h hV => h.continuousOn.mono hV
  have radial : ∀ lam : ℝ, ∃ f g : ℝ → ℂ, f r₀ = xm ∧ g r₀ = xp ∧ ∀ r ∈ Ioo (r₀ - 2 * δ) (r₀ + 2 * δ), HasDerivAt f ((Complex.I * lam * A₁ r) * f r + (Complex.I * lam * A₂ r) * g r) r ∧
      HasDerivAt g ((Complex.I * lam * A₃ r) * f r + (-(Complex.I * lam * A₁ r) + b₂ r) * g r) r := fun lam =>
    exists_pair_ode (by linarith : 0 < 2 * δ) (continuousOn_const.mul (mk cA₁ J1)) (continuousOn_const.mul (mk cA₂ J1)) (continuousOn_const.mul (mk cA₃ J1)) ((continuousOn_const.mul (mk cA₁ J1)).neg.add (mk cb₂ J1)) xm xp
  have angular : ∀ lam : ℝ, ∃ f g : ℝ → ℂ, f θ₀ = ym ∧ g θ₀ = yp ∧ ∀ θ ∈ Ioo (θ₀ - 2 * δ) (θ₀ + 2 * δ), HasDerivAt f ((Complex.I * lam * D₁ θ + d₁ θ) * f θ + (Complex.I * lam * D₂ θ) * g θ) θ ∧
      HasDerivAt g ((Complex.I * lam * D₃ θ) * f θ + (-(Complex.I * lam * D₁ θ) + d₁ θ) * g θ) θ := fun lam =>
    exists_pair_ode (by linarith : 0 < 2 * δ) ((continuousOn_const.mul (mk cD₁ J2)).add (mk cd₁ J2)) (continuousOn_const.mul (mk cD₂ J2)) (continuousOn_const.mul (mk cD₃ J2)) ((continuousOn_const.mul (mk cD₁ J2)).neg.add (mk cd₁ J2)) ym yp
  choose Rm Rp Rm0 Rp0 hR using radial
  choose Sm Sp Sm0 Sp0 hSS using angular
  obtain ⟨C₁, hC1, H1⟩ := slow_two oU₁ hδ I1 cA₁ cA₂ cA₃ (b₁ := fun _ => 0) contDiffOn_const (cb₂.of_le (by norm_num)) cq₁ nq₁ hA (x := xm) (y := xp) (by linear_combination kx1) (by linear_combination kx2)
  obtain ⟨C₂, hC2, H2⟩ := slow_two oU₂ hδ I2 cD₁ cD₂ cD₃ (cd₁.of_le (by norm_num)) (cd₁.of_le (by norm_num)) cq₂ nq₂ hB (x := ym) (y := yp) (by linear_combination ky1) (by linear_combination ky2)
  -- the phase taken off
  let ph₁ : ℝ → ℝ → ℂ := fun lam r => Complex.exp (-(Complex.I * lam * Θ₁ r))
  let ph₂ : ℝ → ℝ → ℂ := fun lam θ => Complex.exp (-(Complex.I * lam * Θ₂ θ))
  let rm : ℝ → ℝ → ℂ := fun lam r => ph₁ lam r * Rm lam r
  let rp : ℝ → ℝ → ℂ := fun lam r => ph₁ lam r * Rp lam r
  let sm : ℝ → ℝ → ℂ := fun lam θ => ph₂ lam θ * Sm lam θ
  let sp : ℝ → ℝ → ℂ := fun lam θ => ph₂ lam θ * Sp lam θ
  have drm : ∀ lam, ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), HasDerivAt (rm lam) _ r := fun lam r hr => phase_off (T1 r hr) (hR lam r (i1 hr)).1
  have drp : ∀ lam, ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), HasDerivAt (rp lam) _ r := fun lam r hr => phase_off (T1 r hr) (hR lam r (i1 hr)).2
  have dsm : ∀ lam, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), HasDerivAt (sm lam) _ θ := fun lam θ hθ => phase_off (T2 θ hθ) (hSS lam θ (i2 hθ)).1
  have dsp : ∀ lam, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), HasDerivAt (sp lam) _ θ := fun lam θ hθ => phase_off (T2 θ hθ) (hSS lam θ (i2 hθ)).2
  let W : Coord 4 → ℝ := fun q => -(E * q 0) + Θ₁ (q 1) + Θ₂ (q 2) + Lz * q 3
  let Ψ : ℝ → Coord 4 → Fin 4 → ℂ := fun lam => kerrSpinor a 0 0 (rm lam) (rp lam) (sm lam) (sp lam)
  have hΨ : ∀ lam : ℝ, (fun q => Complex.exp (Complex.I * lam * W q) • Ψ lam q) = kerrSpinor a (lam * E) (lam * Lz) (Rm lam) (Rp lam) (Sm lam) (Sp lam) := fun lam => by
    funext q
    have e : Complex.exp (Complex.I * lam * W q) * ph₁ lam (q 1) * ph₂ lam (q 2) = Complex.exp (-Complex.I * (lam * E) * q 0) * Complex.exp (Complex.I * (lam * Lz) * q 3) := by
      simp only [ph₁, ph₂, W]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hm : ∀ R T : ℝ → ℂ, Complex.exp (Complex.I * lam * W q) * mode 0 0 (fun r => ph₁ lam r * R r) (fun θ => ph₂ lam θ * T θ) q = mode (lam * E) (lam * Lz) R T q := fun R T => by
      simp only [mode, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      linear_combination (R (q 1) * T (q 2)) * e
    funext s
    revert s
    simp only [Ψ, kerrSpinor, Pi.smul_apply, smul_eq_mul]
    refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, ← hm]
    · simp only [rm, sm]; ring
    · simp only [rp, sp]
    · simp only [rp, sm]
    · simp only [rm, sp]; ring
  -- the action
  have dW : ∀ q ∈ boxAt (γ t) δ, HasFDerivAt W (-(E • (ContinuousLinearMap.proj 0 : Coord 4 →L[ℝ] ℝ)) + q₁ (q 1) • (ContinuousLinearMap.proj 1 : Coord 4 →L[ℝ] ℝ) + q₂ (q 2) • (ContinuousLinearMap.proj 2 : Coord 4 →L[ℝ] ℝ) +
      Lz • (ContinuousLinearMap.proj 3 : Coord 4 →L[ℝ] ℝ)) q := fun q hq => by
    obtain ⟨b1, b2, _⟩ := inbox q hq
    have hc : ∀ i : Fin 4, HasFDerivAt (fun q : Coord 4 => q i) (ContinuousLinearMap.proj i : Coord 4 →L[ℝ] ℝ) q := fun i => hasFDerivAt_apply i q
    exact ((((hc 0).const_mul E).fun_neg.fun_add ((T1 _ b1).comp_hasFDerivAt q (hc 1))).fun_add ((T2 _ b2).comp_hasFDerivAt q (hc 2))).fun_add ((hc 3).const_mul Lz)
  have pW : ∀ q ∈ boxAt (γ t) δ, coordPartial 0 W q = -E ∧ coordPartial 1 W q = q₁ (q 1) ∧ coordPartial 2 W q = q₂ (q 2) ∧ coordPartial 3 W q = Lz := fun q hq => by
    unfold coordPartial
    rw [(dW q hq).fderiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have hself : γ t ∈ boxAt (γ t) δ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- the bounds of the coefficients on the box
  have cK := (isCompact_Icc (a := r₀ - δ) (b := r₀ + δ)).prod (isCompact_Icc (a := θ₀ - δ) (b := θ₀ + δ))
  have pq : ∀ x ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (θ₀ - δ) (θ₀ + δ), (![0, x.1, x.2, 0] : Coord 4) ∈ kerrDomain M a := fun x hx =>
    (inbox ![0, x.1, x.2, 0] ⟨by rw [← hr0]; exact hx.1, by rw [← hθ0]; exact hx.2⟩).2.2
  have cc : Continuous fun x : ℝ × ℝ => ((x.1 : ℝ) : ℂ) := by fun_prop
  have cc2 : Continuous fun x : ℝ × ℝ => Complex.I * a * ((Real.cos x.2 : ℝ) : ℂ) := by fun_prop
  obtain ⟨K₁, k₁⟩ := cK.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ => ((x.1 : ℂ) - Complex.I * a * (Real.cos x.2 : ℝ))⁻¹) ((cc.sub cc2).continuousOn.inv₀ fun x hx => (letters (pq x hx)).R0)
  obtain ⟨K₂, k₂⟩ := cK.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ => ((x.1 : ℂ) + Complex.I * a * (Real.cos x.2 : ℝ))⁻¹) ((cc.add cc2).continuousOn.inv₀ fun x hx => (letters (pq x hx)).Q0)
  obtain ⟨K₃, k₃⟩ := (isCompact_Icc (a := r₀ - δ) (b := r₀ + δ)).exists_bound_of_continuousOn (f := fun r : ℝ => (Del M a r : ℂ)) (Complex.continuous_ofReal.comp cD.continuous).continuousOn
  obtain ⟨K₄, k₄⟩ := (isCompact_Icc (a := r₀ - δ) (b := r₀ + δ)).exists_bound_of_continuousOn (f := fun r : ℝ => (r : ℂ) - M) (by fun_prop)
  obtain ⟨K₅, k₅⟩ := (isCompact_Icc (a := r₀ - δ) (b := r₀ + δ)).exists_bound_of_continuousOn (f := fun r : ℝ => (r : ℂ)) (by fun_prop)
  obtain ⟨K₆, k₆⟩ := (isCompact_Icc (a := θ₀ - δ) (b := θ₀ + δ)).exists_bound_of_continuousOn (mk cd₁ I2)
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + |K₁| + |K₂| + |K₁| * |K₂| + |K₃| + |K₄| + |K₅| + |K₆| + |a| := ⟨_, rfl⟩
  have a₁ := abs_nonneg K₁; have a₂ := abs_nonneg K₂; have a₃ := abs_nonneg K₃; have a₄ := abs_nonneg K₄; have a₅ := abs_nonneg K₅; have a₆ := abs_nonneg K₆; have a₇ := abs_nonneg a
  have a₈ := mul_nonneg a₁ a₂
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + 2 * K) * (C₁ + C₂) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have t1 : C₁ ≤ T := by rw [hT]; exact (size_num hK0 hC1 hC2).1
  have t2 : C₂ ≤ T := by rw [hT]; exact (size_num hK0 hC1 hC2).2.1
  refine ⟨δ, hδ, W, 2 * K ^ 2 * T ^ 2, ![xm * ym / rhoC a (γ t), xp * yp, xp * ym, -(xm * yp) / rhoB a (γ t)], Ψ, ?_, ?_, ?_, ?_⟩
  · intro h0
    have c0 : xm * ym / rhoC a (γ t) = 0 := congrFun h0 0
    have c1 : xp * yp = 0 := congrFun h0 1
    have c2 : xp * ym = 0 := congrFun h0 2
    have c3 : -(xm * yp) / rhoB a (γ t) = 0 := congrFun h0 3
    have c0' := (div_eq_zero_iff.1 c0).resolve_right L.R0
    have c3' := neg_eq_zero.1 ((div_eq_zero_iff.1 c3).resolve_right L.Q0)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact mul_ne_zero hx hy c0'
    · exact mul_ne_zero hx hy c3'
    · exact mul_ne_zero hx hy c2
    · exact mul_ne_zero hx hy c1
  · obtain ⟨w0, w1, w2, w3⟩ := pW _ hself
    refine all4 ?_ ?_ ?_ ?_
    · rw [w0, hE, e0, neg_neg]
    · rw [w1, ← hr0, q10, hp1]
    · rw [w2, ← hθ0, q20, hp2]
    · rw [w3, hLz, e3]
  · intro q hq
    obtain ⟨b1, b2, b3⟩ := inbox q hq
    obtain ⟨w0, w1, w2, w3⟩ := pW q hq
    exact ⟨b3, (dW q hq).differentiableAt, w0, w3, by rw [w1]; exact sq₁ _ (I1 b1), by rw [w2]; exact sq₂ _ (I2 b2)⟩
  · intro lam
    refine ⟨?_, ?_, ?_⟩
    · funext s
      revert s
      refine all4 ?_ ?_ ?_ ?_ <;> simp only [Ψ, kerrSpinor, mode, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, Complex.exp_zero, one_mul, ← hr0, ← hθ0, rm, rp, sm, sp, ph₁, ph₂, T10, T20,
        Complex.ofReal_zero, neg_zero, Rm0, Rp0, Sm0, Sp0]
    · intro q hq
      obtain ⟨b1, b2, b3⟩ := inbox q hq
      have LQ := letters b3
      obtain ⟨d1, d2⟩ := hR lam _ (i1 b1)
      obtain ⟨d3, d4⟩ := hSS lam _ (i2 b2)
      have hDq : ((Del M a (q 1) : ℝ) : ℂ) ≠ 0 := LQ.D0
      have hsq : ((Real.sin (q 2) : ℝ) : ℂ) ≠ 0 := LQ.s0
      have w1 : rad0 M a (lam * E) (lam * Lz) (Rm lam) (q 1) = (lam * μ₀ * q 1 + Complex.I * (lam * l₀)) * Rp lam (q 1) := by
        rw [rad0, d1.deriv]; simp only [A₁, A₂]; linear_combination (-(lam * (μ₀ * q 1 + Complex.I * l₀) * Rp lam (q 1))) * Complex.I_mul_I
      have w2 : rad1 M a (lam * E) (lam * Lz) (Rp lam) (q 1) = (lam * μ₀ * q 1 - Complex.I * (lam * l₀)) * Rm lam (q 1) := by
        rw [rad1, d2.deriv]; simp only [A₁, A₃, b₂]
        field_simp
        linear_combination (-(lam * (μ₀ * q 1 - Complex.I * l₀) * Rm lam (q 1))) * Complex.I_mul_I
      have w3 : angM a (lam * E) (lam * Lz) (Sp lam) (q 2) = -Complex.I * (lam * l₀ + lam * μ₀ * a * (Real.cos (q 2) : ℝ)) * Sm lam (q 2) := by
        rw [angM, d4.deriv]; simp only [D₁, D₃, d₁]; push_cast
        linear_combination (-(lam * (a * E * Complex.sin (q 2) - Lz / Complex.sin (q 2)) * Sp lam (q 2))) * Complex.I_mul_I
      have w4 : angP a (lam * E) (lam * Lz) (Sm lam) (q 2) = -Complex.I * (lam * l₀ - lam * μ₀ * a * (Real.cos (q 2) : ℝ)) * Sp lam (q 2) := by
        rw [angP, d3.deriv]; simp only [D₁, D₂, d₁]; push_cast
        linear_combination (lam * (a * E * Complex.sin (q 2) - Lz / Complex.sin (q 2)) * Sm lam (q 2)) * Complex.I_mul_I
      constructor
      · rw [hΨ lam, congrFun (hΨ lam) q, dirac_eq_iff b3 d1.differentiableAt d2.differentiableAt d3.differentiableAt d4.differentiableAt, w1, w2, w3, w4, rhoB, rhoC]
        refine ⟨by ring, by ring, by ring, by ring⟩
      · rw [hΨ lam, congrFun (hΨ lam) q]
        exact holeOp_eigen b3 d1.differentiableAt d2.differentiableAt d3.differentiableAt d4.differentiableAt w1 w2 w3 w4
    · intro hlam q hq
      obtain ⟨b1, b2, b3⟩ := inbox q hq
      obtain ⟨n1, n2, n3, n4⟩ := H1 lam hlam Θ₁ (Rm lam) (Rp lam) T10 (Rm0 lam) (Rp0 lam) T1 (fun r hr => (hR lam r (i1 hr)).1.congr_deriv (by ring)) (fun r hr => (hR lam r (i1 hr)).2.congr_deriv (by ring)) _ b1
      obtain ⟨n5, n6, n7, n8⟩ := H2 lam hlam Θ₂ (Sm lam) (Sp lam) T20 (Sm0 lam) (Sp0 lam) T2 (fun r hr => (hSS lam r (i2 hr)).1.congr_deriv (by ring)) (fun r hr => (hSS lam r (i2 hr)).2.congr_deriv (by ring)) _ b2
      have u1 : ‖rm lam (q 1)‖ ≤ C₁ := (phase_norm _ _ _).le.trans n1
      have u2 : ‖rp lam (q 1)‖ ≤ C₁ := (phase_norm _ _ _).le.trans n2
      have u3 : ‖sm lam (q 2)‖ ≤ C₂ := (phase_norm _ _ _).le.trans n5
      have u4 : ‖sp lam (q 2)‖ ≤ C₂ := (phase_norm _ _ _).le.trans n6
      have v1 : ‖deriv (rm lam) (q 1)‖ ≤ C₁ := by rw [(drm lam _ b1).deriv, phase_norm]; refine le_trans (le_of_eq (congrArg _ ?_)) n3; ring
      have v2 : ‖deriv (rp lam) (q 1)‖ ≤ C₁ := by rw [(drp lam _ b1).deriv, phase_norm]; refine le_trans (le_of_eq (congrArg _ ?_)) n4; ring
      have v3 : ‖deriv (sm lam) (q 2)‖ ≤ C₂ := by rw [(dsm lam _ b2).deriv, phase_norm]; refine le_trans (le_of_eq (congrArg _ ?_)) n7; ring
      have v4 : ‖deriv (sp lam) (q 2)‖ ≤ C₂ := by rw [(dsp lam _ b2).deriv, phase_norm]; refine le_trans (le_of_eq (congrArg _ ?_)) n8; ring
      have z1 : ‖(rhoC a q)⁻¹‖ ≤ K := (k₁ (q 1, q 2) ⟨b1, b2⟩).trans (by rw [hK]; linarith [le_abs_self K₁])
      have z2 : ‖(rhoB a q)⁻¹‖ ≤ K := (k₂ (q 1, q 2) ⟨b1, b2⟩).trans (by rw [hK]; linarith [le_abs_self K₂])
      have z3 : ‖(((Sig a (q 1) (q 2) : ℝ)) : ℂ)⁻¹‖ ≤ K := by
        rw [rho_mul a q, mul_inv, norm_mul]
        refine (mul_le_mul ((k₁ (q 1, q 2) ⟨b1, b2⟩).trans (le_abs_self K₁)) ((k₂ (q 1, q 2) ⟨b1, b2⟩).trans (le_abs_self K₂)) (norm_nonneg _) a₁).trans ?_
        rw [hK]; linarith
      have z4 : ‖((Del M a (q 1) : ℝ) : ℂ)‖ ≤ K := (k₃ _ b1).trans (by rw [hK]; linarith [le_abs_self K₃])
      have z5 : ‖((q 1 : ℝ) : ℂ) - M‖ ≤ K := (k₄ _ b1).trans (by rw [hK]; linarith [le_abs_self K₄])
      have z6 : ‖((q 1 : ℝ) : ℂ)‖ ≤ K := (k₅ _ b1).trans (by rw [hK]; linarith [le_abs_self K₅])
      have z7 : ‖d₁ (q 2)‖ ≤ K := (k₆ _ b2).trans (by rw [hK]; linarith [le_abs_self K₆])
      have z8 : ‖Complex.I * a * ((Real.cos (q 2) : ℝ) : ℂ)‖ ≤ K := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right a₇ (Real.abs_cos_le_one _)).trans ?_
        rw [hK]; linarith
      obtain ⟨t3, t4, t5, t6⟩ := four_bound (rm := rm lam) (rp := rp lam) (sm := sm lam) (sp := sp lam) hK0 hC1 hC2 z4 z5 z7 u2 u3 u4 v1 v2 v3 v4
      rw [← hT] at t3 t4 t5 t6
      exact amp_bound b3 hK1 hT0 z1 z2 z3 z6 z8 (u1.trans t1) (u2.trans t1) (u3.trans t2) (u4.trans t2) t3 t4 t5 t6 (drm lam _ b1).differentiableAt (drp lam _ b1).differentiableAt (dsm lam _ b2).differentiableAt (dsp lam _ b2).differentiableAt

end RH.DiracTwistor
