import Vendor.Whole.Dec25.HalphenFlow.ModularUniverse
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.FG.Inequalities
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Every uneven closed universe under the Ricci flow is a modular one, and the modular ones end round

Tom, 2026-12-25: "push it and keep chasing this".

`ModularUniverse.lean` writes down closed universes made of `E₂` and the theta functions that move by the Ricci flow. Here is the converse.

* `shape_onto`: on the imaginary axis `λ = H₂/(H₂ + H₄)` takes every value between `0` and `1`, from its limit `0` at `i∞` and
  `λ(i/y) = 1 − λ(iy)`.
* **`every_halphen_modular`**: a solution of Halphen's system with `p > q > r` at the time `t₀` is, near `t₀`, the theta solution moved by a
  Möbius map of the time. Three numbers at `t₀` fix the three parameters: the shape `(p − q)/(p − r)` the point of the axis, the size `p − q` the
  rate of the map, and `r` its curvature. The rest is the uniqueness of solutions.
* **`every_universe_modular`**: so a closed universe that moves by the Ricci flow and has three different sides at `t₀` has, near `t₀`, the faces
  of a modular one. (The order `c₀ < c₁ < c₂` is a choice of names for the sides.)
* **`uni_ends_round`**: the ratios of the sides of the modular universes tend to `1` as the universe shrinks to nothing.

**Triviality check.** `every_halphen_modular` has content: that `λ` is onto, and uniqueness. It is Halphen's theorem that his solution is the
general one, for real solutions with this order.

What is not here: the identity on the whole life of the universe and not only near `t₀`; universes with two equal sides, whose faces are
rational and trigonometric functions of the time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open SPPort Filter Topology Set
open RH.GravityLaw.BianchiNine (wallForce)
open scoped Real

/-! ## 1. Every shape occurs -/

/-- The shape on the axis, `H₂/(H₂ + H₄)`. -/
def lam (y : ℝ) : ℝ := ax H₂ y / (ax H₂ y + ax H₄ y)

theorem ax_pos {y : ℝ} (hy : 0 < y) : 0 < ax H₂ y ∧ 0 < ax H₄ y := ⟨H₂_imag_axis_pos.2 _ hy, H₄_imag_axis_pos.2 _ hy⟩

theorem lam_inv {y : ℝ} (hy : 0 < y) : lam y⁻¹ = 1 - lam y := by
  obtain ⟨h2, h4⟩ := ax_pos hy
  have e2 : ax H₂ y⁻¹ = y ^ 2 * ax H₄ y := by
    unfold ax
    rw [H₂_resToImagAxis_inv y hy, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have e4 : ax H₄ y⁻¹ = y ^ 2 * ax H₂ y := by
    unfold ax
    rw [H₄_resToImagAxis_inv y hy, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  unfold lam
  rw [e2, e4]
  have : ax H₂ y + ax H₄ y ≠ 0 := by positivity
  field_simp
  ring

theorem lam_tendsto : Tendsto lam atTop (𝓝 0) := by
  have h2 : Tendsto (ax H₂) atTop (𝓝 (0 : ℂ).re) := (Complex.continuous_re.tendsto _).comp tendsto_H₂_resToImagAxis_atTop
  have h4 : Tendsto (ax H₄) atTop (𝓝 (1 : ℂ).re) := (Complex.continuous_re.tendsto _).comp tendsto_H₄_resToImagAxis_atTop
  rw [Complex.zero_re] at h2
  rw [Complex.one_re] at h4
  have h := h2.div (h2.add h4) (by norm_num)
  rw [zero_div] at h
  exact h

theorem lam_continuousOn : ContinuousOn lam (Ioi 0) := by
  have c2 : ContinuousOn (ax H₂) (Ioi 0) := fun y hy =>
    (hasDerivAt_re_resToImagAxis H₂ mdifferentiable_H₂ y hy).continuousAt.continuousWithinAt
  have c4 : ContinuousOn (ax H₄) (Ioi 0) := fun y hy =>
    (hasDerivAt_re_resToImagAxis H₄ mdifferentiable_H₄ y hy).continuousAt.continuousWithinAt
  exact c2.div (c2.add c4) fun y hy => by obtain ⟨h2, h4⟩ := ax_pos hy; positivity

/-- **Every shape between `0` and `1` occurs on the axis.** -/
theorem shape_onto {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ∃ y : ℝ, 0 < y ∧ lam y = s := by
  obtain ⟨a, ha, ha0⟩ := ((lam_tendsto.eventually_lt_const h0).and (eventually_gt_atTop 0)).exists
  obtain ⟨b, hb, hb0⟩ := ((lam_tendsto.eventually_lt_const (sub_pos.2 h1)).and (eventually_gt_atTop 0)).exists
  have hb' : s < lam b⁻¹ := by rw [lam_inv hb0]; linarith
  obtain ⟨y, hy, e⟩ := isPreconnected_Ioi.intermediate_value (show a ∈ Ioi (0 : ℝ) from ha0) (show b⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.2 hb0)
    lam_continuousOn ⟨ha.le, hb'.le⟩
  exact ⟨y, hy, e⟩

/-! ## 2. Every solution is the theta solution -/

/-- A solution moved by the Möbius map `(a t + b)/(c t + d)`, with the round universe added. -/
def moved (f : ℝ → ℝ) (a b c d t : ℝ) : ℝ := (a * d - b * c) / (c * t + d) ^ 2 * f ((a * t + b) / (c * t + d)) + c / (2 * (c * t + d))

/-- Halphen's vector field. -/
def field (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * (v.2.1 * v.2.2 - v.1 * v.2.1 - v.1 * v.2.2), 2 * (v.2.2 * v.1 - v.2.1 * v.2.2 - v.2.1 * v.1),
    2 * (v.1 * v.2.1 - v.2.2 * v.1 - v.2.2 * v.2.1))

theorem contDiff_field : ContDiff ℝ 1 field := by
  unfold field
  fun_prop

theorem halphen_iff_field {p q r : ℝ → ℝ} {t : ℝ} (h : Halphen p q r t) :
    HasDerivAt (fun t => (p t, q t, r t)) (field (p t, q t, r t)) t :=
  h.1.prodMk (h.2.1.prodMk h.2.2)

/-- Two solutions that agree at one time agree near it. -/
theorem halphen_unique {p q r p' q' r' : ℝ → ℝ} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝 t₀, Halphen p q r t) (h' : ∀ᶠ t in 𝓝 t₀, Halphen p' q' r' t)
    (e0 : p t₀ = p' t₀) (e1 : q t₀ = q' t₀) (e2 : r t₀ = r' t₀) : ∀ᶠ t in 𝓝 t₀, p t = p' t ∧ q t = q' t ∧ r t = r' t := by
  obtain ⟨K, U, hU, hK⟩ := (contDiff_field.contDiffAt (x := (p t₀, q t₀, r t₀))).exists_lipschitzOnWith
  have m := (halphen_iff_field h.self_of_nhds).continuousAt.eventually hU
  have hU' : U ∈ 𝓝 (p' t₀, q' t₀, r' t₀) := by rw [← e0, ← e1, ← e2]; exact hU
  have m' := (halphen_iff_field h'.self_of_nhds).continuousAt.eventually hU'
  have key := ODE_solution_unique_of_eventually (v := fun _ => field) (s := fun _ => U) (K := K) (t₀ := t₀)
    (f := fun t => (p t, q t, r t)) (g := fun t => (p' t, q' t, r' t)) (Eventually.of_forall fun _ => hK)
    ((h.mono fun t ht => halphen_iff_field ht).and m) ((h'.mono fun t ht => halphen_iff_field ht).and m') (by simp only [e0, e1, e2])
  filter_upwards [key] with t ht
  simpa only [Prod.mk.injEq] using ht

/-- **Halphen's theorem for the closed universe**: every solution with `p > q > r` at `t₀` is, near `t₀`, the theta solution moved by a Möbius
map of the time. -/
theorem every_halphen_modular {p q r : ℝ → ℝ} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝 t₀, Halphen p q r t) (hpq : q t₀ < p t₀) (hqr : r t₀ < q t₀) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ c * t₀ + d = 1 ∧ (a * t₀ + b) / (c * t₀ + d) < 0 ∧
      ∀ᶠ t in 𝓝 t₀, p t = moved th0 a b c d t ∧ q t = moved th1 a b c d t ∧ r t = moved th2 a b c d t := by
  have hpr : 0 < p t₀ - r t₀ := by linarith
  obtain ⟨y, hy, hs⟩ := shape_onto (s := (p t₀ - q t₀) / (p t₀ - r t₀)) (div_pos (by linarith) hpr) ((div_lt_one hpr).2 (by linarith))
  obtain ⟨h2, h4⟩ := ax_pos hy
  have hpi := Real.pi_pos
  -- the point, the rate and the curvature of the map
  obtain ⟨u, hu⟩ : ∃ u, u = -(2 * π * y) := ⟨_, rfl⟩
  have hu0 : u < 0 := by rw [hu]; have : 0 < 2 * π * y := by positivity
                         linarith
  have huy : -u / (2 * π) = y := by rw [hu]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = 8 * (p t₀ - q t₀) / ax H₂ y := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by linarith) h2
  obtain ⟨g, hg⟩ : ∃ g, g = r t₀ - k * th2 u := ⟨_, rfl⟩
  have ed : (2 * g * u + k) * (1 - 2 * g * t₀) - (u * (1 - 2 * g * t₀) - k * t₀) * (2 * g) = k := by ring
  have e1 : 2 * g * t₀ + (1 - 2 * g * t₀) = 1 := by ring
  have eu : (2 * g * u + k) * t₀ + (u * (1 - 2 * g * t₀) - k * t₀) = u := by ring
  refine ⟨2 * g * u + k, u * (1 - 2 * g * t₀) - k * t₀, 2 * g, 1 - 2 * g * t₀, by rw [ed]; exact hk0, e1, by rw [e1, eu, div_one]; exact hu0, ?_⟩
  have val : ∀ f : ℝ → ℝ, moved f (2 * g * u + k) (u * (1 - 2 * g * t₀) - k * t₀) (2 * g) (1 - 2 * g * t₀) t₀ = k * f u + g := fun f => by
    unfold moved
    rw [ed, e1, eu]
    ring
  -- the moved theta solution solves the system near `t₀`
  have hsol : ∀ᶠ t in 𝓝 t₀, Halphen (moved th0 (2 * g * u + k) (u * (1 - 2 * g * t₀) - k * t₀) (2 * g) (1 - 2 * g * t₀))
      (moved th1 (2 * g * u + k) (u * (1 - 2 * g * t₀) - k * t₀) (2 * g) (1 - 2 * g * t₀))
      (moved th2 (2 * g * u + k) (u * (1 - 2 * g * t₀) - k * t₀) (2 * g) (1 - 2 * g * t₀)) t := by
    have c1 : ContinuousAt (fun t : ℝ => 2 * g * t + (1 - 2 * g * t₀)) t₀ := by fun_prop
    have c2 : ContinuousAt (fun t : ℝ => ((2 * g * u + k) * t + (u * (1 - 2 * g * t₀) - k * t₀)) / (2 * g * t + (1 - 2 * g * t₀))) t₀ :=
      ContinuousAt.div (by fun_prop) c1 (by rw [e1]; norm_num)
    filter_upwards [c1.eventually_ne (by rw [e1]; norm_num : 2 * g * t₀ + (1 - 2 * g * t₀) ≠ 0),
      c2.eventually_lt_const (u := 0) (by beta_reduce; rw [e1, eu, div_one]; exact hu0)] with t n1 n2
    exact mobius_halphen n1 (theta_halphen n2)
  -- the three values at `t₀`
  have d01 : th0 u - th1 u = ax H₂ y / 8 := by unfold th0 th1; rw [huy]; ring
  have d12 : th1 u - th2 u = ax H₄ y / 8 := by unfold th1 th2; rw [huy]; ring
  have k1 : k * (ax H₂ y / 8) = p t₀ - q t₀ := by rw [hk]; field_simp
  have k2 : k * (ax H₄ y / 8) = q t₀ - r t₀ := by
    have hsum : ax H₂ y + ax H₄ y ≠ 0 := by positivity
    have h5 : ax H₂ y * (p t₀ - r t₀) = (p t₀ - q t₀) * (ax H₂ y + ax H₄ y) := by
      unfold lam at hs
      rw [div_eq_div_iff hsum hpr.ne'] at hs
      exact hs
    rw [hk]
    field_simp
    linear_combination -h5
  refine halphen_unique h hsol ?_ ?_ ?_ <;> rw [val]
  · linear_combination -hg - k1 - k2 - k * d01 - k * d12
  · linear_combination -hg - k2 - k * d12
  · linear_combination -hg

/-! ## 3. Universes -/

theorem ofFaces_face (c : Fin 3 → ℝ) : ofFaces (face c 0) (face c 1) (face c 2) = c := by
  have l : ∀ a b : ℝ, Real.log (Real.exp (2 * a) * Real.exp (2 * b)) = 2 * a + 2 * b := fun a b => by
    rw [← Real.exp_add, Real.log_exp]
  have f0 : Real.log (face c 0) = 2 * c 1 + 2 * c 2 := l _ _
  have f1 : Real.log (face c 1) = 2 * c 2 + 2 * c 0 := l _ _
  have f2 : Real.log (face c 2) = 2 * c 0 + 2 * c 1 := l _ _
  funext i
  fin_cases i
  · show (Real.log (face c 1) + Real.log (face c 2) - Real.log (face c 0)) / 4 = c 0
    rw [f0, f1, f2]; ring
  · show (Real.log (face c 2) + Real.log (face c 0) - Real.log (face c 1)) / 4 = c 1
    rw [f0, f1, f2]; ring
  · show (Real.log (face c 0) + Real.log (face c 1) - Real.log (face c 2)) / 4 = c 2
    rw [f0, f1, f2]; ring

/-- **Every closed universe with three different sides, under the Ricci flow, is a modular one.** If `cᵢ' = wallForce c i` near `t₀` and
`c₀ < c₁ < c₂` at `t₀`, its sides near `t₀` are those of the theta solution moved by a Möbius map of the time. -/
theorem every_universe_modular {c : ℝ → Fin 3 → ℝ} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝 t₀, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t)
    (h01 : c t₀ 0 < c t₀ 1) (h12 : c t₀ 1 < c t₀ 2) :
    ∃ a b e d : ℝ, 0 < a * d - b * e ∧ e * t₀ + d = 1 ∧ (a * t₀ + b) / (e * t₀ + d) < 0 ∧
      ∀ᶠ t in 𝓝 t₀, c t = ofFaces (moved th0 a b e d t) (moved th1 a b e d t) (moved th2 a b e d t) := by
  have hm : ∀ {x y : ℝ}, x < y → Real.exp (2 * x) < Real.exp (2 * y) := fun h => Real.exp_lt_exp.2 (by linarith)
  have p0 : face (c t₀) 1 < face (c t₀) 0 := by
    show Real.exp (2 * c t₀ 2) * Real.exp (2 * c t₀ 0) < Real.exp (2 * c t₀ 1) * Real.exp (2 * c t₀ 2)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (hm h01) (Real.exp_pos _)
  have p1 : face (c t₀) 2 < face (c t₀) 1 := by
    show Real.exp (2 * c t₀ 0) * Real.exp (2 * c t₀ 1) < Real.exp (2 * c t₀ 2) * Real.exp (2 * c t₀ 0)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (hm h12) (Real.exp_pos _)
  obtain ⟨a, b, e, d, h1, h2, h3, h4⟩ := every_halphen_modular (h.mono fun t ht => halphen_of_force ht) p0 p1
  refine ⟨a, b, e, d, h1, h2, h3, h4.mono fun t ht => ?_⟩
  rw [← ht.1, ← ht.2.1, ← ht.2.2]
  exact (ofFaces_face (c t)).symm

/-! ## 4. The end -/

theorem mul_uniFace_tendsto {f : ℝ → ℝ} {u₀ m : ℝ} (hf : ContinuousAt f u₀) : Tendsto (fun T => T * uniFace f u₀ m T) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun T : ℝ => (u₀ * T - m) / T) atTop (𝓝 u₀) := by
    have h2 : Tendsto (fun T : ℝ => u₀ - m / T) atTop (𝓝 (u₀ - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
  have h3 : Tendsto (fun T : ℝ => m / T * f ((u₀ * T - m) / T) + 1 / 2) atTop (𝓝 (0 * f u₀ + 1 / 2)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).mul (hf.tendsto.comp h1)).add_const _
  rw [zero_mul, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  unfold uniFace
  field_simp

/-- **The modular universes end round**: the difference of any two of the logarithms of the sides tends to `0`. -/
theorem uni_ends_round {u₀ m : ℝ} (hu : u₀ < 0) (i j : Fin 3) : Tendsto (fun T => uni u₀ m T i - uni u₀ m T j) atTop (𝓝 0) := by
  obtain ⟨c0, c1, c2⟩ := theta_halphen hu
  have L : ∀ {f : ℝ → ℝ}, ContinuousAt f u₀ →
      Tendsto (fun T => Real.log (uniFace f u₀ m T) + Real.log T) atTop (𝓝 (Real.log (1 / 2))) := fun hf => by
    refine ((mul_uniFace_tendsto (m := m) hf).log (by norm_num)).congr' ?_
    filter_upwards [uniFace_pos (m := m) hf, eventually_gt_atTop 0] with T h1 h2
    rw [Real.log_mul h2.ne' h1.ne', add_comm]
  have l0 := L c0.continuousAt
  have l1 := L c1.continuousAt
  have l2 := L c2.continuousAt
  have key : ∀ i, Tendsto (fun T => uni u₀ m T i + Real.log T / 4) atTop (𝓝 (Real.log (1 / 2) / 4)) := fun i => by
    have e : Real.log (1 / 2) / 4 = (Real.log (1 / 2) + Real.log (1 / 2) - Real.log (1 / 2)) / 4 := by ring
    rw [e]
    fin_cases i
    · refine (((l1.add l2).sub l0).div_const 4).congr fun T => ?_
      show _ = (Real.log (uniFace th1 u₀ m T) + Real.log (uniFace th2 u₀ m T) - Real.log (uniFace th0 u₀ m T)) / 4 + Real.log T / 4
      ring
    · refine (((l2.add l0).sub l1).div_const 4).congr fun T => ?_
      show _ = (Real.log (uniFace th2 u₀ m T) + Real.log (uniFace th0 u₀ m T) - Real.log (uniFace th1 u₀ m T)) / 4 + Real.log T / 4
      ring
    · refine (((l0.add l1).sub l2).div_const 4).congr fun T => ?_
      show _ = (Real.log (uniFace th0 u₀ m T) + Real.log (uniFace th1 u₀ m T) - Real.log (uniFace th2 u₀ m T)) / 4 + Real.log T / 4
      ring
  have h := (key i).sub (key j)
  rw [sub_self] at h
  exact h.congr fun T => by ring

end RH.HalphenFlow

#print axioms RH.HalphenFlow.shape_onto
#print axioms RH.HalphenFlow.every_halphen_modular
#print axioms RH.HalphenFlow.every_universe_modular
#print axioms RH.HalphenFlow.uni_ends_round
