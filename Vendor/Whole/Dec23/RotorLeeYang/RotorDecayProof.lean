import Vendor.Whole.Dec23.RotorLeeYang.RotorMean

/-!
# Exponential decay of the truncated correlations of rotors

`rotorDecay : RotorDecay`: for every number of components, every bound on the row sums of the couplings and every compact set of uniform
fields with positive real part, the truncated correlations decay exponentially in the distance, with constants that do not depend on the
finite set of sites.

`hecke_rotor_decay'`: hence one rate serves the rotors on the classes of every genus coupled by a Hecke operator of a fixed degree.

The truncated correlation is holomorphic in the field, bounded at complex fields uniformly in the volume (`deriv_mean_le`), and at most
`4 · 2^{-d}` at strong real fields (`strong_decay`); `ellipse_interp` carries the decay to the compact set.

Why it is here: it proves the hypothesis of `hecke_rotor_decay`.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Filter Topology MeasureTheory RH.HeckeLeeYang

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The derivative at `0` of an integral of exponentials. -/
theorem hasDerivAt_expInt {A b c : (V → Rotor m) → ℂ} (hA : Continuous A) (hb : Continuous b) (hc : Continuous c) (w₀ : ℂ) :
    HasDerivAt (fun w : ℂ => ∫ s, c s * Complex.exp (A s + w * b s) ∂spins V m) (∫ s, c s * b s * Complex.exp (A s + w₀ * b s) ∂spins V m) w₀ := by
  have hcont : Continuous (Function.uncurry fun (s : V → Rotor m) (w : ℂ) => c s * Complex.exp (A s + w * b s)) :=
    (hc.comp continuous_fst).mul (Complex.continuous_exp.comp ((hA.comp continuous_fst).add (continuous_snd.mul (hb.comp continuous_fst))))
  have hd : ∀ s, ∀ w, HasDerivAt (fun w : ℂ => c s * Complex.exp (A s + w * b s)) (c s * b s * Complex.exp (A s + w * b s)) w := fun s w => by
    have h1 : HasDerivAt (fun w : ℂ => A s + w * b s) (b s) w := by simpa using ((hasDerivAt_id w).mul_const (b s)).const_add (A s)
    have h2 := (h1.cexp).const_mul (c s)
    have e : c s * b s * Complex.exp (A s + w * b s) = c s * (Complex.exp (A s + w * b s) * b s) := by ring
    rw [e]; exact h2
  have h := hasDerivAt_integral (μ := spins V m) hcont (fun s w => (hd s w).differentiableAt) w₀
  simp only [(hd _ _).deriv] at h
  exact h

theorem continuous_comp_at (i : Fin (m + 2)) (x : V) : Continuous fun s : V → Rotor m => (comp i (s x) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_comp i).comp (continuous_apply x))

/-- The rotor partition function in the uniform field `z`, the field `t` at `(y, j)` and the field `w` at `(x, i)`. -/
theorem rotorZ_fields (J : V → V → ℝ) (x y : V) (i j : Fin (m + 2)) (z t w : ℂ) :
    rotorZ J (fun v k => ((if k = 0 then z else 0) + t * if v = y ∧ k = j then 1 else 0) + w * if v = x ∧ k = i then 1 else 0)
      = ∫ s : V → Rotor m, 1 * Complex.exp (uniE J y j z t s + w * comp i (s x)) ∂spins V m := by
  unfold rotorZ
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [one_mul]
  congr 1
  have h1 : (1 / 2 : ℂ) * ∑ x, ∑ y, (if x = y then 0 else J x y * (spin (s x) ⬝ᵥ spin (s y))) = ((pairE J s : ℝ) : ℂ) := by
    rw [pairE, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy, spin_dot]; push_cast; ring
  have hsp : ∀ v k, spin (s v) k = (comp k (s v) : ℂ) := fun v k => rfl
  have h2 : ∀ v : V, (fun k => ((if k = 0 then z else 0) + t * if v = y ∧ k = j then 1 else 0) + w * if v = x ∧ k = i then 1 else 0) ⬝ᵥ spin (s v)
      = z * comp 0 (s v) + (if v = y then t * comp j (s v) else 0) + (if v = x then w * comp i (s v) else 0) := by
    intro v
    simp only [dotProduct, hsp, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases hv : v = y
        · simp [hv]
        · simp [hv]
    · by_cases hv : v = x
      · simp [hv]
      · simp [hv]
  rw [h1, Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), ← Finset.mul_sum, uniE]
  ring

/-- The truncated correlation is the derivative of the mean at `x` in the field at `y`. -/
theorem ddlogZ_eq (J : V → V → ℝ) (x y : V) (i j : Fin (m + 2)) (z : ℂ) :
    ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j = deriv (fun t => cM J y j x i z t) 0 := by
  unfold ddlogZ
  congr 1
  funext t
  have hE : Continuous fun s : V → Rotor m => uniE J y j z t s := continuous_uniE J y j continuous_const continuous_const continuous_id
  have h := hasDerivAt_expInt (m := m) hE (continuous_comp_at i x) (continuous_const (y := (1 : ℂ))) 0
  simp only [zero_mul, add_zero, one_mul] at h
  rw [dlogZ, logDeriv_apply]
  simp only [rotorZ_fields, one_mul]
  rw [h.deriv]
  simp only [zero_mul, add_zero, cM, uZ, uI, one_mul]

/-- The truncated correlation as a covariance. -/
theorem deriv_cM {J : V → V → ℝ} (x y : V) (i j : Fin (m + 2)) {z : ℂ} (hZ : uZ (m := m) J y j z 0 ≠ 0) :
    deriv (fun t => cM J y j x i z t) 0 = (uI J y j (fun s => comp i (s x) * comp j (s y)) z 0 * uZ (m := m) J y j z 0
      - uI J y j (fun s => comp i (s x)) z 0 * uI J y j (fun s => comp j (s y)) z 0) / uZ (m := m) J y j z 0 ^ 2 := by
  have hA : Continuous fun s : V → Rotor m => uniE J y j z 0 s := continuous_uniE J y j continuous_const continuous_const continuous_id
  have e : ∀ (f : (V → Rotor m) → ℂ) (t : ℂ), uI J y j f z t = ∫ s, f s * Complex.exp (uniE J y j z 0 s + t * comp j (s y)) ∂spins V m := by
    intro f t; unfold uI uniE; simp only [zero_mul, add_zero]
  have h1 : ∀ {f : (V → Rotor m) → ℂ}, Continuous f → HasDerivAt (fun t => uI J y j f z t) (uI J y j (fun s => f s * comp j (s y)) z 0) 0 := by
    intro f hf
    have h := hasDerivAt_expInt hA (continuous_comp_at j y) hf 0
    simp only [← e] at h
    exact h
  have h2 := h1 (continuous_comp_at i x)
  have h3 := h1 (f := fun _ => 1) continuous_const
  have h4 := h2.fun_div h3 hZ
  simp only [one_mul] at h4
  exact h4.deriv

theorem uI_real (J : V → V → ℝ) (y : V) (j : Fin (m + 2)) (F : (V → Rotor m) → ℝ) (h : ℝ) :
    uI J y j (fun s => (F s : ℂ)) (h : ℂ) 0 = ((ev J h F : ℝ) : ℂ) := by
  unfold uI ev
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [uniE, totE]
  push_cast
  rw [zero_mul, add_zero]; rfl

/-- At a real field the truncated correlation is the covariance. -/
theorem deriv_cM_real (J : V → V → ℝ) (x y : V) (i j : Fin (m + 2)) (h : ℝ) :
    deriv (fun t => cM J y j x i (h : ℂ) t) 0 = ((covR (m := m) J h (fun s => comp i (s x)) (fun s => comp j (s y)) : ℝ) : ℂ) := by
  have hZ : uZ (m := m) J y j (h : ℂ) 0 = ((ev (m := m) J h (fun _ => 1) : ℝ) : ℂ) := by
    have := uI_real (m := m) J y j (fun _ => 1) h
    simpa [uZ] using this
  have hpos := ev_one_pos (m := m) J h
  have hne : ((ev (m := m) J h (fun _ => 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hprod := uI_real (m := m) J y j (fun s => comp i (s x) * comp j (s y)) h
  simp only [Complex.ofReal_mul] at hprod
  rw [deriv_cM x y i j (by rw [hZ]; exact hne), hZ, hprod, uI_real J y j (fun s => comp i (s x)) h, uI_real J y j (fun s => comp j (s y)) h, covR]
  push_cast
  field_simp

/-- The truncated correlation is holomorphic in the field. -/
theorem deriv_cM_holo {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (x y : V) (i j : Fin (m + 2)) :
    DifferentiableOn ℂ (fun z => deriv (fun t => cM J y j x i z t) 0) {z | 0 < z.re} := by
  have hZ : ∀ z ∈ {z : ℂ | 0 < z.re}, uZ (m := m) J y j z 0 ≠ 0 := fun z hz => uZ_ne_zero hJ y j (by
    have hz : 0 < z.re := hz
    simpa using hz)
  have hd : ∀ {f : (V → Rotor m) → ℂ}, Continuous f → Differentiable ℂ fun z => uI J y j f z 0 := fun hf => uI_diff_z J y j hf 0
  have h1 := hd ((continuous_comp_at i x).mul (continuous_comp_at j y))
  have h2 := hd (continuous_comp_at i x)
  have h3 := hd (continuous_comp_at j y)
  have h4 : Differentiable ℂ fun z => uZ (m := m) J y j z 0 := hd continuous_const
  refine DifferentiableOn.congr (f := fun z => (uI J y j (fun s => comp i (s x) * comp j (s y)) z 0 * uZ (m := m) J y j z 0
      - uI J y j (fun s => comp i (s x)) z 0 * uI J y j (fun s => comp j (s y)) z 0) / uZ (m := m) J y j z 0 ^ 2) ?_
    fun z hz => deriv_cM x y i j (hZ z hz)
  exact fun z hz => (((h1 z).mul (h4 z)).sub ((h2 z).mul (h3 z))).div ((h4 z).pow 2) (pow_ne_zero 2 (hZ z hz)) |>.differentiableWithinAt

/-- **Exponential decay of the truncated correlations of rotors**, uniformly in the volume. -/
theorem rotorDecay : RotorDecay := by
  intro m K C hC hCpos
  obtain ⟨h₀, hstrong⟩ := strong_decay m (le_max_right K 0)
  obtain ⟨c, δ, x₀, hδ, hδc, hx0, hx1, hinterp⟩ := ellipse_interp hC hCpos h₀
  set B : ℝ := max 1 (24 * (m + 2) * c / δ ^ 2) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * B, (1 - x₀) * Real.log 2, by positivity, mul_pos (by linarith) hlog, fun V _ _ J hJs hJ0 hK z hz x y i j d hd => ?_⟩
  rw [ddlogZ_eq]
  obtain ⟨t, ht0, ht1, ht⟩ := hinterp (fun z => deriv (fun t => cM J y j x i z t) 0) (deriv_cM_holo hJ0 x y i j) (4 * (1 / 2) ^ d) B
    (fun w hw => (deriv_mean_le hJ0 y j x i hδ hδc hw).trans (le_max_right _ _))
    (fun h hh => by
      rw [deriv_cM_real, Complex.norm_real, Real.norm_eq_abs]
      exact hstrong V J hJs hJ0 (fun x => (hK x).trans (le_max_left _ _)) h hh x y i j d hd) z hz
  refine ht.trans ?_
  -- the two factors
  have h1 : B ^ t ≤ B := by
    calc B ^ t ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
      _ = B := Real.rpow_one B
  have h2 : (4 * (1 / 2 : ℝ) ^ d) ^ (1 - t) ≤ 4 * Real.exp (-((1 - x₀) * Real.log 2) * d) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
    · calc (4 : ℝ) ^ (1 - t) ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    · have e : (1 / 2 : ℝ) ^ d = Real.exp (-(d * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
      rw [e, ← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 : 0 ≤ (d : ℝ) * Real.log 2 := by positivity
      nlinarith
  calc _ ≤ (4 * Real.exp (-((1 - x₀) * Real.log 2) * d)) * B := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = _ := by ring

/-- **One decay rate for every genus**: for `m + 2` components, `β ≥ 0`, a degree `N` and a field `z` with `Re z > 0` there are `A, μ > 0` such
that for every number of classes, weights `0 ≤ w ≤ 1` and reciprocal gluing `B ≥ 0` with rows at most `N`, the truncated correlations of the
rotors on the classes are at most `A e^{-μ d}` at distance `d` in the graph of the operator. The constants do not depend on the number of
classes, so not on the level. -/
theorem hecke_rotor_decay' (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (n : ℕ) (w : Fin n → ℝ) (B : Fin n → Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ i j, 0 ≤ B i j) → (∀ i j, w i * B i j = w j * B j i) → (∀ i, ∑ j, B i j ≤ N) →
        ∀ (x y : Fin n) (i j : Fin (m + 2)) (d : ℕ),
          (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < β * flux w B x y).edist x y →
            ‖ddlogZ (fun x y => β * flux w B x y) (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * d) :=
  hecke_rotor_decay rotorDecay m hβ N hz

end RH.RotorLeeYang
