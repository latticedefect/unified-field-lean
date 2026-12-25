import Vendor.Whole.Dec25.RootIILimit.Decouple

/-!
# The decoupling of the states is not uniform in the number of points

`Decouple.lean`: at each number of points the evolution of a state becomes that of independent billiards after a time `T0(n)`. Here a lower bound for `T0(n)`, on a product
`f` of Hecke waves, which the free evolution only multiplies by a phase. The coupling shifts the energy of `f` and that of the lowest state by different amounts, and the
difference of the phases, `ρ ∫ e^{−2t}/(ħZ)² dt` times the difference of the mean couplings, has to stay small.

* `coupMean J`: the mean of `∑_i d(z_i, z_{i+1})²` in the product of the waves `J`. `coupVec J`: the coupling times that product.
* **`decoupling_lower`**: if `‖V (τ+s) τ f − freeFlow s f‖ ≤ η` for all `s ≥ 0`, and `2 ‖coupVec J‖ η ≤ coupMean J − coupMean J₀`, `J₀` a product of lowest energy, then
  `ρ (coupMean J − coupMean J₀)/(4(ħZ)²) · e^{−2τ} ≤ η`. No hypothesis on the waves.
* `WaveExcess`: products of waves whose mean coupling exceeds that of the lowest product by at least `γ` per point (a hypothesis: for equal waves at all points it says
  that one wave has a larger mean square distance of two independent points than the lowest wave has). **`no_uniform_time`**: then no time `T0` serves for all numbers of
  points, for these states, although their energy per point is that of the waves: `T0(n)` grows at least like `log n`.

So uniformity of the norm of states is not the thing to ask in general, and `UniformDecoupling` is stated for the matrix elements of the smeared fields.

Used by name: `freeFlow_waves`, `ham_zero_waveBasis`, `ham_dom`, `rayleigh`, `coup_exists`, `mono_right`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-- The mean of the coupling in a product of waves. -/
def coupMean (J : Fin (n + 1) → κ) : ℝ := ∫ z, coupling z * ‖T.waveBasis (n + 1) J z‖ ^ 2 ∂muN (n + 1)

/-- The coupling times a product of waves. -/
def coupVec (J : Fin (n + 1) → κ) : HN (n + 1) := (coup_exists (n + 1) (toQ (T.waveC J))).choose

theorem coupVec_spec (J : Fin (n + 1) → κ) (u : QN (n + 1)) : ⟪u, coupOp (n + 1) (toQ (T.waveC J))⟫_ℂ = ⟪embN (n + 1) u, coupVec T n J⟫_ℂ :=
  (coup_exists (n + 1) (toQ (T.waveC J))).choose_spec.1 u

theorem inner_coupVec (J : Fin (n + 1) → κ) : ⟪T.waveBasis (n + 1) J, coupVec T n J⟫_ℂ = ((coupMean T n J : ℝ) : ℂ) := by
  have h := coupVec_spec T n J (toQ (T.waveC J))
  rw [T.embN_waveC, inner_coupOp, T.embN_waveC] at h
  rw [← h, coupMean, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [Complex.conj_mul']
  push_cast
  rfl

/-- The lowest eigenvalue moves by at most the mean of the coupling in a product of lowest energy. -/
theorem lam_sub_le {J₀ : Fin (n + 1) → κ} (hJ : T.evN J₀ = lamN T (n + 1) 0 0) {ε : ℝ} (hε : 0 ≤ ε) :
    lamN T (n + 1) 0 ε - lamN T (n + 1) 0 0 ≤ ε * coupMean T n J₀ := by
  have h := rayleigh T (n + 1) hε (toQ (T.waveC J₀))
  have h1 : ‖T.waveBasis (n + 1) J₀‖ = 1 := (T.waveBasis (n + 1)).orthonormal.1 J₀
  have h2 : ⟪T.waveBasis (n + 1) J₀, T.waveBasis (n + 1) J₀⟫_ℂ = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T.waveBasis (n + 1) J₀); rw [h1] at this; simpa using this
  rw [inner_pert, T.weak_eigen, coupVec_spec, T.embN_waveC, h1, h2, inner_coupVec, hJ] at h
  rw [← Complex.ofReal_mul] at h
  simp only [mul_one, one_pow, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h
  linarith

section lower

variable {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hn hL hV

/-- **A lower bound for the time of decoupling.** -/
theorem decoupling_lower {J J₀ : Fin (n + 1) → κ} (hJ : T.evN J₀ = lamN T (n + 1) 0 0) {τ η : ℝ}
    (hc : 2 * (‖coupVec T n J‖ * η) ≤ coupMean T n J - coupMean T n J₀)
    (H : ∀ s : ℝ, 0 ≤ s → ‖V (τ + s) τ (T.waveBasis (n + 1) J) - freeFlow T n (freeRate L Z ħ n) s (T.waveBasis (n + 1) J)‖ ≤ η) :
    freeRate L Z ħ n * (coupMean T n J - coupMean T n J₀) / (4 * (ħ * Z ħ n) ^ 2) * Real.exp (-2 * τ) ≤ η := by
  set ρ := freeRate L Z ħ n with hρ
  have hρ0 : 0 < ρ := freeRate_pos n hn hL
  set D := (ħ * Z ħ n) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set f := T.waveBasis (n + 1) J with hf
  have nf : ‖f‖ = 1 := (T.waveBasis (n + 1)).orthonormal.1 J
  set m := coupMean T n J
  set m₀ := coupMean T n J₀
  set l0 := lamN T (n + 1) 0 0 with hl0
  set a : ℝ := T.evN J - l0 with ha
  obtain ⟨hd, e0⟩ := ham_zero_waveBasis T (n + 1) J
  rw [← T.evN_eq] at e0
  set v : ℝ → HN (n + 1) := fun s => V (τ + s) τ f with hv
  have nv : ∀ s, ‖v s‖ = 1 := fun s => (LinearIsometryEquiv.norm_map _ _).trans nf
  -- the phase of the free evolution, and its inverse
  set P : ℝ → ℂ := fun s => Complex.exp (Complex.I * ((ρ * a : ℝ) : ℂ) * (s : ℂ)) with hP
  have nP : ∀ s, ‖P s‖ = 1 := fun s => by
    have : P s = Complex.exp (((ρ * a * s : ℝ) : ℂ) * Complex.I) := by simp only [hP]; congr 1; push_cast; ring
    rw [this, norm_phase]
  have hF : ∀ s, P s • freeFlow T n ρ s f = f := fun s => by
    rw [hf, freeFlow_waves, ← T.evN_eq, smul_smul]
    simp only [hP]
    rw [← Complex.exp_add]
    have : Complex.I * ((ρ * a : ℝ) : ℂ) * (s : ℂ) + -Complex.I * ((ρ * s : ℝ) : ℂ) * (((T.evN J : ℝ) : ℂ) - ((lamN T (n + 1) 0 0 : ℝ) : ℂ)) = 0 := by
      rw [ha, hl0]; push_cast; ring
    rw [this, Complex.exp_zero, one_smul]
  -- the overlap with the free evolution
  set h : ℝ → ℂ := fun s => P s * ⟪f, v s⟫_ℂ with hh
  have hder : ∀ s, 0 ≤ s → ∃ h' : ℂ, HasDerivAt h h' s ∧ h'.im ≤ -(ρ * (m - m₀) / (2 * D) * Real.exp (-2 * (τ + s))) := fun s hs => by
    obtain ⟨φ, c, e1, -, e3, -, e5⟩ := ham_dom T (n + 1) ⟨f, hd⟩
    have hφ : φ = toQ (T.waveC J) := embN_injective (e1.trans (T.embN_waveC J).symm)
    have hcc : c = coupVec T n J := by
      refine ext_inner_left ℂ fun y => congrFun ((formE T (n + 1)).dense.equalizer (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const) (funext fun u => ?_)) y
      show ⟪embN (n + 1) u, c⟫_ℂ = ⟪embN (n + 1) u, coupVec T n J⟫_ℂ
      rw [← e3, ← coupVec_spec, hφ]
    have hε := eps_nonneg (gRen Z ħ) n (τ + s)
    set ε := eps (gRen Z ħ) n (τ + s) with hεd
    obtain ⟨k, h1⟩ := hV.schrodinger τ f ⟨f, hd⟩ (τ + s)
    obtain ⟨k', e6⟩ := e5 hε
    have e7 : ham T (n + 1) hε ⟨f, k⟩ = ((T.evN J : ℝ) : ℂ) • f + (ε : ℂ) • coupVec T n J := by rw [← e0, ← hcc]; exact e6
    have h2 : HasDerivAt (fun t => ⟪f, v t⟫_ℂ) _ s := h1.comp_const_add τ s
    have h3 : HasDerivAt P (P s * (Complex.I * ((ρ * a : ℝ) : ℂ))) s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * ((ρ * a : ℝ) : ℂ))).cexp
      simpa [hP] using this
    refine ⟨_, h3.mul h2, ?_⟩
    set Δ := lamN T (n + 1) 0 ε - l0 with hΔ
    have e8 : P s * (Complex.I * ((ρ * a : ℝ) : ℂ)) * ⟪f, v s⟫_ℂ + P s * (-Complex.I * ((rate L (gRen Z ħ) (cCl ħ) n (τ + s) : ℝ) *
        (⟪ham T (n + 1) hε ⟨f, k⟩, V (τ + s) τ f⟫_ℂ - (lamN T (n + 1) 0 ε : ℝ) * ⟪f, V (τ + s) τ f⟫_ℂ))) =
        -Complex.I * (ρ : ℂ) * ((ε : ℂ) * (P s * ⟪coupVec T n J, v s⟫_ℂ) - (Δ : ℂ) * (P s * ⟪f, v s⟫_ℂ)) := by
      rw [e7, show rate L (gRen Z ħ) (cCl ħ) n (τ + s) = ρ from gRen_rate n hn hL _]
      show _ + P s * (-Complex.I * ((ρ : ℂ) * (⟪((T.evN J : ℝ) : ℂ) • f + (ε : ℂ) • coupVec T n J, v s⟫_ℂ -
        (lamN T (n + 1) 0 ε : ℝ) * ⟪f, v s⟫_ℂ))) = _
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, hΔ, ha]
      push_cast
      ring
    refine le_trans (le_of_eq (congrArg Complex.im e8)) ?_
    have e9 : ∀ x y : ℂ, (-Complex.I * (ρ : ℂ) * ((ε : ℂ) * x - (Δ : ℂ) * y)).im = -(ρ * (ε * x.re - Δ * y.re)) := fun x y => by
      simp [Complex.mul_im, Complex.mul_re]
    rw [e9]
    -- the first term
    have k1 : P s * ⟪coupVec T n J, v s⟫_ℂ = ((m : ℝ) : ℂ) + P s * ⟪coupVec T n J, v s - freeFlow T n ρ s f⟫_ℂ := by
      have : P s * ⟪coupVec T n J, freeFlow T n ρ s f⟫_ℂ = ((m : ℝ) : ℂ) := by
        rw [← inner_smul_right, hF, ← inner_conj_symm, inner_coupVec, Complex.conj_ofReal]
      rw [inner_sub_right, mul_sub, this]
      ring
    have k2 : m - ‖coupVec T n J‖ * η ≤ (P s * ⟪coupVec T n J, v s⟫_ℂ).re := by
      rw [k1, Complex.add_re, Complex.ofReal_re]
      have : ‖P s * ⟪coupVec T n J, v s - freeFlow T n ρ s f⟫_ℂ‖ ≤ ‖coupVec T n J‖ * η := by
        rw [norm_mul, nP, one_mul]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (H s hs) (norm_nonneg _))
      have := (abs_le.1 ((Complex.abs_re_le_norm _).trans this)).1
      linarith
    -- the second term
    have k3 : (P s * ⟪f, v s⟫_ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (by
      rw [norm_mul, nP, one_mul]; exact (norm_inner_le_norm _ _).trans (by rw [nf, nv, one_mul]))
    have k4 : 0 ≤ Δ := sub_nonneg.2 (lamN_bounds T (n + 1) le_rfl hε 0).1
    have k5 : Δ ≤ ε * m₀ := lam_sub_le T n hJ hε
    have k6 : ε = Real.exp (-2 * (τ + s)) / D := gRen_eps n hn.le _
    have k7 : ε * ((m - m₀) / 2) ≤ ε * (P s * ⟪coupVec T n J, v s⟫_ℂ).re - Δ * (P s * ⟪f, v s⟫_ℂ).re := by
      have a1 := mul_le_mul_of_nonneg_left k2 hε
      have a2 := mul_le_mul_of_nonneg_left k3 k4
      have a3 := mul_le_mul_of_nonneg_left hc hε
      nlinarith
    have k8 := mul_le_mul_of_nonneg_left k7 hρ0.le
    have k9 : ρ * (ε * ((m - m₀) / 2)) = ρ * (m - m₀) / (2 * D) * Real.exp (-2 * (τ + s)) := by rw [k6]; field_simp
    linarith
  -- the overlap stays near one
  have near : ∀ s, 0 ≤ s → -(h s).im ≤ η := fun s hs => by
    have k1 : h s - 1 = P s * ⟪f, v s - freeFlow T n ρ s f⟫_ℂ := by
      have k2 : P s * ⟪f, freeFlow T n ρ s f⟫_ℂ = 1 := by
        rw [← inner_smul_right, hF, inner_self_eq_norm_sq_to_K, nf]; simp
      rw [inner_sub_right, mul_sub, k2]
    have k2 : ‖h s - 1‖ ≤ η := by
      rw [k1, norm_mul, nP, one_mul]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [nf, one_mul]
      exact H s hs
    have k3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans k2)).1
    rw [Complex.sub_im, Complex.one_im, sub_zero] at k3
    linarith
  have h0 : (h 0).im = 0 := by
    have k1 : v 0 = f := by
      show V (τ + 0) τ f = f
      rw [add_zero, hV.refl]; rfl
    simp only [hh]
    rw [k1, inner_self_eq_norm_sq_to_K, nf]
    simp [hP]
  set K := ρ * (m - m₀) / (4 * D) with hK
  -- integrate
  have main : ∀ s, 0 ≤ s → K * Real.exp (-2 * τ) - K * Real.exp (-2 * (τ + s)) ≤ η := fun s hs => by
    choose! h' hd' hb using hder
    have hE : ∀ r, HasDerivAt (fun r => K * Real.exp (-2 * (τ + r))) (-(ρ * (m - m₀) / (2 * D) * Real.exp (-2 * (τ + r)))) r := fun r =>
      ((((hasDerivAt_id r).const_add τ).const_mul (-2)).exp.const_mul K).congr_deriv (by simp [hK]; field_simp; ring)
    have k1 : MonotoneOn (fun r => -(h r).im + K * Real.exp (-2 * (τ + r))) (Icc 0 s) := by
      have hd1 : ∀ r ∈ Icc 0 s, HasDerivWithinAt (fun r => -(h r).im + K * Real.exp (-2 * (τ + r)))
          (-(h' r).im + -(ρ * (m - m₀) / (2 * D) * Real.exp (-2 * (τ + r)))) (Icc 0 s) r := fun r hr =>
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hd' r hr.1)).neg.add (hE r)).hasDerivWithinAt
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun r hr => (hd1 r hr).continuousWithinAt)
        (fun r hr => (hd1 r (interior_subset hr)).mono interior_subset) fun r hr => ?_
      have := hb r (interior_subset hr).1
      linarith
    have k2 := k1 (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
    beta_reduce at k2
    rw [h0, add_zero] at k2
    linarith [near s hs]
  have lim : Tendsto (fun s : ℝ => K * Real.exp (-2 * τ) - K * Real.exp (-2 * (τ + s))) atTop (𝓝 (K * Real.exp (-2 * τ) - K * 0)) := by
    refine tendsto_const_nhds.sub (Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_))
    exact (tendsto_atTop_add_const_left _ τ tendsto_id).const_mul_atTop_of_neg (by norm_num)
  rw [mul_zero, sub_zero] at lim
  exact le_of_tendsto lim (by filter_upwards [eventually_ge_atTop 0] with s hs using main s hs)

end lower

/-- **Products of waves with an excess of the mean coupling** of at least `γ` per point over a product of lowest energy, and with the coupling of size at most `M` per
point. For equal waves `k` at all points and `n ≥ 1` the first says that two independent points in the wave `k` have a larger mean square distance than in the
lowest wave. A hypothesis. -/
structure WaveExcess (γ M : ℝ) (J J₀ : ∀ n, Fin (n + 1) → κ) : Prop where
  lowest : ∀ n, T.evN (J₀ n) = lamN T (n + 1) 0 0
  excess : ∀ᶠ n : ℕ in atTop, γ * ((n : ℝ) + 1) ≤ coupMean T n (J n) - coupMean T n (J₀ n)
  size : ∀ᶠ n : ℕ in atTop, ‖coupVec T n (J n)‖ ≤ M * ((n : ℝ) + 1)

/-- **No time of decoupling serves for all numbers of points**, for the states of `WaveExcess` and a bounded renormalisation. -/
theorem no_uniform_time {L : ℝ} (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hn : ∀ n, 0 < ħ * Z ħ n) (hz : ∀ n, ħ * Z ħ n ≤ z)
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {γ M : ℝ} (hγ : 0 < γ)
    (hM : 0 < M) {J J₀ : ∀ n, Fin (n + 1) → κ} (E : WaveExcess T γ M J J₀) {η : ℝ} (hη : 0 < η) (hη' : η ≤ γ / (2 * M)) :
    ¬ ∃ T0 : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ s →
      ‖V n (T0 + s) T0 (T.waveBasis (n + 1) (J n)) - freeFlow T n (freeRate L Z ħ n) s (T.waveBasis (n + 1) (J n))‖ ≤ η := by
  rintro ⟨T0, h0⟩
  have hz0 : 0 < z := (hn 0).trans_le (hz 0)
  have h1 : Tendsto (fun n : ℕ => γ / (8 * L * z) * Real.exp (-2 * T0) * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  obtain ⟨n, a, b, c, d⟩ := (h0.and (E.excess.and (E.size.and (h1.eventually_gt_atTop η)))).exists
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have k1 : 2 * (‖coupVec T n (J n)‖ * η) ≤ coupMean T n (J n) - coupMean T n (J₀ n) := by
    refine le_trans ?_ b
    have : ‖coupVec T n (J n)‖ * η ≤ M * ((n : ℝ) + 1) * (γ / (2 * M)) := mul_le_mul c hη' hη.le (by positivity)
    have e : M * ((n : ℝ) + 1) * (γ / (2 * M)) = γ * ((n : ℝ) + 1) / 2 := by field_simp
    linarith
  have k2 := decoupling_lower T n (hn n) hL (hV n) (E.lowest n) k1 a
  have k3 : γ / (8 * L * z) * ((n : ℝ) + 1) ≤ freeRate L Z ħ n * (coupMean T n (J n) - coupMean T n (J₀ n)) / (4 * (ħ * Z ħ n) ^ 2) := by
    have hp := hn n
    have e : freeRate L Z ħ n * (coupMean T n (J n) - coupMean T n (J₀ n)) / (4 * (ħ * Z ħ n) ^ 2) =
        ((n : ℝ) + 1) * (coupMean T n (J n) - coupMean T n (J₀ n)) / (8 * L * (ħ * Z ħ n)) := by
      rw [freeRate]
      have : ħ * Z ħ n ≠ 0 := hp.ne'
      generalize ħ * Z ħ n = x at *
      field_simp
      ring
    rw [e]
    have q1 : γ ≤ ((n : ℝ) + 1) * γ := le_mul_of_one_le_left hγ.le hN
    calc γ / (8 * L * z) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * γ / (8 * L * z) := by ring
      _ ≤ ((n : ℝ) + 1) * (coupMean T n (J n) - coupMean T n (J₀ n)) / (8 * L * z) := by
          gcongr
          linarith
      _ ≤ _ := by
          have q2 : 0 ≤ coupMean T n (J n) - coupMean T n (J₀ n) := le_trans (by positivity) b
          have q3 := hz n
          gcongr
  have k4 := mul_le_mul_of_nonneg_right k3 (Real.exp_pos (-2 * T0)).le
  have e : γ / (8 * L * z) * Real.exp (-2 * T0) * ((n : ℝ) + 1) = γ / (8 * L * z) * ((n : ℝ) + 1) * Real.exp (-2 * T0) := by ring
  rw [e] at d
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.inner_coupVec
#print axioms RH.GravityLaw.RootIILimit.decoupling_lower
#print axioms RH.GravityLaw.RootIILimit.no_uniform_time
