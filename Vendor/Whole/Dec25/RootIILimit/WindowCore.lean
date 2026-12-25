import Vendor.Whole.Dec25.RootIILimit.WindowStill
import Vendor.Whole.Dec25.RootIILimit.SeedRun

/-!
# The window as a theorem, and what empties it

All statements are for insertions whose slope is bounded in the number of points, unless a slope `S` is named.

* `InWindow Z`: at each `ħ > 0`, `Z ħ n → 0` and `ħ Z ħ n (n + 1)² → ∞`. `zLog ħ n = 1/(1 + ħ log(n + 1))`, the logarithmic point; `zLog_window`, `zLog_renormalised'`: it is in the window and `Renormalised'` allows it.
* **`core_heat_floor`**: if `CoreInputs'` holds and the heat is at most of the size `ℓ n`, `1 ≤ ℓ`, then `ħ Z ħ n ≥ c/ℓ n` for one `c > 0` and all large `n`.
* **`core_window`**: what `CoreInputs'` forces: `Z ħ n → 0` (`core_Z_zero`); `ħ Z ħ n (n + 1)² ≥ c > 0` for all large `n` (the case `ℓ n = (n + 1)²`); the gap closes like `1/n` at every time (`gap_closes`);
  the heat is not bounded uniformly in `n`, although `Z → 0`. The lower end is weaker than that of `InWindow`: `ħ Z (n + 1)²` is shown to stay away from `0`, not to tend to infinity.
* `ExpGap T` (a named proposition, **not proved**): `gapN ε ≥ c e^{−C√ε}` for all numbers of points. At `ε ≤ ε₀` it is `weakGap`. **`core_log_of_expGap`**: with it `CoreInputs'` forces `ħ Z ħ n log(n + 1) → 0`, because
  `gap_closes` is asked at late times too. So **`zLog_excluded`**: the logarithmic point is out. And **`window_empty_of_expGap`**: with `ExpGap` and a heat at most of the size `1 + log(n + 1)`, the size it has in the free analogue
  (`SpeedFree.sum_above_log`), `CoreInputs'` fails for **every** renormalisation. The two hypotheses pull against each other: the heat asks `ħ Z ≥ c/log n`, the gap asks `ħ Z = o(1/log n)`.
* `times_zLog`: at `zLog` that same bound of the heat gives the field `times` (`uniformTimes_gowdy_of_upTo`). Conditional.
* The two-sided estimate of the gap. **`gap_fluct`**: `(n + 1) · gapN ε · (1 − |⟪vac, e^{iΦ} vac⟫|²) ≤ 4C²L² sup|h|²` at every coupling: the gap is at most `1/n` as long as one smeared field fluctuates in the lowest
  state. **`gap_not_closing`**: at a fixed coupling `ε ≤ ε₀` the product `(n + 1) gapN ε` is not bounded; `gap_not_closing_of_expGap`: under `ExpGap` at no fixed coupling. So an upper bound `(n + 1) gapN ε ≤ K` for all
  `n` and all `ε ≥ ε₁` is incompatible with `ExpGap`.

Used by name: `no_field_of_heat`, `heat_square` (`WindowStill.lean`), `core_Z_zero` (`SeedRun.lean`), `gap_closes` (`SeedCollapse.lean`), `insertion_near_line`, `gapN` (`SeedGap.lean`), `weakGap` (`FlipGap.lean`),
`off_line`, `flipProb` (`FlipHeat.lean`), `exists_field_all` (`Existence.lean`), `uniformTimes_gowdy_of_upTo` (`SpeedGowdy.lean`), `Renormalised'` (`Statement.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. The window -/

/-- **The window**: the coupling factor tends to `0` with the number of points, slower than `1/n²`, at each `ħ`. -/
def InWindow (Z : ℝ → ℕ → ℝ) : Prop := ∀ ħ, 0 < ħ → Tendsto (fun n => Z ħ n) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => ħ * Z ħ n * ((n : ℝ) + 1) ^ 2) atTop atTop

/-- The coupling running like one over the logarithm of the number of points. -/
def zLog (ħ : ℝ) (n : ℕ) : ℝ := 1 / (1 + ħ * Real.log ((n : ℝ) + 1))

theorem log_nonneg' (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem tendsto_log_succ : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem zLog_pos {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : 0 < zLog ħ n := by
  have := log_nonneg' n
  unfold zLog; positivity

/-- **The logarithmic point is in the window.** -/
theorem zLog_window : InWindow zLog := fun ħ hħ => by
  have h1 : Tendsto (fun n : ℕ => 1 + ħ * Real.log ((n : ℝ) + 1)) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_log_succ.const_mul_atTop hħ)
  refine ⟨h1.inv_tendsto_atTop.congr fun n => by simp [zLog], ?_⟩
  have h2 : Tendsto (fun n : ℕ => ħ / (1 + ħ) * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono (fun n => ?_) h2
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h4 := log_nonneg' n
  have h5 : 1 + ħ * Real.log ((n : ℝ) + 1) ≤ (1 + ħ) * ((n : ℝ) + 1) := by nlinarith
  have h6 : 1 / ((1 + ħ) * ((n : ℝ) + 1)) ≤ zLog ħ n := one_div_le_one_div_of_le (by positivity) h5
  calc ħ / (1 + ħ) * ((n : ℝ) + 1) = ħ * (1 / ((1 + ħ) * ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- **`Renormalised'` allows the logarithmic point.** -/
theorem zLog_renormalised' (f : ℕ → Obs) : Renormalised' zLog (fun _ _ => f) f where
  Z_pos _ hħ n := zLog_pos hħ n
  Z_classical n := by
    have h : ContinuousAt (fun ħ : ℝ => zLog ħ n) 0 := by
      unfold zLog
      exact ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
    have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [zLog] using h1
  A_classical := ⟨fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ => f, fun _ _ _ _ => one_pos, fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds,
    fun _ _ _ _ _ => by rw [one_mul, add_zero], fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by rwa [sub_self, abs_zero]⟩⟩

theorem zLog_heat {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : ħ * zLog ħ n * (1 + Real.log ((n : ℝ) + 1)) ≤ 1 + ħ := by
  have h4 := log_nonneg' n
  rw [zLog, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hħ.le hħ.le) h4]

/-! ## 2. What the lattice inputs force -/

/-- A slope may be made larger, and positive. -/
theorem Slope.pos {C : ℝ} {A : Obs} (h : Slope C A) : Slope (|C| + 1) A := by
  obtain ⟨a, h1, h2, h3⟩ := h
  have : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
  exact ⟨a, h1, h2, fun z => ⟨(h3 z).1.trans this, (h3 z).2.trans this⟩⟩

/-- **A gap that is at worst exponentially small in the root of the coupling, uniformly in the number of points.** A named proposition, not proved. -/
def ExpGap : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → c * Real.exp (-(C * √ε)) ≤ gapN T n ε

section core

variable {T} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ)
include hħ hZ hL hV hA I

/-- **The coupling factor is at least of the size of one over the heat.** -/
theorem core_heat_floor {ℓ : ℕ → ℝ} (hℓ : ∀ n, 1 ≤ ℓ n) (HE : UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ħ * Z ħ n * ℓ n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, h1⟩ := extraction_forall_of_frequently (P := fun k n => ħ * Z ħ n * ℓ n < 1 / ((k : ℝ) + 1)) fun k => hcon _ (by positivity)
  obtain ⟨q, hq, Q, h2, h3, -⟩ := exists_field_all hL (laws_of_flow hV) (fun n => by
    have d := gRen_data n (mul_pos hħ (hZ n)) hL
    exact flow_translation T d.1 d.2.1 d.2.2 (hV n)) I hp
  choose C hC using hA
  have h4 : Tendsto (fun k => ħ * Z ħ (p k) * ℓ (p k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => mul_nonneg (mul_pos hħ (hZ _)).le (zero_le_one.trans (hℓ _))) (fun k => (h1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine no_field_of_heat T hħ hZ hL hV (S := fun v _ => |C v| + 1) (fun _ _ => by positivity) (fun v n => (hC v n).pos) hℓ HE (hp.comp hq).tendsto_atTop (fun v => ?_) h2 h3
  have h5 := (h4.comp hq.tendsto_atTop).const_mul ((|C v| + 1) ^ 2)
  rw [mul_zero] at h5
  exact h5.congr fun k => by simp only [Function.comp]; ring

/-- **What `CoreInputs'` forces on a renormalisation, in one theorem**: it runs to `0`, not faster than `1/n²`; the gap closes like `1/n` at every time; the heat is unbounded in the number of points. -/
theorem core_window : Tendsto (fun n => Z ħ n) atTop (𝓝 0) ∧ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ ħ * Z ħ n * ((n : ℝ) + 1) ^ 2) ∧
    (∀ τ, ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ) ≤ C) ∧
    ¬ UniformEnergy T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) := by
  have h0 := core_Z_zero hħ hZ hL hV hA I
  refine ⟨h0, ?_, gap_closes hħ hZ hL hV hA I, fun HE => ?_⟩
  · obtain ⟨M, hM⟩ := (h0.const_mul ħ).bddAbove_range
    exact core_heat_floor hħ hZ hL hV hA I (fun n => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (heat_square T hħ hZ hL hV hA fun n => hM ⟨n, rfl⟩)
  · obtain ⟨c, hc, h1⟩ := core_heat_floor hħ hZ hL hV hA I (ℓ := fun _ => 1) (fun _ => le_rfl) ((upTo_one T _ _ _ _ _).2 HE)
    have h2 := (h0.const_mul ħ).eventually_lt_const (show ħ * 0 < c by rwa [mul_zero])
    obtain ⟨n, a, b⟩ := (h1.and h2).exists
    rw [mul_one] at a
    exact absurd b (not_lt.2 a)

/-- **With `ExpGap` the coupling factor is `o(1/log n)`.** Conditional on `ExpGap`. -/
theorem core_log_of_expGap (HG : ExpGap T) : Tendsto (fun n : ℕ => ħ * Z ħ n * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hg⟩ := HG
  have h0 := (core_Z_zero hħ hZ hL hV hA I).const_mul ħ
  rw [mul_zero] at h0
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  have ht : Tendsto (fun τ : ℝ => C * Real.exp (-τ)) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  rw [mul_zero] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_lt_const (half_pos hη)).exists
  obtain ⟨K, hK⟩ := gap_closes hħ hZ hL hV hA I τ
  have hK0 : 0 < K := lt_of_lt_of_le (mul_pos (by positivity) (gapN_pos T 0 (eps_nonneg _ _ _))) (hK 0)
  have h1 : Tendsto (fun n => ħ * Z ħ n * |Real.log (K / c)|) atTop (𝓝 0) := by simpa using h0.mul_const |Real.log (K / c)|
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hη))
  refine ⟨N, fun n hn => ?_⟩
  have hp := mul_pos hħ (hZ n)
  set z := ħ * Z ħ n with hz
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hp.le (log_nonneg' n))]
  have k1 := (mul_le_mul_of_nonneg_left (hg n _ (eps_nonneg (gRen Z ħ) n τ)) hm.le).trans (hK n)
  have k2 : √(eps (gRen Z ħ) n τ) = Real.exp (-τ) / z := by
    rw [gRen_eps n hp.le, Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_sq hp.le]
    congr 1
    rw [show -2 * τ = -τ + -τ by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [k2] at k1
  have k3 : ((n : ℝ) + 1) * Real.exp (-(C * (Real.exp (-τ) / z))) ≤ K / c := by rw [le_div_iff₀ hc]; linarith
  have k4 := Real.log_le_log (by positivity) k3
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at k4
  have k5 : z * Real.log ((n : ℝ) + 1) ≤ z * |Real.log (K / c)| + C * Real.exp (-τ) := by
    have := mul_le_mul_of_nonneg_left (k4.trans (le_abs_self _)) hp.le
    have e : z * (Real.log ((n : ℝ) + 1) + -(C * (Real.exp (-τ) / z))) = z * Real.log ((n : ℝ) + 1) - C * Real.exp (-τ) := by field_simp; ring
    linarith
  have := hN n hn
  linarith

/-- **`ExpGap` and a heat of the size `log n` leave no renormalisation at all.** Conditional on both. -/
theorem window_empty_of_expGap (HG : ExpGap T) :
    ¬ UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) fun n => 1 + Real.log ((n : ℝ) + 1) := fun HE => by
  obtain ⟨c, hc, h1⟩ := core_heat_floor hħ hZ hL hV hA I (fun n => by linarith [log_nonneg' n]) HE
  have h2 := ((core_Z_zero hħ hZ hL hV hA I).const_mul ħ).add (core_log_of_expGap hħ hZ hL hV hA I HG)
  rw [mul_zero, add_zero] at h2
  obtain ⟨n, a, b⟩ := (h1.and (h2.eventually_lt_const hc)).exists
  linarith

end core

/-- **With `ExpGap` the logarithmic point is excluded**, for all phases and rates. Conditional on `ExpGap`. -/
theorem zLog_excluded (HG : ExpGap T) {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen zLog ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) :
    ¬ CoreInputs' T L (gRen zLog ħ) (fun _ => A) V ρ θ := fun I => by
  have h1 := core_log_of_expGap hħ (zLog_pos hħ) hL hV hA I HG
  have h2 := (zLog_window ħ hħ).1
  have h3 : Tendsto (fun n => zLog ħ n + ħ * zLog ħ n * Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have := log_nonneg' n
    rw [zLog]; field_simp
  have := tendsto_nhds_unique h3 (h2.add h1)
  norm_num at this

/-- **At the logarithmic point a heat of the size `log n` gives the field `times`.** Conditional on the bound of the heat. -/
theorem times_zLog {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen zLog ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v))
    (HE : UniformEnergyUpTo T L (gRen zLog ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen zLog ħ)) fun n => 1 + Real.log ((n : ℝ) + 1)) :
    UniformTimes L (fun _ => A) V (vac0 T (gRen zLog ħ)) :=
  uniformTimes_gowdy_of_upTo T hħ (zLog_pos hħ) hL hV hA (fun n => by linarith [log_nonneg' n]) (zLog_heat hħ) HE

/-! ## 3. The gap from above -/

/-- **The gap is at most of the size `1/n` as long as one smeared field fluctuates in the lowest state**, at every coupling. -/
theorem gap_fluct {n v : ℕ} {B : ℕ → ℕ → Obs} {C b : ℝ} (hB : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    ((n : ℝ) + 1) * gapN T n ε * (1 - ‖⟪vac T (n + 1) hε, phaseU (smear L B n v h) (vac T (n + 1) hε)⟫_ℂ‖ ^ 2) ≤ 4 * C ^ 2 * (L ^ 2 * b ^ 2) := by
  have h1 := insertion_near_line T n hB h hb hε
  rwa [off_line T hε (by rw [LinearIsometryEquiv.norm_map, norm_vac])] at h1

/-- **At a fixed weak coupling `(n + 1) gapN` is not bounded.** -/
theorem gap_not_closing : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ¬ ∃ K : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n ε ≤ K := by
  obtain ⟨ε₀, γ, h0, hγ, hg⟩ := weakGap T
  refine ⟨ε₀, h0, fun ε hε h1 ⟨K, hK⟩ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (K / γ)
  rw [div_lt_iff₀ hγ] at hn
  have h2 := (mul_le_mul_of_nonneg_left (hg n ε hε h1) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hK n)
  nlinarith

/-- **Under `ExpGap` it is not bounded at any fixed coupling.** Conditional on `ExpGap`. -/
theorem gap_not_closing_of_expGap (HG : ExpGap T) {ε : ℝ} (hε : 0 ≤ ε) : ¬ ∃ K : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n ε ≤ K := by
  obtain ⟨c, C, hc, -, hg⟩ := HG
  rintro ⟨K, hK⟩
  set γ := c * Real.exp (-(C * √ε)) with hγd
  have hγ : 0 < γ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (K / γ)
  rw [div_lt_iff₀ hγ] at hn
  have h2 := (mul_le_mul_of_nonneg_left (hg n ε hε) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hK n)
  nlinarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.zLog_window
#print axioms RH.GravityLaw.RootIILimit.zLog_renormalised'
#print axioms RH.GravityLaw.RootIILimit.core_heat_floor
#print axioms RH.GravityLaw.RootIILimit.core_window
#print axioms RH.GravityLaw.RootIILimit.core_log_of_expGap
#print axioms RH.GravityLaw.RootIILimit.window_empty_of_expGap
#print axioms RH.GravityLaw.RootIILimit.zLog_excluded
#print axioms RH.GravityLaw.RootIILimit.times_zLog
#print axioms RH.GravityLaw.RootIILimit.gap_fluct
#print axioms RH.GravityLaw.RootIILimit.gap_not_closing
#print axioms RH.GravityLaw.RootIILimit.gap_not_closing_of_expGap
