import Vendor.Whole.Dec29.YMLight.Steps

/-!
# The collapse of the Migdal–Kadanoff flow, and the chain of steps refuted by a finite mass (light layer)

Tom, 2026-12-29: "try all 3"; the second of them, "Tubes in Lean: prove the leading-tube rates at small a, making the negative a Lean refutation
of WilsonDescent".

`Steps.lean` showed with rates, named, that below the crossover a Migdal–Kadanoff step makes the small table fall faster than the big one.
Sharp tube rates on both tables need a cluster bound with four plaquettes per unit of time. The tree's influence bound has one
(`defW_le_of_infl`), so it cannot reach them. Here the refutation goes another way. It needs two things: a proved collapse of the flow, and
one physical input, that a fixed theory has a finite mass.

* **`near_conv`**: a weight within the factor `1 − ε` of constant, `ε ≤ 1/2`, convolves to one within `1 − 8ε²`. Write `w = μ + f` with
  `∫ f = 0`. Since `w` is a class function, `∫ w(g⁻¹x) dg = μ` (**`integral_inv_mul`**), so `w ∗ w = μ² + f ∗ f` and `|f ∗ f| ≤ ε²M²`.
* **`near_mkStep`**: one step, a fourth power then two convolutions, sends `ε ≤ 1/16` to `2¹⁷ ε⁴`. This is `a ↦ 256a⁴` of ym_gap's
  laboratory, proved, with its constant.
* **`near_mkIter`**: from `ε₀ ≤ 2⁻⁶`, the weight after `k` steps is within `(2⁶ε₀)^{4^k}/2⁶` of constant: a doubly exponential collapse.
  **`defB_collapse`**: its box `2` has defect at most `24 (2⁶ε₀)^{4^K}`.
* **`FiniteMass ω A M`** (physics, named): the theory of the weight `ω` has box defect at least `A e^{−ML}` at every side `L ≥ 2`. Its
  correlation length is not zero. At strong coupling the leading tubes give `M ≈ 4|log a|`.
* **`not_purer_chain_of_mass`**: `Purer` at the `K` steps from `ω` would give, through SameTable's chain, `defB ω (2^K·2) ≤ 24 (2⁶ε₀)^{4^K}`.
  A finite mass gives at least `A e^{−M 2^{K+1}}`. Once the first is below the second, the chain is false.
  **`eventually_not_purer_chain`**: and that happens for every large `K`, because `4^K` beats `2^{K+1}`.
* **`not_wilsonDescent_of_mass`**: so `WilsonDescent P` is false as soon as some step `k₁` of the flow from Wilson's weight at `P` is within
  `2⁻⁶` of constant, its theory has a finite mass `(A, M)`, and the `descentSteps P − k₁` steps left satisfy the explicit inequality.

**What it teaches.** The refutation is about speeds of collapse. In the box, a true 4D blocking only doubles the side, so a theory with a mass
loses its defect like `e^{−M·2^K}`. The Migdal–Kadanoff weight loses its distance from constant like `θ^{4^K}`, because convolving a near-constant
weight squares its deviation and a step convolves twice. So a chain of `Purer` steps run deep into the collapse claims a box purer than any theory
with a mass can have. The flat end of the descent, where the tree's crude bound `1536 ε` works, lies in that region. With these tools the
descent must hand over before the collapse (`Steps.lean`, `Entry.lean`). For the flow from the passage, the collapse starts near `a = 256^{−1/3}`
and the descent runs about 80 steps past it, so with `M` of order `20` the explicit inequality holds after a handful of them.

**What is not trivial and what is.** `near_conv` is the new estimate: variance squared under convolution, from Haar invariance and the class
property. `near_mkStep` and `near_mkIter` are its iteration with `near_pow`. The refutations are SameTable's chain and `defB_le_of_near`
against the named mass, plus a limit. `FiniteMass` is not proved: it is a lower bound on a defect, which the tree has only for Wilson's weight
in other forms (`fluxFrac_le_boxDefect`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open MeasureTheory Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.WeakCoupling RH.SameTable

theorem near_mono {ε ε' : ℝ} (h : ε ≤ ε') {ω : PlaqWeight 2} (hn : Near ε ω) : Near ε' ω := fun x y =>
  (mul_le_mul_of_nonneg_right (by linarith) (ω.w_pos y).le).trans (hn x y)

/-- **A class function averages the same against `g⁻¹x` as against `g`.** -/
theorem integral_inv_mul (ω : PlaqWeight 2) (x : SUN 2) : ∫ g, ω.w (g⁻¹ * x) ∂sunHaar 2 = ∫ g, ω.w g ∂sunHaar 2 := by
  have h1 : ∀ g : SUN 2, ω.w (g⁻¹ * x) = ω.w (x * g⁻¹) := fun g => by
    rw [← ω.conj x (g⁻¹ * x)]
    congr 1
    group
  simp_rw [h1]
  have h2 := integral_inv_eq_self (fun g => ω.w (x * g)) (sunHaar 2)
  rw [h2]
  exact integral_mul_left_eq_self (fun g => ω.w g) x

/-- **Convolution squares the deviation from constant**: `Near ε ω → Near (8ε²) (convW ω)` for `0 ≤ ε ≤ 1/2`. -/
theorem near_conv {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) {ω : PlaqWeight 2} (h : Near ε ω) : Near (8 * ε ^ 2) (convW ω) := by
  obtain ⟨m, hm⟩ := exists_max ω
  have hM : 0 < ω.w m := ω.w_pos m
  have hlo : ∀ g, (1 - ε) * ω.w m ≤ ω.w g := fun g => h g m
  have hint : Integrable ω.w (sunHaar 2) := int_c ω.cont
  have hμlo : (1 - ε) * ω.w m ≤ ∫ g, ω.w g ∂sunHaar 2 := by
    have := integral_mono (integrable_const ((1 - ε) * ω.w m)) hint hlo
    simpa using this
  have hμhi : ∫ g, ω.w g ∂sunHaar 2 ≤ ω.w m := by
    have := integral_mono hint (integrable_const (ω.w m)) hm
    simpa using this
  set μ := ∫ g, ω.w g ∂sunHaar 2 with hμdef
  set M := ω.w m with hMdef
  have hdev : ∀ g, |ω.w g - μ| ≤ ε * M := fun g => by
    rw [abs_le]; constructor <;> nlinarith [hlo g, hm g]
  have key : ∀ x, |(convW ω).w x - μ ^ 2| ≤ (ε * M) ^ 2 := fun x => by
    have hc : Continuous fun g : SUN 2 => ω.w (g⁻¹ * x) := ω.cont.comp (by fun_prop)
    have i1 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c (ω.cont.mul hc)
    have i2 : Integrable (fun g => ω.w (g⁻¹ * x)) (sunHaar 2) := int_c hc
    have e : (convW ω).w x - μ ^ 2 = ∫ g, (ω.w g - μ) * (ω.w (g⁻¹ * x) - μ) ∂sunHaar 2 := by
      have hexp : (fun g => (ω.w g - μ) * (ω.w (g⁻¹ * x) - μ)) =
          fun g => ω.w g * ω.w (g⁻¹ * x) - μ * ω.w (g⁻¹ * x) - μ * ω.w g + μ ^ 2 := by funext g; ring
      have i3 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x) - μ * ω.w (g⁻¹ * x)) (sunHaar 2) := i1.sub (i2.const_mul μ)
      have i4 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x) - μ * ω.w (g⁻¹ * x) - μ * ω.w g) (sunHaar 2) :=
        i3.sub (hint.const_mul μ)
      rw [hexp, integral_add i4 (integrable_const _), integral_sub i3 (hint.const_mul μ), integral_sub i1 (i2.const_mul μ),
        integral_const_mul, integral_const_mul, integral_inv_mul, integral_const, convW_w]
      simp
      ring
    rw [e]
    have hb : ∀ g, ‖(ω.w g - μ) * (ω.w (g⁻¹ * x) - μ)‖ ≤ (ε * M) ^ 2 := fun g => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hdev g) (hdev _) (abs_nonneg _) (by positivity)
    have := norm_integral_le_of_norm_le_const (μ := sunHaar 2) (Eventually.of_forall hb)
    simpa using this
  intro x y
  have hx := key x
  have hy := key y
  rw [abs_le] at hx hy
  have hμ' : M / 2 ≤ μ := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) hM.le]
  have hμ2 : M ^ 2 / 4 ≤ μ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hμ') (by linarith : (0 : ℝ) ≤ μ + M / 2)]
  by_cases hε8 : 8 * ε ^ 2 ≤ 1
  · have h1' : (1 - 8 * ε ^ 2) * (convW ω).w y ≤ (1 - 8 * ε ^ 2) * (μ ^ 2 + (ε * M) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2' : 2 * ε ^ 2 * M ^ 2 ≤ 8 * ε ^ 2 * μ ^ 2 := by nlinarith [sq_nonneg ε]
    nlinarith [sq_nonneg (ε * M), sq_nonneg ε]
  · push Not at hε8
    have : (1 - 8 * ε ^ 2) * (convW ω).w y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) ((convW ω).w_pos y).le
    linarith [(convW ω).w_pos x]

/-- **One Migdal–Kadanoff step**: `Near ε ω → Near (2¹⁷ ε⁴) (mkStep ω)` for `0 ≤ ε ≤ 1/16`. -/
theorem near_mkStep {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) {ω : PlaqWeight 2} (h : Near ε ω) :
    Near (2 ^ 17 * ε ^ 4) (mkStep ω) := by
  have hp := near_pow (by linarith) h
  have hc1 := near_conv (by positivity) (by linarith) hp
  have hc2 := near_conv (by positivity) (by nlinarith) hc1
  have e : 8 * (8 * (4 * ε) ^ 2) ^ 2 = 2 ^ 17 * ε ^ 4 := by ring
  rw [e] at hc2
  exact hc2

/-- **The doubly exponential collapse**: from `ε₀ ≤ 2⁻⁶`, after `k` steps the weight is within `(2⁶ε₀)^{4^k}/2⁶` of constant. -/
theorem near_mkIter {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (h1 : ε₀ ≤ 1 / 2 ^ 6) {ω : PlaqWeight 2} (h : Near ε₀ ω) :
    ∀ k : ℕ, Near ((2 ^ 6 * ε₀) ^ (4 ^ k) / 2 ^ 6) (mkIter k ω) := by
  have hθ0 : 0 ≤ 2 ^ 6 * ε₀ := by positivity
  have hθ1 : 2 ^ 6 * ε₀ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 6)).1 h1
    linarith
  intro k
  induction k with
  | zero =>
    rw [mkIter_zero, pow_zero, pow_one]
    convert h using 1
    field_simp
  | succ k ih =>
    rw [mkIter_succ]
    have hq0 : 0 ≤ (2 ^ 6 * ε₀) ^ (4 ^ k) := pow_nonneg hθ0 _
    have hq1 : (2 ^ 6 * ε₀) ^ (4 ^ k) ≤ 1 := pow_le_one₀ hθ0 hθ1
    have he0 : 0 ≤ (2 ^ 6 * ε₀) ^ (4 ^ k) / 2 ^ 6 := by positivity
    have he1 : (2 ^ 6 * ε₀) ^ (4 ^ k) / 2 ^ 6 ≤ 1 / 16 := by
      calc (2 ^ 6 * ε₀) ^ (4 ^ k) / 2 ^ 6 ≤ 1 / 2 ^ 6 := div_le_div_of_nonneg_right hq1 (by positivity)
        _ ≤ 1 / 16 := by norm_num
    refine near_mono ?_ (near_mkStep he0 he1 ih)
    have e1 : (2 ^ 6 * ε₀) ^ (4 ^ (k + 1)) = ((2 ^ 6 * ε₀) ^ (4 ^ k)) ^ 4 := by
      rw [show 4 ^ (k + 1) = 4 ^ k * 4 from pow_succ 4 k, pow_mul]
    have e2 : (2 : ℝ) ^ 17 * ((2 ^ 6 * ε₀) ^ (4 ^ k) / 2 ^ 6) ^ 4 = ((2 ^ 6 * ε₀) ^ (4 ^ k)) ^ 4 / 2 ^ 7 := by ring
    rw [e1, e2]
    have : 0 ≤ ((2 ^ 6 * ε₀) ^ (4 ^ k)) ^ 4 := by positivity
    exact div_le_div_of_nonneg_left this (by norm_num) (by norm_num)

/-- **The box of the collapsed weight**: `defB (mkIter K ω) 2 ≤ 24 (2⁶ε₀)^{4^K}`. -/
theorem defB_collapse {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (h1 : ε₀ ≤ 1 / 2 ^ 6) {ω : PlaqWeight 2} (h : Near ε₀ ω) (K : ℕ) :
    defB (mkIter K ω) 2 ≤ 24 * (2 ^ 6 * ε₀) ^ (4 ^ K) := by
  have hθ0 : 0 ≤ 2 ^ 6 * ε₀ := by positivity
  have hθ1 : 2 ^ 6 * ε₀ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 6)).1 h1
    linarith
  have hq1 : (2 ^ 6 * ε₀) ^ (4 ^ K) ≤ 1 := pow_le_one₀ hθ0 hθ1
  have hle : (2 ^ 6 * ε₀) ^ (4 ^ K) / 2 ^ 6 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hf := defB_le_of_near (mkIter K ω) hle (near_mkIter h0 h1 h K) 2
  calc defB (mkIter K ω) 2 ≤ (((2 * 2) ^ 4 * 6 : ℕ) : ℝ) * ((2 ^ 6 * ε₀) ^ (4 ^ K) / 2 ^ 6) := hf
    _ = 24 * (2 ^ 6 * ε₀) ^ (4 ^ K) := by push_cast; ring

/-- **The theory of the weight `ω` has a finite mass** (physics, named): its box defect is at least `A e^{−ML}` at every side `L ≥ 2`. -/
def FiniteMass (ω : PlaqWeight 2) (A M : ℝ) : Prop := ∀ L : ℕ, 2 ≤ L → A * Real.exp (-(M * L)) ≤ defB ω L

/-- **A chain of steps into the collapse is refuted by a finite mass**, explicit form. -/
theorem not_purer_chain_of_mass {ω : PlaqWeight 2} {ε₀ A M : ℝ} (h0 : 0 ≤ ε₀) (h1 : ε₀ ≤ 1 / 2 ^ 6) (hn : Near ε₀ ω)
    (hm : FiniteMass ω A M) {K : ℕ} (hbig : 24 * (2 ^ 6 * ε₀) ^ (4 ^ K) < A * Real.exp (-(M * ((2 ^ K * 2 : ℕ) : ℝ)))) :
    ¬ ∀ i < K, Purer (mkIter i ω) (2 ^ (K - 1 - i) * 2) := by
  intro hs
  have hc := chain ω K hs K le_rfl
  rw [Nat.sub_self, mkIter_zero] at hc
  have hL : 2 ≤ 2 ^ K * 2 := by have := Nat.one_le_two_pow (n := K); omega
  have := hm _ hL
  linarith [defB_collapse h0 h1 hn K]

/-- **Every long enough chain into the collapse is refuted by a finite mass.** -/
theorem eventually_not_purer_chain {ω : PlaqWeight 2} {ε₀ A M : ℝ} (h1 : ε₀ < 1 / 2 ^ 6) (hn : Near ε₀ ω)
    (hA : 0 < A) (hm : FiniteMass ω A M) : ∀ᶠ K in atTop, ¬ ∀ i < K, Purer (mkIter i ω) (2 ^ (K - 1 - i) * 2) := by
  set ε₁ := max ε₀ (1 / 2 ^ 7) with hε₁
  have hε₁0 : 0 < ε₁ := lt_max_of_lt_right (by norm_num)
  have hε₁1 : ε₁ < 1 / 2 ^ 6 := max_lt h1 (by norm_num)
  have hn₁ : Near ε₁ ω := near_mono (le_max_left _ _) hn
  set θ := 2 ^ 6 * ε₁ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 6)).1 hε₁1
    linarith
  have hlog : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have heq : ∀ K : ℕ, 24 * θ ^ (4 ^ K) * Real.exp (M * ((2 ^ K * 2 : ℕ) : ℝ)) =
      24 * Real.exp ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * Real.log θ + 2 * M)) := fun K => by
    have h4 : θ ^ (4 ^ K) = Real.exp ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * Real.log θ)) := by
      have : Real.exp ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * Real.log θ)) = Real.exp (Real.log θ) ^ (4 ^ K) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      rw [Real.exp_log hθ0] at this
      exact this.symm
    rw [h4, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have ht : Tendsto (fun K : ℕ => 24 * θ ^ (4 ^ K) * Real.exp (M * ((2 ^ K * 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hx : Tendsto (fun K : ℕ => (2 : ℝ) ^ K) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h2 : Tendsto (fun x : ℝ => x * Real.log θ + 2 * M) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg hlog)
    have hf : Tendsto (fun x : ℝ => x * (x * Real.log θ + 2 * M)) atTop atBot := tendsto_id.atTop_mul_atBot₀ h2
    have he := ((Real.tendsto_exp_atBot.comp hf).comp hx).const_mul 24
    rw [mul_zero] at he
    exact he.congr fun K => (heq K).symm
  filter_upwards [ht.eventually (gt_mem_nhds hA)] with K hK
  refine not_purer_chain_of_mass hε₁0.le hε₁1.le hn₁ hm ?_
  have hpos : 0 < Real.exp (-(M * ((2 ^ K * 2 : ℕ) : ℝ))) := Real.exp_pos _
  have hprod : Real.exp (M * ((2 ^ K * 2 : ℕ) : ℝ)) * Real.exp (-(M * ((2 ^ K * 2 : ℕ) : ℝ))) = 1 := by
    rw [← Real.exp_add]; simp
  calc 24 * (2 ^ 6 * ε₁) ^ (4 ^ K) = 24 * θ ^ (4 ^ K) * Real.exp (M * ((2 ^ K * 2 : ℕ) : ℝ)) *
        Real.exp (-(M * ((2 ^ K * 2 : ℕ) : ℝ))) := by rw [mul_assoc (24 * θ ^ (4 ^ K)), hprod, mul_one]
    _ < A * Real.exp (-(M * ((2 ^ K * 2 : ℕ) : ℝ))) := mul_lt_mul_of_pos_right hK hpos

/-- **`WilsonDescent` refuted by a finite mass**: if some step `k₁` of the flow from Wilson's weight at `P` is within `2⁻⁶` of constant, its theory
has a finite mass, and the steps left satisfy the explicit inequality, then `WilsonDescent P` is false. -/
theorem not_wilsonDescent_of_mass {P : ℝ} (hP : 0 ≤ P) {k₁ : ℕ} (hk : k₁ ≤ descentSteps P) {ε₀ A M : ℝ} (h0 : 0 ≤ ε₀)
    (h1 : ε₀ ≤ 1 / 2 ^ 6) (hn : Near ε₀ (mkIter k₁ (wilson 2 hP))) (hm : FiniteMass (mkIter k₁ (wilson 2 hP)) A M)
    (hbig : 24 * (2 ^ 6 * ε₀) ^ (4 ^ (descentSteps P - k₁)) <
      A * Real.exp (-(M * ((2 ^ (descentSteps P - k₁) * 2 : ℕ) : ℝ)))) :
    ¬ WilsonDescent P hP := by
  intro hd
  refine not_purer_chain_of_mass h0 h1 hn hm hbig fun i hi => ?_
  have h := hd (k₁ + i) (by omega)
  have e1 : mkIter (k₁ + i) (wilson 2 hP) = mkIter i (mkIter k₁ (wilson 2 hP)) := by
    unfold mkIter
    rw [add_comm, Function.iterate_add_apply]
  have e2 : descentSteps P - 1 - (k₁ + i) = descentSteps P - k₁ - 1 - i := by omega
  rwa [e1, e2] at h

end RH.YMLight
