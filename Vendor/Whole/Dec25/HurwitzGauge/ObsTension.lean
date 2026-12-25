import Vendor.Whole.Dec25.HurwitzGauge.ObsLoop

/-!
# The 4D string tension at width one of the weight of `k` class steps

`s`, `u` is a finite nonempty set of non-central points of `SU(2)`, `c_n = coef s u n` its mean normalised character of spin `n/2`, and
the 4D theory has the density `dens s u k` of `k` steps on every face. `W_k(T)` is its Wilson loop of spin `n/2` round a `T × 1`
rectangle. `ObsLoop.lean` gives `W_k(T) = c_n^{kT}` with an explicit error. Here `k → ∞`, for any bound `M` of the `|c_m|`, `m ≥ 1`, with
`M² < |c_n|`:

* **`step_loop`**: the bound of `loop_expansion` with `c = c_n^k` and any `ε ≥ |dens_k - 1|`.
* **`step_loop_ratio`**: `W_k(T)/c_n^{kT} → 1`, uniformly in the side `L`, the place and the plane.
* **`step_tension`**: `-log |W_k(T)| = T · (-k log |c_n|) + o(1)`, uniformly in the same.
* **`step_tension_lower`**: for every `s < -log |c_n|` and `k ≥ k₀(s)`, `|W_k(T)| ≤ e^{-s k T}` for all `T ≤ L` and all `L ≥ 3` at once.
* **`exists_dominant`**: there is always a spin to which this applies: some `n ≥ 1` with `c_n ≠ 0` and `|c_m| ≤ |c_n|` for `m ≥ 1`.
* **`loop_odd_zero`**: a weight that does not see the centre gives `W(T) = 0` at odd `n`, exactly.

**Triviality.** All of it holds for any points off the centre, one element included (`one_point_tension`). The arithmetic enters in `ObsHurwitz.lean` through the value of `c_n`.

**What it is not.** Width one is the smallest distance between the two sources. `T → ∞` at fixed `k` is controlled from one side only
(`step_tension_lower`); the two-sided statement is for each `T` as `k → ∞`.

Used by name: `loop_expansion`, `loop_upper`, `kap_le` (`ObsLoop.lean`), `abs_dens_sub_one_le`, `integral_dens_mul_chiK`,
`continuous_dens`, `abs_coef_le_inv`, `avg_chiK` (`ClassStep.lean`), `hol_flip`, `integral_mulLink` (`Dec23/CubeGlue`),
`two_halfReTr_mul_chiK` (Seth Schultz).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D RH.CubeGlue
open YMCentre.Compactified (halfReTr)
open YMIRBasin.ConcreteHaar (negOne)

variable {ι : Type*} {s : Finset ι} {u : ι → SUN 2}

section steps

variable (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
include hs hσ h

theorem cf_dens {k : ℕ} (hk : 4 ≤ k) (n : ℕ) : cf (dens s u k) n = coef s u n ^ k := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [cf, integral_dens_mul_chiK hs hσ h hk]; field_simp

/-- **The 4D Wilson loop of width one with `k` class steps on every face**, `k ≥ 4`, for any `ε < 1` with `|dens_k - 1| ≤ ε`. -/
theorem step_loop {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε1 : ε < 1) (hε : ∀ U, |dens s u k U - 1| ≤ ε) {n : ℕ} (hn : 1 ≤ n) {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {T : ℕ} (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    |faceExp L (dens s u k) (loopVar n x μ ν T) - coef s u n ^ (k * T)| ≤
      ((|coef s u n| ^ k + kap ε) / (1 - ε) ^ 11) ^ T - |coef s u n| ^ (k * T) := by
  have h1 := loop_expansion (continuous_dens hs hσ h hk) (dens_conj k) (dens_inv k) hε1 hε hn hL hT x hμν
  rwa [cf_dens hs hσ h hk, abs_pow, ← pow_mul, ← pow_mul] at h1

/-- The bound of `|dens_k - 1|` from a bound `M` of the coefficients. -/
theorem dens_eps {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, 1 ≤ m → |coef s u m| ≤ M) {k : ℕ} (hk : 4 ≤ k) (U : SUN 2) :
    |dens s u k U - 1| ≤ M ^ (k - 4) / σ ^ 4 := abs_dens_sub_one_le hs hσ h hk hM0 hM U

end steps

/-- The factor by which a plaquette of the sheet can differ from its leading value. -/
def excess (M σ a : ℝ) (k : ℕ) : ℝ := (1 + kap (M ^ (k - 4) / σ ^ 4) / a ^ k) / (1 - M ^ (k - 4) / σ ^ 4) ^ 11

theorem tendsto_eps {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) (σ : ℝ) : Tendsto (fun k : ℕ => M ^ (k - 4) / σ ^ 4) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hM0 hM1).comp (tendsto_sub_atTop_nat 4)).div_const (σ ^ 4)
  simpa using h

/-- **If `M² < a` the excess tends to `1`.** -/
theorem tendsto_excess {M σ a : ℝ} (hM0 : 0 < M) (hM1 : M < 1) (hσ : 0 < σ) (ha : M ^ 2 < a) :
    Tendsto (excess M σ a) atTop (𝓝 1) := by
  have ha0 : 0 < a := (by positivity : 0 < M ^ 2).trans ha
  have he := tendsto_eps hM0.le hM1 σ
  have hq : Tendsto (fun k : ℕ => 1984 / (σ ^ 8 * M ^ 8) * (M ^ 2 / a) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one ha0).2 ha)).const_mul (1984 / (σ ^ 8 * M ^ 8))
  have hk : Tendsto (fun k : ℕ => kap (M ^ (k - 4) / σ ^ 4) / a ^ k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
      (Eventually.of_forall fun k => div_nonneg (kap_nonneg (by positivity)) (by positivity)) ?_
    filter_upwards [he.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 4] with k h1 h4
    refine (div_le_div_of_nonneg_right (kap_le (by positivity) h1.le) (by positivity)).trans (le_of_eq ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h4
    rw [Nat.add_sub_cancel, div_pow, div_pow, ← pow_mul, ← pow_mul]
    field_simp
    ring
  have h1 : Tendsto (excess M σ a) atTop (𝓝 ((1 + 0) / (1 - 0) ^ 11)) :=
    (hk.const_add 1).div ((he.const_sub 1).pow 11) (by norm_num)
  have e : ((1 : ℝ) + 0) / (1 - 0) ^ 11 = 1 := by norm_num
  rwa [e] at h1

section asymptotics

variable (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {M : ℝ}
  (hM : ∀ m, 1 ≤ m → |coef s u m| ≤ M) {n : ℕ} (hn : 1 ≤ n) (hMn : M ^ 2 < |coef s u n|)
include hs hσ h hM hn hMn

theorem dominant_bounds : 0 < M ∧ M < 1 ∧ 0 < |coef s u n| := by
  have h1 : 0 < |coef s u n| := (sq_nonneg M).trans_lt hMn
  have h2 := abs_coef_le_one (u := u) hs n
  refine ⟨h1.trans_le (hM n hn), ?_, h1⟩
  nlinarith [hM n hn]

/-- **The relative error of the leading term**, for all volumes at once. -/
theorem step_loop_rel {k : ℕ} (hk : 4 ≤ k) (hε1 : M ^ (k - 4) / σ ^ 4 < 1) {L : ℕ} [NeZero L] (hL : 3 ≤ L) {T : ℕ} (hT : T ≤ L)
    (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    |faceExp L (dens s u k) (loopVar n x μ ν T) / coef s u n ^ (k * T) - 1| ≤ excess M σ |coef s u n| k ^ T - 1 := by
  obtain ⟨hM0, -, ha⟩ := dominant_bounds hs hσ h hM hn hMn
  have h1 := step_loop hs hσ h hk hε1 (dens_eps hs hσ h hM0.le hM hk) hn hL hT x hμν
  have hc : coef s u n ≠ 0 := abs_pos.1 ha
  have hp : 0 < |coef s u n| ^ (k * T) := by positivity
  have e : faceExp L (dens s u k) (loopVar n x μ ν T) / coef s u n ^ (k * T) - 1 =
      (faceExp L (dens s u k) (loopVar n x μ ν T) - coef s u n ^ (k * T)) / coef s u n ^ (k * T) := by
    rw [sub_div, div_self (pow_ne_zero _ hc)]
  rw [e, abs_div, abs_pow, div_le_iff₀ hp]
  refine h1.trans (le_of_eq ?_)
  have e2 : (|coef s u n| ^ k + kap (M ^ (k - 4) / σ ^ 4)) / (1 - M ^ (k - 4) / σ ^ 4) ^ 11 =
      excess M σ |coef s u n| k * |coef s u n| ^ k := by
    have : |coef s u n| ^ k ≠ 0 := by positivity
    rw [excess, div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ this]
  rw [e2, mul_pow, ← pow_mul]; ring

/-- **The 4D loop is `c_n^{kT}` to leading order, uniformly in the volume.** -/
theorem step_loop_ratio (T : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L →
    ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
      |faceExp L (dens s u k) (loopVar n x μ ν T) / coef s u n ^ (k * T) - 1| ≤ η := by
  obtain ⟨hM0, hM1, ha⟩ := dominant_bounds hs hσ h hM hn hMn
  have h1 : Tendsto (fun k => excess M σ |coef s u n| k ^ T - 1) atTop (𝓝 0) := by
    simpa using ((tendsto_excess hM0 hM1 hσ hMn).pow T).sub_const 1
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds hη)).and
    ((tendsto_eps hM0.le hM1 σ).eventually (gt_mem_nhds one_pos)))
  refine ⟨max k₀ 4, le_max_right _ _, fun k hk L _ hL hT x μ ν hμν => ?_⟩
  obtain ⟨h2, h3⟩ := hk₀ k ((le_max_left _ _).trans hk)
  exact (step_loop_rel hs hσ h hM hn hMn ((le_max_right _ _).trans hk) h3 hL hT x hμν).trans h2.le

/-- **The string tension at width one**: `-log |W_k(T)| = T · (-k log |c_n|) + o(1)` as `k → ∞`, uniformly in the volume. -/
theorem step_tension (T : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L →
    ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν → faceExp L (dens s u k) (loopVar n x μ ν T) ≠ 0 ∧
      |-Real.log |faceExp L (dens s u k) (loopVar n x μ ν T)| - T * (-(k * Real.log |coef s u n|))| ≤ η := by
  obtain ⟨-, -, ha⟩ := dominant_bounds hs hσ h hM hn hMn
  obtain ⟨k₀, h4, hk₀⟩ := step_loop_ratio hs hσ h hM hn hMn T (η := min (η / 2) (1 / 2)) (by positivity)
  refine ⟨k₀, h4, fun k hk L _ hL hT x μ ν hμν => ?_⟩
  have h1 := hk₀ k hk L hL hT x μ ν hμν
  set W := faceExp L (dens s u k) (loopVar n x μ ν T)
  set y := W / coef s u n ^ (k * T) with hy
  have hc : coef s u n ^ (k * T) ≠ 0 := pow_ne_zero _ (abs_pos.1 ha)
  have h2 : |y - 1| ≤ η / 2 := h1.trans (min_le_left _ _)
  have h3 : |y - 1| ≤ 1 / 2 := h1.trans (min_le_right _ _)
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  have hy0 : 0 < y := by linarith
  have hW : W = y * coef s u n ^ (k * T) := by rw [hy, div_mul_cancel₀ _ hc]
  have hW0 : W ≠ 0 := by rw [hW]; exact mul_ne_zero hy0.ne' hc
  refine ⟨hW0, ?_⟩
  have e : -Real.log |W| - T * (-(k * Real.log |coef s u n|)) = -Real.log y := by
    rw [hW, abs_mul, abs_of_pos hy0, abs_pow, Real.log_mul hy0.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [e, abs_neg, abs_le]
  have l1 := Real.log_le_sub_one_of_pos hy0
  have l2 := Real.one_sub_inv_le_log_of_pos hy0
  have l3 : y⁻¹ - 1 ≤ η := by
    have : y⁻¹ - 1 = (1 - y) / y := by field_simp
    rw [this, div_le_iff₀ hy0]; nlinarith
  constructor <;> linarith

/-- **At every length at once**: for `t < -log |c_n|` and `k ≥ k₀(t)`, `|W_k(T)| ≤ e^{-t k T}` for all `L ≥ 3` and all `T ≤ L`. -/
theorem step_tension_lower {t : ℝ} (ht : t < -Real.log |coef s u n|) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L],
    3 ≤ L → ∀ T : ℕ, T ≤ L → ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
      |faceExp L (dens s u k) (loopVar n x μ ν T)| ≤ Real.exp (-(t * k)) ^ T := by
  obtain ⟨hM0, hM1, ha⟩ := dominant_bounds hs hσ h hM hn hMn
  have hb : 1 < Real.exp (-t) / |coef s u n| := by
    rw [one_lt_div ha, ← Real.log_lt_iff_lt_exp ha]; linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (((tendsto_excess hM0 hM1 hσ hMn).eventually (gt_mem_nhds one_lt_two)).and
    (((tendsto_eps hM0.le hM1 σ).eventually (gt_mem_nhds one_pos)).and
      ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop 2))))
  refine ⟨max k₀ 4, le_max_right _ _, fun k hk L _ hL T hT x μ ν hμν => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hk₀ k ((le_max_left _ _).trans hk)
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  have h1 := loop_upper (continuous_dens hs hσ h hk4) (dens_conj k) (dens_inv k) h3 (dens_eps hs hσ h hM0.le hM hk4) hn hL hT x hμν
  rw [cf_dens hs hσ h hk4, abs_pow] at h1
  refine h1.trans (pow_le_pow_left₀ (div_nonneg (add_nonneg (by positivity) (kap_nonneg (by positivity)))
    (pow_nonneg (by linarith) _)) ?_ T)
  have e2 : (|coef s u n| ^ k + kap (M ^ (k - 4) / σ ^ 4)) / (1 - M ^ (k - 4) / σ ^ 4) ^ 11 =
      excess M σ |coef s u n| k * |coef s u n| ^ k := by
    have : |coef s u n| ^ k ≠ 0 := by positivity
    rw [excess, div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ this]
  have e3 : Real.exp (-(t * k)) = Real.exp (-t) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [div_pow, le_div_iff₀ (by positivity)] at h4
  rw [e2, e3]
  exact (mul_le_mul_of_nonneg_right h2.le (by positivity)).trans h4

end asymptotics

/-- **The same for the steps of one arbitrary non-central element `g`**: the tension per step is `-log |χ_n(g)/(n+1)|`. True, and with no
arithmetic in it. -/
theorem one_point_tension (g : SUN 2) (hg : halfReTr g ^ 2 < 1) {M : ℝ} (hM : ∀ m : ℕ, 1 ≤ m → |chiK m g / ((m : ℝ) + 1)| ≤ M) {n : ℕ}
    (hn : 1 ≤ n) (hMn : M ^ 2 < |chiK n g / ((n : ℝ) + 1)|) (T : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
      ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L → ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
        |-Real.log |faceExp L (dens ({()} : Finset Unit) (fun _ => g) k) (loopVar n x μ ν T)| -
          T * (-(k * Real.log |chiK n g / ((n : ℝ) + 1)|))| ≤ η := by
  have e : ∀ m, coef ({()} : Finset Unit) (fun _ => g) m = chiK m g / ((m : ℝ) + 1) := fun m => by simp [coef]
  obtain ⟨k₀, h4, h⟩ := step_tension (s := ({()} : Finset Unit)) (u := fun _ => g) ⟨(), by simp⟩ (Real.sqrt_pos.2 (sub_pos.2 hg))
    (fun _ _ => by rw [Real.sq_sqrt (sub_pos.2 hg).le]; linarith) (M := M) (fun m hm => by rw [e]; exact hM m hm) hn
    (by rwa [e]) T hη
  refine ⟨k₀, h4, fun k hk L _ hL hT x μ ν hμν => ?_⟩
  have := (h k hk L hL hT x μ ν hμν).2
  rwa [e] at this

/-! ## There is always a dominant spin -/

/-- If every coefficient off spin zero vanished, the mean over the points of a polynomial in the trace would be its Haar mean. -/
theorem mean_poly (hs : s.Nonempty) (h0 : ∀ m, 1 ≤ m → coef s u m = 0) (q : Polynomial ℝ) :
    ∑ x ∈ s, q.eval (halfReTr (u x)) = s.card * ∫ Z, q.eval (halfReTr Z) ∂sunHaar 2 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  let P : (SUN 2 → ℝ) → Prop := fun f => Continuous f ∧ ∑ x ∈ s, f (u x) = s.card * ∫ Z, f Z ∂sunHaar 2
  have Padd : ∀ {f g : SUN 2 → ℝ}, P f → P g → P (fun U => f U + g U) := fun {f g} hf hg => by
    refine ⟨hf.1.add hg.1, ?_⟩
    have e : ∫ Z, (f Z + g Z) ∂sunHaar 2 = ∫ Z, f Z ∂sunHaar 2 + ∫ Z, g Z ∂sunHaar 2 :=
      integral_add (integrable_sunHaar hf.1) (integrable_sunHaar hg.1)
    rw [Finset.sum_add_distrib, e, hf.2, hg.2]; ring
  have Psm : ∀ (c : ℝ) {f : SUN 2 → ℝ}, P f → P (fun U => c * f U) := fun c {f} hf => by
    refine ⟨continuous_const.mul hf.1, ?_⟩
    rw [← Finset.mul_sum, integral_const_mul, hf.2]; ring
  have P0 : ∀ l, P (chiK l) := fun l => by
    refine ⟨continuous_chiK l, ?_⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [chiK_zero]
    · have h1 := char_orthonormal openSU2CharacterStatements l 0
      simp only [chiK_zero, mul_one] at h1
      rw [if_neg (by omega)] at h1
      have h2 := h0 l hl
      rw [coef, div_eq_zero_iff] at h2
      rw [h1, mul_zero]
      exact h2.resolve_right (mul_ne_zero hc (by positivity))
  have key : ∀ n l : ℕ, P fun U => halfReTr U ^ n * chiK l U := by
    intro n
    induction n with
    | zero => intro l; simpa using P0 l
    | succ n ih =>
      intro l
      rcases l with _ | l
      · have := Psm (1 / 2) (ih 1)
        convert this using 2 with U
        rw [← two_halfReTr_mul_chiK_zero U]; ring
      · have := Psm (1 / 2) (Padd (ih (l + 2)) (ih l))
        convert this using 2 with U
        linear_combination (1 / 2 * halfReTr U ^ n) * two_halfReTr_mul_chiK l U
  have hp : P fun U => q.eval (halfReTr U) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa using Padd hp hq
    | monomial n a => simpa [chiK_zero] using Psm a (key n 0)
  exact hp.2

/-- **Some coefficient off spin zero is not zero**: a finite set of non-central points is not Haar measure on characters. -/
theorem exists_coef_ne_zero (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) :
    ∃ m, 1 ≤ m ∧ coef s u m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let q : Polynomial ℝ := ∏ x ∈ s, (Polynomial.X - Polynomial.C (halfReTr (u x))) ^ 2
  have hq : ∀ a : ℝ, q.eval a = ∏ x ∈ s, (a - halfReTr (u x)) ^ 2 := fun a => by simp [q, Polynomial.eval_prod]
  have h1 := mean_poly hs hcon q
  have h2 : ∑ x ∈ s, q.eval (halfReTr (u x)) = 0 := Finset.sum_eq_zero fun x hx => by
    rw [hq]; exact Finset.prod_eq_zero hx (by simp)
  have hone : halfReTr (1 : SUN 2) = 1 := by simp [halfReTr]
  have h3 : 0 < ∫ Z, q.eval (halfReTr Z) ∂sunHaar 2 :=
    (q.continuous.comp continuous_halfReTr).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun Z => by simp only [Function.comp_apply, hq]; positivity) (x := 1) (by
        simp only [hq, hone]
        refine Finset.prod_ne_zero_iff.2 fun x hx => pow_ne_zero 2 fun e => ?_
        have := h x hx
        rw [← sub_eq_zero.1 e] at this
        nlinarith [pow_pos hσ 2])
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [h2] at h1
  exact (mul_pos hc h3).ne h1

/-- **There is a dominant spin**: some `n ≥ 1` with `c_n ≠ 0` and `|c_m| ≤ |c_n|` for every `m ≥ 1`. Then `|c_n|² < |c_n|`, so the
theorems above hold with `M = |c_n|`. -/
theorem exists_dominant (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) :
    ∃ n, 1 ≤ n ∧ coef s u n ≠ 0 ∧ (∀ m, 1 ≤ m → |coef s u m| ≤ |coef s u n|) ∧ |coef s u n| ^ 2 < |coef s u n| := by
  obtain ⟨m₀, hm₀, hne⟩ := exists_coef_ne_zero hs hσ h
  have ha := abs_pos.2 hne
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (σ * |coef s u m₀|))
  have hmem : m₀ ∈ Finset.Icc 1 (max N m₀) := Finset.mem_Icc.2 ⟨hm₀, le_max_right _ _⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (max N m₀)) (fun m => |coef s u m|) ⟨m₀, hmem⟩
  have hn1 := (Finset.mem_Icc.1 hn).1
  have h0 := hmax m₀ hmem
  have hpos := ha.trans_le h0
  refine ⟨n, hn1, abs_pos.1 hpos, fun m hm => ?_, ?_⟩
  · by_cases hmN : m ≤ max N m₀
    · exact hmax m (Finset.mem_Icc.2 ⟨hm, hmN⟩)
    · refine le_trans ((abs_coef_le_inv hs hσ h m).trans ?_) h0
      have h1 : (N : ℝ) ≤ m := by exact_mod_cast (le_max_left N m₀).trans (not_le.1 hmN).le
      rw [div_lt_iff₀ (by positivity)] at hN
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hσ ha]
  · have h1 := (abs_coef_le_gap hs hσ h hn1).trans_lt (gapR_lt_one hσ)
    nlinarith

/-! ## Half-integer spin -/

theorem weight_negOne_pow {f : SUN 2 → ℝ} (hf : ∀ U, f (negOne * U) = f U) (e : ℕ) (U : SUN 2) : f (negOne ^ e * U) = f U := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, hf, ih]

/-- **A weight that does not see the centre gives no loop of half-integer spin**, exactly, at every length `1 ≤ T ≤ L`. -/
theorem loop_odd_zero {f : SUN 2 → ℝ} (hf : Continuous f) (hz : ∀ U, f (negOne * U) = f U) {n : ℕ} (hn : Odd n) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {T : ℕ} (hT1 : 1 ≤ T) (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    faceExp L f (loopVar n x μ ν T) = 0 := by
  set l := bL x μ 0 with hl
  let F : LatticeConfig 2 L → ℝ := fun U => loopVar n x μ ν T U * ∏ p, f (hol U p)
  have crow : ∀ (m : ℕ → Link L) (j : ℕ), Continuous (Strip.row m j) := Strip.continuous_row
  have hF : Continuous F := by
    refine Continuous.mul (((continuous_chiK n).comp ?_).div_const _) (continuous_finsetProd _ fun p _ => hf.comp (continuous_face p))
    exact (((crow _ T).mul (continuous_lk _)).mul (crow _ T).inv).mul (continuous_lk _).inv
  have h1 := integral_mulLink l hF negOne
  have e1 : ∀ U, F (setLink U l (negOne * U l.1 l.2)) = -F U := fun U => by
    have hb : ∀ j, 0 < j → j < L → bL x μ j ≠ l := fun j h0 hj e => by
      have := st_inj (x := x) (μ := μ) hj (h0.trans hj) (congrFun (Prod.ext_iff.1 e).1 μ)
      omega
    have ht : ∀ j, tL x μ ν j ≠ l := fun j e => by
      have h2 := congrFun (Prod.ext_iff.1 e).1 ν
      simp only [bL, tL, hl] at h2
      rw [shift_self, st_apply_ne hμν.symm, st_apply_ne hμν.symm] at h2
      exact one_ne hL (by simpa using h2)
    have he : ∀ j, eL x μ ν j ≠ l := fun j e => hμν (Prod.ext_iff.1 e).2.symm
    have r1 : ∀ j, j + 1 ≤ L → Strip.row (bL x μ) (j + 1) (setLink U l (negOne * U l.1 l.2)) = negOne * Strip.row (bL x μ) (j + 1) U := by
      intro j
      induction j with
      | zero => intro _; simp only [Strip.row, one_mul]; exact lk_set l U _
      | succ j ih =>
        intro hj
        rw [Strip.row, ih (by omega), free_lk (hb (j + 1) (Nat.succ_pos j) (by omega)) U _, mul_assoc]; rfl
    have r2 : Strip.row (tL x μ ν) T (setLink U l (negOne * U l.1 l.2)) = Strip.row (tL x μ ν) T U :=
      Strip.free_row (fun i _ => ht i) U _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hT1
    have e2 : loopHol (setLink U l (negOne * U l.1 l.2)) x μ ν (j + 1) = negOne ^ 1 * loopHol U x μ ν (j + 1) := by
      rw [loopHol, r1 j hT, r2, free_lk (he _) U _, free_lk (he _) U _, loopHol, pow_one]; simp only [mul_assoc]
    show loopVar n x μ ν (j + 1) _ * ∏ p, f (hol _ p) = -(loopVar n x μ ν (j + 1) U * ∏ p, f (hol U p))
    have e3 : ∏ p, f (hol (setLink U l (negOne * U l.1 l.2)) p) = ∏ p, f (hol U p) :=
      Finset.prod_congr rfl fun p _ => by rw [hol_flip, weight_negOne_pow hz]
    rw [e3, loopVar, loopVar, e2, chiK_negOne_pow_mul, mul_one, hn.neg_one_pow]
    ring
  simp only [e1, integral_neg] at h1
  have h2 : ∫ U, F U ∂latticeHaar 2 L = 0 := by linarith
  rw [faceExp]
  exact div_eq_zero_iff.2 (Or.inl h2)

/-- The density does not see the centre when the odd coefficients vanish. -/
theorem dens_negOne (h : ∀ m, Odd m → coef s u m = 0) {k : ℕ} (hk : 4 ≤ k) (U : SUN 2) : dens s u k (negOne * U) = dens s u k U := by
  unfold dens
  refine tsum_congr fun m => ?_
  rcases Nat.even_or_odd m with hm | hm
  · have := chiK_negOne_pow_mul m 1 U
    rw [pow_one] at this
    rw [this, mul_one, hm.neg_one_pow, one_mul]
  · rw [h m hm, zero_pow (by omega)]; simp

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.step_loop
#print axioms RH.HurwitzGauge.step_loop_ratio
#print axioms RH.HurwitzGauge.step_tension
#print axioms RH.HurwitzGauge.step_tension_lower
#print axioms RH.HurwitzGauge.one_point_tension
#print axioms RH.HurwitzGauge.exists_dominant
#print axioms RH.HurwitzGauge.loop_odd_zero
