import Vendor.Whole.Dec29.ThroatNodes.ThroatGap
import Vendor.Whole.Dec29.GapStrip.Time
import Vendor.P2M.Definitions.Def_SpherePacking

/-!
# ThroatLadder: the poles of the throat's density, and the throat in GapStrip's strip form

Tom 2026-12-29: "Prove the ladder. Poles of G at i(n/2 + 2k), holomorphic between them, and the throat in GapStrip's Strip form".

`ThroatGap` proved the first pole of the density `G(z) = Γ(n/4 + iz/2) Γ(n/4 − iz/2)` (`Gc`) and its strip `|Im z| < n/2`. Here, at every rank
`n ≥ 1`:

* **The ladder.** `ladder n k = i(n/2 + 2k)`. **`Gc_pole_ladder`**: `|G(z)| → ∞` at every `ladder n k`, and at every `−ladder n k`
  (`Gc_pole_ladder_neg`, since `G` is even, `Gc_even`). **`Gc_residue`**: the pole is simple, `(z − ladder n k) G(z) → −2i (−1)ᵏ Γ(n/2 + k)/k!`. Both from
  the tree's residue of `Γ` at `−k`, `CohnElkies.complexGamma_residue_neg_nat`, through `n/4 + iz/2 + k = (i/2)(z − ladder n k)`.
* **Holomorphic between them.** **`Gc_holo_off`**: `G` is holomorphic at every point off the two ladders; **`Gc_holo_band`**: in particular on each band
  `n/2 + 2k < Im z < n/2 + 2k + 2` between two poles.
* **GapStrip's strip form.** `StripOf Z δ` is GapStrip's `Strip` with the box partition functions replaced by any sequence `Z`; for the boxes it is
  `Strip` itself (**`strip_eq_stripOf`**, by `Iff.rfl`). **`stripOf_iff`**: if `Z(m) = λᵐ + R(m)` with `c μᵐ ≤ |R(m)| ≤ K μᵐ`, `0 < μ < λ`, `c > 0`, then
  `StripOf Z δ ↔ δ ≤ log(λ/μ)`: the strip is exactly the distance from the leading pole to the next. One way builds the continuation as GapStrip's
  `extend` does; the other is GapStrip's Cauchy bound `RH.GapStrip.coeff_bound`, which also forces the vacuum value to be `λ`.
* **The throat, two readings.** `thZ n m = cosh(m)^{−n/2}/2^{n/2}`, the throat at length `m` normalised so that its leading level has weight `1`, as
  GapStrip's vacuum has. **`throat_strip_iff`**: `StripOf (thZ n) δ ↔ δ ≤ 2`: read as a partition function, with its own leading level `e^{−n/2}` as
  the vacuum, the throat's strip is `2` at every rank. **`connected_strip_iff`**: `StripOf (1 + thZ n) δ ↔ δ ≤ n/2`: read as the connected part above
  a vacuum of value `1`, it is `n/2`. **`strip_widths`**: the two widths are the first pole of `G` and the distance between its first two poles.

**What it teaches.** The two widths are the two rungs of one ladder. The density's poles are the levels `n/2 + 2k` of the throat, which are the
levels of the `n`-dimensional oscillator on its rotation-invariant states; the throat's gap above the vacuum is the lowest of them and grows by `½`
per dimension, and the spacing above it is `2` in every dimension, because the poles of `Γ` are one apart.

**What it does not say.** The generating function's further poles `e^{n/2 + 2k}`, `k ≥ 2`, are not proved, nor is the contour shift that would
expand the throat over the residues. The widths are exact; the level expansion beyond the first two levels is not used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology Metric

variable {n : ℕ}

/-! ## 1. The poles of `Γ` -/

/-- **`|Γ(w)| → ∞` at every `−k`**, from the tree's residue of `Γ` there. -/
theorem norm_Gamma_tendsto_neg_nat (k : ℕ) : Tendsto (fun w : ℂ => ‖Complex.Gamma w‖) (𝓝[≠] (-(k : ℂ))) atTop := by
  have hres := (CohnElkies.complexGamma_residue_neg_nat k).norm
  have hpos : 0 < ‖((-1 : ℂ) ^ k) / (k.factorial : ℂ)‖ := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
  have hsh : Tendsto (fun w : ℂ => w + (k : ℂ)) (𝓝[≠] (-(k : ℂ))) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => w + (k : ℂ)) (𝓝 (-(k : ℂ))) (𝓝 (-(k : ℂ) + k)) := (continuous_add_const _).tendsto _
      rw [neg_add_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h0
      apply hw
      have h0' : w + (k : ℂ) = 0 := h0
      rw [Set.mem_singleton_iff]
      linear_combination h0'
  have hinv : Tendsto (fun w : ℂ => ‖w + (k : ℂ)‖⁻¹) (𝓝[≠] (-(k : ℂ))) atTop :=
    (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero).comp hsh
  refine (hinv.atTop_mul_pos hpos hres).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w + (k : ℂ) ≠ 0 := fun h => hw (by rw [Set.mem_singleton_iff]; linear_combination h)
  show ‖w + (k : ℂ)‖⁻¹ * ‖(w + (k : ℂ)) * Complex.Gamma w‖ = ‖Complex.Gamma w‖
  rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0), one_mul]

/-! ## 2. The ladder of `G` -/

/-- The `k`-th pole of `G` in the upper half-plane: `i(n/2 + 2k)`. -/
def ladder (n k : ℕ) : ℂ := Complex.I * ((((n : ℝ) / 2 + 2 * k : ℝ)) : ℂ)

theorem ladder_im (n k : ℕ) : (ladder n k).im = (n : ℝ) / 2 + 2 * k := by simp [ladder]

theorem plus_at_ladder (n k : ℕ) : (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * ladder n k / 2 = -(k : ℂ) := by
  simp only [ladder]; push_cast
  linear_combination (((n : ℂ) / 2 + 2 * k) / 2) * Complex.I_sq

theorem minus_at_ladder (n k : ℕ) : (((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * ladder n k / 2 = (((n : ℝ) / 2 + k : ℝ) : ℂ) := by
  simp only [ladder]; push_cast
  linear_combination (-((n : ℂ) / 2 + 2 * k) / 2) * Complex.I_sq

theorem eq_ladder_of_plus {z : ℂ} {m : ℕ} (h : (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2 = -(m : ℂ)) : z = ladder n m := by
  simp only [ladder]; push_cast at h ⊢
  linear_combination (-2 * Complex.I) * h + z * Complex.I_sq

theorem eq_neg_ladder_of_minus {z : ℂ} {m : ℕ} (h : (((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2 = -(m : ℂ)) : z = -ladder n m := by
  simp only [ladder]; push_cast at h ⊢
  linear_combination (2 * Complex.I) * h + z * Complex.I_sq

/-- `G` is even. -/
theorem Gc_even (n : ℕ) (z : ℂ) : Gc n (-z) = Gc n z := by
  unfold Gc
  rw [mul_comm]
  congr 2 <;> ring

theorem Gamma_at_half_pos (hn : 1 ≤ n) (k : ℕ) : 0 < ((((n : ℝ) / 2 + k : ℝ)) : ℂ).re := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Complex.ofReal_re]; positivity

theorem tendsto_plus_ladder (k : ℕ) :
    Tendsto (fun z : ℂ => (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2) (𝓝[≠] (ladder n k)) (𝓝[≠] (-(k : ℂ))) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous fun z : ℂ => (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2 := by fun_prop
    have := hc.tendsto (ladder n k)
    rw [plus_at_ladder] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    intro h0
    exact hz (eq_ladder_of_plus h0)

theorem tendsto_Gamma_minus_ladder (hn : 1 ≤ n) (k : ℕ) :
    Tendsto (fun z : ℂ => Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2)) (𝓝[≠] (ladder n k))
      (𝓝 (Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ))) := by
  have hc : ContinuousAt Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ) :=
    (Complex.differentiableAt_Gamma _ (Gamma_avoid (Gamma_at_half_pos hn k))).continuousAt
  have hv : Continuous fun z : ℂ => (((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2 := by fun_prop
  have h := hv.tendsto (ladder n k)
  rw [minus_at_ladder] at h
  exact (hc.tendsto.comp h).mono_left nhdsWithin_le_nhds

/-- **`|G(z)| → ∞` at every rung `i(n/2 + 2k)` of the ladder.** -/
theorem Gc_pole_ladder (hn : 1 ≤ n) (k : ℕ) : Tendsto (fun z => ‖Gc n z‖) (𝓝[≠] (ladder n k)) atTop := by
  have hpos : 0 < ‖Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ)‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (Gamma_at_half_pos hn k))
  have h := ((norm_Gamma_tendsto_neg_nat k).comp (tendsto_plus_ladder k)).atTop_mul_pos hpos (tendsto_Gamma_minus_ladder hn k).norm
  refine h.congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Gc, norm_mul]

/-- **The pole at `i(n/2 + 2k)` is simple**, with residue `−2i (−1)ᵏ Γ(n/2 + k)/k!`. -/
theorem Gc_residue (hn : 1 ≤ n) (k : ℕ) :
    Tendsto (fun z => (z - ladder n k) * Gc n z) (𝓝[≠] (ladder n k))
      (𝓝 (-2 * Complex.I * (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ))) := by
  have h1 := (CohnElkies.complexGamma_residue_neg_nat k).comp (tendsto_plus_ladder (n := n) k)
  have h2 := (h1.const_mul (-2 * Complex.I)).mul (tendsto_Gamma_minus_ladder hn k)
  refine h2.congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Gc, ladder]
  push_cast
  linear_combination (-(Complex.Gamma ((n : ℂ) / 4 + Complex.I * z / 2) * Complex.Gamma ((n : ℂ) / 4 - Complex.I * z / 2)) * z) * Complex.I_sq

/-- **And at every `−i(n/2 + 2k)`**, since `G` is even. -/
theorem Gc_pole_ladder_neg (hn : 1 ≤ n) (k : ℕ) : Tendsto (fun z => ‖Gc n z‖) (𝓝[≠] (-ladder n k)) atTop := by
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝[≠] (-ladder n k)) (𝓝[≠] (ladder n k)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (continuous_neg (G := ℂ)).tendsto (-ladder n k)
      rw [neg_neg] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h0
      apply hz
      rw [Set.mem_singleton_iff] at h0 ⊢
      rw [← h0, neg_neg]
  refine ((Gc_pole_ladder hn k).comp hneg).congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Gc_even]

/-- **`G` is holomorphic at every point off the two ladders.** -/
theorem Gc_differentiableAt_off {z : ℂ} (h : ∀ k : ℕ, z ≠ ladder n k ∧ z ≠ -ladder n k) : DifferentiableAt ℂ (Gc n) z := by
  have d1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2)) z :=
    (Complex.differentiableAt_Gamma _ fun m hm => (h m).1 (eq_ladder_of_plus hm)).comp z (by fun_prop)
  have d2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2)) z :=
    (Complex.differentiableAt_Gamma _ fun m hm => (h m).2 (eq_neg_ladder_of_minus hm)).comp z (by fun_prop)
  exact d1.mul d2

theorem Gc_holo_off (n : ℕ) : DifferentiableOn ℂ (Gc n) {z : ℂ | ∀ k : ℕ, z ≠ ladder n k ∧ z ≠ -ladder n k} :=
  fun _ hz => (Gc_differentiableAt_off hz).differentiableWithinAt

/-- **Holomorphic between two rungs**: on the band `n/2 + 2k < Im z < n/2 + 2k + 2`. -/
theorem Gc_holo_band (n k : ℕ) : DifferentiableOn ℂ (Gc n) {z : ℂ | (n : ℝ) / 2 + 2 * k < z.im ∧ z.im < (n : ℝ) / 2 + 2 * k + 2} := by
  refine (Gc_holo_off n).mono fun z hz => ?_
  obtain ⟨h1, h2⟩ := hz
  intro m
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [he, ladder_im] at h1 h2
    have a1 : (k : ℝ) < m := by linarith
    have a2 : (m : ℝ) < k + 1 := by linarith
    have b1 : k < m := by exact_mod_cast a1
    have b2 : m < k + 1 := by exact_mod_cast a2
    omega
  · rw [he, Complex.neg_im, ladder_im] at h1
    have : (0 : ℝ) ≤ (n : ℝ) / 2 + 2 * k := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) / 2 + 2 * m := by positivity
    linarith

/-! ## 3. GapStrip's strip form, for any sequence -/

/-- **GapStrip's `Strip`, for a sequence `Z`**: past the vacuum's term `Σ (λz)ᵐ`, the series `Σ_{m ≥ 2} Z(m) zᵐ` continues to a function holomorphic on
`|z| < e^δ/λ`. -/
def StripOf (Z : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (Real.exp δ / lam)) ∧
    ∀ z : ℂ, ‖z‖ < 1 / lam → HasSum (fun m : ℕ => (Z (m + 2) : ℂ) * z ^ (m + 2)) (RH.GapStrip.vac lam z + F z)

/-- **For the box partition functions, `StripOf` is GapStrip's `Strip`.** -/
theorem strip_eq_stripOf (N : ℕ) (β : ℝ) (L : ℕ) (δ : ℝ) :
    RH.GapStrip.Strip N β L δ ↔ StripOf (fun m => RH.OneBox.boxZ N β m L L L) δ := Iff.rfl

section general

variable {Z R : ℕ → ℝ} {lam μ c K : ℝ}

/-- The continuation, as GapStrip's `extend` builds it. -/
theorem stripOf_of_le (hlam : 0 < lam) (hμ : 0 < μ) (hμl : μ < lam) (hZ : ∀ m, Z m = lam ^ m + R m) (hhi : ∀ m, |R m| ≤ K * μ ^ m)
    {δ : ℝ} (hδ : Real.exp δ / lam ≤ 1 / μ) : StripOf Z δ := by
  have hK : 0 ≤ K := by
    have := hhi 0
    rw [pow_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  set F : ℕ → ℂ → ℂ := fun m z => ((R (m + 2) : ℝ) : ℂ) * z ^ (m + 2) with hF
  have bound : ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ m z, ‖z‖ ≤ ρ → ‖F m z‖ ≤ (μ * ρ) ^ m * (K * μ ^ 2 * ρ ^ 2) := fun {ρ} hρ m z hz => by
    rw [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |R (m + 2)| * ‖z‖ ^ (m + 2) ≤ K * μ ^ (m + 2) * ρ ^ (m + 2) :=
          mul_le_mul (hhi _) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) (by positivity)
      _ = (μ * ρ) ^ m * (K * μ ^ 2 * ρ ^ 2) := by ring
  have sm : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 / μ → Summable fun m : ℕ => (μ * ρ) ^ m * (K * μ ^ 2 * ρ ^ 2) := fun hρ h => by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_right _
    rwa [lt_div_iff₀ hμ, mul_comm] at h
  refine ⟨lam, hlam, fun z => ∑' m, F m z, fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : ‖z‖ < 1 / μ := (mem_ball_zero_iff.1 hz).trans_le hδ
    obtain ⟨ρ, h1, h2⟩ := exists_between hz'
    have hρ : 0 ≤ ρ := (norm_nonneg z).trans h1.le
    have := Complex.differentiableOn_tsum_of_summable_norm (F := F) (sm hρ h2)
      (fun m => ((differentiable_id.pow (m + 2)).const_mul _).differentiableOn) (isOpen_ball (x := (0 : ℂ)) (ε := ρ))
      fun m w hw => bound hρ m w (mem_ball_zero_iff.1 hw).le
    exact (this.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).differentiableWithinAt
  · have hz' : ‖z‖ < 1 / μ := hz.trans (one_div_lt_one_div_of_lt hμ hμl)
    have e := (Summable.of_norm_bounded (sm (norm_nonneg z) hz') fun m => bound (norm_nonneg z) m z le_rfl).hasSum
    refine ((RH.GapStrip.hasSum_vac hlam hz).add e).congr_fun fun m => ?_
    rw [hF, hZ]; push_cast; ring

/-- No wider strip, by GapStrip's Cauchy bound; it also forces the vacuum value to be `λ`. -/
theorem le_of_stripOf (hlam : 0 < lam) (hμ : 0 < μ) (hμl : μ < lam) (hc : 0 < c) (hZ : ∀ m, Z m = lam ^ m + R m)
    (hhi : ∀ m, |R m| ≤ K * μ ^ m) (hlo : ∀ m, c * μ ^ m ≤ |R m|) {δ : ℝ} (hs : StripOf Z δ) : δ ≤ Real.log (lam / μ) := by
  have hq : 1 < lam / μ := (one_lt_div hμ).2 hμl
  rcases le_or_gt δ 0 with hδ | hδ
  · exact hδ.trans (Real.log_pos hq).le
  obtain ⟨lam', hl, F, hF, h⟩ := hs
  set a : ℕ → ℂ := fun m => if m < 2 then 0 else ((Z m - lam' ^ m : ℝ) : ℂ) with ha
  have h' : ∀ z : ℂ, ‖z‖ < 1 / lam' → HasSum (fun m => a m * z ^ m) (F z) := fun z hz => by
    have e := (h z hz).sub (RH.GapStrip.hasSum_vac hl hz)
    rw [add_sub_cancel_left] at e
    have e2 := (hasSum_nat_add_iff (f := fun m => a m * z ^ m) 2).1 (e.congr_fun fun m => by
      simp only [ha, show ¬ m + 2 < 2 by omega, if_false]; push_cast; ring)
    simpa [ha, Finset.sum_range_succ] using e2
  have cb : ∀ ρ, 0 < ρ → ρ < Real.exp δ / lam' → ∃ M : ℝ, ∀ m, 2 ≤ m → |Z m - lam' ^ m| * ρ ^ m ≤ M := fun ρ r0 r1 => by
    obtain ⟨M, hM⟩ := RH.GapStrip.coeff_bound (one_div_pos.2 hl) hF h' r0 r1
    refine ⟨M, fun m hm => ?_⟩
    have := hM m
    simp only [ha, show ¬ m < 2 by omega, if_false, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hR : 1 / lam' < Real.exp δ / lam' := by gcongr; exact Real.one_lt_exp_iff.2 hδ
  obtain ⟨ρ₁, a1, a2⟩ := exists_between hR
  have ρ0 : 0 < ρ₁ := (one_div_pos.2 hl).trans a1
  obtain ⟨M, hM⟩ := cb ρ₁ ρ0 a2
  have hlρ : 1 < lam' * ρ₁ := by rwa [div_lt_iff₀' hl] at a1
  have lim : Tendsto (fun m => Z m / lam' ^ m) atTop (𝓝 1) := by
    have t1 : Tendsto (fun m : ℕ => M * (1 / (lam' * ρ₁)) ^ m) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / (lam' * ρ₁)) (by positivity) ((div_lt_one (by positivity)).2 hlρ)).const_mul M
      rwa [mul_zero] at this
    have t2 : Tendsto (fun m => Z m / lam' ^ m - 1) atTop (𝓝 0) := squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop 2] with m hm
      have e : Z m / lam' ^ m - 1 = (Z m - lam' ^ m) * ρ₁ ^ m * (1 / (lam' * ρ₁)) ^ m := by
        rw [one_div, inv_pow, mul_pow]; field_simp
      rw [e, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ ρ₁ ^ m by positivity),
        Real.norm_of_nonneg (show 0 ≤ (1 / (lam' * ρ₁)) ^ m by positivity)]
      exact mul_le_mul_of_nonneg_right (hM m hm) (by positivity)) t1
    simpa using t2.add_const 1
  have lim2 : Tendsto (fun m => Z m / lam ^ m) atTop (𝓝 1) := by
    have t : Tendsto (fun m : ℕ => K * (μ / lam) ^ m) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := μ / lam) (by positivity) ((div_lt_one hlam).2 hμl)).const_mul K
      rwa [mul_zero] at this
    have t2 : Tendsto (fun m => Z m / lam ^ m - 1) atTop (𝓝 0) := squeeze_zero_norm (fun m => by
      have hl0 : (0 : ℝ) < lam ^ m := by positivity
      rw [hZ, add_div, div_self hl0.ne', add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hl0, div_pow]
      calc |R m| / lam ^ m ≤ K * μ ^ m / lam ^ m := div_le_div_of_nonneg_right (hhi m) hl0.le
        _ = K * (μ ^ m / lam ^ m) := by ring) t
    simpa using t2.add_const 1
  have top : lam' = lam := by
    have hq' : Tendsto (fun m : ℕ => (lam / lam') ^ m) atTop (𝓝 1) := by
      have := lim.div lim2 one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [lim2.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with m hm
      have hZm : Z m ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hm
        exact lt_irrefl 0 hm
      show Z m / lam' ^ m / (Z m / lam ^ m) = (lam / lam') ^ m
      rw [div_pow]
      field_simp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hl).2 hlt)) 1 hq'
    · exact zero_ne_one (tendsto_nhds_unique (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hl).2 hgt)) hq')
  rw [top] at cb
  have key : ∀ ρ, 0 < ρ → ρ < Real.exp δ / lam → μ * ρ ≤ 1 := fun ρ r0 r1 => by
    obtain ⟨M, hM⟩ := cb ρ r0 r1
    by_contra hcon
    push Not at hcon
    obtain ⟨m, h1, h2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hcon).eventually (eventually_gt_atTop (M / c))).and (eventually_ge_atTop 2)).exists
    have h3 := hM m h2
    rw [hZ, add_sub_cancel_left] at h3
    have h4 : c * (μ * ρ) ^ m ≤ M := by
      rw [mul_pow, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hlo m) (by positivity)).trans h3
    rw [div_lt_iff₀ hc] at h1
    linarith
  have hle : Real.exp δ / lam ≤ 1 / μ := le_of_forall_lt_imp_le_of_dense fun ρ hρ => by
    rcases le_or_gt ρ 0 with h | h
    · exact h.trans (by positivity)
    · rw [le_div_iff₀ hμ, mul_comm]; exact key ρ h hρ
  rw [div_le_div_iff₀ hlam hμ, one_mul] at hle
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hμ]
  exact hle

/-- **The strip is exactly the distance from the leading pole to the next**: `StripOf Z δ ↔ δ ≤ log(λ/μ)`. -/
theorem stripOf_iff (hlam : 0 < lam) (hμ : 0 < μ) (hμl : μ < lam) (hc : 0 < c) (hZ : ∀ m, Z m = lam ^ m + R m)
    (hhi : ∀ m, |R m| ≤ K * μ ^ m) (hlo : ∀ m, c * μ ^ m ≤ |R m|) (δ : ℝ) : StripOf Z δ ↔ δ ≤ Real.log (lam / μ) := by
  refine ⟨le_of_stripOf hlam hμ hμl hc hZ hhi hlo, fun hδ => stripOf_of_le hlam hμ hμl hZ hhi ?_⟩
  have h1 : Real.exp δ ≤ lam / μ := by
    rw [← Real.exp_log (show 0 < lam / μ by positivity)]
    exact Real.exp_le_exp.2 hδ
  calc Real.exp δ / lam ≤ (lam / μ) / lam := div_le_div_of_nonneg_right h1 hlam.le
    _ = 1 / μ := by field_simp

end general

/-! ## 4. The throat in GapStrip's form -/

/-- The throat at length `m`, normalised so that its leading level has weight `1`: `cosh(m)^{−n/2}/2^{n/2}`. -/
def thZ (n m : ℕ) : ℝ := Real.cosh m ^ (-((n : ℝ) / 2)) / 2 ^ ((n : ℝ) / 2)

theorem cosh_nat_eq (m : ℕ) : Real.cosh m = Real.exp m * (1 + Real.exp (-2 * m)) / 2 := by
  rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
  ring_nf

/-- `thZ n m = e^{−nm/2} (1 + e^{−2m})^{−n/2}`. -/
theorem thZ_eq (n m : ℕ) : thZ n m = Real.exp (-((n : ℝ) / 2)) ^ m * (1 + Real.exp (-2 * m)) ^ (-((n : ℝ) / 2)) := by
  have hu : 0 < 1 + Real.exp (-2 * m) := by positivity
  unfold thZ
  rw [cosh_nat_eq, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (Real.exp_pos _).le hu.le, ← Real.exp_mul,
    ← Real.exp_nat_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (0 : ℝ) < 2 ^ ((n : ℝ) / 2) := by positivity
  field_simp

/-- The four bounds on `y = (1 + u)^{−a}`, `0 ≤ u ≤ 1`. -/
theorem rpow_bounds {a u : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 : ℝ) ^ (-a) ≤ (1 + u) ^ (-a) ∧ (1 + u) ^ (-a) ≤ 1 ∧ 1 - (1 + u) ^ (-a) ≤ a * u ∧ a / (2 * (1 + a)) * u ≤ 1 - (1 + u) ^ (-a) := by
  have h1u : 0 < 1 + u := by linarith
  have hl0 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlu : Real.log (1 + u) ≤ u := by have := Real.log_le_sub_one_of_pos h1u; linarith
  have hl2 : Real.log (1 + u) ≤ Real.log 2 := Real.log_le_log h1u (by linarith)
  have hlo : u / 2 ≤ Real.log (1 + u) := by
    have := Real.one_sub_inv_le_log_of_pos h1u
    have e : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    rw [e] at this
    refine le_trans ?_ this
    rw [div_le_div_iff₀ (by norm_num) h1u]
    nlinarith
  have hy : (1 + u) ^ (-a) = Real.exp (-(a * Real.log (1 + u))) := by
    rw [Real.rpow_def_of_pos h1u]; ring_nf
  have h2 : (2 : ℝ) ^ (-a) = Real.exp (-(a * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  set t := a * Real.log (1 + u) with ht
  have t0 : 0 ≤ t := mul_nonneg ha.le hl0
  have tu : t ≤ a * u := mul_le_mul_of_nonneg_left hlu ha.le
  have ta : t ≤ a := tu.trans (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy, h2]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [hy]
    exact Real.exp_le_one_iff.2 (by linarith)
  · rw [hy]
    have := Real.add_one_le_exp (-t)
    linarith
  · rw [hy]
    have he : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    have hy1 : Real.exp (-t) ≤ 1 / (1 + t) := by
      rw [hexp, one_div]
      exact inv_anti₀ (by linarith) he
    have hstep : 1 / (1 + t) ≤ 1 - t / (1 + a) := by
      rw [div_le_iff₀ (by linarith)]
      have : t / (1 + a) * (1 + t) ≤ t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have hfin : a / (2 * (1 + a)) * u ≤ t / (1 + a) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by linarith)]
      have : a * u / 2 ≤ t := by rw [ht]; nlinarith
      nlinarith
    linarith

theorem exp_neg_two_mul_le_one (m : ℕ) : Real.exp (-2 * m) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)

theorem exp_pow_split (a : ℝ) (m : ℕ) : Real.exp (-a - 2) ^ m = Real.exp (-a) ^ m * Real.exp (-2 * m) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

/-- **Read as a partition function, the throat's strip is `2`, at every rank**: with its own leading level `e^{−n/2}` as the vacuum, past it the
series continues exactly to `|z| < e^{n/2 + 2}`. -/
theorem throat_strip_iff (hn : 1 ≤ n) (δ : ℝ) : StripOf (thZ n) δ ↔ δ ≤ 2 := by
  set a : ℝ := (n : ℝ) / 2 with ha
  have ha0 : 0 < a := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                         rw [ha]; linarith
  have hc : 0 < a / (2 * (1 + a)) := by positivity
  have key := stripOf_iff (Z := thZ n) (R := fun m => Real.exp (-a) ^ m * ((1 + Real.exp (-2 * m)) ^ (-a) - 1))
    (lam := Real.exp (-a)) (μ := Real.exp (-a - 2)) (c := a / (2 * (1 + a))) (K := a) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_lt_exp.2 (by linarith)) hc (fun m => by rw [thZ_eq]; ring)
    (fun m => by
      obtain ⟨-, b2, b3, -⟩ := rpow_bounds ha0 (Real.exp_pos (-2 * (m : ℝ))).le (exp_neg_two_mul_le_one m)
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonpos (by linarith), exp_pow_split]
      have : 0 ≤ Real.exp (-a) ^ m := by positivity
      nlinarith)
    (fun m => by
      obtain ⟨-, b2, -, b4⟩ := rpow_bounds ha0 (Real.exp_pos (-2 * (m : ℝ))).le (exp_neg_two_mul_le_one m)
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonpos (by linarith), exp_pow_split]
      have : 0 ≤ Real.exp (-a) ^ m := by positivity
      nlinarith) δ
  rw [key, ← Real.exp_sub, Real.log_exp]
  ring_nf

/-- **Read as the connected part above a vacuum of value `1`, the throat's strip is `n/2`.** -/
theorem connected_strip_iff (hn : 1 ≤ n) (δ : ℝ) : StripOf (fun m => 1 + thZ n m) δ ↔ δ ≤ (n : ℝ) / 2 := by
  set a : ℝ := (n : ℝ) / 2 with ha
  have ha0 : 0 < a := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                         rw [ha]; linarith
  have key := stripOf_iff (Z := fun m => 1 + thZ n m) (R := thZ n) (lam := 1) (μ := Real.exp (-a)) (c := (2 : ℝ) ^ (-a)) (K := 1)
    one_pos (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) (by positivity) (fun m => by rw [one_pow])
    (fun m => by
      obtain ⟨b1, b2, -, -⟩ := rpow_bounds ha0 (Real.exp_pos (-2 * (m : ℝ))).le (exp_neg_two_mul_le_one m)
      rw [thZ_eq, abs_of_nonneg (by positivity)]
      have : 0 ≤ Real.exp (-a) ^ m := by positivity
      nlinarith)
    (fun m => by
      obtain ⟨b1, b2, -, -⟩ := rpow_bounds ha0 (Real.exp_pos (-2 * (m : ℝ))).le (exp_neg_two_mul_le_one m)
      rw [thZ_eq, abs_of_nonneg (by positivity)]
      have : 0 ≤ Real.exp (-a) ^ m := by positivity
      nlinarith) δ
  rw [key, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- **The two widths are the first two rungs of the ladder**: above a vacuum of value `1` the strip is the height of the first pole of `G`; with
the throat's own leading level as the vacuum it is the distance from the first pole of `G` to the second. -/
theorem strip_widths (hn : 1 ≤ n) (δ : ℝ) :
    (StripOf (fun m => 1 + thZ n m) δ ↔ δ ≤ (ladder n 0).im) ∧ (StripOf (thZ n) δ ↔ δ ≤ (ladder n 1).im - (ladder n 0).im) := by
  rw [ladder_im, ladder_im, connected_strip_iff hn, throat_strip_iff hn]
  constructor
  · simp
  · push_cast; ring_nf

/-- **The ladder, assembled**: at every rank `n ≥ 1`, `G` has a simple pole at every `±i(n/2 + 2k)`, is holomorphic everywhere else, and the throat's
strips in GapStrip's form are its first pole and its first spacing. -/
theorem throat_ladder (hn : 1 ≤ n) :
    (∀ k : ℕ, Tendsto (fun z => ‖Gc n z‖) (𝓝[≠] (ladder n k)) atTop) ∧
      (∀ k : ℕ, Tendsto (fun z => ‖Gc n z‖) (𝓝[≠] (-ladder n k)) atTop) ∧
      (∀ k : ℕ, Tendsto (fun z => (z - ladder n k) * Gc n z) (𝓝[≠] (ladder n k))
        (𝓝 (-2 * Complex.I * (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ)))) ∧
      DifferentiableOn ℂ (Gc n) {z : ℂ | ∀ k : ℕ, z ≠ ladder n k ∧ z ≠ -ladder n k} ∧
      (∀ δ : ℝ, StripOf (fun m => 1 + thZ n m) δ ↔ δ ≤ (n : ℝ) / 2) ∧
      (∀ δ : ℝ, StripOf (thZ n) δ ↔ δ ≤ 2) :=
  ⟨Gc_pole_ladder hn, Gc_pole_ladder_neg hn, Gc_residue hn, Gc_holo_off n, connected_strip_iff hn, throat_strip_iff hn⟩

end RH.ThroatNodes
