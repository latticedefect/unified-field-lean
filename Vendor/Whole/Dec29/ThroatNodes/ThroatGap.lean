import Vendor.Whole.Dec29.ThroatNodes.AllRankMoments

/-!
# ThroatGap: the throat's gap is the strip of its spectral density

Tom 2026-12-29: "Gap as a strip". In a field theory the mass gap is the rate at which correlations die, and it is read off the spectral side as
the distance from the real axis to the first singularity. The throat has this structure exactly, at every rank `n ≥ 1`, with both numbers equal
to `n/2`:

* **`throat_decay`**: `cosh(x)^{−n/2} e^{nx/2} → 2^{n/2}`: the throat dies at exactly the rate `n/2`, and **`throat_rate`**:
  `−log(cosh(x)^{−n/2})/x → n/2`.
* **`Gc`**: the spectral density continued off the line, `G(z) = Γ(n/4 + iz/2) Γ(n/4 − iz/2)`; **`Gc_real`**: on the real line it is `|Γ(n/4 + it/2)|²`, the
  measure whose Fourier transform is the throat (`throatN_spectral_exp`).
* **`Gc_holo`**: `G` is holomorphic on the strip `|Im z| < n/2`; **`Gc_pole`**: `|G(z)| → ∞` at `z = i·n/2`, where `n/4 + iz/2` reaches the pole of `Γ`
  at `0` while `Γ(n/4 − iz/2) → Γ(n/2) ≠ 0`. So the pole-free strip has half-width exactly `n/2`.
* **`gap_eq_strip`**: the four together with the Fourier link: the decay rate of the throat equals the half-width of the pole-free strip of its
  spectral density.

**The strip changes with the dimension** (Tom: "strip changes with dimensions"). Both numbers are `n/2`: half a unit for each dimension, because the
`n`-dimensional throat is the one-dimensional one to the `n`-th power, so its decay rate adds over the dimensions and the first pole moves out with it.
The other side of the duality does not move: **`throat_strip_fixed`**, the throat itself continues to `|Im x| < π/2` and no further at every rank,
since `cosh` vanishes at `iπ/2`; that strip is set by the density's decay `e^{−π|t|/2}`, which is the same in every dimension up to a power of `|t|`.

**What it does not say.** The two numbers are computed separately here, each from its closed form; the general theorem that analyticity in a strip
gives the decay (Paley–Wiener, a contour shift) is not proved. Of the dual pair, the throat's strip `|Im x| < π/2` is proved
(`throat_strip_fixed`); the density's decay `e^{−π|t|/2}` needs Stirling on vertical lines and is not here. Nothing here is about the lattice Yang–Mills gap;
it is the same shape, gap = strip, in a model where both sides are explicit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology

variable {n : ℕ}

/-! ## 1. The throat dies at the rate `n/2` -/

theorem cosh_mul_exp_neg (x : ℝ) : Real.cosh x * Real.exp (-x) = (1 + Real.exp (0 - 2 * x)) / 2 := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-x) * Real.exp (-x) = Real.exp (0 - 2 * x) := by rw [← Real.exp_add]; ring_nf
  rw [Real.cosh_eq]
  linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2

/-- **The throat dies at exactly the rate `n/2`**: `cosh(x)^{−n/2} e^{nx/2} → 2^{n/2}`. -/
theorem throat_decay (n : ℕ) :
    Tendsto (fun x : ℝ => Real.cosh x ^ (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) / 2 * x)) atTop (𝓝 (2 ^ ((n : ℝ) / 2))) := by
  have e : ∀ x : ℝ, Real.cosh x ^ (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) / 2 * x) =
      ((1 + Real.exp (0 - 2 * x)) / 2) ^ (-((n : ℝ) / 2)) := by
    intro x
    rw [← cosh_mul_exp_neg, Real.mul_rpow (Real.cosh_pos x).le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  simp_rw [e]
  have h1 : Tendsto (fun x : ℝ => (1 + Real.exp (0 - 2 * x)) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    ((tendsto_exp_lin (c := 0)).const_add 1).div_const 2
  have h2 := h1.rpow_const (p := -((n : ℝ) / 2)) (Or.inl (by norm_num))
  convert h2 using 2
  rw [add_zero, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- **`−log(cosh(x)^{−n/2})/x → n/2`.** -/
theorem throat_rate (n : ℕ) : Tendsto (fun x : ℝ => -Real.log (Real.cosh x ^ (-((n : ℝ) / 2))) / x) atTop (𝓝 ((n : ℝ) / 2)) := by
  have hL : Tendsto (fun x : ℝ => Real.log (Real.cosh x ^ (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) / 2 * x))) atTop
      (𝓝 (Real.log (2 ^ ((n : ℝ) / 2)))) :=
    (throat_decay n).log (by positivity)
  have h0 : Tendsto (fun x : ℝ => Real.log (Real.cosh x ^ (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) / 2 * x)) / x) atTop (𝓝 0) :=
    hL.div_atTop tendsto_id
  have h1 := (tendsto_const_nhds (x := (n : ℝ) / 2)).sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hc : 0 < Real.cosh x ^ (-((n : ℝ) / 2)) := Real.rpow_pos_of_pos (Real.cosh_pos x) _
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-! ## 2. The spectral density off the line -/

/-- The spectral density continued off the real line: `G(z) = Γ(n/4 + iz/2) Γ(n/4 − iz/2)`. -/
def Gc (n : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2) * Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2)

/-- **On the real line `G` is `|Γ(n/4 + it/2)|²`.** -/
theorem Gc_real (n : ℕ) (t : ℝ) : Gc n t = ((gN n t : ℝ) : ℂ) := by
  unfold Gc gN
  have h1 : (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ) / 2 = (((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * (t : ℂ) / 2 =
      (starRingEnd ℂ) ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [h1, h2, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem Gamma_avoid {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -m := by
  intro m hm
  have := congrArg Complex.re hm
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem re_plus (n : ℕ) (z : ℂ) : ((((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2).re = (n : ℝ) / 4 - z.im / 2 := by simp; ring

theorem re_minus (n : ℕ) (z : ℂ) : ((((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2).re = (n : ℝ) / 4 + z.im / 2 := by simp; ring

/-- **`G` is holomorphic on the strip `|Im z| < n/2`.** -/
theorem Gc_holo (n : ℕ) : DifferentiableOn ℂ (Gc n) {z : ℂ | |z.im| < (n : ℝ) / 2} := by
  intro z hz
  have hz' : |z.im| < (n : ℝ) / 2 := hz
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hz'
  have ha : 0 < ((((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2).re := by rw [re_plus]; linarith
  have hb : 0 < ((((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2).re := by rw [re_minus]; linarith
  apply DifferentiableAt.differentiableWithinAt
  have d1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2)) z :=
    (Complex.differentiableAt_Gamma _ (Gamma_avoid ha)).comp z (by fun_prop)
  have d2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2)) z :=
    (Complex.differentiableAt_Gamma _ (Gamma_avoid hb)).comp z (by fun_prop)
  exact d1.mul d2

/-- `|Γ(w)| → ∞` as `w → 0`. -/
theorem norm_Gamma_tendsto_zero : Tendsto (fun w : ℂ => ‖Complex.Gamma w‖) (𝓝[≠] 0) atTop := by
  have hinv : Tendsto (fun w : ℂ => ‖w‖⁻¹) (𝓝[≠] 0) atTop := tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero
  have hone : Tendsto (fun w : ℂ => ‖Complex.Gamma (w + 1)‖) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt Complex.Gamma 1 := Complex.differentiableAt_Gamma_one.continuousAt
    have hw1 : Tendsto (fun w : ℂ => w + 1) (𝓝 0) (𝓝 1) := by simpa using (continuous_add_const (1 : ℂ)).tendsto 0
    have h := (hc.tendsto.comp hw1).norm
    rw [Complex.Gamma_one, norm_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (hinv.atTop_mul_pos one_pos hone).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  rw [Complex.Gamma_add_one w hw0, norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0), one_mul]

/-- **`|G(z)| → ∞` at `z = i·n/2`**: the strip of `G` ends at the edge `Im z = n/2`. -/
theorem Gc_pole (hn : 1 ≤ n) : Tendsto (fun z => ‖Gc n z‖) (𝓝[≠] (Complex.I * (((n : ℝ) / 2 : ℝ) : ℂ))) atTop := by
  set z0 : ℂ := Complex.I * (((n : ℝ) / 2 : ℝ) : ℂ) with hz0
  set w : ℂ → ℂ := fun z => (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2 with hwdef
  set v : ℂ → ℂ := fun z => (((n : ℝ) / 4 : ℝ) : ℂ) - Complex.I * z / 2 with hvdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : w z0 = 0 := by
    simp only [hwdef, hz0]; push_cast
    linear_combination ((n : ℂ) / 4) * Complex.I_sq
  have hv0 : v z0 = (((n : ℝ) / 2 : ℝ) : ℂ) := by
    simp only [hvdef, hz0]; push_cast
    linear_combination (-(n : ℂ) / 4) * Complex.I_sq
  have hw : Tendsto w (𝓝[≠] z0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous w := by simp only [hwdef]; fun_prop
      have := hc.tendsto z0
      rw [hw0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h0
      apply hz
      have h0' : (((n : ℝ) / 4 : ℝ) : ℂ) + Complex.I * z / 2 = 0 := h0
      rw [Set.mem_singleton_iff, hz0]
      push_cast at h0' ⊢
      linear_combination (-2 * Complex.I) * h0' + z * Complex.I_sq
  have hv : Tendsto (fun z => ‖Complex.Gamma (v z)‖) (𝓝[≠] z0) (𝓝 ‖Complex.Gamma (((n : ℝ) / 2 : ℝ) : ℂ)‖) := by
    have hre : 0 < ((((n : ℝ) / 2 : ℝ) : ℂ)).re := by simp; positivity
    have hc : ContinuousAt Complex.Gamma (((n : ℝ) / 2 : ℝ) : ℂ) :=
      (Complex.differentiableAt_Gamma _ (Gamma_avoid hre)).continuousAt
    have hvc : Continuous v := by simp only [hvdef]; fun_prop
    have h := hvc.tendsto z0
    rw [hv0] at h
    exact ((hc.tendsto.comp h).norm).mono_left nhdsWithin_le_nhds
  have hpos : 0 < ‖Complex.Gamma (((n : ℝ) / 2 : ℝ) : ℂ)‖ := by
    have hre : 0 < ((((n : ℝ) / 2 : ℝ) : ℂ)).re := by simp; positivity
    exact norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre)
  have h := (norm_Gamma_tendsto_zero.comp hw).atTop_mul_pos hpos hv
  refine h.congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Gc, hwdef, hvdef, norm_mul]

/-- `cosh z ≠ 0` on the strip `|Im z| < π/2`. -/
theorem cosh_ne_zero_strip {z : ℂ} (hz : |z.im| < π / 2) : Complex.cosh z ≠ 0 := by
  intro h
  have e : Complex.cosh z = ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) + ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_sin]
    push_cast; ring
  rw [e] at h
  have hre : Real.cosh z.re * Real.cos z.im = 0 := by
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.zero_re] at this
    exact this
  have hc : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hz).1], (abs_lt.mp hz).2⟩
  exact (mul_ne_zero (Real.cosh_pos z.re).ne' hc.ne') hre

/-- **The throat's own strip does not change with the dimension**: `cosh(x)^{−n/2}` continues to `|Im x| < π/2` (`cosh` has no zero there) and no
further (`cosh(iπ/2) = 0`), whatever `n`. -/
theorem throat_strip_fixed :
    (∀ z : ℂ, |z.im| < π / 2 → Complex.cosh z ≠ 0) ∧ Complex.cosh (((π / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
  refine ⟨fun z hz => cosh_ne_zero_strip hz, ?_⟩
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]

/-! ## 3. Gap = strip -/

/-- **The throat's gap is the strip of its spectral density**: at every rank `n ≥ 1`, the throat `cosh(x)^{−n/2}` dies at the rate `n/2`; it is the
Fourier transform of `|Γ(n/4 + it/2)|²`; that density continues to `G(z) = Γ(n/4 + iz/2)Γ(n/4 − iz/2)`, holomorphic on `|Im z| < n/2` and unbounded at
`z = i·n/2`. Both numbers are `n/2`. -/
theorem gap_eq_strip (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ => Real.cosh x ^ (-((n : ℝ) / 2)) * Real.exp ((n : ℝ) / 2 * x)) atTop (𝓝 (2 ^ ((n : ℝ) / 2))) ∧
      (∀ x : ℝ, ((Real.cosh x ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) =
        ((cN n : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ)) ∧
      (∀ t : ℝ, Gc n t = ((gN n t : ℝ) : ℂ)) ∧
      DifferentiableOn ℂ (Gc n) {z : ℂ | |z.im| < (n : ℝ) / 2} ∧
      Tendsto (fun z => ‖Gc n z‖) (𝓝[≠] (Complex.I * (((n : ℝ) / 2 : ℝ) : ℂ))) atTop :=
  ⟨throat_decay n, throatN_spectral_exp hn, Gc_real n, Gc_holo n, Gc_pole hn⟩

end RH.ThroatNodes
