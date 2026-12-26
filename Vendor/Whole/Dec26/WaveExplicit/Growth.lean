import Vendor.Whole.Dec25.WaveEdge.Continuation
import Vendor.Whole.Dec24.FieldWeilLevels.LChi
import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import AlpogeZeros.P.M30782

/-!
# The wave's `L`-function grows polynomially on `Re u ≥ −½` (2026-12-26)

For an odd Hecke wave `ψ` (`RH.BilliardBound.HeckeWave ψ s lam`) let `L(u) = Λ(u + ½)/G(u + ½)`, the tree's
`RH.GravityLaw.WaveRamanujan.edgeL ψ s C₁` with `C₁ = cw h` (`Vendor/Whole/Dec25/WaveEdge/Continuation.lean`): entire
(`differentiable_edgeL`), and the Dirichlet series `∑ b(n) n^{−u}` on `Re u > 1` (`Lw_eq_LSeries`).

**`Lw_growth`**: `‖L(u)‖ ≤ C (1 + ‖u‖)²` on `Re u ≥ −½`. The three inputs of Phragmén–Lindelöf in the strip
`−½ ≤ Re u ≤ 2` (Alpöge's `v648205.w838313.w251896`, `Ports/AlpogeZeros/AlpogeZeros/P/M30782.lean`):
* **right**: on `Re u ≥ 2`, `‖L(u)‖ ≤ ∑ |b(n)| n^{−2}`;
* **left, exactly**: on `Re u = −½`, with `Re ν = 0` (`ν = s − ½`), the Gamma arguments of `G(3/2 − u)` are
  `conj z + 1` for those `z = (u + 1 ± ν)/2` of `G(u + ½)`, so `‖G(3/2 − u)‖ π² = ‖z₁‖ ‖z₂‖ ‖G(u + ½)‖`
  (`norm_edgeG_reflect`: `Γ(conj z + 1) = conj z · Γ(conj z)`, `Complex.Gamma_conj`; the pattern of Alpöge's `w577242`,
  `P/M93503.lean`). With `Λ(u + ½) = −Λ(3/2 − u)` (`HeckeWave.fe`) and `Re (1 − u) = 3/2`, `‖L(u)‖ ≤ C (1 + ‖u‖)²`
  (`Lw_left_edge`). No Stirling, no reflection formula;
* **inside**: `Λ` is bounded on vertical strips (`lambda_bounded_strip`, from `RH.FieldWeilLevels.LChi.mellin_bounded_strip`,
  `Vendor/Whole/Dec24/FieldWeilLevels/LChi.lean`, once the Mellin integral of `∂ₓψ(iy)` converges everywhere,
  `mellinConvergent_gx`), and `‖Γ(z)⁻¹‖ ≤ exp(2‖z‖ + ‖z‖²)` (`SelbergZeros.reciprocal_gamma_bound`,
  `Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean`), so `‖L(u)‖ ≤ C₀ exp(C₀ ‖u‖²)` (`Lw_order_two`).

`gx_isBigO_top`, `gx_isBigO_bot`: `∂ₓψ(iy)` is `O(e^{−πy})` at `∞` and `O(y^c)` for every `c` at `0`. `WaveMellin.lean`'s
docstring names these, but in the tree they are local steps inside `HeckeWave.lambda` (`WaveLambda.lean`); here they are stated,
by the same proof (`HeckeWave.euler`, `gx_hasSum`, `series_bound`, `gx_S`).

Used by name: `HeckeWave.euler_one` (its `C₁`, `b` fixed as `cw h`, `bw h`), `HeckeWave.fe`, `HeckeWave.half`, `edgeL`,
`edgeG`, `edgeG_ne_zero`, `differentiable_edgeL`, `besselMellin`, `continuousOn_px`; Mathlib's
`mellinConvergent_of_isBigO_rpow_exp`, `Complex.Gamma_add_one`, `Complex.Gamma_conj`, `LSeries.norm_term_le_of_re_le_re`.

**Triviality check.** `Lw` is defined as `Λ/G`; the growth is a bound on it, not its definition, and it is not vacuous: `Lw` is
the Dirichlet series on `Re u > 1` (`Lw_eq_LSeries`), nonzero there (`RH.GravityLaw.WaveRamanujan.L_ne_zero`), and `HeckeWave`
has instances (`RH.BilliardBound.exists_hecke_wave`). The exponent `2` is the convexity exponent of a degree-two `L`-function
on the line `Re u = −½`, read off the Gamma factors, not assumed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveExplicit

open RH.BilliardBound RH.GravityLaw.WaveRamanujan Complex Filter Asymptotics Topology Set MeasureTheory

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. `∂ₓψ(iy)` and its Mellin transform -/

/-- **`∂ₓψ(iy) = O(e^{−πy})` at `∞`.** -/
theorem gx_isBigO_top (h : HeckeWave ψ s lam) : gx ψ =O[atTop] fun t => Real.exp (-Real.pi * t) := by
  obtain ⟨C₁, b, -, -, -, hcoef, -, hbn, -⟩ := h.euler
  have hser : ∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ => 4 * Real.pi * I * ((n + 1 : ℕ) : ℂ) *
        (C₁ * b (n + 1) * prof (s - 1 / 2) (freq (n + 1)) y)) (gx ψ y) := by
    intro y hy
    refine (gx_hasSum h.smooth h.inv h.odd hy).congr_fun fun n => ?_
    rw [hcoef (n + 1) (Nat.succ_pos n) y hy]
    push_cast
    rfl
  obtain ⟨D, hD⟩ := series_bound (s - 1 / 2) C₁ hbn
  refine IsBigO.of_bound D (eventually_atTop.2 ⟨1, fun y hy => ?_⟩)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hD y hy (hser y (lt_of_lt_of_le one_pos hy))

/-- **`∂ₓψ(iy) = O(y^c)` at `0`, for every `c`**: `∂ₓψ(iy) = −y⁻² ∂ₓψ(i/y)` (`gx_S`). -/
theorem gx_isBigO_bot (h : HeckeWave ψ s lam) (c : ℝ) : gx ψ =O[𝓝[>] 0] fun y : ℝ => y ^ c := by
  have htop := gx_isBigO_top h
  have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  have ha : (fun y : ℝ => gx ψ y⁻¹) =O[𝓝[>] 0] fun y : ℝ => Real.exp (-Real.pi * y⁻¹) :=
    htop.comp_tendsto tendsto_inv_nhdsGT_zero
  have hb : (fun y : ℝ => Real.exp (-Real.pi * y⁻¹)) =O[𝓝[>] 0] fun y : ℝ => y ^ (c + 2) := by
    have := ((isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos (-(c + 2))).comp_tendsto
      tendsto_inv_nhdsGT_zero).isBigO
    refine this.congr' (Eventually.of_forall fun y => rfl) ?_
    filter_upwards [hpos] with y hy
    simp only [Function.comp]
    rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]
  have hcI : (fun y : ℝ => -((y : ℂ) ^ 2)⁻¹) =O[𝓝[>] 0] fun y : ℝ => y ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hpos] with y hy
    rw [one_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
      Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), Real.rpow_neg hy.le]
    norm_cast
  have hprod := hcI.mul (ha.trans hb)
  refine (hprod.congr' ?_ ?_)
  · filter_upwards [hpos] with y hy
    exact (gx_S h.smooth h.inv hy).symm
  · filter_upwards [hpos] with y hy
    rw [← Real.rpow_add hy]
    ring_nf

/-- **The Mellin integral of `∂ₓψ(iy)` converges at every `w`.** -/
theorem mellinConvergent_gx (h : HeckeWave ψ s lam) (w : ℂ) : MellinConvergent (gx ψ) w := by
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1
  have hcont : ContinuousOn (gx ψ) (Ioi 0) := by
    have hmap : Continuous fun y : ℝ => ((0 : ℝ), y) := continuous_const.prodMk continuous_id
    have := (continuousOn_px h1).comp hmap.continuousOn
      (fun y (hy : y ∈ Ioi (0 : ℝ)) => show (0 : ℝ) < ((0 : ℝ), y).2 from hy)
    exact this
  exact mellinConvergent_of_isBigO_rpow_exp (b := w.re - 1) Real.pi_pos
    (hcont.locallyIntegrableOn measurableSet_Ioi) (gx_isBigO_top h) (gx_isBigO_bot h (-(w.re - 1))) (by linarith)

/-- **`Λ` is bounded on every vertical strip.** -/
theorem lambda_bounded_strip (h : HeckeWave ψ s lam) (α β : ℝ) :
    ∃ M : ℝ, ∀ w : ℂ, α ≤ w.re → w.re ≤ β → ‖mellin (gx ψ) w‖ ≤ M :=
  RH.FieldWeilLevels.LChi.mellin_bounded_strip (mellinConvergent_gx h) α β

/-! ## 2. The wave's `L`-function -/

/-- The constant `C₁` of `HeckeWave.euler_one`. -/
def cw (h : HeckeWave ψ s lam) : ℂ := h.euler_one.choose

/-- The Hecke-normalised coefficients `b` of `HeckeWave.euler_one`. -/
def bw (h : HeckeWave ψ s lam) : ℕ → ℂ := h.euler_one.choose_spec.choose

/-- The wave's `L`-function `L(u) = Λ(u + ½)/G(u + ½)` (`edgeL`), entire. -/
def Lw (h : HeckeWave ψ s lam) : ℂ → ℂ := edgeL ψ s (cw h)

/-- What `HeckeWave.euler_one` says of `cw h`, `bw h`. -/
theorem euler_spec (h : HeckeWave ψ s lam) :
    cw h ≠ 0 ∧ HeckeRec (bw h) ∧ bw h 0 = 0 ∧
      (∀ p : ℕ, p.Prime → bw h p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ w : ℂ, 1 < w.re → Summable fun n : ℕ => ‖bw h n‖ * (n : ℝ) ^ (-w.re)) ∧
      (∀ w : ℂ, 1 < w.re →
        HasProd (fun p : Nat.Primes => (1 - bw h p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
          (∑' n : ℕ, bw h n * (n : ℂ) ^ (-w))) ∧
      ∀ w : ℂ, 3 / 2 < w.re →
        mellin (gx ψ) w = 4 * (Real.pi : ℂ) * I * cw h * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) *
          besselMellin (s - 1 / 2) (w + 1 / 2) * ∑' n : ℕ, bw h n * (n : ℂ) ^ (-(w - 1 / 2)) := by
  obtain ⟨a, b, c, -, e, f, g, k⟩ := h.euler_one.choose_spec.choose_spec
  exact ⟨a, b, c, e, f, g, k⟩

theorem half_re (h : HeckeWave ψ s lam) : (s - 1 / 2).re = 0 := by simp [h.half]

/-- **`L` is entire.** -/
theorem differentiable_Lw (h : HeckeWave ψ s lam) : Differentiable ℂ (Lw h) := differentiable_edgeL h (cw h)

/-- `Λ(u + ½) = G(u + ½) · ∑ b(n) n^{−u}` for `Re u > 1`. -/
theorem lambda_eq_edgeG_mul (h : HeckeWave ψ s lam) {u : ℂ} (hu : 1 < u.re) :
    mellin (gx ψ) (u + 1 / 2) = edgeG s (cw h) (u + 1 / 2) * ∑' n : ℕ, bw h n * (n : ℂ) ^ (-u) := by
  obtain ⟨-, -, -, -, -, -, hmel⟩ := euler_spec h
  rw [hmel (u + 1 / 2) (by simp; linarith), edgeG, show u + 1 / 2 - 1 / 2 = u by ring]

/-- **On `Re u > 1`, `L` is the wave's Dirichlet series.** -/
theorem Lw_eq_LSeries (h : HeckeWave ψ s lam) {u : ℂ} (hu : 1 < u.re) : Lw h u = LSeries (bw h) u := by
  obtain ⟨hC1, -, hb0, -, -, -, -⟩ := euler_spec h
  have hG : edgeG s (cw h) (u + 1 / 2) ≠ 0 := edgeG_ne_zero (half_re h) hC1 (by simp; linarith)
  unfold Lw edgeL
  rw [lambda_eq_edgeG_mul h hu, mul_comm, ← mul_assoc, inv_mul_cancel₀ hG, one_mul]
  simp only [LSeries, LSeries.term_def₀ hb0]

/-- `L(b, σ)` converges absolutely for real `σ > 1`. -/
theorem lseriesSummable_bw (h : HeckeWave ψ s lam) {σ : ℝ} (hσ : 1 < σ) : LSeriesSummable (bw h) σ := by
  obtain ⟨-, -, hb0, -, hsum, -, -⟩ := euler_spec h
  have hS := hsum σ (by simpa using hσ)
  simp only [Complex.ofReal_re] at hS
  refine Summable.of_norm_bounded hS fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb0]
  · rw [LSeries.norm_term_eq, if_neg hn, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- `‖L(f, w)‖ ≤ ∑ ‖term f σ₀ n‖` for `Re w ≥ σ₀`, when the series converges absolutely at `σ₀`. -/
theorem norm_LSeries_le_of_re_le {f : ℕ → ℂ} {σ₀ : ℝ} (hf : LSeriesSummable f σ₀) {w : ℂ} (hw : σ₀ ≤ w.re) :
    ‖LSeries f w‖ ≤ ∑' n, ‖LSeries.term f σ₀ n‖ := by
  have hle : ∀ n, ‖LSeries.term f w n‖ ≤ ‖LSeries.term f σ₀ n‖ := fun n =>
    LSeries.norm_term_le_of_re_le_re f (by simpa using hw) n
  have hsum : Summable fun n => ‖LSeries.term f w n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hf.norm
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hf.norm)

/-! ## 3. The left edge `Re u = −½`: the Gamma factors exactly -/

/-- The size of `G(z)`. -/
theorem norm_edgeG (C₁ z : ℂ) :
    ‖edgeG s C₁ z‖ = 4 * Real.pi * ‖C₁‖ * (2 * Real.pi) ^ (-(z.re + 1 / 2)) * (2 : ℝ) ^ (z.re - 1 / 2) *
      ‖Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2)‖ * ‖Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2)‖ := by
  have h1 : ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(z + 1 / 2))‖ = (2 * Real.pi) ^ (-(z.re + 1 / 2)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1
    simp
  have h2 : ‖(2 : ℂ) ^ (z + 1 / 2 - 1)‖ = (2 : ℝ) ^ (z.re - 1 / 2) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    congr 1
    simp
    ring
  unfold edgeG besselMellin
  simp only [norm_mul, h1, h2, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one]
  ring

/-- `‖Γ(conj z + 1)‖ = ‖z‖ ‖Γ(z)‖` when `Re z ≠ 0`. -/
theorem norm_Gamma_conj_add_one {z : ℂ} (hz : z.re ≠ 0) :
    ‖Complex.Gamma (starRingEnd ℂ z + 1)‖ = ‖z‖ * ‖Complex.Gamma z‖ := by
  have h0 : starRingEnd ℂ z ≠ 0 := fun h0 => hz (by simpa using congrArg Complex.re h0)
  rw [Complex.Gamma_add_one _ h0, norm_mul, Complex.Gamma_conj, Complex.norm_conj, Complex.norm_conj]

/-- **The Gamma factors at `3/2 − u` and `u + ½`, `Re u = −½`, exactly**:
`‖G(3/2 − u)‖ π² = ‖(u + 1 + ν)/2‖ ‖(u + 1 − ν)/2‖ ‖G(u + ½)‖`, `ν = s − ½`, `Re ν = 0`. -/
theorem norm_edgeG_reflect (hs : s.re = 1 / 2) (C₁ : ℂ) {u : ℂ} (hu : u.re = -1 / 2) :
    ‖edgeG s C₁ (3 / 2 - u)‖ * Real.pi ^ 2 =
      ‖(u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2‖ * ‖(u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2‖ *
        ‖edgeG s C₁ (u + 1 / 2)‖ := by
  set z₁ : ℂ := (u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2 with hz₁
  set z₂ : ℂ := (u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2 with hz₂
  have e1 : (3 / 2 - u + 1 / 2 + (s - 1 / 2)) / 2 = starRingEnd ℂ z₂ + 1 := by
    apply Complex.ext <;> rw [hz₂] <;> simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.conj_re, Complex.add_im,
      Complex.sub_im, Complex.div_ofNat_im, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat] <;> linarith
  have e2 : (3 / 2 - u + 1 / 2 - (s - 1 / 2)) / 2 = starRingEnd ℂ z₁ + 1 := by
    apply Complex.ext <;> rw [hz₁] <;> simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.conj_re, Complex.add_im,
      Complex.sub_im, Complex.div_ofNat_im, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat] <;> linarith
  have hr1 : z₁.re ≠ 0 := by simp [hz₁, hs, hu]; norm_num
  have hr2 : z₂.re ≠ 0 := by simp [hz₂, hs, hu]; norm_num
  have hre1 : (3 / 2 - u).re = 2 := by simp [hu]; norm_num
  have hre2 : (u + 1 / 2).re = 0 := by simp [hu]; norm_num
  rw [norm_edgeG, norm_edgeG, e1, e2, norm_Gamma_conj_add_one hr1, norm_Gamma_conj_add_one hr2, hre1, hre2,
    ← hz₁, ← hz₂]
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2 : (2 * Real.pi) ^ (-(2 : ℝ)) = ((2 * Real.pi) ^ 2)⁻¹ := by rw [Real.rpow_neg hp.le, Real.rpow_two]
  have ha : (2 * Real.pi) ^ (-((2 : ℝ) + 1 / 2)) = (2 * Real.pi) ^ (-((0 : ℝ) + 1 / 2)) * ((2 * Real.pi) ^ 2)⁻¹ := by
    rw [← h2, ← Real.rpow_add hp]; norm_num
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
  have hb : (2 : ℝ) ^ ((2 : ℝ) - 1 / 2) = (2 : ℝ) ^ ((0 : ℝ) - 1 / 2) * 4 := by
    rw [← h4, ← Real.rpow_add (by norm_num)]; norm_num
  rw [ha, hb]
  field_simp
  ring

/-- **The left edge**: `‖L(u)‖ ≤ C (1 + ‖u‖)²` on `Re u = −½`. -/
theorem Lw_left_edge (h : HeckeWave ψ s lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, u.re = -1 / 2 → ‖Lw h u‖ ≤ C * (1 + ‖u‖) ^ 2 := by
  obtain ⟨hC1, -, hb0, -, -, -, -⟩ := euler_spec h
  have hs := h.half
  have hν := half_re h
  have hS := lseriesSummable_bw h (σ := 3 / 2) (by norm_num)
  set S := ∑' n, ‖LSeries.term (bw h) ((3 / 2 : ℝ) : ℂ) n‖ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  set A := 1 + ‖s - 1 / 2‖ with hA
  have hA1 : 1 ≤ A := by linarith [norm_nonneg (s - 1 / 2)]
  refine ⟨A ^ 2 * S / Real.pi ^ 2, by positivity, fun u hu => ?_⟩
  have hG : edgeG s (cw h) (u + 1 / 2) ≠ 0 := edgeG_ne_zero hν hC1 (by simp [hu])
  have hGn : 0 < ‖edgeG s (cw h) (u + 1 / 2)‖ := norm_pos_iff.2 hG
  -- `Λ(u + ½) = −Λ(3/2 − u) = −G(3/2 − u) L(1 − u)`
  have hfe : mellin (gx ψ) (u + 1 / 2) = -(edgeG s (cw h) (3 / 2 - u) * LSeries (bw h) (1 - u)) := by
    have h1 := h.fe (u + 1 / 2)
    rw [show (2 : ℂ) - (u + 1 / 2) = (1 - u) + 1 / 2 by ring] at h1
    rw [h1, lambda_eq_edgeG_mul h (by simp [hu]; norm_num), show (1 - u) + 1 / 2 = 3 / 2 - u by ring]
    simp only [LSeries, LSeries.term_def₀ hb0]
  have hL : ‖LSeries (bw h) (1 - u)‖ ≤ S := norm_LSeries_le_of_re_le hS (by simp [hu]; norm_num)
  have hR := norm_edgeG_reflect hs (cw h) hu
  have hz : ∀ c : ℂ, ‖c‖ ≤ ‖s - 1 / 2‖ → ‖(u + 1 / 2 + 1 / 2 + c) / 2‖ ≤ A * (1 + ‖u‖) := by
    intro c hc
    have : ‖u + 1 / 2 + 1 / 2 + c‖ ≤ ‖u‖ + 1 + ‖c‖ := by
      rw [show u + 1 / 2 + 1 / 2 + c = (u + 1) + c by ring]
      have h1 := norm_add_le (u + 1) c
      have h2 := norm_add_le u (1 : ℂ)
      rw [norm_one] at h2
      linarith
    rw [norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg u, norm_nonneg (s - 1 / 2)]
  have hz1 := hz (s - 1 / 2) le_rfl
  have hz2 : ‖(u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2‖ ≤ A * (1 + ‖u‖) := by
    rw [sub_eq_add_neg]; exact hz _ (by rw [norm_neg])
  have hpi : 0 < Real.pi ^ 2 := by positivity
  unfold Lw edgeL
  rw [hfe, norm_mul, norm_neg, norm_mul, norm_inv]
  have key : ‖edgeG s (cw h) (3 / 2 - u)‖ * (‖edgeG s (cw h) (u + 1 / 2)‖)⁻¹ =
      ‖(u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2‖ * ‖(u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2‖ / Real.pi ^ 2 := by
    have hGn' := hGn.ne'
    generalize ‖edgeG s (cw h) (3 / 2 - u)‖ = g₁ at hR ⊢
    generalize ‖edgeG s (cw h) (u + 1 / 2)‖ = g₂ at hR hGn' ⊢
    generalize ‖(u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2‖ = a at hR ⊢
    generalize ‖(u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2‖ = b at hR ⊢
    field_simp
    linarith
  calc ‖edgeG s (cw h) (3 / 2 - u)‖ * ‖LSeries (bw h) (1 - u)‖ * (‖edgeG s (cw h) (u + 1 / 2)‖)⁻¹
      = ‖(u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2‖ * ‖(u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2‖ / Real.pi ^ 2 *
          ‖LSeries (bw h) (1 - u)‖ := by rw [← key]; ring
    _ ≤ (A * (1 + ‖u‖)) * (A * (1 + ‖u‖)) / Real.pi ^ 2 * S := by gcongr
    _ = A ^ 2 * S / Real.pi ^ 2 * (1 + ‖u‖) ^ 2 := by ring

/-! ## 4. Inside the strip: order two -/

/-- `1/G(z)` written out. -/
theorem edgeG_inv_eq (C₁ z : ℂ) : (edgeG s C₁ z)⁻¹ = (4 * (Real.pi : ℂ) * I * C₁)⁻¹ *
    (((2 * Real.pi : ℝ) : ℂ) ^ (z + 1 / 2) * ((2 : ℂ) ^ (-(z + 1 / 2 - 1)) *
      (Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2))⁻¹ * (Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2))⁻¹)) := by
  simp only [edgeG, besselMellin, mul_inv, Complex.cpow_neg, inv_inv]
  ring

/-- `‖Γ(w)⁻¹‖ ≤ exp(3x² + 2A² + 2A + 1)` when `‖w‖ ≤ x + A`, `x, A ≥ 0`. -/
theorem norm_inv_Gamma_le {w : ℂ} {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hw : ‖w‖ ≤ x + A) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ Real.exp (3 * x ^ 2 + (2 * A ^ 2 + 2 * A + 1)) := by
  refine (SelbergZeros.reciprocal_gamma_bound w).trans (Real.exp_le_exp.2 ?_)
  have h0 := norm_nonneg w
  nlinarith [sq_nonneg (x - A), sq_nonneg (x - 1), mul_le_mul hw hw h0 (by linarith)]

/-- **Order two in the strip**: `‖L(u)‖ ≤ C₀ exp(C₀ ‖u‖²)` on `−½ ≤ Re u ≤ 2`. -/
theorem Lw_order_two (h : HeckeWave ψ s lam) :
    ∃ C₀ : ℝ, ∀ u : ℂ, -1 / 2 ≤ u.re → u.re ≤ 2 → ‖Lw h u‖ ≤ C₀ * Real.exp (C₀ * ‖u‖ ^ 2) := by
  obtain ⟨M, hM⟩ := lambda_bounded_strip h 0 (5 / 2)
  set A : ℝ := 1 + ‖s - 1 / 2‖ with hA
  have hA0 : 0 ≤ A := by positivity
  set D : ℝ := 2 * A ^ 2 + 2 * A + 1 with hD
  set K : ℝ := ‖(4 * (Real.pi : ℂ) * I * cw h)⁻¹‖ * (2 * Real.pi) ^ (3 : ℝ) * 2 * Real.exp (2 * D) with hK
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by norm_num) (by norm_num))
  set C' : ℝ := M * K with hC'
  refine ⟨max C' 6, fun u hu1 hu2 => ?_⟩
  set z : ℂ := u + 1 / 2 with hz
  have hzr1 : 0 ≤ z.re := by simp [hz]; linarith
  have hzr2 : z.re ≤ 5 / 2 := by simp [hz]; linarith
  have hΛ := hM z hzr1 hzr2
  have hp1 : ‖((2 * Real.pi : ℝ) : ℂ) ^ (z + 1 / 2)‖ ≤ (2 * Real.pi) ^ (3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three]) ?_
    simp; linarith
  have hp2 : ‖(2 : ℂ) ^ (-(z + 1 / 2 - 1))‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    calc (2 : ℝ) ^ (-(z + 1 / 2 - 1)).re ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp; linarith)
      _ = 2 := Real.rpow_one 2
  have hw : ∀ c : ℂ, ‖c‖ ≤ ‖s - 1 / 2‖ → ‖(z + 1 / 2 + c) / 2‖ ≤ ‖u‖ + A := by
    intro c hc
    have h1 : ‖z + 1 / 2 + c‖ ≤ ‖u‖ + 1 + ‖c‖ := by
      rw [show z + 1 / 2 + c = (u + 1) + c by rw [hz]; ring]
      have h1 := norm_add_le (u + 1) c
      have h2 := norm_add_le u (1 : ℂ)
      rw [norm_one] at h2
      linarith
    rw [norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg u, norm_nonneg c]
  have hg1 := norm_inv_Gamma_le (norm_nonneg u) hA0 (hw (s - 1 / 2) le_rfl)
  have hg2 := norm_inv_Gamma_le (norm_nonneg u) hA0
    (show ‖(z + 1 / 2 - (s - 1 / 2)) / 2‖ ≤ ‖u‖ + A by rw [sub_eq_add_neg]; exact hw _ (by rw [norm_neg]))
  have hinv : ‖(edgeG s (cw h) z)⁻¹‖ ≤ K * Real.exp (6 * ‖u‖ ^ 2) := by
    rw [edgeG_inv_eq, norm_mul, norm_mul, norm_mul, norm_mul]
    have e : Real.exp (3 * ‖u‖ ^ 2 + D) * Real.exp (3 * ‖u‖ ^ 2 + D) = Real.exp (2 * D) * Real.exp (6 * ‖u‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc ‖(4 * (Real.pi : ℂ) * I * cw h)⁻¹‖ * (‖((2 * Real.pi : ℝ) : ℂ) ^ (z + 1 / 2)‖ *
          (‖(2 : ℂ) ^ (-(z + 1 / 2 - 1))‖ * ‖(Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2))⁻¹‖ *
            ‖(Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2))⁻¹‖))
        ≤ ‖(4 * (Real.pi : ℂ) * I * cw h)⁻¹‖ * ((2 * Real.pi) ^ (3 : ℝ) *
          (2 * Real.exp (3 * ‖u‖ ^ 2 + D) * Real.exp (3 * ‖u‖ ^ 2 + D))) := by gcongr
      _ = K * Real.exp (6 * ‖u‖ ^ 2) := by
          rw [hK, mul_assoc 2, e]; ring
  have hexp : Real.exp (6 * ‖u‖ ^ 2) ≤ Real.exp (max C' 6 * ‖u‖ ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  unfold Lw edgeL
  rw [norm_mul]
  calc ‖mellin (gx ψ) z‖ * ‖(edgeG s (cw h) z)⁻¹‖ ≤ M * (K * Real.exp (6 * ‖u‖ ^ 2)) :=
        mul_le_mul hΛ hinv (norm_nonneg _) hM0
    _ = C' * Real.exp (6 * ‖u‖ ^ 2) := by rw [hC']; ring
    _ ≤ max C' 6 * Real.exp (max C' 6 * ‖u‖ ^ 2) :=
        mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le (le_trans (by norm_num) (le_max_right _ _))

/-! ## 5. Phragmén–Lindelöf -/

/-- **The convexity bound for the wave's `L`-function**: `‖L(u)‖ ≤ C (1 + ‖u‖)²` on `Re u ≥ −½`. -/
theorem Lw_growth (h : HeckeWave ψ s lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, -1 / 2 ≤ u.re → ‖Lw h u‖ ≤ C * (1 + ‖u‖) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := Lw_order_two h
  obtain ⟨Cl, hCl0, hCl⟩ := Lw_left_edge h
  have hS := lseriesSummable_bw h (σ := 2) (by norm_num)
  set S := ∑' n, ‖LSeries.term (bw h) ((2 : ℝ) : ℂ) n‖ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  set C := max Cl S with hC
  have ha : ∀ u : ℂ, u.re = -1 / 2 → ‖Lw h u‖ ≤ C * (1 + ‖u‖) ^ 2 := fun u hu =>
    (hCl u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hb : ∀ u : ℂ, 2 ≤ u.re → ‖Lw h u‖ ≤ C * (1 + ‖u‖) ^ 2 := by
    intro u hu
    rw [Lw_eq_LSeries h (by linarith)]
    have h1 : 1 ≤ (1 + ‖u‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg u])
    calc ‖LSeries (bw h) u‖ ≤ S := norm_LSeries_le_of_re_le hS (by simpa using hu)
      _ ≤ C := le_max_right _ _
      _ ≤ C * (1 + ‖u‖) ^ 2 := le_mul_of_one_le_right (le_trans hS0 (le_max_right _ _)) h1
  obtain ⟨C', hC'⟩ := v648205.w838313.w251896 (differentiable_Lw h) (by norm_num : (-1 / 2 : ℝ) < 2)
    (fun u h1 h2 => hC₀ u h1 h2) ha hb
  refine ⟨max C' 0, le_max_right _ _, fun u hu => (hC' u hu).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end RH.WaveExplicit

end

#print axioms RH.WaveExplicit.gx_isBigO_top
#print axioms RH.WaveExplicit.gx_isBigO_bot
#print axioms RH.WaveExplicit.mellinConvergent_gx
#print axioms RH.WaveExplicit.lambda_bounded_strip
#print axioms RH.WaveExplicit.Lw_eq_LSeries
#print axioms RH.WaveExplicit.norm_edgeG_reflect
#print axioms RH.WaveExplicit.Lw_left_edge
#print axioms RH.WaveExplicit.Lw_order_two
#print axioms RH.WaveExplicit.Lw_growth
