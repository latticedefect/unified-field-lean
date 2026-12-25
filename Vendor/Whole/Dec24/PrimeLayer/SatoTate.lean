import Vendor.Whole.Dec24.PrimeLayer.SeamAsymp
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The other moments: the Sato–Tate law of a wave's angles

Tom, 2026-12-24: "now do the other moments, the Sato–Tate law", "just make sure you serach what esle in ther and wired up".

What was in the tree, used here by name:
* the characters `χ_k = RH.BoostRotation.su2Char k`, with `χ_{k+2} = 2 cos θ χ_{k+1} − χ_k` (`su2Char_succ_succ`);
* the Sato–Tate measure, as Haar's class density `RH.HeckeAngleLaw.haar θ = (2/π) sin²θ`, with Weyl's orthogonality
  `∫₀^π χ_k haar = δ_{k0}` (`integral_su2Char_haar`). The same file has the law of one prime at finite `p` (`law`, `plancherel`, Kesten–McKay)
  and cites Serre's theorem for it (the angles of many forms at one prime); the law here is the other one, one wave over all primes;
* Hecke's recursion `b(p^{k+2}) = b(p) b(p^{k+1}) − b(p^k)` (`HeckeRec.pow_two_step`), the same recursion as the characters';
* the symmetric-power traces `RH.BilliardBound.symTrace`, `towerC_rotation`: the same `χ_k`;
* the wave's `Λ` entire (`wave_L_inputs`), its factor holomorphic and nonzero (`RH.WavePrimeDoor.factor_diff_ne`), and the tree's open input
  `RH.GravityLaw.Root.WaveEdge` (no zero of `Λ` on `Re w = 3/2`);
* `mean_coeff_sq`, `mean_cos_two_theta` of `SeamAsymp`.

**The angle.** `satakeAngle lam p = arccos(c_p/2) ∈ [0, π]`, so `c_p = 2 cos θ_p` (`coneCoeff_eq_two_cos`).
* **`hecke_pow_eq_su2Char`**: `b(p^k) = χ_k(θ_p)`. The `k`-th character at the angle is the wave's own coefficient at `p^k`.

**The mean of an observable.** `angleMean lam g σ = Σ_p g(θ_p) p^{−σ} / Σ_p p^{−σ}`, the mean of `g` over the primes weighted by `p^{−σ}`.
* `SatoTateLaw lam`: for every continuous `g`, `angleMean lam g σ → ∫₀^π g(θ) (2/π) sin²θ dθ` as `σ → 1⁺`.
* `SatoTateMoments lam`: for every `k ≥ 1`, `angleMean lam χ_k σ → 0`.
* **`satoTate_iff_moments`**: they are the same statement. One way is Weyl's orthogonality; the other is Weierstrass: a continuous `g` on
  `[0, π]` is uniformly close to a polynomial in `cos θ` (`exists_polynomial_near_of_continuousOn`), and polynomials in `cos θ` are
  combinations of the `χ_k` (`poly_cos_mem`).

**What is proved of it.**
* `stGood_zero`, **`stMoment_two`**: the moments `k = 0` and `k = 2` have their Sato–Tate values, `1` and `0`.
* **`satoTate_zero_two`**: so the law holds for every observable `a + b χ_2`, that is `a' + b' cos 2θ`.
* `satoTate_layers`: under the moments, the mean of `2 cos kθ_p`, the trace of layer `k`, is `−1` for `k = 2` and `0` for every other `k ≥ 1`:
  the second layer is the only one with a mean.

**The first moment is the edge.** `Σ_p c_p p^{−u}` is the wave's first layer at real `u`.
* `norm_lambda_eq`: for `u > 1`, `|Λ(u + ½)| = |c(u)| · exp(Σ_p c_p p^{−u} + Re waveDeep u)`.
* **`first_layer_bounded_iff`**: the first layer stays bounded as `u → 1⁺` exactly when `Λ(3/2) ≠ 0`.
  `first_layer_tendsto_atBot`: and if `Λ(3/2) = 0` it tends to `−∞`.
* **`stMoment_one_of_edge`**: so if `Λ(3/2) ≠ 0`, the real point of the tree's `WaveEdge`, the first moment is `0`: the mean of `cos θ_p` is `0`.

`sato_tate` puts these together.

Hypothesis: the light cone at every prime (Ramanujan for that wave). Not proved: `Λ(3/2) ≠ 0`; the moments `k ≥ 3`, which are statements
about the symmetric powers `Sym^k` of the wave at `1` (the tree has `Sym²` only, `SymSqCompleted`); so the law itself. The mean is the
weighted one (the Dirichlet density), not the natural density of primes up to `x`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset
open RH.BilliardBound (HeckeWave HeckeRec gx)
open RH.BoostRotation (su2Char su2Char_zero su2Char_one su2Char_succ_succ)
open RH.HeckeAngleLaw (haar integral_su2Char_haar)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. The angle, and the characters at it -/

/-- The Satake angle of a prime: `θ_p = arccos(c_p/2) ∈ [0, π]`. -/
def satakeAngle (lam : ℕ → ℂ) (p : Nat.Primes) : ℝ := Real.arccos (coneCoeff lam p / 2)

theorem satakeAngle_mem (lam : ℕ → ℂ) (p : Nat.Primes) : satakeAngle lam p ∈ Set.Icc (0 : ℝ) π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Inside the light cone `c_p = 2 cos θ_p`. -/
theorem coneCoeff_eq_two_cos (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) (p : Nat.Primes) :
    coneCoeff lam p = 2 * cos (satakeAngle lam p) := by
  have h : -2 ≤ coneCoeff lam p ∧ coneCoeff lam p ≤ 2 :=
    abs_le.1 (coeff_le_two (by exact_mod_cast p.2.pos : (0 : ℝ) < ((p : ℕ) : ℝ)) (hcone p p.2))
  rw [satakeAngle, Real.cos_arccos (by linarith [h.1]) (by linarith [h.2])]
  ring

/-- **The `k`-th character at the angle is the Hecke coefficient at `p^k`**: `b(p^k) = χ_k(θ)` when `b(p) = 2 cos θ`. Hecke's recursion
(`HeckeRec.pow_two_step`) is the characters' (`su2Char_succ_succ`). -/
theorem hecke_pow_eq_su2Char {b : ℕ → ℂ} (hHR : HeckeRec b) (p : Nat.Primes) {θ : ℝ} (hb : b p = ((2 * cos θ : ℝ) : ℂ)) :
    ∀ k : ℕ, b ((p : ℕ) ^ k) = ((su2Char k θ : ℝ) : ℂ)
  | 0 => by rw [pow_zero, hHR.one, su2Char_zero]; simp
  | 1 => by rw [pow_one, hb, su2Char_one]
  | k + 2 => by
    rw [hHR.pow_two_step p.2 k, hecke_pow_eq_su2Char hHR p hb (k + 1), hecke_pow_eq_su2Char hHR p hb k, hb, su2Char_succ_succ]
    push_cast
    ring

/-- For the wave: its coefficient at `p^k` is `χ_k` at the prime's angle. -/
theorem wave_coeff_pow (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ (p : Nat.Primes) (k : ℕ), b ((p : ℕ) ^ k) = ((su2Char k (satakeAngle lam p) : ℝ) : ℂ) := by
  obtain ⟨C₁, b, -, hHR, -, -, hbp, -, -, -⟩ := h.euler_one
  refine ⟨b, hHR, hbp, fun p k => hecke_pow_eq_su2Char hHR p ?_ k⟩
  have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
  rw [hbp p p.2, ← coneCoeff_eq_two_cos hcone p, coneCoeff, Complex.ofReal_div, ← hlr]

theorem continuous_su2Char (k : ℕ) : Continuous (su2Char k) := by
  unfold su2Char
  fun_prop

theorem su2Char_two_angle (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) (p : Nat.Primes) :
    su2Char 2 (satakeAngle lam p) = coneCoeff lam p ^ 2 - 1 := by
  have h2 : su2Char 2 (satakeAngle lam p) =
      2 * cos (satakeAngle lam p) * su2Char 1 (satakeAngle lam p) - su2Char 0 (satakeAngle lam p) :=
    su2Char_succ_succ 0 _
  rw [h2, su2Char_one, su2Char_zero, coneCoeff_eq_two_cos hcone p]
  ring

/-! ## 2. The mean of an observable over the primes -/

/-- The mean of `g(θ_p)` over the primes, weighted by `p^{−σ}`. -/
def angleMean (lam : ℕ → ℂ) (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (∑' p : Nat.Primes, g (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ)) / ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)

theorem primeSum_pos {σ : ℝ} (hσ : 1 < σ) : 0 < ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  exact ((first_layer_iff σ).2 hσ).tsum_pos (fun p => (hx0 p).le) ⟨2, Nat.prime_two⟩ (hx0 _)

theorem angle_summable {g : ℝ → ℝ} {B : ℝ} (hB : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g θ| ≤ B) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : Nat.Primes => g (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ) := by
  refine Summable.of_norm_bounded (((first_layer_iff σ).2 hσ).mul_left B) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (hB _ (satakeAngle_mem lam p)) (rpow_nonneg (Nat.cast_nonneg _) _)

/-- The mean of an observable bounded by `B` on `[0, π]` is at most `B`. -/
theorem abs_angleMean_le {g : ℝ → ℝ} {B : ℝ} (hB : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g θ| ≤ B) {σ : ℝ} (hσ : 1 < σ) :
    |angleMean lam g σ| ≤ B := by
  have hpos := primeSum_pos hσ
  have hs := angle_summable (lam := lam) hB hσ
  have hs1 := (first_layer_iff σ).2 hσ
  have hn : Summable fun p : Nat.Primes => ‖g (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ)‖ := hs.norm
  have h1 : |∑' p : Nat.Primes, g (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ)| ≤
      B * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [← tsum_mul_left]
    refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun p => ?_) (hs1.mul_left B))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (hB _ (satakeAngle_mem lam p)) (rpow_nonneg (Nat.cast_nonneg _) _)
  rw [angleMean, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact h1

theorem angleMean_add {g₁ g₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (h₁ : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g₁ θ| ≤ B₁)
    (h₂ : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g₂ θ| ≤ B₂) {σ : ℝ} (hσ : 1 < σ) :
    angleMean lam (fun θ => g₁ θ + g₂ θ) σ = angleMean lam g₁ σ + angleMean lam g₂ σ := by
  have s1 := angle_summable (lam := lam) h₁ hσ
  have s2 := angle_summable (lam := lam) h₂ hσ
  rw [angleMean, angleMean, angleMean, ← add_div, ← s1.tsum_add s2]
  congr 1
  exact tsum_congr fun p => by ring

theorem angleMean_sub {g₁ g₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (h₁ : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g₁ θ| ≤ B₁)
    (h₂ : ∀ θ ∈ Set.Icc (0 : ℝ) π, |g₂ θ| ≤ B₂) {σ : ℝ} (hσ : 1 < σ) :
    angleMean lam (fun θ => g₁ θ - g₂ θ) σ = angleMean lam g₁ σ - angleMean lam g₂ σ := by
  have s1 := angle_summable (lam := lam) h₁ hσ
  have s2 := angle_summable (lam := lam) h₂ hσ
  rw [angleMean, angleMean, angleMean, ← sub_div, ← s1.tsum_sub s2]
  congr 1
  exact tsum_congr fun p => by ring

theorem angleMean_const_mul (lam : ℕ → ℂ) (g : ℝ → ℝ) (c σ : ℝ) :
    angleMean lam (fun θ => c * g θ) σ = c * angleMean lam g σ := by
  rw [angleMean, angleMean, ← mul_div_assoc, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun p => by ring

theorem bdd_on_angles {g : ℝ → ℝ} (hg : Continuous g) : ∃ B : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) π, |g θ| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun θ hθ => hC θ hθ⟩

theorem continuous_haar : Continuous haar := by
  unfold haar
  fun_prop

theorem intervalIntegrable_mul_haar {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun θ => g θ * haar θ) MeasureTheory.volume 0 π :=
  (hg.mul continuous_haar).intervalIntegrable _ _

/-! ## 3. The law and its moments -/

/-- **The Sato–Tate law** of the wave's angles, in the mean weighted by `p^{−σ}` as `σ → 1⁺`: every continuous observable has the mean
`∫₀^π g(θ) (2/π) sin²θ dθ`. -/
def SatoTateLaw (lam : ℕ → ℂ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → Tendsto (angleMean lam g) (𝓝[>] 1) (𝓝 (∫ θ in (0 : ℝ)..π, g θ * haar θ))

/-- **Its moments**: every character `χ_k`, `k ≥ 1`, has mean `0`. -/
def SatoTateMoments (lam : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → Tendsto (angleMean lam (su2Char k)) (𝓝[>] 1) (𝓝 0)

/-- An observable with its Sato–Tate mean. -/
def STGood (lam : ℕ → ℂ) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ Tendsto (angleMean lam g) (𝓝[>] 1) (𝓝 (∫ θ in (0 : ℝ)..π, g θ * haar θ))

theorem STGood.add {g₁ g₂ : ℝ → ℝ} (h₁ : STGood lam g₁) (h₂ : STGood lam g₂) : STGood lam (fun θ => g₁ θ + g₂ θ) := by
  obtain ⟨B₁, hB₁⟩ := bdd_on_angles h₁.1
  obtain ⟨B₂, hB₂⟩ := bdd_on_angles h₂.1
  refine ⟨h₁.1.add h₂.1, ?_⟩
  rw [show (fun θ => (g₁ θ + g₂ θ) * haar θ) = fun θ => g₁ θ * haar θ + g₂ θ * haar θ from funext fun θ => add_mul _ _ _,
    intervalIntegral.integral_add (intervalIntegrable_mul_haar h₁.1) (intervalIntegrable_mul_haar h₂.1)]
  refine (h₁.2.add h₂.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (angleMean_add hB₁ hB₂ hσ).symm

theorem STGood.const_mul {g : ℝ → ℝ} (hg : STGood lam g) (c : ℝ) : STGood lam (fun θ => c * g θ) := by
  refine ⟨continuous_const.mul hg.1, ?_⟩
  rw [show (fun θ => c * g θ * haar θ) = fun θ => c * (g θ * haar θ) from funext fun θ => mul_assoc _ _ _,
    intervalIntegral.integral_const_mul]
  exact (hg.2.const_mul c).congr fun σ => (angleMean_const_mul lam g c σ).symm

theorem stGood_zero_fun : STGood lam (0 : ℝ → ℝ) := by
  refine ⟨continuous_const, ?_⟩
  have h0 : angleMean lam (0 : ℝ → ℝ) = fun _ => 0 := by
    funext σ
    simp [angleMean]
  have hi : ∫ θ in (0 : ℝ)..π, (0 : ℝ → ℝ) θ * haar θ = 0 := by simp
  rw [h0, hi]
  exact tendsto_const_nhds

/-- **The moment `k = 0`**: the constant has mean `1`. -/
theorem stGood_zero : STGood lam (su2Char 0) := by
  refine ⟨continuous_su2Char 0, ?_⟩
  rw [integral_su2Char_haar, if_pos rfl]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  rw [angleMean]
  simp only [su2Char_zero, one_mul]
  exact (div_self (primeSum_pos hσ').ne').symm

theorem stGood_su2Char (hM : SatoTateMoments lam) (k : ℕ) : STGood lam (su2Char k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact stGood_zero
  · refine ⟨continuous_su2Char k, ?_⟩
    rw [integral_su2Char_haar, if_neg hk.ne']
    exact hM k hk

/-- The span of the characters. -/
abbrev stSpan : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range su2Char)

theorem su2Char_mem (k : ℕ) : su2Char k ∈ stSpan := Submodule.subset_span ⟨k, rfl⟩

/-- The span is closed under multiplication by `cos θ`: `cos θ · χ_{k+1} = (χ_{k+2} + χ_k)/2`. -/
theorem cos_mul_mem {g : ℝ → ℝ} (hg : g ∈ stSpan) : (fun θ => cos θ * g θ) ∈ stSpan := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rcases k with _ | k
    · have e : (fun θ => cos θ * su2Char 0 θ) = (1 / 2 : ℝ) • su2Char 1 := by
        funext θ
        rw [Pi.smul_apply, smul_eq_mul, su2Char_zero, su2Char_one]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ (su2Char_mem 1)
    · have e : (fun θ => cos θ * su2Char (k + 1) θ) = (1 / 2 : ℝ) • (su2Char (k + 2) + su2Char k) := by
        funext θ
        rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, su2Char_succ_succ]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (su2Char_mem _) (su2Char_mem _))
  | zero =>
    have e : (fun θ => cos θ * (0 : ℝ → ℝ) θ) = 0 := by
      funext θ
      simp
    rw [e]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun θ => cos θ * (x + y) θ) = (fun θ => cos θ * x θ) + fun θ => cos θ * y θ := by
      funext θ
      simp [mul_add]
    rw [e]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : (fun θ => cos θ * (a • x) θ) = a • fun θ => cos θ * x θ := by
      funext θ
      simp [mul_left_comm]
    rw [e]
    exact Submodule.smul_mem _ a hx

theorem cos_pow_mem (n : ℕ) : (fun θ : ℝ => cos θ ^ n) ∈ stSpan := by
  induction n with
  | zero =>
    have e : (fun θ : ℝ => cos θ ^ 0) = su2Char 0 := by
      funext θ
      rw [pow_zero, su2Char_zero]
    rw [e]
    exact su2Char_mem 0
  | succ n ih =>
    have e : (fun θ : ℝ => cos θ ^ (n + 1)) = fun θ => cos θ * cos θ ^ n := by
      funext θ
      rw [pow_succ]
      ring
    rw [e]
    exact cos_mul_mem ih

/-- **Every polynomial in `cos θ` is a combination of the characters.** -/
theorem poly_cos_mem (q : Polynomial ℝ) : (fun θ : ℝ => q.eval (cos θ)) ∈ stSpan := by
  have e : (fun θ : ℝ => q.eval (cos θ)) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • fun θ : ℝ => cos θ ^ i := by
    funext θ
    rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
    simp
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cos_pow_mem i)

/-- Under the moments, every combination of the characters has its Sato–Tate mean. -/
theorem stGood_of_mem (hM : SatoTateMoments lam) {g : ℝ → ℝ} (hg : g ∈ stSpan) : STGood lam g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact stGood_su2Char hM k
  | zero => exact stGood_zero_fun
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_mul a

/-- An observable that is uniformly close on `[0, π]` to observables with their Sato–Tate means has its own. -/
theorem stGood_of_approx {f : ℝ → ℝ} (hf : Continuous f)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ P : ℝ → ℝ, STGood lam P ∧ ∀ θ ∈ Set.Icc (0 : ℝ) π, |f θ - P θ| ≤ ε) :
    Tendsto (angleMean lam f) (𝓝[>] 1) (𝓝 (∫ θ in (0 : ℝ)..π, f θ * haar θ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hPg, hclose⟩ := happ (ε / 4) (by positivity)
  obtain ⟨BP, hBP⟩ := bdd_on_angles hPg.1
  have hint : |(∫ θ in (0 : ℝ)..π, f θ * haar θ) - ∫ θ in (0 : ℝ)..π, P θ * haar θ| ≤ ε / 2 := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_haar hf) (intervalIntegrable_mul_haar hPg.1)]
    have hb : ∀ θ ∈ Set.uIoc (0 : ℝ) π, ‖f θ * haar θ - P θ * haar θ‖ ≤ ε / 4 * (2 / π) := fun θ hθ => by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hh0 : 0 ≤ haar θ := by
        unfold haar
        positivity
      have hh1 : haar θ ≤ 2 / π := by
        unfold haar
        exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one θ)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh0]
      exact mul_le_mul (hclose θ ⟨hθ.1.le, hθ.2⟩) hh1 hh0 (by positivity)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at h1
    calc _ ≤ ε / 4 * (2 / π) * π := h1
      _ = ε / 2 := by
        have := Real.pi_pos.ne'
        field_simp
        ring
  have hev := (Metric.tendsto_nhds.1 hPg.2) (ε / 4) (by positivity)
  filter_upwards [hev, self_mem_nhdsWithin] with σ hσP hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have hsplit : angleMean lam f σ = angleMean lam (fun θ => f θ - P θ) σ + angleMean lam P σ := by
    have h2 := angleMean_add (lam := lam) (g₁ := fun θ => f θ - P θ) (g₂ := P) hclose hBP hσ'
    simp only [sub_add_cancel] at h2
    exact h2
  have h1 := abs_le.1 (abs_angleMean_le (lam := lam) hclose hσ')
  rw [Real.dist_eq] at hσP ⊢
  have h3 := abs_lt.1 hσP
  have h4 := abs_le.1 hint
  rw [hsplit]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **The law follows from its moments** (Weierstrass). -/
theorem satoTate_of_moments (hM : SatoTateMoments lam) : SatoTateLaw lam := by
  intro f hf
  refine stGood_of_approx hf fun ε hε => ?_
  have hcont : ContinuousOn (fun x : ℝ => f (Real.arccos x)) (Set.Icc (-1) 1) :=
    (hf.comp Real.continuous_arccos).continuousOn
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hcont ε hε
  refine ⟨fun θ => q.eval (cos θ), stGood_of_mem hM (poly_cos_mem q), fun θ hθ => ?_⟩
  have h1 := hq (cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  rw [Real.arccos_cos hθ.1 hθ.2] at h1
  show |f θ - q.eval (cos θ)| ≤ ε
  rw [abs_sub_comm]
  exact h1.le

/-- **The Sato–Tate law is its moments.** -/
theorem satoTate_iff_moments : SatoTateLaw lam ↔ SatoTateMoments lam := by
  refine ⟨fun hL k hk => ?_, satoTate_of_moments⟩
  have h := hL (su2Char k) (continuous_su2Char k)
  rwa [integral_su2Char_haar, if_neg (by omega)] at h

/-! ## 4. What is proved of it: the moments `0` and `2` -/

/-- **The moment `k = 2` has its Sato–Tate value, `0`**: `χ_2(θ_p) = c_p² − 1` and the mean of `c_p²` is `1` (`mean_coeff_sq`). -/
theorem stMoment_two (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (angleMean lam (su2Char 2)) (𝓝[>] 1) (𝓝 0) := by
  have h1 := (mean_coeff_sq h hcone).sub_const 1
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have hpos := primeSum_pos hσ'
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ'
  have hsc : Summable fun p : Nat.Primes => coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (hx0 p).le)
      (fun p => mul_le_mul_of_nonneg_right (coneCoeff_sq_le hcone p) (hx0 p).le) (hs1.mul_left 4)
  have e : ∑' p : Nat.Primes, su2Char 2 (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ) =
      (∑' p : Nat.Primes, coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) - ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [← hsc.tsum_sub hs1]
    exact tsum_congr fun p => by rw [su2Char_two_angle hcone p]; ring
  rw [angleMean, e, sub_div, div_self hpos.ne']

theorem stGood_two (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    STGood lam (su2Char 2) := by
  refine ⟨continuous_su2Char 2, ?_⟩
  rw [integral_su2Char_haar, if_neg (by norm_num)]
  exact stMoment_two h hcone

/-- **The law holds for every observable `a χ_0 + b χ_2`**, that is `a' + b' cos 2θ`. -/
theorem satoTate_zero_two (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) (a b : ℝ) :
    Tendsto (angleMean lam (fun θ => a * su2Char 0 θ + b * su2Char 2 θ)) (𝓝[>] 1)
      (𝓝 (∫ θ in (0 : ℝ)..π, (a * su2Char 0 θ + b * su2Char 2 θ) * haar θ)) :=
  ((stGood_zero.const_mul a).add ((stGood_two h hcone).const_mul b)).2

/-- **Under the moments the second layer is the only one with a mean**: the mean of `2 cos((k + 2)θ_p)`, the trace of layer `k + 2`, is `−1`
for `k = 0` and `0` for every `k ≥ 1` (`χ_{k+2} − χ_k = 2 cos((k + 2)θ)`, the tree's `su2Char_add_two_sub`). -/
theorem satoTate_layers (hM : SatoTateMoments lam) (k : ℕ) :
    Tendsto (angleMean lam (fun θ => 2 * cos (((k : ℝ) + 2) * θ))) (𝓝[>] 1) (𝓝 (if k = 0 then -1 else 0)) := by
  have h2 := stGood_su2Char hM (k + 2)
  have h0 := stGood_su2Char hM k
  obtain ⟨B₂, hB₂⟩ := bdd_on_angles h2.1
  obtain ⟨B₀, hB₀⟩ := bdd_on_angles h0.1
  have ht := h2.2.sub h0.2
  rw [integral_su2Char_haar, integral_su2Char_haar, if_neg (by omega)] at ht
  have hlim : (0 : ℝ) - (if k = 0 then 1 else 0) = if k = 0 then -1 else 0 := by
    split_ifs <;> norm_num
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [← angleMean_sub hB₂ hB₀ hσ]
  congr 1
  funext θ
  exact RH.HeckeAngleLaw.su2Char_add_two_sub k θ

/-! ## 5. The first moment is the edge -/

theorem cone_sum_eq (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) (p : Nat.Primes) :
    α p + β p = (coneCoeff lam p : ℂ) := by
  have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
  rw [hR.1 p, coneCoeff, Complex.ofReal_div, ← hlr]

/-- At a real `u` the wave's first layer is the real sum `Σ_p c_p p^{−u}`. -/
theorem wave_first_re (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) (u : ℝ) :
    (∑' p : Nat.Primes, (α p + β p) * ((p : ℕ) : ℂ) ^ (-(u : ℂ))).re =
      ∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u) := by
  have e : ∀ p : Nat.Primes, (α p + β p) * ((p : ℕ) : ℂ) ^ (-(u : ℂ)) =
      ((coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u) : ℝ) : ℂ) := fun p => by
    rw [cone_sum_eq h hR p, cpow_prime_real]
    exact (Complex.ofReal_mul _ _).symm
  rw [tsum_congr e, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- **`|Λ(u + ½)| = |c(u)| · exp(first layer + deep layers)`** for real `u > 1`, with `c` the factor of `HeckeWave.euler_one`, holomorphic and
nonzero at `1` (the tree's `factor_diff_ne`). -/
theorem norm_lambda_eq (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    ∃ Fc : ℂ → ℂ, DifferentiableAt ℂ Fc 1 ∧ Fc 1 ≠ 0 ∧ ∀ u : ℝ, 1 < u →
      ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖ =
        ‖Fc u‖ * Real.exp ((∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u)) + (waveDeep α β u).re) := by
  obtain ⟨C₁, hC1, hL⟩ := wave_layers h hR
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  obtain ⟨hFd, hFne⟩ := RH.WavePrimeDoor.factor_diff_ne hC1 hν (u := (1 : ℂ)) (by norm_num)
  refine ⟨fun v : ℂ => 4 * π * Complex.I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(v + 1 / 2 + 1 / 2)) *
    RH.BilliardBound.besselMellin (s - 1 / 2) (v + 1 / 2 + 1 / 2), hFd, hFne, fun u hu => ?_⟩
  have hre : ((u : ℂ) + 1 / 2).re = u + 1 / 2 := by simp
  have hw : 3 / 2 < ((u : ℂ) + 1 / 2).re := by rw [hre]; linarith
  show ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖ =
    ‖4 * π * Complex.I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-((u : ℂ) + 1 / 2 + 1 / 2)) *
      RH.BilliardBound.besselMellin (s - 1 / 2) ((u : ℂ) + 1 / 2 + 1 / 2)‖ *
      Real.exp ((∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u)) + (waveDeep α β u).re)
  rw [hL _ hw, add_sub_cancel_right, norm_mul _ (Complex.exp _ * Complex.exp _), norm_mul (Complex.exp _) (Complex.exp _),
    Complex.norm_exp, Complex.norm_exp, wave_first_re h hR u, ← Real.exp_add]

theorem tendsto_ofReal_one : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) :=
  (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds

theorem tendsto_norm_lambda_edge (h : HeckeWave ψ s lam) :
    Tendsto (fun u : ℝ => ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖) (𝓝[>] 1) (𝓝 ‖mellin (gx ψ) (3 / 2)‖) := by
  have hd := (RH.GravityLaw.WaveRamanujan.wave_L_inputs h).1 (3 / 2)
  have h2 : Tendsto (fun u : ℝ => (u : ℂ) + 1 / 2) (𝓝[>] 1) (𝓝 (3 / 2 : ℂ)) := by
    have h3 := tendsto_ofReal_one.add_const (1 / 2 : ℂ)
    rwa [show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num] at h3
  exact (hd.continuousAt.tendsto.comp h2).norm

theorem tendsto_waveDeep_edge {α β : Nat.Primes → ℂ} (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) :
    Tendsto (fun u : ℝ => (waveDeep α β u).re) (𝓝[>] 1) (𝓝 (waveDeep α β 1).re) := by
  have hU : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableAt ℂ (waveDeep α β) 1 :=
    (waveDeep_differentiable hα hβ).differentiableAt (hU.mem_nhds (by show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num))
  exact (Complex.continuous_re.tendsto _).comp (hd.continuousAt.tendsto.comp tendsto_ofReal_one)

/-- **The first layer stays bounded at the edge exactly when the wave does not vanish there**: `Σ_p c_p p^{−u}` is bounded as `u → 1⁺` if
and only if `Λ(3/2) ≠ 0`. -/
theorem first_layer_bounded_iff (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    (∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ), |∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u)| ≤ C) ↔
      mellin (gx ψ) (3 / 2) ≠ 0 := by
  obtain ⟨Fc, hFd, hFne, hN⟩ := norm_lambda_eq h hR
  have hΛ := tendsto_norm_lambda_edge h
  have hF : Tendsto (fun u : ℝ => ‖Fc u‖) (𝓝[>] 1) (𝓝 ‖Fc 1‖) := (hFd.continuousAt.tendsto.comp tendsto_ofReal_one).norm
  have hD := tendsto_waveDeep_edge hR.2.2.1 hR.2.2.2
  have hF1 : 0 < ‖Fc 1‖ := norm_pos_iff.2 hFne
  constructor
  · rintro ⟨C, hC⟩ h0
    rw [h0, norm_zero] at hΛ
    have hlow : Tendsto (fun u : ℝ => ‖Fc u‖ * Real.exp (-C + (waveDeep α β u).re)) (𝓝[>] 1)
        (𝓝 (‖Fc 1‖ * Real.exp (-C + (waveDeep α β 1).re))) :=
      hF.mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add hD))
    have hle : (fun u : ℝ => ‖Fc u‖ * Real.exp (-C + (waveDeep α β u).re)) ≤ᶠ[𝓝[>] 1]
        fun u : ℝ => ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖ := by
      filter_upwards [hC, self_mem_nhdsWithin] with u hu hu1
      rw [hN u hu1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      linarith [(abs_le.1 hu).1]
    have h1 := le_of_tendsto_of_tendsto hlow hΛ hle
    have hpos : 0 < ‖Fc 1‖ * Real.exp (-C + (waveDeep α β 1).re) := mul_pos hF1 (Real.exp_pos _)
    linarith
  · intro hne
    have hN1 : 0 < ‖mellin (gx ψ) (3 / 2)‖ := norm_pos_iff.2 hne
    have hlogN := (Real.continuousAt_log hN1.ne').tendsto.comp hΛ
    have hlogF := (Real.continuousAt_log hF1.ne').tendsto.comp hF
    obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun u : ℝ =>
        Real.log ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖ - Real.log ‖Fc u‖ - (waveDeep α β u).re) (𝓝[>] 1) (𝓝 L) :=
      ⟨_, (hlogN.sub hlogF).sub hD⟩
    have hev := hL.eventually (Metric.ball_mem_nhds L one_pos)
    have hFev : ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ), 0 < ‖Fc u‖ := hF.eventually (lt_mem_nhds hF1)
    refine ⟨|L| + 1, ?_⟩
    filter_upwards [hev, hFev, self_mem_nhdsWithin] with u hd hFu hu1
    rw [Real.dist_eq] at hd
    have hT : ∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u) =
        Real.log ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖ - Real.log ‖Fc u‖ - (waveDeep α β u).re := by
      rw [hN u hu1, Real.log_mul hFu.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hT]
    have hd' := abs_lt.1 hd
    exact abs_le.2 ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩

/-- **If the wave vanishes at the edge, its first layer runs off to `−∞` there.** -/
theorem first_layer_tendsto_atBot (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β)
    (h0 : mellin (gx ψ) (3 / 2) = 0) :
    Tendsto (fun u : ℝ => ∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u)) (𝓝[>] 1) atBot := by
  obtain ⟨Fc, hFd, hFne, hN⟩ := norm_lambda_eq h hR
  have hΛ := tendsto_norm_lambda_edge h
  rw [h0, norm_zero] at hΛ
  have hF : Tendsto (fun u : ℝ => ‖Fc u‖) (𝓝[>] 1) (𝓝 ‖Fc 1‖) := (hFd.continuousAt.tendsto.comp tendsto_ofReal_one).norm
  have hD := tendsto_waveDeep_edge hR.2.2.1 hR.2.2.2
  have hF1 : 0 < ‖Fc 1‖ := norm_pos_iff.2 hFne
  have hFev : ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ), 0 < ‖Fc u‖ := hF.eventually (lt_mem_nhds hF1)
  -- `|Λ(u + ½)| → 0` through positive values, so its logarithm tends to `−∞`
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ), ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖ ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hFev, self_mem_nhdsWithin] with u hFu hu1
    rw [hN u hu1]
    exact mul_pos hFu (Real.exp_pos _)
  have hlogN : Tendsto (fun u : ℝ => Real.log ‖mellin (gx ψ) ((u : ℂ) + 1 / 2)‖) (𝓝[>] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hΛ, hpos⟩)
  have hlogF := (Real.continuousAt_log hF1.ne').tendsto.comp hF
  have hG := (hlogF.neg.sub hD).add_atBot hlogN
  refine hG.congr' ?_
  filter_upwards [hFev, self_mem_nhdsWithin] with u hFu hu1
  rw [hN u hu1, Real.log_mul hFu.ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [Function.comp_apply]
  ring

/-- `Σ_p p^{−σ} → +∞` as `σ → 1⁺`. -/
theorem primeSum_tendsto_atTop :
    Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := prime_first_layer_bounded
  have h1 : Tendsto (fun σ : ℝ => -Real.log (σ - 1) + -C) (𝓝[>] 1) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp tendsto_log_sub_one)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hC] with σ hσ
  linarith [(abs_le.1 hσ).1]

/-- **If `Λ(3/2) ≠ 0` the first moment has its Sato–Tate value, `0`**: the mean of `χ_1(θ_p) = 2 cos θ_p` is `0`. -/
theorem stMoment_one_of_edge (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) (hedge : mellin (gx ψ) (3 / 2) ≠ 0) :
    Tendsto (angleMean lam (su2Char 1)) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (first_layer_bounded_iff h hR).2 hedge
  have h0 : Tendsto (fun σ : ℝ => C / ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop primeSum_tendsto_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hC, self_mem_nhdsWithin] with σ hσC hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have hpos := primeSum_pos hσ'
  have e : ∑' p : Nat.Primes, su2Char 1 (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ) =
      ∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-σ) :=
    tsum_congr fun p => by rw [su2Char_one, ← coneCoeff_eq_two_cos hcone p]
  rw [Real.norm_eq_abs, angleMean, e, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hσC hpos.le

/-! ## 6. All of it -/

/-- **The Sato–Tate law of a wave's angles.** The law is the vanishing of the means of all the characters `χ_k`, `k ≥ 1`. For a wave inside
the light cone: the coefficient at `p^k` is `χ_k` at the prime's angle; the moments `0` and `2` have their Sato–Tate values, so the law holds
for every observable `a χ_0 + b χ_2`; the first layer stays bounded at the edge exactly when `Λ(3/2) ≠ 0`, and then the first moment is `0`. -/
theorem sato_tate (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {α β : Nat.Primes → ℂ}
    (hR : ConeRoots lam α β) :
    (SatoTateLaw lam ↔ SatoTateMoments lam) ∧
      (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
        ∀ (p : Nat.Primes) (k : ℕ), b ((p : ℕ) ^ k) = ((su2Char k (satakeAngle lam p) : ℝ) : ℂ)) ∧
      Tendsto (angleMean lam (su2Char 2)) (𝓝[>] 1) (𝓝 0) ∧
      (∀ a b : ℝ, Tendsto (angleMean lam (fun θ => a * su2Char 0 θ + b * su2Char 2 θ)) (𝓝[>] 1)
        (𝓝 (∫ θ in (0 : ℝ)..π, (a * su2Char 0 θ + b * su2Char 2 θ) * haar θ))) ∧
      ((∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ), |∑' p : Nat.Primes, coneCoeff lam p * ((p : ℕ) : ℝ) ^ (-u)| ≤ C) ↔
        mellin (gx ψ) (3 / 2) ≠ 0) ∧
      (mellin (gx ψ) (3 / 2) ≠ 0 → Tendsto (angleMean lam (su2Char 1)) (𝓝[>] 1) (𝓝 0)) :=
  ⟨satoTate_iff_moments, wave_coeff_pow h hcone, stMoment_two h hcone, satoTate_zero_two h hcone,
    first_layer_bounded_iff h hR, stMoment_one_of_edge h hcone hR⟩

end RH.PrimeLayer
