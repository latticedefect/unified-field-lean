import Vendor.Whole.Dec18.SethWilsonNotes.WilsonLoops
import Vendor.Whole.Dec28.DensityFabric.DensityFabric
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# A prime is a plaquette of SU(2): its weight, the weight that glues, and the network between them

Tom, 2026-12-31: "Prime as plaquette". From OpenAI's arithmetic tensor curve (family 389, paper III, Theorem 1.2, and the guide, §1.3): at a finite prime the symmetry of a point is the local Weil group times `SU(2)`, and the `j`-th return to the prime averages
`u ∈ SU(2)` against `1/det(1 − r u)`, `r = q^(−j/2)`, which gives `r^k/(k + 1)` on spin `k/2`. Only that reading is theirs; everything below is proved here, with no hypothesis.

With `θ` the angle of `u`, `det(1 − r u) = 1 − 2r cos θ + r²` (`det_eq`), and `1/det` is the tree's prime density (`weight_eq_pairZ`, `RH.DensityFabric.pairZ`), read on the group instead of the circle. As laws of a plaquette (`RH.WilsonLoops.ClassLaw`):

* **`returnLaw_ratio`**: the prime's weight has `⟨χ_k⟩/(k + 1) = r^k/(k + 1)`. So its loops obey the area law with tension `k·½log q + log(k + 1)` (`return_area_law`, `return_tension`).
* **`exactLaw_ratio`**: the weight `(1 − r²)/det(1 − r u)²`, the Poisson kernel of the ball in four dimensions on its sphere `SU(2)`, has ratio `r^k`. **`exact_glue`**: two of these glued, at `r` and `s`, have the ratios of one at `rs`. **`returns_are_area`**: `n + 1` plaquettes at `q^(−1/2)` are one at the
  `(n + 1)`-st return, `q^(−(n+1)/2)`, in every spin: time round the prime is area. **`exact_tension`**: the tension at spin `k/2` is `k·½log q`, the rapidity `η` for each half unit of spin, and no coupling has been matched.
* **`return_is_mean_of_exact`**: the prime's weight is the mean of the exact ones over `r s`, `0 ≤ s ≤ 1`, in every spin: that is where the `1/(k + 1)` comes from.
* **`network_is_even_half`**: the angle law of the network of degree `q + 1` (Kesten–McKay, `RH.HeckeAngleLaw.plancherel`) is half the sum of the prime's law and its flip by the centre, `θ ↦ π − θ`. So the network is the prime with the sign of `u` forgotten: it keeps the whole spins and loses the half ones, which is
  why its fundamental loops vanish (`RH.WilsonLoops.hecke_fundamental_loop`).
* `wilson_against_exact`: Wilson's weight at the coupling matched to `q` has tension `η − log 2 + log(1 + 1/q)` at spin ½; the exact weight has `η`, the prime's `η + log 2`.

**What it teaches.** `log q` is a string tension: a loop on the plane costs `½log q` for each plaquette it encloses and each half unit of spin. The length of the closed orbit of a prime (`RH.MeetIntegers.closed_iff`) is then the cost of one plaquette in the adjoint.

**Triviality check.** The moments are the generating function of the characters, `Σ r^k χ_k = 1/det(1 − r u)`, and Weyl's orthogonality. The area law is `ClassLaw.ratio_pow`. "Glued" means the class law of `x · u y u⁻¹`, `u` Haar, as in `WilsonLoops.lean`; equality is proved in every character, and not as an equality of measures.

**Not here.** Four dimensions: there the plaquettes are tied together and nothing above says anything of the gap. The first draft of this statement (`dag/plans/2026-12-31_openai_dec31_list.md`, item 1) said that the prime's own weight glues exactly with tension `½log q`: that is false, and true of the exact weight.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimePlaquette

open Real Filter Topology RH.BoostRotation RH.HeckeAngleLaw RH.ClassGaugeBridge RH.WilsonLoops

/-! ## 1. The weight -/

/-- `det(1 − r u)` at the class angle `θ`. -/
def den (r θ : ℝ) : ℝ := 1 - 2 * r * cos θ + r ^ 2

/-- **`den` is the determinant**: for a `2 × 2` matrix of determinant `1` and trace `2 cos θ`. -/
theorem det_eq (r θ : ℝ) (u : Matrix (Fin 2) (Fin 2) ℂ) (h1 : u.det = 1) (h2 : u.trace = ((2 * cos θ : ℝ) : ℂ)) : (1 - (r : ℂ) • u).det = (den r θ : ℂ) := by
  have h1' := h1
  rw [Matrix.det_fin_two u] at h1'
  rw [Matrix.trace_fin_two u] at h2
  rw [Matrix.det_fin_two (1 - (r : ℂ) • u)]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, den]
  push_cast at h2 ⊢
  simp
  linear_combination (r : ℂ) ^ 2 * h1' - (r : ℂ) * h2

theorem weight_eq_pairZ (r θ : ℝ) : ((1 / den r θ : ℝ) : ℂ) = RH.DensityFabric.pairZ r ((θ : ℂ) * Complex.I) := (RH.DensityFabric.pairZ_imag r θ).symm

theorem den_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 0 < den r θ := by
  have h1 := mul_cos_le_abs r θ
  have h2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  have h3 : 0 < (1 - |r|) * (1 - |r|) := mul_pos (by linarith) (by linarith)
  unfold den; nlinarith

theorem continuous_den (r : ℝ) : Continuous (den r) := by unfold den; fun_prop

/-! ## 2. The generating functions of the characters -/

theorem den_mul_sum (r θ : ℝ) : ∀ N : ℕ, den r θ * ∑ j ∈ Finset.range (N + 1), r ^ j * su2Char j θ = 1 - r ^ (N + 1) * su2Char (N + 1) θ + r ^ (N + 2) * su2Char N θ
  | 0 => by simp [den, su2Char_zero, su2Char_one]; ring
  | N + 1 => by rw [Finset.sum_range_succ, mul_add, den_mul_sum r θ N, su2Char_succ_succ]; unfold den; ring

theorem den_mul_sum' (r θ : ℝ) : ∀ N : ℕ, den r θ * ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) * r ^ j * su2Char j θ =
    (1 - r ^ 2) * ∑ j ∈ Finset.range (N + 1), r ^ j * su2Char j θ - ((N : ℝ) + 1) * r ^ (N + 1) * su2Char (N + 1) θ + ((N : ℝ) + 2) * r ^ (N + 2) * su2Char N θ
  | 0 => by simp [den, su2Char_zero, su2Char_one]; ring
  | N + 1 => by rw [Finset.sum_range_succ, mul_add, den_mul_sum' r θ N, Finset.sum_range_succ _ (N + 1), su2Char_succ_succ]; unfold den; push_cast; ring

theorem summable_bound {r : ℝ} (hr : |r| < 1) (c : ℝ) : Summable fun j : ℕ => c * (((j : ℝ) + 1) ^ 2 * |r| ^ j) := by
  have hn : ‖|r|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hn
  exact (((h2.add (h1.mul_left 2)).add h0).mul_left c).congr fun j => by ring

theorem bound_term {r θ : ℝ} (j : ℕ) : |((j : ℝ) + 1) * r ^ j * su2Char j θ| ≤ 1 * (((j : ℝ) + 1) ^ 2 * |r| ^ j) := by
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  nlinarith [abs_su2Char_le j θ, mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) (pow_nonneg (abs_nonneg r) j)]

theorem bound_term' {r θ : ℝ} (j : ℕ) : |r ^ j * su2Char j θ| ≤ 1 * (((j : ℝ) + 1) ^ 2 * |r| ^ j) := by
  refine le_trans ?_ (bound_term (r := r) (θ := θ) j)
  rw [mul_assoc, abs_mul ((j : ℝ) + 1), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  nlinarith [abs_nonneg (r ^ j * su2Char j θ), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem tail_zero {r : ℝ} (hr : |r| < 1) (θ : ℝ) : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * r ^ (N + 1) * su2Char (N + 1) θ) atTop (𝓝 0) ∧ Tendsto (fun N : ℕ => ((N : ℝ) + 2) * r ^ (N + 2) * su2Char N θ) atTop (𝓝 0) := by
  have hS := (summable_bound hr 1).tendsto_atTop_zero
  have hS1 := hS.comp (tendsto_add_atTop_nat 1)
  have hS2 := hS.comp (tendsto_add_atTop_nat 2)
  constructor
  · refine squeeze_zero_norm (fun N => ?_) hS1
    have h := bound_term (r := r) (θ := θ) (N + 1)
    simp only [Function.comp, Real.norm_eq_abs]
    refine le_trans ?_ h
    rw [mul_assoc, mul_assoc, abs_mul, abs_mul ((((N + 1 : ℕ) : ℝ)) + 1)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    push_cast
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
  · refine squeeze_zero_norm (fun N => ?_) hS2
    simp only [Function.comp, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)]
    have h1 := abs_su2Char_le N θ
    have h2 : (0 : ℝ) ≤ |r| ^ (N + 2) := by positivity
    have h3 : ((N : ℝ) + 2) * |su2Char N θ| ≤ (((N + 2 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [abs_nonneg (su2Char N θ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith [mul_le_mul_of_nonneg_right h3 h2]

theorem tail_zero' {r : ℝ} (hr : |r| < 1) (θ : ℝ) : Tendsto (fun N : ℕ => r ^ (N + 1) * su2Char (N + 1) θ) atTop (𝓝 0) ∧ Tendsto (fun N : ℕ => r ^ (N + 2) * su2Char N θ) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tail_zero hr θ
  constructor
  · refine squeeze_zero_norm (fun N => ?_) (tendsto_norm_zero.comp h1)
    simp only [Function.comp, Real.norm_eq_abs]
    rw [mul_assoc, abs_mul ((N : ℝ) + 1), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    nlinarith [abs_nonneg (r ^ (N + 1) * su2Char (N + 1) θ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · refine squeeze_zero_norm (fun N => ?_) (tendsto_norm_zero.comp h2)
    simp only [Function.comp, Real.norm_eq_abs]
    rw [mul_assoc, abs_mul ((N : ℝ) + 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)]
    nlinarith [abs_nonneg (r ^ (N + 2) * su2Char N θ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- **The characters add up to the prime's weight**: `Σ r^j χ_j(θ) = 1/det(1 − r u)`. -/
theorem hasSum_return {r : ℝ} (hr : |r| < 1) (θ : ℝ) : HasSum (fun j : ℕ => r ^ j * su2Char j θ) (1 / den r θ) := by
  have hs : Summable fun j : ℕ => r ^ j * su2Char j θ := .of_norm_bounded (summable_bound hr 1) fun j => bound_term' j
  rw [hs.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  have hd := (den_pos hr θ).ne'
  obtain ⟨h1, h2⟩ := tail_zero' hr θ
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2).div_const (den r θ)
  rw [sub_zero, add_zero] at this
  exact this.congr fun N => by rw [← den_mul_sum, mul_div_cancel_left₀ _ hd]

/-- **With their dimensions, they add up to the exact weight**: `Σ (j + 1) r^j χ_j(θ) = (1 − r²)/det(1 − r u)²`. -/
theorem hasSum_exact {r : ℝ} (hr : |r| < 1) (θ : ℝ) : HasSum (fun j : ℕ => ((j : ℝ) + 1) * r ^ j * su2Char j θ) ((1 - r ^ 2) / den r θ ^ 2) := by
  have hs : Summable fun j : ℕ => ((j : ℝ) + 1) * r ^ j * su2Char j θ := .of_norm_bounded (summable_bound hr 1) fun j => bound_term j
  rw [hs.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  have hd := (den_pos hr θ).ne'
  obtain ⟨h1, h2⟩ := tail_zero hr θ
  have h3 := (tendsto_add_atTop_iff_nat 1).2 (hasSum_return hr θ).tendsto_sum_nat
  have := (((h3.const_mul (1 - r ^ 2)).sub h1).add h2).div_const (den r θ)
  rw [sub_zero, add_zero] at this
  rw [show (1 - r ^ 2) / den r θ ^ 2 = (1 - r ^ 2) * (1 / den r θ) / den r θ by field_simp]
  exact this.congr fun N => by rw [← den_mul_sum', mul_div_cancel_left₀ _ hd]

/-! ## 3. Weyl's orthogonality -/

theorem integral_cos_nat (n : ℤ) : ∫ θ in (0 : ℝ)..π, cos (n * θ) = if n = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · have h' : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h', integral_cos, mul_zero, sin_zero, sin_int_mul_pi]; simp

theorem orthogonal (k j : ℕ) : ∫ θ in (0 : ℝ)..π, su2Char k θ * (haar θ * su2Char j θ) = if k = j then 1 else 0 := by
  have e : ∀ θ : ℝ, su2Char k θ * (haar θ * su2Char j θ) = 1 / π * (cos (((k : ℤ) - j : ℤ) * θ) - cos (((k : ℤ) + j + 2 : ℤ) * θ)) := fun θ => by
    have h1 := su2Char_mul_sin θ k
    have h2 := su2Char_mul_sin θ j
    have h3 : su2Char k θ * (haar θ * su2Char j θ) = 2 / π * ((su2Char k θ * sin θ) * (su2Char j θ * sin θ)) := by unfold haar; ring
    rw [h3, h1, h2]
    have a1 : (((k : ℤ) - j : ℤ) : ℝ) * θ = ((k : ℝ) + 1) * θ - ((j : ℝ) + 1) * θ := by push_cast; ring
    have a2 : (((k : ℤ) + j + 2 : ℤ) : ℝ) * θ = ((k : ℝ) + 1) * θ + ((j : ℝ) + 1) * θ := by push_cast; ring
    rw [a1, a2, cos_sub, cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), integral_cos_nat, integral_cos_nat, if_neg (by omega : ¬ ((k : ℤ) + j + 2 = 0))]
  by_cases h : k = j
  · rw [if_pos (by omega), if_pos h]; field_simp; ring
  · rw [if_neg (by omega), if_neg h]; simp

/-- A series in the characters is integrated term by term. -/
theorem moment_of_series {r : ℝ} (hr : |r| < 1) {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ ((j : ℝ) + 1) * |r| ^ j) {w : ℝ → ℝ} (hw : ∀ θ, HasSum (fun j => c j * su2Char j θ) (w θ)) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, su2Char k θ * (haar θ * w θ) = c k := by
  have hcont : ∀ j, Continuous fun θ => su2Char k θ * (haar θ * (c j * su2Char j θ)) := fun j =>
    (continuous_finsetSum _ fun i _ => by fun_prop : Continuous (su2Char k)).mul ((by unfold haar; fun_prop : Continuous haar).mul (continuous_const.mul (continuous_finsetSum _ fun i _ => by fun_prop : Continuous (su2Char j))))
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume) (a := 0) (b := π)
    (F := fun j θ => su2Char k θ * (haar θ * (c j * su2Char j θ))) (f := fun θ => su2Char k θ * (haar θ * w θ))
    (fun j _ => ((k : ℝ) + 1) * (2 / π) * (((j : ℝ) + 1) ^ 2 * |r| ^ j)) (fun j => (hcont j).aestronglyMeasurable)
    (fun j => .of_forall fun θ _ => ?_) (.of_forall fun θ _ => summable_bound hr _) (by simp) (.of_forall fun θ _ => ((hw θ).mul_left _).mul_left _)
  · have e : ∀ j, ∫ θ in (0 : ℝ)..π, su2Char k θ * (haar θ * (c j * su2Char j θ)) = if j = k then c k else 0 := fun j => by
      have : ∀ θ, su2Char k θ * (haar θ * (c j * su2Char j θ)) = c j * (su2Char k θ * (haar θ * su2Char j θ)) := fun θ => by ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul, orthogonal]
      by_cases h : k = j
      · rw [if_pos h, if_pos h.symm, h, mul_one]
      · rw [if_neg h, if_neg fun h' => h h'.symm, mul_zero]
    simp only [e] at h
    exact h.unique (hasSum_ite_eq k (c k))
  · have h1 := abs_su2Char_le k θ
    have h2 := abs_su2Char_le j θ
    have h3 : |haar θ| ≤ 2 / π := by
      unfold haar
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (sin_sq_le_one θ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h4 : |c j| * |su2Char j θ| ≤ ((j : ℝ) + 1) ^ 2 * |r| ^ j := by
      calc _ ≤ (((j : ℝ) + 1) * |r| ^ j) * ((j : ℝ) + 1) := mul_le_mul (hc j) h2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc _ ≤ ((k : ℝ) + 1) * (2 / π * (((j : ℝ) + 1) ^ 2 * |r| ^ j)) := mul_le_mul h1 (mul_le_mul h3 h4 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring

/-! ## 4. The two plaquettes of a prime -/

/-- **The prime's plaquette**: Haar's law times `1/det(1 − r u)`. -/
def returnLaw (r : ℝ) : ClassLaw where
  E g := ∫ θ in (0 : ℝ)..π, g θ * (haar θ * (1 / den r θ))
  E_smul c g := by simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- **The exact plaquette**: Haar's law times `(1 − r²)/det(1 − r u)²`. -/
def exactLaw (r : ℝ) : ClassLaw where
  E g := ∫ θ in (0 : ℝ)..π, g θ * (haar θ * ((1 - r ^ 2) / den r θ ^ 2))
  E_smul c g := by simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- **The prime's ratio is `r^k/(k + 1)`**: OpenAI's average. -/
theorem returnLaw_ratio {r : ℝ} (hr : |r| < 1) (k : ℕ) : (returnLaw r).ratio k = r ^ k / ((k : ℝ) + 1) := by
  unfold ClassLaw.ratio returnLaw
  simp only [← su2Char_eq_cu]
  rw [moment_of_series hr (c := fun j => r ^ j) (fun j => ?_) (hasSum_return hr) k]
  rw [abs_pow]; nlinarith [pow_nonneg (abs_nonneg r) j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **The exact ratio is `r^k`.** -/
theorem exactLaw_ratio {r : ℝ} (hr : |r| < 1) (k : ℕ) : (exactLaw r).ratio k = r ^ k := by
  unfold ClassLaw.ratio exactLaw
  simp only [← su2Char_eq_cu]
  rw [moment_of_series hr (c := fun j => ((j : ℝ) + 1) * r ^ j) (fun j => ?_) (hasSum_exact hr) k, mul_div_cancel_left₀ _ (by positivity)]
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]

/-- Both are probability laws. -/
theorem total_mass {r : ℝ} (hr : |r| < 1) : (returnLaw r).ratio 0 = 1 ∧ (exactLaw r).ratio 0 = 1 := by
  rw [returnLaw_ratio hr, exactLaw_ratio hr]; simp

/-! ## 5. Gluing -/

theorem abs_mul_lt {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) : |r * s| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg s]

/-- **Two exact plaquettes glue to one**: at `r` and `s`, to the one at `rs`, in every spin. -/
theorem exact_glue {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) (k : ℕ) : ((exactLaw r).conv (exactLaw s)).ratio k = (exactLaw (r * s)).ratio k := by
  rw [ClassLaw.ratio_conv, exactLaw_ratio hr, exactLaw_ratio hs, exactLaw_ratio (abs_mul_lt hr hs), mul_pow]

/-- `q^(−1/2)`. -/
def rad (q : ℝ) : ℝ := (√q)⁻¹

theorem rad_eq {q : ℝ} (hq : 1 < q) : rad q = exp (-rapidity q) := by
  have h0 : 0 < q := by linarith
  rw [rad, exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0, rapidity]; congr 2; ring

theorem rad_lt {q : ℝ} (hq : 1 < q) : |rad q| < 1 := by
  have h : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hq
  rw [rad, abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ h

/-- **Time round the prime is area**: `n + 1` exact plaquettes at `q^(−1/2)`, glued, are the exact plaquette of the `(n + 1)`-st return, in every spin. -/
theorem returns_are_area {q : ℝ} (hq : 1 < q) (k n : ℕ) : ((exactLaw (rad q)).pow n).ratio k = (exactLaw (rad q ^ (n + 1))).ratio k := by
  have h : |rad q ^ (n + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (rad_lt hq) (by omega)
  rw [ClassLaw.ratio_pow, exactLaw_ratio (rad_lt hq), exactLaw_ratio h, ← pow_mul, ← pow_mul, mul_comm]

/-- **The tension of the exact plaquette at spin `k/2` is `k · ½log q`.** -/
theorem exact_tension {q : ℝ} (hq : 1 < q) (k n : ℕ) : ((exactLaw (rad q)).pow n).ratio k = exp (-(k * rapidity q * ((n : ℝ) + 1))) := by
  rw [ClassLaw.ratio_pow, exactLaw_ratio (rad_lt hq), rad_eq hq, ← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring

/-- **The area law of the prime's own plaquette.** -/
theorem return_area_law {q : ℝ} (hq : 1 < q) (k n : ℕ) : ((returnLaw (rad q)).pow n).ratio k = (rad q ^ k / ((k : ℝ) + 1)) ^ (n + 1) := by
  rw [ClassLaw.ratio_pow, returnLaw_ratio (rad_lt hq)]

/-- Its tension at spin `k/2` is `k · ½log q + log(k + 1)`. -/
theorem return_tension {q : ℝ} (hq : 1 < q) (k n : ℕ) : ((returnLaw (rad q)).pow n).ratio k = exp (-((k * rapidity q + Real.log ((k : ℝ) + 1)) * ((n : ℝ) + 1))) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e : rad q ^ k / ((k : ℝ) + 1) = exp (-(k * rapidity q + Real.log ((k : ℝ) + 1))) := by
    rw [rad_eq hq, ← exp_nat_mul, neg_add, exp_add, exp_neg (Real.log _), exp_log hk, div_eq_mul_inv]; congr 2; ring
  rw [return_area_law hq, e, ← exp_nat_mul]; congr 1; push_cast; ring

/-- **The prime's plaquette is the mean of the exact ones** at `r s`, `0 ≤ s ≤ 1`, in every spin. -/
theorem return_is_mean_of_exact {r : ℝ} (hr : |r| < 1) (k : ℕ) : (returnLaw r).ratio k = ∫ s in (0 : ℝ)..1, (exactLaw (r * s)).ratio k := by
  have h : ∫ s in (0 : ℝ)..1, (exactLaw (r * s)).ratio k = ∫ s in (0 : ℝ)..1, r ^ k * s ^ k := intervalIntegral.integral_congr fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : |r * s| < 1 := by rw [abs_mul, abs_of_nonneg hs.1]; nlinarith [abs_nonneg r, hs.1, hs.2]
    show (exactLaw (r * s)).ratio k = _
    rw [exactLaw_ratio h1, mul_pow]
  rw [h, intervalIntegral.integral_const_mul, integral_pow, returnLaw_ratio hr]; simp; ring

/-! ## 6. The network, and Wilson's weight -/

/-- **The network is the prime with the sign forgotten**: the angle law of the network of degree `q + 1` is half the prime's law and half its flip by the centre. -/
theorem network_is_even_half {q : ℝ} (hq : 1 < q) (θ : ℝ) : plancherel q θ = (haar θ * (1 / den (rad q) θ) + haar (π - θ) * (1 / den (rad q) (π - θ))) / 2 := by
  have h1 := (den_pos (rad_lt hq) θ).ne'
  have h2 := (den_pos (rad_lt hq) (π - θ)).ne'
  have h0 : 0 < q := by linarith
  have hi : |q⁻¹| < 1 := by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hq
  have h3 := (letter_pos hi θ).ne'
  have hr : rad q ^ 2 = q⁻¹ := by rw [rad, inv_pow, sq_sqrt h0.le]
  have hp : den (rad q) θ * den (rad q) (π - θ) = letter q⁻¹ θ := by
    rw [letter, ← hr, den, den, cos_pi_sub, cos_two_mul]; ring
  have hs : den (rad q) θ + den (rad q) (π - θ) = 2 * (1 + q⁻¹) := by rw [← hr, den, den, cos_pi_sub]; ring
  have hh : haar (π - θ) = haar θ := by unfold haar; rw [sin_pi_sub]
  rw [hh, plancherel, law, ← hp]
  have hs' : 1 + q⁻¹ = (den (rad q) θ + den (rad q) (π - θ)) / 2 := by rw [hs]; ring
  rw [hs']; field_simp; ring

/-- **Wilson's weight at the coupling matched to `q`** has tension `η − log 2 + log(1 + 1/q)` at spin ½, `η = ½log q`: below the exact `η`, and the prime's own is `η + log 2`. -/
theorem wilson_against_exact {q : ℝ} (hq : 1 < q) : tension 1 (couplingStar q) = rapidity q - Real.log 2 + Real.log (1 + q⁻¹) := by
  have h0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 h0
  rw [tension_one_couplingStar hq, show (q + 1) / (2 * √q) = √q * (1 + q⁻¹) / 2 by
    have := Real.sq_sqrt h0.le
    field_simp; nlinarith, Real.log_div (by positivity) two_ne_zero, Real.log_mul hs.ne' (by positivity), Real.log_sqrt h0.le, rapidity]
  ring

end RH.PrimePlaquette

end

#print axioms RH.PrimePlaquette.det_eq
#print axioms RH.PrimePlaquette.hasSum_return
#print axioms RH.PrimePlaquette.hasSum_exact
#print axioms RH.PrimePlaquette.returnLaw_ratio
#print axioms RH.PrimePlaquette.exactLaw_ratio
#print axioms RH.PrimePlaquette.exact_glue
#print axioms RH.PrimePlaquette.returns_are_area
#print axioms RH.PrimePlaquette.exact_tension
#print axioms RH.PrimePlaquette.return_tension
#print axioms RH.PrimePlaquette.return_is_mean_of_exact
#print axioms RH.PrimePlaquette.network_is_even_half
#print axioms RH.PrimePlaquette.wilson_against_exact
