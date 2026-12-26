import Vendor.Whole.Dec26.PrimesInAP.LeastPrime

/-!
# The least prime in a progression at the classical GRH size `(φ(Q) log Q)²` (2026-12-26)

Tom: "sharpen it to the classical (φ(Q) log Q)² bound".

**`least_prime_AP_sharp`**: there is one `K` such that every progression `a mod Q`, `a` a unit, holds a prime
`p ≤ K (φ(Q)(1 + log(Q + 1)))²`. `least_prime_AP` had `Q² (1 + log(Q + 1))⁸`; the six logarithms came from the squeeze,
which differences the Riesz mean and so sums `1/|ρ|` over the zeros, `≈ log² T`. Here the Riesz mean is used undifferenced:
its zeros carry `1/(ρ(ρ + 1))`, and `Σ 1/|ρ|²` converges, at most `C (1 + log(Q + 1))` for every height (`recip_sq_bound`).

The chain:
* `recip_sq_bound`: the fibres `⌊|γ|⌋ = n` of the zero density give `Σ_{|γ| ≤ T} 1/|ρ|² ≤ Σ_{|γ| ≤ 1} 1/|ρ|² + 2C′ S`,
  `S = Σ log(n + 5/2)/n²` (convergent: `log(n + 5/2)/n² ≤ 4/n^{3/2}`);
* `riesz_mean_chi`: for `χ ≠ 1`, OpenAI's rectangle at base point `1` (where `ψ₁(1, χ) = 0`) with `DirichletRiesz`'s
  edges: `|ψ₁(y, χ)| ≤ C ((1 + log(Q + 1)) y^{3/2} + (1 + log(Q + 1))²)`, one `C` for every modulus;
* `rieszW_vonMangoldt_ge`: von Koch's Riesz difference over ℚ (`RH.NFExplicit.riesz_error`) from `y/2` to `y`, and
  `ψ₁(y/2) ≥ 0`: `ψ₁(y) ≥ (3/8) y² − C₀ y^{3/2} log² y`. This error is not multiplied by `φ(Q)`, so its `log² y` costs nothing;
* `trivial_le_AP`: orthogonality, `ψ₁(y, 1) ≤ φ(Q) ψ₁(y; Q, a) + φ(Q) max_{χ ≠ 1} |ψ₁(y, χ)|`;
* with no prime `p ≤ y`, `p ≡ a`, the progression's Riesz mean is at most `y · 2 √y log y` (`Chebyshev.psi_sub_theta_le`);
  at `y = (k φ(Q)(1 + log(Q + 1)))²` the five terms are each below `y²/16` (`sharp_contra`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimesInAP

open Complex MeasureTheory Filter Topology Set RH.NFExplicit
open SelbergZeros.Perron (line line_re line_im line_cont κ κ_diff factor avg factor_int factor_norm height_int
  avg_sub avg_const)
open SelbergZeros.Zeta (height height_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)
open scoped ArithmeticFunction.vonMangoldt

/-! ### `Σ 1/|ρ|²`, uniformly in the height -/

theorem log_div_sq_nonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2 :=
  div_nonneg (Real.log_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)) (sq_nonneg _)

/-- `log(n + 5/2)/n² ≤ 4/n^{3/2}`. -/
theorem log_div_sq_le (n : ℕ) : Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2 ≤ 4 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hpos : (0 : ℝ) < (n : ℝ) + 5 / 2 := by positivity
  have h1 : Real.log ((n : ℝ) + 5 / 2) ≤ 2 * Real.sqrt ((n : ℝ) + 5 / 2) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    rw [Real.log_sqrt hpos.le] at this
    linarith
  have h2 : Real.sqrt ((n : ℝ) + 5 / 2) ≤ 2 * Real.sqrt n := by
    have e : 2 * Real.sqrt (n : ℝ) = Real.sqrt (4 * n) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]; exact Real.sqrt_le_sqrt (by linarith)
  have hr : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hr, div_le_iff₀ (by positivity)]
  have e : 4 * (1 / ((n : ℝ) * Real.sqrt n)) * (n : ℝ) ^ 2 = 4 * Real.sqrt n := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
  rw [e]; linarith

theorem summable_log_div_sq : Summable fun n : ℕ => Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2 :=
  Summable.of_nonneg_of_le log_div_sq_nonneg log_div_sq_le
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 4)

/-- `S = Σ_n log(n + 5/2)/n²`. -/
def logSqSum : ℝ := ∑' n : ℕ, Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2

theorem logSqSum_nonneg : 0 ≤ logSqSum := tsum_nonneg log_div_sq_nonneg

/-- Zeros with `⌊|γ|⌋ = n ≥ 1` contribute at most `(1/n²)(countNear(n + ½) + countNear(−(n + ½)))` to `Σ m(ρ)/|ρ|²`. -/
theorem fiber_bound_sq_of (g : ℂ → ℂ) (hg : EntireOne g) (n : ℕ) (hn : 1 ≤ n) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ⌊|ρ.im|⌋₊ = n) :
    ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2) ≤
      (1 / (n : ℝ) ^ 2) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2) ≤
      (1 / (n : ℝ)) * ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hle : (n : ℝ) ≤ |ρ.im| := by rw [← (hF ρ hρ).2.2.2]; exact Nat.floor_le (abs_nonneg _)
    have hnorm : (n : ℝ) ≤ ‖ρ‖ := hle.trans (Complex.abs_im_le_norm ρ)
    have hρ0 : 0 < ‖ρ‖ := by linarith
    have hq : 1 / ‖ρ‖ ^ 2 ≤ (1 / (n : ℝ)) * (1 / ‖ρ‖) := by
      rw [div_mul_div_comm, one_mul, sq]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hnorm hρ0.le)
    calc (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)
        ≤ (analyticOrderNatAt g ρ : ℝ) * ((1 / (n : ℝ)) * (1 / ‖ρ‖)) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = (1 / (n : ℝ)) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖)) := by ring
  refine h1.trans ?_
  have h2 := fiber_bound_of g hg n hn F hF
  calc (1 / (n : ℝ)) * ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖)
      ≤ (1 / (n : ℝ)) * ((1 / (n : ℝ)) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2)))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (n : ℝ) ^ 2) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2))) := by ring

/-- **`Σ 1/|ρ|²` is bounded for every height**: from `countNear g t ≤ C′ log(|t| + 2)`,
`Σ_{|γ| ≤ T} 1/|ρ|² ≤ Σ_{|γ| ≤ 1} 1/|ρ|² + 2 C′ S`. -/
theorem recip_sq_bound (g : ℂ → ℂ) (hg : EntireOne g) {C' : ℝ} (hC'0 : 0 ≤ C')
    (hC' : ∀ t : ℝ, countNear g t ≤ C' * Real.log (|t| + 2)) (T : ℝ) :
    zsumR g T (fun ρ => 1 / ‖ρ‖ ^ 2) ≤ zsumR g 1 (fun ρ => 1 / ‖ρ‖ ^ 2) + 2 * C' * logSqSum := by
  rw [zsumR_eq_of g hg T]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun ρ => |ρ.im| ≤ 1)]
  refine add_le_add ?_ ?_
  · rw [zsumR_eq_of g hg 1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ => by positivity)
    intro ρ hρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    rw [Set.Finite.mem_toFinset]
    obtain ⟨⟨h0, h1, h2, -⟩, h3⟩ := hρ
    exact ⟨h0, h1, h2, h3⟩
  · have hmaps : ∀ ρ ∈ (zerosBox_finite_of g hg T).toFinset.filter (fun ρ => ¬ |ρ.im| ≤ 1),
        (fun ρ : ℂ => ⌊|ρ.im|⌋₊) ρ ∈ Finset.Icc 1 ⌊T⌋₊ := by
      intro ρ hρ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      obtain ⟨⟨-, -, -, h3⟩, h4⟩ := hρ
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor ?_, Nat.floor_le_floor h3⟩
      push_cast; linarith [not_le.mp h4]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
            (1 / (n : ℝ) ^ 2) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2))) := by
          refine Finset.sum_le_sum fun n hn => fiber_bound_sq_of g hg n (Finset.mem_Icc.mp hn).1 _ ?_
          intro ρ hρ
          rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
          obtain ⟨⟨⟨h0, h1, h2, -⟩, -⟩, h5⟩ := hρ
          exact ⟨h0, h1, h2, h5⟩
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, 2 * C' * (Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have e1 : |(n : ℝ) + 1 / 2| = n + 1 / 2 := abs_of_pos (by positivity)
          have e2 : |-((n : ℝ) + 1 / 2)| = n + 1 / 2 := by rw [abs_neg, e1]
          have c1 := hC' ((n : ℝ) + 1 / 2)
          have c2 := hC' (-((n : ℝ) + 1 / 2))
          rw [e1] at c1
          rw [e2] at c2
          have e3 : (n : ℝ) + 1 / 2 + 2 = n + 5 / 2 := by ring
          rw [e3] at c1 c2
          have hn2 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
          calc (1 / (n : ℝ) ^ 2) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2)))
              ≤ (1 / (n : ℝ) ^ 2) * (2 * C' * Real.log ((n : ℝ) + 5 / 2)) :=
                mul_le_mul_of_nonneg_left (by linarith) hn2
            _ = 2 * C' * (Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2) := by ring
      _ = 2 * C' * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, Real.log ((n : ℝ) + 5 / 2) / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * C' * logSqSum :=
          mul_le_mul_of_nonneg_left (summable_log_div_sq.sum_le_tsum _ fun n _ => log_div_sq_nonneg n)
            (by positivity)

/-! ### The Riesz mean of `χ ≠ 1` -/

variable {Q : ℕ} [NeZero Q]

/-- `‖κ(ρ)((1 + h)^{ρ+1} − 1)‖ ≤ 2 (1 + h)^{3/2}/‖ρ‖²` on `Re ρ = ½`. -/
theorem norm_kappa_rieszDiff_sq {h : ℝ} (hh : 0 ≤ h) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖κ ρ * rieszDiff 1 h ρ‖ ≤ 2 * (1 + h) ^ (3 / 2 : ℝ) * (1 / ‖ρ‖ ^ 2) := by
  have hρ0 : 0 < ‖ρ‖ := by have := Complex.re_le_norm ρ; linarith
  have hρ1 : ‖ρ‖ ≤ ‖ρ + 1‖ := by
    rw [← sq_le_sq₀ hρ0.le (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith [hρ]
  have hκ : ‖κ ρ‖ ≤ 1 / ‖ρ‖ ^ 2 := by
    rw [κ, norm_inv, norm_mul, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_left hρ1 hρ0.le)
  have hD := norm_rieszDiff_le' (x := 1) one_pos hh (s := ρ) (by rw [hρ]; norm_num)
  rw [hρ, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hD
  rw [norm_mul]
  calc ‖κ ρ‖ * ‖rieszDiff 1 h ρ‖ ≤ (1 / ‖ρ‖ ^ 2) * (2 * (1 + h) ^ (3 / 2 : ℝ)) :=
        mul_le_mul hκ hD (norm_nonneg _) (by positivity)
    _ = 2 * (1 + h) ^ (3 / 2 : ℝ) * (1 / ‖ρ‖ ^ 2) := by ring

theorem two_term_le {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    a * X + b * Y ≤ (a + b) * (X + Y) := by nlinarith [mul_nonneg ha hY, mul_nonneg hb hX]

theorem rpow_three_halves {y : ℝ} (hy : 0 < y) : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]

set_option maxHeartbeats 1600000 in
/-- **The Riesz mean of `χ ≠ 1`, with one constant for every modulus**: for `y ≥ 2`,
`|ψ₁(y, χ)| ≤ C ((1 + log(Q + 1)) y^{3/2} + (1 + log(Q + 1))²)`. -/
theorem riesz_mean_chi : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 →
    ∀ y : ℝ, 2 ≤ y →
      ‖psi1Chi χ y‖ ≤ C * ((1 + Real.log (Q + 1)) * (y * Real.sqrt y) + (1 + Real.log (Q + 1)) ^ 2) := by
  obtain ⟨Cg, hCg, hgood⟩ := good_height_L
  obtain ⟨Cd, hCd, hdens⟩ := zero_density_L
  obtain ⟨Cℓ, hCℓ, hℓ⟩ := logDeriv_left_line_L
  obtain ⟨K₀, hK₀, hl⟩ := norm_left_edge_f
  set AΛ := ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ with hAΛ
  have hAΛ0 : 0 ≤ AΛ := tsum_nonneg fun n => norm_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hS0 := logSqSum_nonneg
  set cz := Cd / Real.log 2 * (4 * Real.log 2 + 2 * logSqSum) with hcz
  have hcz0 : 0 ≤ cz := by positivity
  refine ⟨2 * cz + 8 * K₀ * Cℓ + 32 * Cg + 2 * AΛ, by positivity, fun Q _ χ hχ y hy => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  set ℓ := Real.log (Q + 1) with hℓdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  set W := (1 + ℓ) ^ 2 with hW
  obtain ⟨hW1, hW1', hW8, hW32⟩ := weight_facts hℓ0
  set g := DirichletCharacter.LFunction χ with hgdef
  have hg := entireOne_L χ hχ
  set Φ : ℂ → ℂ := fun s => -logDeriv g s with hΦ
  set C' := Cd * (ℓ / Real.log 2 + 1) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hdens' : ∀ t : ℝ, countNear g t ≤ C' * Real.log (|t| + 2) := by
    intro t
    have hlt : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have e : Real.log ((Q + 1) * (|t| + 2)) = ℓ + Real.log (|t| + 2) := Real.log_mul (by positivity) (by positivity)
    have h1 : ℓ ≤ ℓ / Real.log 2 * Real.log (|t| + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hlt hℓ0
    calc countNear g t ≤ Cd * Real.log ((Q + 1) * (|t| + 2)) := hdens Q χ hχ t
      _ = Cd * (ℓ + Real.log (|t| + 2)) := by rw [e]
      _ ≤ Cd * (ℓ / Real.log 2 * Real.log (|t| + 2) + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCd
      _ = C' * Real.log (|t| + 2) := by rw [hC']; ring
  -- the low zeros: `Σ_{|γ| ≤ 1} 1/|ρ|² ≤ 4 countNear(0)`, every zero on `Re ρ = ½`
  have hset : zerosBox g 1 = zerosNear g 0 := by
    ext ρ; simp only [zerosBox, zerosNear, Set.mem_ofPred_eq, sub_zero]
  have hcount1 : zsumR g 1 (fun _ => 1) = countNear g 0 := by
    unfold zsumR countNear; rw [hset]; simp only [mul_one]
  have hle4 : zsumR g 1 (fun ρ => 1 / ‖ρ‖ ^ 2) ≤ 4 * zsumR g 1 (fun _ => 1) := by
    rw [zsumR_eq_of g hg, zsumR_eq_of g hg, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hmem := (Set.Finite.mem_toFinset _).mp hρ
    have hre := zero_re_L χ hχ hmem.2.1 hmem.1
    have hn : 1 / 2 ≤ ‖ρ‖ := by have := Complex.re_le_norm ρ; linarith
    have h2 : 1 / ‖ρ‖ ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2) ≤ (analyticOrderNatAt g ρ : ℝ) * 4 :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = 4 * ((analyticOrderNatAt g ρ : ℝ) * 1) := by ring
  have hlow : zsumR g 1 (fun ρ => 1 / ‖ρ‖ ^ 2) ≤ 4 * (C' * Real.log 2) := by
    have h0 := hdens' 0
    rw [abs_zero, zero_add] at h0
    calc _ ≤ 4 * zsumR g 1 (fun _ => 1) := hle4
      _ = 4 * countNear g 0 := by rw [hcount1]
      _ ≤ 4 * (C' * Real.log 2) := by linarith
  have hC'b : C' ≤ Cd / Real.log 2 * (1 + ℓ) := by
    rw [hC']
    have : ℓ / Real.log 2 + 1 ≤ (1 + ℓ) / Real.log 2 := by
      rw [div_add_one hl2.ne', div_le_div_iff_of_pos_right hl2]; linarith
    calc Cd * (ℓ / Real.log 2 + 1) ≤ Cd * ((1 + ℓ) / Real.log 2) := mul_le_mul_of_nonneg_left this hCd
      _ = Cd / Real.log 2 * (1 + ℓ) := by ring
  -- `Σ_{|γ| ≤ T} 1/|ρ|² ≤ cz (1 + ℓ)` for every `T`
  have hzs : ∀ T : ℝ, zsumR g T (fun ρ => 1 / ‖ρ‖ ^ 2) ≤ cz * (1 + ℓ) := by
    intro T
    have h1 := recip_sq_bound g hg hC'0 hdens' T
    calc zsumR g T (fun ρ => 1 / ‖ρ‖ ^ 2) ≤ 4 * (C' * Real.log 2) + 2 * C' * logSqSum := by linarith
      _ = C' * (4 * Real.log 2 + 2 * logSqSum) := by ring
      _ ≤ Cd / Real.log 2 * (1 + ℓ) * (4 * Real.log 2 + 2 * logSqSum) :=
          mul_le_mul_of_nonneg_right hC'b (by positivity)
      _ = cz * (1 + ℓ) := by rw [hcz]; ring
  -- the factor `Φ = −L′/L` on the left line and on `Re s = 2`
  set CΦ := Cℓ * (ℓ + 8) with hCΦ
  have hCΦ0 : 0 ≤ CΦ := by positivity
  have hΦleft : ∀ t : ℝ, ‖Φ ((1 / 4 : ℝ) + t * I)‖ ≤ CΦ * height t ^ (1 / 4 : ℝ) := by
    intro t
    have hq1 : 1 ≤ height t ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by unfold height; linarith [abs_nonneg t]) (by norm_num)
    have e : Real.log ((Q + 1) * (|t| + 2)) = ℓ + Real.log (|t| + 2) := Real.log_mul (by positivity) (by positivity)
    rw [hΦ, norm_neg]
    calc ‖logDeriv g ((1 / 4 : ℝ) + t * I)‖ ≤ Cℓ * Real.log ((Q + 1) * (|t| + 2)) := (hℓ Q χ hχ t).2
      _ = Cℓ * (ℓ + Real.log (|t| + 2)) := by rw [e]
      _ ≤ Cℓ * (ℓ * height t ^ (1 / 4 : ℝ) + 8 * height t ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (log_le_height t)) hCℓ
          calc ℓ = ℓ * 1 := (mul_one _).symm
            _ ≤ ℓ * height t ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hq1 hℓ0
      _ = CΦ * height t ^ (1 / 4 : ℝ) := by rw [hCΦ]; ring
  have hΦ2 : ∀ t : ℝ, ‖Φ (line 2 t)‖ ≤ AΛ := by
    intro t
    show ‖-logDeriv g (line 2 t)‖ ≤ AΛ
    rw [hgdef, ← LSeries_chiLam_eq χ (s := line 2 t) (by rw [line_re]; norm_num)]
    exact norm_LSeries_chiLam_le χ t
  -- base point `1`, `h = y − 1`
  have hy0 : 0 < y := by linarith
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = y - 1 := ⟨_, rfl⟩
  have hh : 0 ≤ h := by linarith
  have hxh : (1 : ℝ) + h = y := by linarith
  have hy2 : 2 ≤ (1 : ℝ) + h := by linarith
  have hy1 : 1 ≤ (1 : ℝ) + h := by linarith
  have hy0' : 0 < (1 : ℝ) + h := by linarith
  obtain ⟨h8y, hpow4⟩ := cube_facts hy2
  have hY2 : 2 ≤ ((1 : ℝ) + h) ^ 3 := by linarith
  obtain ⟨T, hT1, hT2, hTb⟩ := hgood Q χ hχ ((1 + h) ^ 3) hY2
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  have hTn : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0 := fun σ h1 h2 =>
    ⟨(hTb σ h1 h2).1.1, (hTb σ h1 h2).2.1⟩
  have hrect := chi_rect χ hχ (x := 1) (h := h) one_pos hy0' hT0 hTn
  rw [boundaryIntegral] at hrect
  have hpsi := psi1Chi_sub_eq χ (x := 1) one_pos hh
  have hpsi1 : psi1Chi χ 1 = 0 := by simp [psi1Chi]
  set S := ∑ ρ ∈ (zerosBox_finite_of _ (entireOne_L χ hχ) T).toFinset,
    (analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff 1 h ρ) with hS
  set V₂ := verticalEdge (chiKernel χ 1 h) 2 (-T) T with hV₂
  set V₁ := verticalEdge (chiKernel χ 1 h) (1 / 4) (-T) T with hV₁
  set H := horizontalEdge (chiKernel χ 1 h) (-T) (1 / 4) 2 - horizontalEdge (chiKernel χ 1 h) T (1 / 4) 2 with hH
  set Av := avg (fun t => chiKernel χ 1 h (line 2 t)) with hAv
  have hid : psi1Chi χ (1 + h) - psi1Chi χ 1 = -S + V₁ - H + (Av - V₂) := by
    rw [hpsi]
    linear_combination hrect
  -- the zero sum
  have hSb : ‖S‖ ≤ 2 * cz * (1 + ℓ) * y ^ (3 / 2 : ℝ) := by
    have h1 : ‖S‖ ≤ 2 * (1 + h) ^ (3 / 2 : ℝ) * zsumR g T (fun ρ => 1 / ‖ρ‖ ^ 2) := by
      rw [hS, zsumR_eq_of g (entireOne_L χ hχ), Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
      have hmem := (Set.Finite.mem_toFinset _).mp hρ
      have hre := zero_re_L χ hχ hmem.2.1 hmem.1
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt g ρ : ℝ) * ‖κ ρ * rieszDiff 1 h ρ‖
          ≤ (analyticOrderNatAt g ρ : ℝ) * (2 * (1 + h) ^ (3 / 2 : ℝ) * (1 / ‖ρ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (norm_kappa_rieszDiff_sq hh hre) (Nat.cast_nonneg _)
        _ = 2 * (1 + h) ^ (3 / 2 : ℝ) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖ ^ 2)) := by ring
    rw [hxh] at h1
    calc ‖S‖ ≤ 2 * y ^ (3 / 2 : ℝ) * zsumR g T (fun ρ => 1 / ‖ρ‖ ^ 2) := h1
      _ ≤ 2 * y ^ (3 / 2 : ℝ) * (cz * (1 + ℓ)) := mul_le_mul_of_nonneg_left (hzs T) (by positivity)
      _ = 2 * cz * (1 + ℓ) * y ^ (3 / 2 : ℝ) := by ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ 8 * K₀ * Cℓ * (1 + ℓ) * y ^ (3 / 2 : ℝ) := by
    have h1 := hl Φ CΦ hCΦ0 hΦleft 1 h one_pos hh T hT0.le
    have hCΦW : CΦ ≤ 8 * Cℓ * (1 + ℓ) := by
      rw [hCΦ]; nlinarith [mul_nonneg hCℓ hℓ0]
    have hsq : Real.sqrt h * (1 + h) ^ (3 / 4 : ℝ) ≤ y ^ (3 / 2 : ℝ) := by
      rw [hxh]
      have h2 : Real.sqrt h ≤ y ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      have h3 : y ^ (1 / 2 : ℝ) * y ^ (3 / 4 : ℝ) = y ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hy0]; norm_num
      have h4 : y ^ (5 / 4 : ℝ) ≤ y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc Real.sqrt h * y ^ (3 / 4 : ℝ) ≤ y ^ (1 / 2 : ℝ) * y ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = y ^ (5 / 4 : ℝ) := h3
        _ ≤ y ^ (3 / 2 : ℝ) := h4
    have hQ0 : 0 ≤ Real.sqrt h * (1 + h) ^ (3 / 4 : ℝ) := by positivity
    calc ‖V₁‖ ≤ K₀ * CΦ * Real.sqrt h * (1 + h) ^ (3 / 4 : ℝ) := h1
      _ = K₀ * CΦ * (Real.sqrt h * (1 + h) ^ (3 / 4 : ℝ)) := by ring
      _ ≤ K₀ * (8 * Cℓ * (1 + ℓ)) * y ^ (3 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCΦW hK₀) hsq hQ0 (by positivity)
      _ = 8 * K₀ * Cℓ * (1 + ℓ) * y ^ (3 / 2 : ℝ) := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 32 * Cg * W := by
    obtain ⟨B, hB⟩ : ∃ B, B = Cg * Real.log ((Q + 1) * ((1 + h) ^ 3 + 3)) ^ 2 := ⟨_, rfl⟩
    have hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖Φ (σ + T * I)‖ ≤ B ∧ ‖Φ (σ - T * I)‖ ≤ B := by
      intro σ h1 h2
      rw [hΦ, norm_neg, norm_neg, hB]
      exact ⟨(hTb σ h1 h2).1.2, (hTb σ h1 h2).2.2⟩
    have h1 := norm_horizontal_f Φ one_pos hh hy1 hT1' hb
    have hlog2 : Real.log (1 + h) ≤ 1 + h := (Real.log_le_sub_one_of_pos hy0').trans (by linarith)
    have hlog0 : 0 ≤ Real.log ((Q + 1) * ((1 + h) ^ 3 + 3)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have hsplit : Real.log ((Q + 1) * ((1 + h) ^ 3 + 3)) = ℓ + Real.log ((1 + h) ^ 3 + 3) :=
      Real.log_mul (by positivity) (by positivity)
    have hlog : Real.log ((1 + h) ^ 3 + 3) ≤ 4 * Real.log (1 + h) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow4
    have hBb : B ≤ 2 * Cg * (ℓ ^ 2 + 16 * (1 + h) ^ 2) := by
      have h5 : Real.log ((Q + 1) * ((1 + h) ^ 3 + 3)) ≤ ℓ + 4 * (1 + h) := by rw [hsplit]; linarith
      have h6 : Real.log ((Q + 1) * ((1 + h) ^ 3 + 3)) ^ 2 ≤ 2 * (ℓ ^ 2 + 16 * (1 + h) ^ 2) := by
        calc _ ≤ (ℓ + 4 * (1 + h)) ^ 2 := pow_le_pow_left₀ hlog0 h5 2
          _ ≤ 2 * (ℓ ^ 2 + (4 * (1 + h)) ^ 2) := sq_add_le_two
          _ = 2 * (ℓ ^ 2 + 16 * (1 + h) ^ 2) := by ring
      calc B = Cg * Real.log ((Q + 1) * ((1 + h) ^ 3 + 3)) ^ 2 := hB
        _ ≤ Cg * (2 * (ℓ ^ 2 + 16 * (1 + h) ^ 2)) := mul_le_mul_of_nonneg_left h6 hCg
        _ = 2 * Cg * (ℓ ^ 2 + 16 * (1 + h) ^ 2) := by ring
    have hy3 : (1 + h) ^ (3 : ℝ) = (1 + h) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hy3] at h1
    have hpos3 : 0 < (1 + h) ^ 3 := by positivity
    have hfrac := frac_cube_le hy2 hT1
    calc ‖H‖ ≤ B * (2 * (1 + h) ^ 3 / T ^ 2) := h1
      _ ≤ (2 * Cg * (ℓ ^ 2 + 16 * (1 + h) ^ 2)) * (2 / (1 + h) ^ 3) :=
          mul_le_mul hBb hfrac (by positivity) (by positivity)
      _ = 4 * Cg * ℓ ^ 2 * (1 / (1 + h) ^ 3) + 64 * Cg * (1 / (1 + h)) := by field_simp; ring
      _ ≤ 4 * Cg * ℓ ^ 2 * 1 + 64 * Cg * (1 / 2) := by
          gcongr
          rw [div_le_iff₀ hpos3]; linarith
      _ = Cg * (4 * ℓ ^ 2 + 32) := by ring
      _ ≤ Cg * (32 * W) := mul_le_mul_of_nonneg_left hW32 hCg
      _ = 32 * Cg * W := by ring
  -- the tail
  have hTlb : ‖Av - V₂‖ ≤ 2 * AΛ := by
    have := norm_tail_f Φ hAΛ0 hΦ2 one_pos hh (integrable_chiKernel_two χ one_pos hh) hT1'
    have hy3 : (1 + h) ^ (3 : ℝ) ≤ T := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT1
    calc ‖Av - V₂‖ ≤ 2 * AΛ * (1 + h) ^ (3 : ℝ) / T := this
      _ ≤ 2 * AΛ := by rw [div_le_iff₀ hT0]; exact mul_le_mul_of_nonneg_left hy3 (by positivity)
  -- together
  have hAW : 2 * AΛ ≤ 2 * AΛ * W := le_mul_of_one_le_right (by positivity) hW1'
  have hfin : psi1Chi χ y = -S + V₁ - H + (Av - V₂) := by rw [← hid, hpsi1, sub_zero, hxh]
  rw [hfin, ← rpow_three_halves hy0]
  have hY0 : 0 ≤ (1 + ℓ) * y ^ (3 / 2 : ℝ) := by positivity
  have hW0 : 0 ≤ W := by positivity
  calc ‖-S + V₁ - H + (Av - V₂)‖ ≤ ‖S‖ + ‖V₁‖ + ‖H‖ + ‖Av - V₂‖ := by
        have e1 := norm_add_le (-S + V₁ - H) (Av - V₂)
        have e2 := norm_sub_le (-S + V₁) H
        have e3 := norm_add_le (-S) V₁
        rw [norm_neg] at e3
        linarith
    _ ≤ (2 * cz + 8 * K₀ * Cℓ) * ((1 + ℓ) * y ^ (3 / 2 : ℝ)) + (32 * Cg + 2 * AΛ) * W := by
        have e : (2 * cz + 8 * K₀ * Cℓ) * ((1 + ℓ) * y ^ (3 / 2 : ℝ)) + (32 * Cg + 2 * AΛ) * W =
            2 * cz * (1 + ℓ) * y ^ (3 / 2 : ℝ) + 8 * K₀ * Cℓ * (1 + ℓ) * y ^ (3 / 2 : ℝ) + 32 * Cg * W +
              2 * AΛ * W := by ring
        rw [e]; linarith
    _ ≤ (2 * cz + 8 * K₀ * Cℓ + (32 * Cg + 2 * AΛ)) * ((1 + ℓ) * y ^ (3 / 2 : ℝ) + W) :=
        two_term_le (by positivity) (by positivity) hY0 hW0
    _ = (2 * cz + 8 * K₀ * Cℓ + 32 * Cg + 2 * AΛ) * ((1 + ℓ) * y ^ (3 / 2 : ℝ) + W) := by ring

/-! ### The trivial character, orthogonality, positivity -/

theorem rieszW_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ rieszW w y :=
  Finset.sum_nonneg fun n hn => mul_nonneg (hw n) (by
    have : (n : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy)
    linarith)

theorem rieszW_le_mul_sumW (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {y : ℝ} : rieszW w y ≤ y * sumW w y := by
  unfold rieszW sumW
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg (hw n) h0]

/-- **The Riesz mean of `ℚ` from below**: `ψ₁(y) ≥ (3/8) y² − C₀ y √y log² y` for `y ≥ 4`, from von Koch's Riesz
difference between `y/2` and `y` and `ψ₁(y/2) ≥ 0`. -/
theorem rieszW_vonMangoldt_ge : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y : ℝ, 4 ≤ y →
    3 / 8 * y ^ 2 - C₀ * (y * Real.sqrt y * Real.log y ^ 2) ≤ rieszW (fun n => Λ n) y := by
  obtain ⟨g, hd, hg1, he, -⟩ := RH.InputJoins.DedekindFE.exists_continuation_erh_fe ℚ
  obtain ⟨C, hC, hE⟩ := riesz_error ℚ g ⟨hd, hg1, he⟩
  refine ⟨3 * C, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have e0 := hE (y / 2) (y / 2) (by linarith) (by linarith) le_rfl
  rw [show y / 2 + y / 2 = y by ring] at e0
  rw [← rieszW_vonMangoldt, ← rieszW_vonMangoldt] at e0
  have hnn : 0 ≤ rieszW (fun n => Λ n) (y / 2) :=
    rieszW_nonneg _ (fun n => ArithmeticFunction.vonMangoldt_nonneg) (by linarith)
  have hL1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]; linarith [Real.exp_one_lt_d9]
  have hL2 : 1 ≤ Real.log y ^ 2 := by nlinarith
  have hs1 : 1 ≤ Real.sqrt y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hys : 1 ≤ y * Real.sqrt y := by nlinarith
  have hP : y / 2 * Real.sqrt y * Real.log y ^ 2 ≤ y * Real.sqrt y * Real.log y ^ 2 := by
    have : 0 ≤ Real.sqrt y * Real.log y ^ 2 := by positivity
    nlinarith
  have hQ : Real.sqrt (y / 2) * y ^ (3 / 4 : ℝ) ≤ y * Real.sqrt y * Real.log y ^ 2 := by
    have h1 : Real.sqrt (y / 2) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
    have h2 : y ^ (3 / 4 : ℝ) ≤ y := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ y) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have h3 : Real.sqrt (y / 2) * y ^ (3 / 4 : ℝ) ≤ Real.sqrt y * y :=
      mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
    have h5 : Real.sqrt y * y ≤ y * Real.sqrt y * Real.log y ^ 2 := by
      rw [mul_comm (Real.sqrt y) y]; exact le_mul_of_one_le_right (by positivity) hL2
    linarith
  have h1 : (1 : ℝ) ≤ y * Real.sqrt y * Real.log y ^ 2 := hys.trans (le_mul_of_one_le_right (by positivity) hL2)
  have hE3 : C * (y / 2 * Real.sqrt y * Real.log y ^ 2 + Real.sqrt (y / 2) * y ^ (3 / 4 : ℝ) + 1) ≤
      C * (3 * (y * Real.sqrt y * Real.log y ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hlow := (abs_le.mp (e0.trans hE3)).1
  have e2 : (y ^ 2 - (y / 2) ^ 2) / 2 = 3 / 8 * y ^ 2 := by ring
  rw [e2] at hlow
  linarith

/-- **Orthogonality, one-sided**: `ψ₁(y, 1) ≤ φ(Q) ψ₁(y; Q, a) + φ(Q) M` when every `|ψ₁(y, χ)|`, `χ ≠ 1`, is at most
`M`. -/
theorem trivial_le_AP {a : ZMod Q} (ha : IsUnit a) {y : ℝ} (hy : 0 ≤ y) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → ‖psi1Chi χ y‖ ≤ M) :
    rieszW (fun n => Λ n) y - rieszW (badW Q) y ≤
      Q.totient * rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y + Q.totient * M := by
  classical
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hφc : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < Q.totient).ne'
  have hR := rieszW_residueClass ha y
  have hinv : IsUnit a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  have hsum : ∑ χ : DirichletCharacter ℂ Q, χ a⁻¹ * psi1Chi χ y =
      psi1Chi (1 : DirichletCharacter ℂ Q) y + ∑ χ ∈ Finset.univ.erase 1, χ a⁻¹ * psi1Chi χ y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), MulChar.one_apply hinv, one_mul]
  have hid : psi1Chi (1 : DirichletCharacter ℂ Q) y =
      (Q.totient : ℂ) * ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y : ℝ) : ℂ) -
        ∑ χ ∈ Finset.univ.erase 1, χ a⁻¹ * psi1Chi χ y := by
    rw [hR, hsum, ← mul_assoc, mul_inv_cancel₀ hφc, one_mul]; ring
  have hrest : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), χ a⁻¹ * psi1Chi χ y‖ ≤
      (Q.totient : ℝ) * M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => M) fun χ hχ => ?_).trans ?_)
    · rw [norm_mul]
      calc ‖χ a⁻¹‖ * ‖psi1Chi χ y‖ ≤ 1 * M :=
            mul_le_mul (DirichletCharacter.norm_le_one χ _) (hM χ (Finset.ne_of_mem_erase hχ)) (norm_nonneg _)
              zero_le_one
        _ = M := one_mul _
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card_erase_one_le hM0
  have hRnn : 0 ≤ rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y :=
    rieszW_nonneg _ (ArithmeticFunction.vonMangoldt.residueClass_nonneg a) hy
  rw [psi1Chi_one] at hid
  have hn := congrArg norm hid
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  have hsub := norm_sub_le ((Q.totient : ℂ) * ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y : ℝ) : ℂ))
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), χ a⁻¹ * psi1Chi χ y)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRnn] at hsub
  have := le_abs_self (rieszW (fun n => Λ n) y - rieszW (badW Q) y)
  linarith

/-- **No prime of the progression up to `y`**: then its Riesz mean is at most `2 y √y log y`. -/
theorem rieszW_residueClass_le_of_no_prime {a : ZMod Q} {y : ℝ} (hy : 1 ≤ y)
    (h : ∀ p : ℕ, p.Prime → (p : ZMod Q) = a → y < p) :
    rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y ≤ 2 * (y * Real.sqrt y * Real.log y) := by
  have h1 := rieszW_le_mul_sumW _ (ArithmeticFunction.vonMangoldt.residueClass_nonneg a) (y := y)
  have h2 := psiAP_le_of_no_prime hy h
  unfold psiAP at h2
  calc _ ≤ y * sumW (ArithmeticFunction.vonMangoldt.residueClass a) y := h1
    _ ≤ y * (2 * Real.sqrt y * Real.log y) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 2 * (y * Real.sqrt y * Real.log y) := by ring

/-! ### The size -/

/-- `64 log k + 128 ≤ k` for `k ≥ 129²`. -/
theorem log_k_le {k : ℝ} (hk : 129 ^ 2 ≤ k) : 64 * Real.log k + 128 ≤ k := by
  have hk0 : 0 < k := by linarith
  have hs : 129 ≤ Real.sqrt k := by
    rw [show (129 : ℝ) = Real.sqrt (129 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hk
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hlog : Real.log k ≤ 2 * Real.sqrt k := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk0)
    rw [Real.log_sqrt hk0.le] at this
    linarith
  nlinarith

/-- `log² s ≤ 16 √s` for `s ≥ 1`. -/
theorem log_sq_le_sqrt {s : ℝ} (hs : 1 ≤ s) : Real.log s ^ 2 ≤ 16 * Real.sqrt s := by
  have hs0 : 0 < s := by linarith
  have h1 := Real.log_le_rpow_div hs0.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hl0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have h2 : Real.log s ≤ 4 * s ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv, show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num] at h1; linarith
  have h3 : (s ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, Real.sqrt_eq_rpow]; norm_num
  calc Real.log s ^ 2 ≤ (4 * s ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 h2 2
    _ = 16 * (s ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = 16 * Real.sqrt s := by rw [h3]

/-- **The five terms against `(3/8) s⁴`**: each is at most `s⁴/16` at `s = k φ L`, so the inequality fails. -/
theorem sharp_contra {C₀ Cm k φ L s lg : ℝ} (hCm : 0 ≤ Cm) (hφ : 1 ≤ φ) (hL : 1 ≤ L)
    (hs : s = k * φ * L) (hk64 : 64 ≤ k) (hkCm : 16 * Cm ≤ k)
    (hlgs : lg ≤ s) (hlg64 : 64 * lg ≤ k * L) (hT1 : 64 * C₀ * lg ^ 2 ≤ s)
    (hmain : 3 / 8 * s ^ 4 ≤ 4 * C₀ * s ^ 3 * lg ^ 2 + 4 * L * s ^ 2 * lg + 4 * φ * s ^ 3 * lg +
      φ * Cm * L * s ^ 3 + φ * Cm * L ^ 2) : False := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs3 : 0 ≤ s ^ 3 / 16 := by positivity
  have hkL : k * L ≤ s := by rw [hs, mul_right_comm]; exact le_mul_of_one_le_right (by positivity) hφ
  have hks : k ≤ s := (le_mul_of_one_le_right hk0.le hL).trans hkL
  have t1 : 4 * C₀ * s ^ 3 * lg ^ 2 ≤ s ^ 4 / 16 := by
    have a1 := mul_le_mul_of_nonneg_left hT1 hs3
    have e1 : s ^ 3 / 16 * (64 * C₀ * lg ^ 2) = 4 * C₀ * s ^ 3 * lg ^ 2 := by ring
    have e2 : s ^ 3 / 16 * s = s ^ 4 / 16 := by ring
    linarith
  have hsL : 64 * L ≤ s := (mul_le_mul_of_nonneg_right hk64 hL0).trans hkL
  have t2 : 4 * L * s ^ 2 * lg ≤ s ^ 4 / 16 := by
    have a1 : 4 * L * s ^ 2 * lg ≤ 4 * L * s ^ 2 * s := mul_le_mul_of_nonneg_left hlgs (by positivity)
    have a2 := mul_le_mul_of_nonneg_left hsL hs3
    have e1 : s ^ 3 / 16 * (64 * L) = 4 * L * s ^ 2 * s := by ring
    have e2 : s ^ 3 / 16 * s = s ^ 4 / 16 := by ring
    linarith
  have t3 : 4 * φ * s ^ 3 * lg ≤ s ^ 4 / 16 := by
    have a1 := mul_le_mul_of_nonneg_left hlg64 (by positivity : (0 : ℝ) ≤ φ * s ^ 3 / 16)
    have e1 : φ * s ^ 3 / 16 * (64 * lg) = 4 * φ * s ^ 3 * lg := by ring
    have e2 : φ * s ^ 3 / 16 * (k * L) = s ^ 4 / 16 := by rw [hs]; ring
    linarith
  have t4 : φ * Cm * L * s ^ 3 ≤ s ^ 4 / 16 := by
    have a1 := mul_le_mul_of_nonneg_left hkCm (by positivity : (0 : ℝ) ≤ φ * L * s ^ 3 / 16)
    have e1 : φ * L * s ^ 3 / 16 * (16 * Cm) = φ * Cm * L * s ^ 3 := by ring
    have e2 : φ * L * s ^ 3 / 16 * k = s ^ 4 / 16 := by rw [hs]; ring
    linarith
  have t5 : φ * Cm * L ^ 2 ≤ s ^ 4 / 16 := by
    have hs1 : φ * L ≤ s := by rw [hs, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hk1
    have hs2 : L ≤ s := (le_mul_of_one_le_left hL0 hφ).trans hs1
    have hsone : 1 ≤ s := hL.trans hs2
    have hφL : φ * L ^ 2 ≤ s ^ 3 := by
      calc φ * L ^ 2 = φ * L * L * 1 := by ring
        _ ≤ s * s * s := mul_le_mul (mul_le_mul hs1 hs2 hL0 hs0.le) hsone zero_le_one (by positivity)
        _ = s ^ 3 := by ring
    have h16 : 16 * Cm ≤ s := hkCm.trans hks
    have a1 : Cm * (φ * L ^ 2) ≤ Cm * s ^ 3 := mul_le_mul_of_nonneg_left hφL hCm
    have a2 := mul_le_mul_of_nonneg_left h16 hs3
    have e1 : s ^ 3 / 16 * (16 * Cm) = Cm * s ^ 3 := by ring
    have e2 : s ^ 3 / 16 * s = s ^ 4 / 16 := by ring
    have e3 : φ * Cm * L ^ 2 = Cm * (φ * L ^ 2) := by ring
    linarith
  have hs4 : 0 < s ^ 4 := by positivity
  linarith

set_option maxHeartbeats 800000 in
/-- **The least prime in an arithmetic progression at the classical GRH size**, from the tree's GRH: there is one `K`
such that for every modulus `Q ≥ 1` and every unit `a` mod `Q`, some prime `p ≡ a mod Q` has
`p ≤ K (φ(Q) (1 + log(Q + 1)))²`. -/
theorem least_prime_AP_sharp : ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a →
    ∃ p : ℕ, p.Prime ∧ (p : ZMod Q) = a ∧ (p : ℝ) ≤ K * (Q.totient * (1 + Real.log (Q + 1))) ^ 2 := by
  obtain ⟨C₀, hC₀, hlowQ⟩ := rieszW_vonMangoldt_ge
  obtain ⟨Cm, hCm, hmean⟩ := riesz_mean_chi
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (1024 * C₀) ^ 2 + 129 ^ 2 + 16 * Cm + 64 := ⟨_, rfl⟩
  have hC2 := sq_nonneg (1024 * C₀)
  have hk0 : 0 < k := by rw [hk]; linarith
  have hk64 : 64 ≤ k := by rw [hk]; linarith
  have hk129 : 129 ^ 2 ≤ k := by rw [hk]; linarith
  have hkCm : 16 * Cm ≤ k := by rw [hk]; linarith
  have hkC : (1024 * C₀) ^ 2 ≤ k := by rw [hk]; linarith
  refine ⟨k ^ 2, by positivity, fun Q _ a ha => ?_⟩
  by_contra! hne
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + Real.log ((Q : ℝ) + 1) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Q.totient := ⟨_, rfl⟩
  have hφ1 : 1 ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hφQ : φ ≤ Q := by rw [hφ]; exact_mod_cast Nat.totient_le Q
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = k * φ * L := ⟨_, rfl⟩
  have hφL : 1 ≤ φ * L := one_le_mul_of_one_le_of_one_le hφ1 hL1
  have hks : k ≤ s := by rw [hs, mul_assoc]; exact le_mul_of_one_le_right hk0.le hφL
  have hs64 : 64 ≤ s := hk64.trans hks
  have hs0 : 0 < s := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = s * s := ⟨_, rfl⟩
  have hyK : k ^ 2 * (φ * L) ^ 2 = y := by rw [hy, hs]; ring
  rw [← hL, ← hφ, hyK] at hne
  have hy4 : 4 ≤ y := by
    have := mul_le_mul hs64 hs64 (by norm_num) hs0.le
    rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hsq : Real.sqrt y = s := by rw [hy]; exact Real.sqrt_mul_self hs0.le
  obtain ⟨lg, hlg⟩ : ∃ lg : ℝ, lg = Real.log s := ⟨_, rfl⟩
  have hlogy : Real.log y = 2 * lg := by rw [hy, hlg, Real.log_mul hs0.ne' hs0.ne']; ring
  -- (i) the trivial character from below
  have f1 := hlowQ y hy4
  rw [hsq, hlogy, hy] at f1
  -- (ii) the bad primes
  have f2 : rieszW (badW Q) y ≤ y * (2 * L * Real.log y) := by
    have h1 := rieszW_le_mul_sumW (badW Q) badW_nonneg (y := y)
    have h2 := sumW_bad_le (Q := Q) (y := y) (by linarith)
    have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have h3 : 2 * Real.log ((Q : ℝ) + 1) * Real.log y ≤ 2 * L * Real.log y :=
      mul_le_mul_of_nonneg_right (by linarith) hly
    calc rieszW (badW Q) y ≤ y * sumW (badW Q) y := h1
      _ ≤ y * (2 * L * Real.log y) := mul_le_mul_of_nonneg_left (h2.trans h3) hy0.le
  rw [hlogy, hy] at f2
  -- (iii) the progression's Riesz mean with no prime
  have f3 := rieszW_residueClass_le_of_no_prime (a := a) (by linarith) hne
  rw [hsq, hlogy] at f3
  -- (iv) the nontrivial characters
  have hMb : ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → ‖psi1Chi χ y‖ ≤ Cm * (L * (y * s) + L ^ 2) := by
    intro χ hχ
    have := hmean Q χ hχ y (by linarith)
    rw [← hL, hsq] at this
    exact this
  have hM0 : 0 ≤ Cm * (L * (y * s) + L ^ 2) := by positivity
  -- (v) orthogonality
  have f4 := trivial_le_AP ha hy0.le hM0 hMb
  rw [← hφ] at f4
  rw [hy] at f3 f4
  -- the inequality in `s` and `lg`
  have hR := mul_le_mul_of_nonneg_left f3 (by linarith : (0 : ℝ) ≤ φ)
  have hmain : 3 / 8 * s ^ 4 ≤ 4 * C₀ * s ^ 3 * lg ^ 2 + 4 * L * s ^ 2 * lg + 4 * φ * s ^ 3 * lg +
      φ * Cm * L * s ^ 3 + φ * Cm * L ^ 2 := by
    linarith [f1, f2, f4, hR]
  -- the sizes of `lg`
  have hlgs : lg ≤ s := by rw [hlg]; linarith [Real.log_le_sub_one_of_pos hs0]
  have hlg64 : 64 * lg ≤ k * L := by
    have hlk : 64 * Real.log k + 128 ≤ k := log_k_le hk129
    have hlk0 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    have hlφ : Real.log φ ≤ L := by
      have h1 : Real.log φ ≤ Real.log ((Q : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
      linarith
    have hlL : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)]
    have hsplit : lg = Real.log k + Real.log φ + Real.log L := by
      rw [hlg, hs, Real.log_mul (by positivity) (by linarith), Real.log_mul hk0.ne' (by linarith)]
    have h1 : 64 * Real.log k ≤ 64 * Real.log k * L := le_mul_of_one_le_right (by positivity) hL1
    have h2 : (64 * Real.log k + 128) * L ≤ k * L := mul_le_mul_of_nonneg_right hlk (by linarith)
    linarith
  have hT1 : 64 * C₀ * lg ^ 2 ≤ s := by
    have hl := log_sq_le_sqrt (by linarith : (1 : ℝ) ≤ s)
    rw [← hlg] at hl
    have hsk : (1024 * C₀) ^ 2 ≤ s := hkC.trans hks
    have hsq2 : 1024 * C₀ ≤ Real.sqrt s := by
      rw [show 1024 * C₀ = Real.sqrt ((1024 * C₀) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hsk
    have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    have a1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 64 * C₀)
    have a2 := mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg s)
    linarith
  exact sharp_contra hCm hφ1 hL1 hs hk64 hkCm hlgs hlg64 hT1 hmain

end RH.PrimesInAP

end
