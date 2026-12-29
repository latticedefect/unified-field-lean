import Vendor.Whole.Dec29.ThroatNodes.IntegerMoments

/-!
# LadderMoments: up the rungs by four, the tower's moments are the moments of `|Γ(n/4 + it/2)|²` for every rank `n ≢ 3 (mod 4)`

Tom 2026-12-29: "take it higher rungs". The ladder of division algebras stops at 8, but the tower `b_m = √(m(m − 1 + n/2))` and its throat
`(1/√cosh u)ⁿ` exist at every rank `n`. One step climbs four ranks:

* **`gN_add_four`**: `|Γ(n/4 + 1 + it/2)|² = ((n/4)² + t²/4) |Γ(n/4 + it/2)|²` (`Γ(z + 1) = zΓ(z)`).
* **`deriv_deriv_thrN`**: with `k = n/2`, `(sechᵏ)'' = k² sechᵏ − k(k + 1) sech^{k+2}`, so `((n/4)² − ¼ d²/du²) sechᵏ = (k(k + 1)/4) sech^{k+2}`: on the
  throat, multiplying the measure by `(n/4)² + t²/4` climbs four ranks.
* **`tower_add_four`**: `⟨e₀, Jʲ e₀⟩_{n+4} = (k² ⟨e₀, Jʲ e₀⟩_n + ⟨e₀, J^{j+2} e₀⟩_n) / (k(k + 1))`.
* **`ladder_step`**: if the rank-`n` moments are `c ∫ tʲ |Γ(n/4 + it/2)|² dt`, the rank-`(n + 4)` moments are `(16c/(n(n + 2))) ∫ tʲ |Γ((n + 4)/4 + it/2)|² dt`.
* **`ladder_moments`**: from the bases `n = 1, 2, 4` (`integers_moments`, `gaussian_moments`, `hurwitz_moments`), for every `n ≥ 1` with
  `n % 4 ≠ 3` there is `c > 0` with `⟨e₀, Jʲ e₀⟩ = c ∫ tʲ |Γ(n/4 + it/2)|² dt` for all `j`. **`ladder_cut_gauss`**: the tower cut at `N` is the Gauss rule
  of that measure. **`lattice_rungs_gauss`**: at the lattice ranks `16, 24, 32`.

**What is left.** The ranks `3, 7, 11, …`: the step is the same, but the base `|Γ(¾ + it/2)|²` is neither a closed form nor in the tree's
Plancherel identities (rank 1 only), and the convolution `g₁ ⋆ g₂` that would give it is Barnes' first lemma, which the tree does not have.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open MeasureTheory Real Filter Topology

/-! ## 1. The weight of rank `n` and the Gamma step -/

/-- The rank-`n` weight `|Γ(n/4 + it/2)|²`. -/
def gN (n : ℕ) (t : ℝ) : ℝ := ‖Complex.Gamma (((n / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2

theorem gN_one : gN 1 = g1 := by
  funext t; unfold gN g1; congr 3; push_cast; ring

theorem gN_two : gN 2 = g2 := by
  funext t; unfold gN g2; congr 3; push_cast; ring

theorem gN_four : gN 4 = g4 := by
  funext t; unfold gN g4; congr 3; push_cast; ring

theorem gN_eight : gN 8 = g8 := by
  funext t; unfold gN g8; congr 3; push_cast; ring

theorem gN_nonneg (n : ℕ) (t : ℝ) : 0 ≤ gN n t := sq_nonneg _

/-- **`|Γ(n/4 + 1 + it/2)|² = ((n/4)² + t²/4) |Γ(n/4 + it/2)|²`** for `n ≥ 1`. -/
theorem gN_add_four {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : gN (n + 4) t = ((n / 4 : ℝ) ^ 2 + t ^ 2 / 4) * gN n t := by
  set z : ℂ := ((n / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [hz] at this
    simp at this
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
  have e : (((n + 4 : ℕ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I = z + 1 := by rw [hz]; push_cast; ring
  unfold gN
  rw [e, h1, norm_mul, mul_pow, ← hz]
  congr 1
  rw [hz, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-! ## 2. The throat ODE -/

/-- `h = 1/√cosh`. -/
theorem hasDerivAt_isqrt_cosh (u : ℝ) :
    HasDerivAt (fun x => (√(Real.cosh x))⁻¹) (-(1 / 2) * Real.tanh u * (√(Real.cosh u))⁻¹) u := by
  have hc := Real.cosh_pos u
  have hs : 0 < √(Real.cosh u) := Real.sqrt_pos.mpr hc
  have h1 := ((Real.hasDerivAt_cosh u).sqrt hc.ne').inv hs.ne'
  convert h1 using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsq : √(Real.cosh u) ^ 2 = Real.cosh u := Real.sq_sqrt hc.le
  field_simp
  rw [hsq]

/-- `(hⁿ)' = −(n/2) tanh · hⁿ`. -/
theorem hasDerivAt_isqrt_cosh_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x => (√(Real.cosh x))⁻¹ ^ n) (-(n / 2 : ℝ) * Real.tanh u * (√(Real.cosh u))⁻¹ ^ n) u := by
  have h := (hasDerivAt_isqrt_cosh u).pow n
  convert h using 1
  rcases n with _ | n
  · simp
  · push_cast
    rw [pow_succ]
    ring

/-- `tanh² = 1 − h⁴` and `sech² = h⁴`. -/
theorem isqrt_cosh_four (u : ℝ) : (√(Real.cosh u))⁻¹ ^ 4 = (Real.cosh u)⁻¹ ^ 2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, inv_pow, Real.sq_sqrt (Real.cosh_pos u).le, inv_pow]

/-- **The throat ODE**: with `k = n/2`, `(thrN n)'' = k² thrN n − k(k + 1) thrN (n + 4)`. -/
theorem deriv_deriv_thrN (n : ℕ) :
    deriv (deriv (thrN n)) = fun u => ((n / 2 : ℝ) ^ 2 : ℂ) * thrN n u - ((n / 2 : ℝ) * (n / 2 + 1) : ℝ) * thrN (n + 4) u := by
  have d1 : deriv (thrN n) = fun u => (((-(n / 2 : ℝ)) * Real.tanh u * (√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ) := by
    funext u
    exact ((hasDerivAt_isqrt_cosh_pow n u).ofReal_comp).deriv
  funext u
  rw [d1]
  have hR : HasDerivAt (fun x => (-(n / 2 : ℝ)) * Real.tanh x * (√(Real.cosh x))⁻¹ ^ n)
      ((-(n / 2 : ℝ)) * (Real.cosh u)⁻¹ ^ 2 * (√(Real.cosh u))⁻¹ ^ n +
        (-(n / 2 : ℝ)) * Real.tanh u * (-(n / 2 : ℝ) * Real.tanh u * (√(Real.cosh u))⁻¹ ^ n)) u := by
    have := ((hasDerivAt_tanh' u).const_mul (-(n / 2 : ℝ))).mul (hasDerivAt_isqrt_cosh_pow n u)
    exact this
  rw [hR.ofReal_comp.deriv]
  have hc := (Real.cosh_pos u).ne'
  have ht2 : Real.tanh u ^ 2 = 1 - (Real.cosh u)⁻¹ ^ 2 := by
    have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have hreal : (-(n / 2 : ℝ)) * (Real.cosh u)⁻¹ ^ 2 * (√(Real.cosh u))⁻¹ ^ n +
        (-(n / 2 : ℝ)) * Real.tanh u * (-(n / 2 : ℝ) * Real.tanh u * (√(Real.cosh u))⁻¹ ^ n) =
      (n / 2 : ℝ) ^ 2 * (√(Real.cosh u))⁻¹ ^ n - (n / 2 : ℝ) * (n / 2 + 1) * (√(Real.cosh u))⁻¹ ^ (n + 4) := by
    rw [pow_add, isqrt_cosh_four]
    have e : (-(n / 2 : ℝ)) * Real.tanh u * (-(n / 2 : ℝ) * Real.tanh u * (√(Real.cosh u))⁻¹ ^ n) =
        (n / 2 : ℝ) ^ 2 * Real.tanh u ^ 2 * (√(Real.cosh u))⁻¹ ^ n := by ring
    rw [e, ht2]; ring
  rw [hreal, thrN, thrN]
  push_cast
  ring

/-! ## 3. The step `n → n + 4` -/

/-- **The tower climbs four ranks**: `⟨e₀, Jʲ e₀⟩_{n+4} = (k² ⟨e₀, Jʲ e₀⟩_n + ⟨e₀, J^{j+2} e₀⟩_n)/(k(k + 1))`, `k = n/2`. -/
theorem tower_add_four {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    moment (n + 4) j = ((n / 2 : ℝ) ^ 2 * moment n j + moment n (j + 2)) / ((n / 2 : ℝ) * (n / 2 + 1)) := by
  have hk : (0 : ℝ) < (n / 2 : ℝ) * (n / 2 + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  set A : ℝ := (n / 2 : ℝ) ^ 2 with hA
  set B : ℝ := (n / 2 : ℝ) * (n / 2 + 1) with hB
  have hthr : thrN (n + 4) = fun u => ((A / B : ℝ) : ℂ) * thrN n u - ((1 / B : ℝ) : ℂ) * deriv (deriv (thrN n)) u := by
    funext u
    rw [deriv_deriv_thrN]
    have hBC : ((B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    rw [hA, hB]
    push_cast
    ring
  have h := iteratedDeriv_throat (n + 4) j
  change iteratedDeriv j (thrN (n + 4)) 0 = _ at h
  have hdd : ContDiff ℝ j (deriv (deriv (thrN n))) := by
    rw [deriv_deriv_thrN]
    exact (contDiff_const.mul (contDiff_thrN n j)).sub (contDiff_const.mul (contDiff_thrN (n + 4) j))
  rw [hthr] at h
  have e : (fun u => ((A / B : ℝ) : ℂ) * thrN n u - ((1 / B : ℝ) : ℂ) * deriv (deriv (thrN n)) u) =
      (fun u => ((A / B : ℝ) : ℂ) * thrN n u) - (fun u => ((1 / B : ℝ) : ℂ) * deriv (deriv (thrN n)) u) := rfl
  rw [e, iteratedDeriv_sub ((contDiff_const.mul (contDiff_thrN n j)).contDiffAt) ((contDiff_const.mul hdd).contDiffAt),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at h
  have h4 : iteratedDeriv j (thrN n) 0 = Complex.I ^ j * (moment n j : ℂ) := iteratedDeriv_throat n j
  have h42 : iteratedDeriv j (deriv (deriv (thrN n))) 0 = Complex.I ^ (j + 2) * (moment n (j + 2) : ℂ) := by
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact iteratedDeriv_throat n (j + 2)
  rw [h4, h42] at h
  have h2 : Complex.I ^ j * (moment (n + 4) j : ℂ) =
      Complex.I ^ j * (((A * moment n j + moment n (j + 2)) / B : ℝ) : ℂ) := by
    rw [← h, pow_add, Complex.I_sq]
    push_cast
    ring
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) h2

/-- The statement climbed: every moment of the rank-`n` weight is finite and the tower's moments are `c` times them. -/
def LadderAt (n : ℕ) : Prop :=
  (∀ j : ℕ, Integrable (fun t : ℝ => t ^ j * gN n t)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, moment n j = c * ∫ t : ℝ, t ^ j * gN n t

/-- **One step up the ladder**: `LadderAt n → LadderAt (n + 4)`, with `c_{n+4} = 16 c_n/(n(n + 2))`. -/
theorem ladder_step {n : ℕ} (hn : 1 ≤ n) (h : LadderAt n) : LadderAt (n + 4) := by
  obtain ⟨hi, c, hc, hm⟩ := h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsplit : ∀ j : ℕ, (fun t : ℝ => t ^ j * gN (n + 4) t) =
      fun t => (n / 4 : ℝ) ^ 2 * (t ^ j * gN n t) + 1 / 4 * (t ^ (j + 2) * gN n t) := by
    intro j; funext t; rw [gN_add_four hn]; ring
  have hint : ∀ j : ℕ, Integrable (fun t : ℝ => t ^ j * gN (n + 4) t) := by
    intro j; rw [hsplit j]; exact ((hi j).const_mul _).add ((hi (j + 2)).const_mul _)
  refine ⟨hint, 16 * c / (n * (n + 2)), by positivity, fun j => ?_⟩
  rw [tower_add_four hn, hm, hm, hsplit j, integral_add ((hi j).const_mul _) ((hi (j + 2)).const_mul _), integral_const_mul,
    integral_const_mul]
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## 4. The bases and the climb -/

theorem ladder_one : LadderAt 1 := by
  rw [LadderAt, gN_one]
  exact ⟨integrable_pow_g1, √2 / (4 * π * √π), by positivity, integers_moments⟩

theorem ladder_two : LadderAt 2 := by
  rw [LadderAt, gN_two]
  exact ⟨integrable_pow_g2, 1 / (2 * π), by positivity, gaussian_moments⟩

theorem ladder_four : LadderAt 4 := by
  rw [LadderAt, gN_four]
  exact ⟨integrable_pow_g4, 1 / π, by positivity, hurwitz_moments⟩

theorem ladder_climb : ∀ q : ℕ, LadderAt (4 * q + 1) ∧ LadderAt (4 * q + 2) ∧ LadderAt (4 * q + 4) := by
  intro q
  induction q with
  | zero => exact ⟨ladder_one, ladder_two, ladder_four⟩
  | succ q ih =>
    obtain ⟨h1, h2, h4⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have := ladder_step (n := 4 * q + 1) (by omega) h1
      rwa [show 4 * q + 1 + 4 = 4 * (q + 1) + 1 by ring] at this
    · have := ladder_step (n := 4 * q + 2) (by omega) h2
      rwa [show 4 * q + 2 + 4 = 4 * (q + 1) + 2 by ring] at this
    · have := ladder_step (n := 4 * q + 4) (by omega) h4
      rwa [show 4 * q + 4 + 4 = 4 * (q + 1) + 4 by ring] at this

/-- **Every rank `n ≥ 1` with `n ≢ 3 (mod 4)`**: the tower's moments are the moments of `c |Γ(n/4 + it/2)|²`. -/
theorem ladder_moments {n : ℕ} (hn : 1 ≤ n) (h3 : n % 4 ≠ 3) : LadderAt n := by
  obtain ⟨h1, h2, h4⟩ := ladder_climb (n / 4)
  have hdiv := Nat.div_add_mod n 4
  have hr : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 by omega) with h0 | h1' | h2'
  · -- n = 4q with q ≥ 1, so n = 4(q − 1) + 4
    obtain ⟨_, _, h4'⟩ := ladder_climb (n / 4 - 1)
    have : 4 * (n / 4 - 1) + 4 = n := by omega
    rwa [this] at h4'
  · have : 4 * (n / 4) + 1 = n := by omega
    rwa [this] at h1
  · have : 4 * (n / 4) + 2 = n := by omega
    rwa [this] at h2

/-- **The cut tower is the Gauss rule of `c |Γ(n/4 + it/2)|² dt`** for every rank `n ≥ 1`, `n ≢ 3 (mod 4)`. -/
theorem ladder_cut_gauss {n : ℕ} (hn : 1 ≤ n) (h3 : n % 4 ≠ 3) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Function.Injective (eig n N) ∧ (∀ i, 0 < U n N 0 i ^ 2) ∧ ∀ j ≤ 2 * N + 1,
      ∑ i, U n N 0 i ^ 2 * eig n N i ^ j = c * ∫ t : ℝ, t ^ j * gN n t := by
  obtain ⟨_, c, hc, hm⟩ := ladder_moments hn h3
  obtain ⟨h1, h2, h3'⟩ := cut_tower_gauss (n := n) (by omega) N
  exact ⟨c, hc, h1, h2, fun j hj => (h3' j hj).trans (hm j)⟩

/-- **The lattice rungs 16, 24, 32** (`E₈ × E₈` and `D₁₆⁺`, Leech, and rank 32). -/
theorem lattice_rungs_gauss : LadderAt 16 ∧ LadderAt 24 ∧ LadderAt 32 :=
  ⟨ladder_moments (by norm_num) (by norm_num), ladder_moments (by norm_num) (by norm_num),
    ladder_moments (by norm_num) (by norm_num)⟩

end RH.ThroatNodes
