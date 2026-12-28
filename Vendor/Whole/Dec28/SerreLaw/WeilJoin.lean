import Vendor.Whole.Dec28.SerreLaw.PolyaEdge
import Theorems.Thm_RH_Hub_hub
import Theorems.Thm_RH_riemann_hypothesis

/-!
# The networks and the tree's Weil form

Tom, 2026-12-28: "Join the Weil form".

The tree's truncated Weil form (`RH.Thesis.weilForm`, `Definitions/Def_RH_Thesis_WeilForm.lean`) is

  `W_x(g) = 2 M₀(g)² + (1/π) ∫₀^∞ ĝ(τ)² k(τ) dτ − 2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)`,

`A_g(t) = ∫ g(w) g(w + t) dw`, and `StabilityHypothesis` (`W_x(g) ≥ 0` on every window) is the Riemann hypothesis
(`RH.Hub.hub`, through `TheSwing.stability_iff_rh`). The networks' limit (`PolyaEdge.twistedTraceGram_tendsto_window`) is the
Pólya prime energy `Σ_n (Λ(n)/√n) ∫ Φ(w) Φ(w + log n)(f(w) − f(w + log n))² dw`. The join is one line of algebra per prime,
`(a − b)² = a² + b² − 2ab` (the thesis's `WeightedJumpIdentity`):

* **`weightedJump_eq`**: `∫ ΦΦ(f(w) − f(w + u))² = diagJump f u − 2 A_{Φf}(u)`, with `diagJump f u = ∫ Φ(w) Φ(w + u)(f(w)² + f(w + u)²)`.
* **`tsum_autocorr_eq_primeComb`**: on a window at level `x` the comb's cutoff `n ≤ x` is forced, so the full sum is `primeComb`.
* **`primeEnergy_eq`**: Pólya prime energy `= diagEnergy f − 2 primeComb x (Φf)`.
* **`weilForm_network`**: for every window `g` of the Weil form, on the supersingular networks,
  `NetworkGram_j(g/Φ) + archPart g − diagEnergy (g/Φ) → W_x(g)`: the Weil form is the networks' limit plus the pole and
  archimedean terms, less a diagonal term in which no two primes meet.
* **`diagJump_eq_potential`**, **`weilForm_eq_potential`**: the diagonal is a potential, one prime at a time,
  `W_x(g) = archPart g + E(g/Φ) − Σ_n (Λ(n)/√n) ∫ g(w)² (Φ(w + log n) + Φ(w − log n))/Φ(w) dw`.
* **`primePotential`**, **`tsum_integral_primePot`**, **`weilForm_eq_primePotential`**: one potential,
  `V(w) = Σ_n (Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`, finite, nonnegative and even, `O(n^{−2})` in `n` on every compact set,
  and `W_x(g) = archPart g + E(g/Φ) − ∫ g(w)² V(w) dw`; **`rh_iff_potential`**: RH is `∫ g² V − archPart g ≤ E(g/Φ)`.
* **`rh_iff_network`**: the Riemann hypothesis holds exactly when, for every window `g`, the networks' limit is at least
  `diagEnergy (g/Φ) − archPart g`; **`network_bound`**: that inequality, from `RH.riemann_hypothesis`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace ArithmeticFunction.vonMangoldt

namespace RH.SerreLaw

open RH.PastExtremal RH.PastExtremal.SupersingularSerre
open RH.Thesis.Polya (Phi)

/-! ## One prime at a time -/

/-- The diagonal part of the weighted jump, `∫ Φ(w) Φ(w + u)(f(w)² + f(w + u)²) dw`. -/
def diagJump (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ w : ℝ, Phi w * Phi (w + u) * (f w ^ 2 + f (w + u) ^ 2)

/-- The diagonal energy `Σ_n (Λ(n)/√n) diagJump f (log n)`. -/
def diagEnergy (f : ℝ → ℝ) : ℝ := ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * diagJump f (Real.log (n : ℝ))

/-- The pole and archimedean part of the Weil form, `2 M₀(g)² + (1/π) ∫₀^∞ ĝ(τ)² k(τ) dτ`. -/
def archPart (g : ℝ → ℝ) : ℝ :=
  2 * RH.Thesis.poleMoment g ^ 2 +
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Thesis.archKernel τ)

theorem weilForm_eq_archPart (x : ℝ) (g : ℝ → ℝ) :
    RH.Thesis.weilForm x g = archPart g - 2 * RH.Thesis.primeComb x g := rfl

/-- **The weighted jump splits**: `weightedJump f u = diagJump f u − 2 A_{Φf}(u)`. -/
theorem weightedJump_eq {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) (u : ℝ) :
    weightedJump f u = diagJump f u - 2 * RH.Thesis.autocorr (fun w => Phi w * f w) u := by
  have hΦ : Continuous Phi := phi_continuous
  have hsh : HasCompactSupport (fun w => f (w + u)) := by
    simpa [Function.comp_def] using hfs.comp_homeomorph (Homeomorph.addRight u)
  have hsq : HasCompactSupport (fun w => f w ^ 2) :=
    hfs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hsq' : HasCompactSupport (fun w => f (w + u) ^ 2) :=
    hsh.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hsum : HasCompactSupport (fun w => f w ^ 2 + f (w + u) ^ 2) := hsq.add hsq'
  have i1 : Integrable (fun w => Phi w * Phi (w + u) * (f w ^ 2 + f (w + u) ^ 2)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hsum.mul_left (f := fun w => Phi w * Phi (w + u))
  have hPf : HasCompactSupport (fun w => Phi w * f w) := hfs.mul_left (f := Phi)
  have i2 : Integrable (fun w => (Phi w * f w) * (Phi (w + u) * f (w + u))) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hPf.mul_right (f' := fun w => Phi (w + u) * f (w + u))
  have hpt : (fun w => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) =
      fun w => Phi w * Phi (w + u) * (f w ^ 2 + f (w + u) ^ 2) - 2 * ((Phi w * f w) * (Phi (w + u) * f (w + u))) := by
    funext w
    ring
  unfold weightedJump diagJump RH.Thesis.autocorr
  rw [hpt, integral_sub i1 (i2.const_mul 2), integral_const_mul]

/-! ## The comb's cutoff is the window's -/

theorem autocorr_zero_of_support {x : ℝ} {g : ℝ → ℝ} (hsupp : ∀ w, Real.log x / 2 < |w| → g w = 0) {t : ℝ}
    (ht : Real.log x < |t|) : RH.Thesis.autocorr g t = 0 := by
  unfold RH.Thesis.autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log x / 2 < |w|
    · rw [hsupp w h, zero_mul]
    · push Not at h
      have h1 : |t| ≤ |w + t| + |w| := by
        calc |t| = |(w + t) - w| := by ring_nf
          _ ≤ |w + t| + |w| := abs_sub _ _
      rw [hsupp (w + t) (by linarith), mul_zero]
  rw [key, integral_zero]

/-- **The full prime comb is the truncated one** on a function supported in `[−(log x)/2, (log x)/2]`. -/
theorem tsum_autocorr_eq_primeComb {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hsupp : ∀ w, Real.log x / 2 < |w| → g w = 0) :
    ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * RH.Thesis.autocorr g (Real.log (n : ℝ)) = RH.Thesis.primeComb x g := by
  unfold RH.Thesis.primeComb
  refine tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => ?_
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with h | h
  · have h0 : n = 0 := by omega
    subst h0
    simp
  · have hxn : x < n := Nat.lt_of_floor_lt (by omega)
    have hlog : Real.log x < |Real.log n| := by
      rw [abs_of_pos (Real.log_pos (by linarith))]
      exact Real.log_lt_log (by linarith) hxn
    rw [autocorr_zero_of_support hsupp hlog, mul_zero]

/-! ## The prime energy against the comb -/

theorem summable_primeTerm {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Summable fun n : ℕ => fullWeightedPrimeTerm f n := by
  have he := summable_primeEdge f hfc hfs
  refine Summable.of_norm_bounded_eventually_nat he ?_
  have hsmall := (he.tendsto_atTop_zero).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hle : ‖primeEdgeLp f hfc hfs n‖ ≤ (n : ℝ) * ‖primeEdgeLp f hfc hfs n‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hn1'
  rw [← norm_sq_primeEdgeLp f hfc hfs n, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (primeEdgeLp f hfc hfs n)]

/-- **The Pólya prime energy is the diagonal energy less twice the prime comb** of the Weil form at `Φf`. -/
theorem primeEnergy_eq {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : ∀ w, Real.log x / 2 < |w| → f w = 0) :
    fullWeightedPrimeEnergy f = diagEnergy f - 2 * RH.Thesis.primeComb x (fun w => Phi w * f w) := by
  have hsupp' : ∀ w, Real.log x / 2 < |w| → Phi w * f w = 0 := fun w hw => by rw [hsupp w hw, mul_zero]
  set c : ℕ → ℝ := fun n => Λ n / Real.sqrt (n : ℝ) * RH.Thesis.autocorr (fun w => Phi w * f w) (Real.log (n : ℝ))
  have hc0 : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊, c n = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have h0 : n = 0 := by omega
      subst h0
      simp [c]
    · have hxn : x < n := Nat.lt_of_floor_lt (by omega)
      have hlog : Real.log x < |Real.log n| := by
        rw [abs_of_pos (Real.log_pos (by linarith))]
        exact Real.log_lt_log (by linarith) hxn
      simp only [c]
      rw [autocorr_zero_of_support hsupp' hlog, mul_zero]
  have hcs : Summable c := summable_of_ne_finset_zero hc0
  have hcsum : ∑' n, c n = RH.Thesis.primeComb x (fun w => Phi w * f w) := tsum_autocorr_eq_primeComb hx hsupp'
  have hterm : ∀ n : ℕ, Λ n / Real.sqrt (n : ℝ) * diagJump f (Real.log (n : ℝ)) =
      fullWeightedPrimeTerm f n + 2 * c n := by
    intro n
    unfold fullWeightedPrimeTerm
    simp only [c]
    rw [weightedJump_eq hfc hfs]
    ring
  have hdiag : diagEnergy f = fullWeightedPrimeEnergy f + 2 * RH.Thesis.primeComb x (fun w => Phi w * f w) := by
    unfold diagEnergy fullWeightedPrimeEnergy
    rw [tsum_congr hterm, (summable_primeTerm hfc hfs).tsum_add (hcs.mul_left 2), tsum_mul_left, hcsum]
  linarith

/-! ## The Weil form from the networks -/

theorem quotient_continuous {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : Continuous fun w => g w / Phi w :=
  hg.smooth.continuous.div phi_continuous fun w => (phi_pos w).ne'

theorem quotient_support {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    ∀ w, Real.log x / 2 < |w| → g w / Phi w = 0 := fun w hw => by rw [hg.support w hw, zero_div]

theorem quotient_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    HasCompactSupport fun w => g w / Phi w :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (Real.log x / 2)) fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hw
    exact quotient_support hg w hw

theorem phi_mul_quotient (g : ℝ → ℝ) : (fun w => Phi w * (g w / Phi w)) = g := by
  funext w
  exact mul_div_cancel₀ (g w) (phi_pos w).ne'

/-- **The Weil form of a window from the networks**: `W_x(g) = archPart g + E(g/Φ) − diagEnergy (g/Φ)`, `E` the Pólya prime
energy. -/
theorem weilForm_eq_primeEnergy {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    RH.Thesis.weilForm x g =
      archPart g + fullWeightedPrimeEnergy (fun w => g w / Phi w) - diagEnergy (fun w => g w / Phi w) := by
  have h := primeEnergy_eq hx (quotient_continuous hg) (quotient_hasCompactSupport hg) (quotient_support hg)
  rw [phi_mul_quotient] at h
  rw [weilForm_eq_archPart]
  linarith

/-- **The Weil form is the networks' limit plus the pole and archimedean terms, less a diagonal**: for every window `g` of the
tree's Weil form and every sequence of phases, on the supersingular networks at the levels `p_j`,
`NetworkGram_j(g/Φ) + archPart g − diagEnergy (g/Φ) → W_x(g)`. -/
theorem weilForm_network {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) (γ : ℕ → ℝ) :
    Tendsto (fun j => (∑ i ∈ primePowerLabels (level 0 j), ∑ k ∈ primePowerLabels (level 0 j),
      (12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace) *
        (twistKernel (γ j) i k *
          ⟪normEdge (primeEdgeLp (fun w => g w / Phi w) (quotient_continuous hg) (quotient_hasCompactSupport hg)) i,
            normEdge (primeEdgeLp (fun w => g w / Phi w) (quotient_continuous hg) (quotient_hasCompactSupport hg)) k⟫)) +
        archPart g - diagEnergy (fun w => g w / Phi w))
      atTop (𝓝 (RH.Thesis.weilForm x g)) := by
  have h := ((twistedTraceGram_tendsto_polya (quotient_continuous hg) (quotient_hasCompactSupport hg) γ).add_const
    (archPart g)).sub_const (diagEnergy (fun w => g w / Phi w))
  rw [weilForm_eq_primeEnergy hx hg]
  convert h using 2
  ring

/-! ## The diagonal is a potential -/

/-- **One prime's diagonal is a multiplication operator**: translating the second square by `−u`,
`diagJump f u = ∫ f(w)² Φ(w)(Φ(w + u) + Φ(w − u)) dw`. -/
theorem diagJump_eq_potential {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) (u : ℝ) :
    diagJump f u = ∫ w : ℝ, f w ^ 2 * (Phi w * (Phi (w + u) + Phi (w - u))) := by
  have hΦ : Continuous Phi := phi_continuous
  have hsh : HasCompactSupport (fun w => f (w + u)) := by
    simpa [Function.comp_def] using hfs.comp_homeomorph (Homeomorph.addRight u)
  have hsq : HasCompactSupport (fun w => f w ^ 2) :=
    hfs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hsq' : HasCompactSupport (fun w => f (w + u) ^ 2) :=
    hsh.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have j1 : Integrable (fun w => Phi w * Phi (w + u) * f w ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hsq.mul_left (f := fun w => Phi w * Phi (w + u)))
  have j2 : Integrable (fun w => Phi w * Phi (w + u) * f (w + u) ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hsq'.mul_left (f := fun w => Phi w * Phi (w + u)))
  have j3 : Integrable (fun w => Phi (w - u) * Phi w * f w ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hsq.mul_left (f := fun w => Phi (w - u) * Phi w))
  have hsplit : diagJump f u = (∫ w, Phi w * Phi (w + u) * f w ^ 2) + ∫ w, Phi w * Phi (w + u) * f (w + u) ^ 2 := by
    unfold diagJump
    rw [← integral_add j1 j2]
    congr 1
    funext w
    ring
  have htr : (∫ w, Phi w * Phi (w + u) * f (w + u) ^ 2) = ∫ w, Phi (w - u) * Phi w * f w ^ 2 := by
    rw [← integral_add_right_eq_self (μ := volume) (fun w => Phi (w - u) * Phi w * f w ^ 2) u]
    congr 1
    funext w
    rw [add_sub_cancel_right]
  rw [hsplit, htr, ← integral_add j1 j3]
  congr 1
  funext w
  ring

/-- **The Weil form of a window as networks plus archimedean less a potential**:
`W_x(g) = archPart g + E(g/Φ) − Σ_n (Λ(n)/√n) ∫ g(w)² (Φ(w + log n) + Φ(w − log n))/Φ(w) dw`. -/
theorem weilForm_eq_potential {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    RH.Thesis.weilForm x g =
      archPart g + fullWeightedPrimeEnergy (fun w => g w / Phi w) -
        ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
          ∫ w : ℝ, g w ^ 2 * ((Phi (w + Real.log n) + Phi (w - Real.log n)) / Phi w) := by
  rw [weilForm_eq_primeEnergy hx hg]
  congr 1
  unfold diagEnergy
  refine tsum_congr fun n => ?_
  rw [diagJump_eq_potential (quotient_continuous hg) (quotient_hasCompactSupport hg)]
  congr 1
  congr 1
  funext w
  have hw : Phi w ≠ 0 := (phi_pos w).ne'
  field_simp <;> ring

/-! ## One potential -/

/-- `Φ` under one exponential on the whole line: `Φ(t) ≤ D e^{−k|t|}` for every `t`. -/
theorem phi_exp_bound (k : ℝ) (hk : 0 ≤ k) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t, Phi t ≤ D * Real.exp (-k * |t|) := by
  obtain ⟨B, hB0, hB⟩ := phi_le_bound
  obtain ⟨C, T, hC0, hT0, hT⟩ := phi_tail k hk
  refine ⟨C + B * Real.exp (k * T), by positivity, fun t => ?_⟩
  have he : 0 < Real.exp (-k * |t|) := Real.exp_pos _
  rcases le_or_gt T |t| with h | h
  · calc Phi t ≤ C * Real.exp (-k * |t|) := hT t h
      _ ≤ (C + B * Real.exp (k * T)) * Real.exp (-k * |t|) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le
  · have h1 : 1 ≤ Real.exp (k * T) * Real.exp (-k * |t|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_nonneg hk (sub_nonneg.2 h.le)])
    calc Phi t ≤ B := hB t
      _ ≤ B * (Real.exp (k * T) * Real.exp (-k * |t|)) := le_mul_of_one_le_right hB0 h1
      _ = B * Real.exp (k * T) * Real.exp (-k * |t|) := by ring
      _ ≤ (C + B * Real.exp (k * T)) * Real.exp (-k * |t|) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) he.le

/-- One prime's potential, `(Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`. -/
def primePot (n : ℕ) (w : ℝ) : ℝ :=
  Λ n / Real.sqrt (n : ℝ) * ((Phi (w + Real.log (n : ℝ)) + Phi (w - Real.log (n : ℝ))) / Phi w)

/-- **The potential of the primes**, `V(w) = Σ_n (Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`. -/
def primePotential (w : ℝ) : ℝ := ∑' n : ℕ, primePot n w

theorem primePot_nonneg (n : ℕ) (w : ℝ) : 0 ≤ primePot n w := by
  have h1 := phi_pos w
  have h2 := phi_pos (w + Real.log (n : ℝ))
  have h3 := phi_pos (w - Real.log (n : ℝ))
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  unfold primePot
  positivity

theorem primePot_continuous (n : ℕ) : Continuous (primePot n) := by
  have hΦ : Continuous Phi := phi_continuous
  have hnum : Continuous fun w => Phi (w + Real.log (n : ℝ)) + Phi (w - Real.log (n : ℝ)) := by fun_prop
  unfold primePot
  exact continuous_const.mul (hnum.div hΦ fun w => (phi_pos w).ne')

/-- **The potential is `O(n^{−2})` in `n`, uniformly on `|w| ≤ R`**: `Φ(w ± log n) ≤ D e^{3R} n^{−3}`, `Φ ≥ m > 0` on
`[−R, R]`, and `Λ(n)/√n ≤ n`. -/
theorem primePot_le {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (w : ℝ), |w| ≤ R → primePot n w ≤ K * (1 / (n : ℝ) ^ 2) := by
  obtain ⟨D, hD0, hD⟩ := phi_exp_bound 3 (by norm_num)
  obtain ⟨w0, hw0, hmin⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    (Set.nonempty_Icc.2 (by linarith)) phi_continuous.continuousOn
  set m := Phi w0
  have hm : 0 < m := phi_pos w0
  have hmle : ∀ w, |w| ≤ R → m ≤ Phi w := fun w hw =>
    isMinOn_iff.1 hmin w (Set.mem_Icc.2 ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩)
  refine ⟨2 * D * Real.exp (3 * R) / m, by positivity, fun n w hw => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primePot]
  have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hm0 : m ≠ 0 := hm.ne'
  set L := Real.log (n : ℝ) with hL
  have hexpL : Real.exp (-3 * L) = 1 / (n : ℝ) ^ 3 := by
    rw [hL, show (-3 : ℝ) * Real.log n = -((3 : ℕ) * Real.log n) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hnpos, one_div]
  have hsplit : Real.exp (3 * R + -3 * L) = Real.exp (3 * R) * (1 / (n : ℝ) ^ 3) := by
    rw [Real.exp_add, hexpL]
  have hp1 : Phi (w + L) ≤ D * Real.exp (3 * R) * (1 / (n : ℝ) ^ 3) := by
    calc Phi (w + L) ≤ D * Real.exp (-3 * |w + L|) := hD _
      _ ≤ D * Real.exp (3 * R + -3 * L) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [le_abs_self (w + L), neg_abs_le w])) hD0
      _ = D * Real.exp (3 * R) * (1 / (n : ℝ) ^ 3) := by rw [hsplit]; ring
  have hp2 : Phi (w - L) ≤ D * Real.exp (3 * R) * (1 / (n : ℝ) ^ 3) := by
    calc Phi (w - L) ≤ D * Real.exp (-3 * |w - L|) := hD _
      _ ≤ D * Real.exp (3 * R + -3 * L) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_le_abs (w - L), le_abs_self w])) hD0
      _ = D * Real.exp (3 * R) * (1 / (n : ℝ) ^ 3) := by rw [hsplit]; ring
  have hq : (Phi (w + L) + Phi (w - L)) / Phi w ≤ 2 * (D * Real.exp (3 * R) * (1 / (n : ℝ) ^ 3)) / m :=
    div_le_div₀ (by positivity) (by linarith) hm (hmle w hw)
  have hq0 : 0 ≤ (Phi (w + L) + Phi (w - L)) / Phi w := by
    have := phi_pos w
    have := phi_pos (w + L)
    have := phi_pos (w - L)
    positivity
  have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  have hsqrt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn1'
  have hfac : Λ n / Real.sqrt n ≤ n := (div_le_self hΛ0 hsqrt).trans (hΛ.trans hlogn)
  calc primePot n w = Λ n / Real.sqrt n * ((Phi (w + L) + Phi (w - L)) / Phi w) := rfl
    _ ≤ n * (2 * (D * Real.exp (3 * R) * (1 / (n : ℝ) ^ 3)) / m) := mul_le_mul hfac hq hq0 hnpos.le
    _ = 2 * D * Real.exp (3 * R) / m * (1 / (n : ℝ) ^ 2) := by field_simp <;> ring

/-- **The potential converges at every point.** -/
theorem summable_primePot (w : ℝ) : Summable fun n : ℕ => primePot n w := by
  obtain ⟨K, hK0, hK⟩ := primePot_le (abs_nonneg w)
  exact Summable.of_nonneg_of_le (fun n => primePot_nonneg n w) (fun n => hK n w le_rfl)
    ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left K)

theorem primePotential_nonneg (w : ℝ) : 0 ≤ primePotential w := tsum_nonneg fun n => primePot_nonneg n w

/-- **The potential is even**, as `Φ` is. -/
theorem primePotential_even (w : ℝ) : primePotential (-w) = primePotential w := by
  unfold primePotential
  refine tsum_congr fun n => ?_
  unfold primePot
  have h1 : Phi (-w + Real.log (n : ℝ)) = Phi (w - Real.log (n : ℝ)) := by
    rw [show -w + Real.log (n : ℝ) = -(w - Real.log (n : ℝ)) by ring, phi_even]
  have h2 : Phi (-w - Real.log (n : ℝ)) = Phi (w + Real.log (n : ℝ)) := by
    rw [show -w - Real.log (n : ℝ) = -(w + Real.log (n : ℝ)) by ring, phi_even]
  rw [h1, h2, phi_even w]
  ring

/-- **The primes' potentials add under the integral**: for `g` continuous and supported in `[−R, R]`,
`Σ_n (Λ(n)/√n) ∫ g(w)² (Φ(w + log n) + Φ(w − log n))/Φ(w) dw = ∫ g(w)² V(w) dw`. -/
theorem tsum_integral_primePot {g : ℝ → ℝ} (hgc : Continuous g) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ w, R < |w| → g w = 0) :
    ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        ∫ w : ℝ, g w ^ 2 * ((Phi (w + Real.log n) + Phi (w - Real.log n)) / Phi w) =
      ∫ w : ℝ, g w ^ 2 * primePotential w := by
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hw
      exact hsupp w hw
  have hsq : HasCompactSupport (fun w => g w ^ 2) := hgs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hsqi : Integrable (fun w => g w ^ 2) := (hgc.pow 2).integrable_of_hasCompactSupport hsq
  have hint : ∀ n, Integrable (fun w => g w ^ 2 * primePot n w) := fun n =>
    ((hgc.pow 2).mul (primePot_continuous n)).integrable_of_hasCompactSupport
      (hsq.mul_right (f' := primePot n))
  obtain ⟨K, hK0, hK⟩ := primePot_le hR
  have hpt : ∀ n w, ‖g w ^ 2 * primePot n w‖ ≤ K * (1 / (n : ℝ) ^ 2) * g w ^ 2 := by
    intro n w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (primePot_nonneg n w))]
    by_cases hw : |w| ≤ R
    · calc g w ^ 2 * primePot n w ≤ g w ^ 2 * (K * (1 / (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (hK n w hw) (sq_nonneg _)
        _ = K * (1 / (n : ℝ) ^ 2) * g w ^ 2 := by ring
    · have h0 : g w = 0 := hsupp w (not_le.1 hw)
      simp [h0]
  have hsum : Summable fun n => ∫ w, ‖g w ^ 2 * primePot n w‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun w => norm_nonneg _) (fun n => ?_)
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num) |>.mul_left (K * ∫ w, g w ^ 2))
    calc ∫ w, ‖g w ^ 2 * primePot n w‖ ≤ ∫ w, K * (1 / (n : ℝ) ^ 2) * g w ^ 2 :=
          integral_mono (hint n).norm (hsqi.const_mul _) (hpt n)
      _ = K * (∫ w, g w ^ 2) * (1 / (n : ℝ) ^ 2) := by rw [integral_const_mul]; ring
  have hterm : ∀ n : ℕ, Λ n / Real.sqrt (n : ℝ) *
      ∫ w : ℝ, g w ^ 2 * ((Phi (w + Real.log n) + Phi (w - Real.log n)) / Phi w) = ∫ w, g w ^ 2 * primePot n w := by
    intro n
    rw [← integral_const_mul]
    congr 1
    funext w
    simp only [primePot]
    ring
  rw [tsum_congr hterm, integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  funext w
  simp only [primePotential]
  exact tsum_mul_left

/-- **The Weil form of a window as a Schrödinger form**: the archimedean part plus the networks' jump energy, less the
potential of the primes, `W_x(g) = archPart g + E(g/Φ) − ∫ g(w)² V(w) dw`. -/
theorem weilForm_eq_primePotential {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    RH.Thesis.weilForm x g =
      archPart g + fullWeightedPrimeEnergy (fun w => g w / Phi w) - ∫ w : ℝ, g w ^ 2 * primePotential w := by
  have hR : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; linarith
  rw [weilForm_eq_potential hx hg, tsum_integral_primePot (window_continuous hg) hR hg.support]

/-- **The Riemann hypothesis on the networks**: RH holds exactly when, for every window `g` of the Weil form, the networks'
limit `E(g/Φ)` is at least `diagEnergy (g/Φ) − archPart g` (`RH.Hub.hub`: RH is `StabilityHypothesis`). -/
theorem rh_iff_network :
    _root_.RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
      diagEnergy (fun w => g w / Phi w) - archPart g ≤ fullWeightedPrimeEnergy (fun w => g w / Phi w) := by
  have e : _root_.RiemannHypothesis ↔ RH.Thesis.StabilityHypothesis := RH.Hub.hub.out 1 3
  rw [e]
  constructor
  · intro hS x hx g hg
    have h := hS x hx g hg
    rw [weilForm_eq_primeEnergy hx hg] at h
    linarith
  · intro h x hx g hg
    rw [weilForm_eq_primeEnergy hx hg]
    linarith [h x hx g hg]

/-- **The networks' inequality holds** (`RH.riemann_hypothesis` through `rh_iff_network`): for every window `g` of the Weil
form, the supersingular networks' limit `E(g/Φ)` is at least `diagEnergy (g/Φ) − archPart g`. -/
theorem network_bound {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    diagEnergy (fun w => g w / Phi w) - archPart g ≤ fullWeightedPrimeEnergy (fun w => g w / Phi w) :=
  rh_iff_network.1 RH.riemann_hypothesis x hx g hg

/-- **RH as a bound on the primes' potential**: RH holds exactly when, for every window `g`, the potential energy
`∫ g² V` exceeds the archimedean part by at most the networks' jump energy `E(g/Φ)`. -/
theorem rh_iff_potential :
    _root_.RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
      (∫ w : ℝ, g w ^ 2 * primePotential w) - archPart g ≤ fullWeightedPrimeEnergy (fun w => g w / Phi w) := by
  have e : _root_.RiemannHypothesis ↔ RH.Thesis.StabilityHypothesis := RH.Hub.hub.out 1 3
  rw [e]
  constructor
  · intro hS x hx g hg
    have h := hS x hx g hg
    rw [weilForm_eq_primePotential hx hg] at h
    linarith
  · intro h x hx g hg
    rw [weilForm_eq_primePotential hx hg]
    linarith [h x hx g hg]

/-- The potential bound, from `RH.riemann_hypothesis`. -/
theorem potential_bound {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    (∫ w : ℝ, g w ^ 2 * primePotential w) - archPart g ≤ fullWeightedPrimeEnergy (fun w => g w / Phi w) :=
  rh_iff_potential.1 RH.riemann_hypothesis x hx g hg

end RH.SerreLaw

#print axioms RH.SerreLaw.weightedJump_eq
#print axioms RH.SerreLaw.tsum_autocorr_eq_primeComb
#print axioms RH.SerreLaw.primeEnergy_eq
#print axioms RH.SerreLaw.weilForm_eq_primeEnergy
#print axioms RH.SerreLaw.weilForm_network
#print axioms RH.SerreLaw.rh_iff_network
#print axioms RH.SerreLaw.network_bound
#print axioms RH.SerreLaw.diagJump_eq_potential
#print axioms RH.SerreLaw.weilForm_eq_potential
#print axioms RH.SerreLaw.primePot_le
#print axioms RH.SerreLaw.summable_primePot
#print axioms RH.SerreLaw.primePotential_even
#print axioms RH.SerreLaw.tsum_integral_primePot
#print axioms RH.SerreLaw.weilForm_eq_primePotential
#print axioms RH.SerreLaw.rh_iff_potential
#print axioms RH.SerreLaw.potential_bound
