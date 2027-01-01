import Vendor.Whole.Dec26.DiracTwistor.HorizonBound
import Vendor.Whole.Jan01.Pauli.Hole

/-!
# The electron at the horizon: its mass drops out, its charge does not

**In plain words.** Take the electron around a spinning hole as the tree has it: Dirac's equation in Kerr's metric with the rest mass `μ`, separated (`RH.DiracTwistor.dirac_separation`), with a charge on the hole (`charged_separation`). Follow its two radial waves down to the horizon. Each becomes a pure wave in the tortoise coordinate, one going in and one going out, with a fixed strength.
The frequency of both is `ω − kΩ + α r₊/(r₊² + a²)`: the energy, less what the turning of the hole takes, and the charge. The rest mass is not in it, and neither is the electron's constant `ℓ`.

* `atHole M a α ω k`: that frequency.
* **`electron_at_horizon`**: for every solution of the radial pair, `R₋ e^{−iω̂r*}` and `√Δ R₊ e^{iω̂r*}` have limits `A`, `B` at the horizon; `|A|² − |B|²` is the flow, which is the same at every `r`; and the two are not both zero unless the wave is zero.
* **`electron_number`**: a packet of that frequency is filled to `1/(e^{ω̂/T} + 1)`, `T = κ/2π`: Fermi's law for the electron, with its charge and its turning as in a gas with two chemical potentials.

**What it teaches.** At the horizon every wave is stretched without end, and a fixed mass is nothing beside it. So the hole does not ask how heavy a thing is; it asks for its energy, its turning, its charge and whether it excludes.

**What it is not.** The number is that of a packet at the horizon, `RH.Pauli.spin_half_number`, at the frequency that the exact waves have there; the packet is not built here as a sum of exact waves. How much of it gets away, which needs `ω > μ`, is not here. The charge's own pull on the metric is left out, as in `ChargedElectron.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Set Filter Topology RH.DiracTwistor RH.GravityLaw.Bogoliubov
open RH.GravityLaw.Horizon (Del)
open RH.KerrComplexTime (rp rm kp omp)
open RH.RadiationEntropy (fermi)

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A function whose slope is at most `K/√(r − c)` has a limit at `c`. -/
theorem limit_at_edge {f f' : ℝ → ℂ} {c d K : ℝ} (hcd : c < d) (hf : ∀ r ∈ Ioo c d, HasDerivAt f (f' r) r) (hb : ∀ r ∈ Ioo c d, ‖f' r‖ ≤ K / √(r - c)) : ∃ A, Tendsto f (𝓝[>] c) (𝓝 A) := by
  set e := √(d - c) with he
  have e0 : 0 < e := Real.sqrt_pos.2 (sub_pos.2 hcd)
  have K0 : 0 ≤ K := by
    have hm : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have h := (norm_nonneg _).trans (hb _ hm)
    have hs : 0 < √((c + d) / 2 - c) := Real.sqrt_pos.2 (by linarith)
    by_contra hK
    exact absurd h (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hK) hs))
  have in_ : ∀ t ∈ Ioo 0 e, c + t ^ 2 ∈ Ioo c d := fun t ht => ⟨by have := pow_pos ht.1 2; linarith, by
    have h1 := pow_lt_pow_left₀ ht.2 ht.1.le two_ne_zero
    rw [he, Real.sq_sqrt (by linarith)] at h1; linarith⟩
  have hg : ∀ t ∈ Ioo 0 e, HasDerivWithinAt (fun t => f (c + t ^ 2)) ((2 * t) • f' (c + t ^ 2)) (Ioo 0 e) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => c + t ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t).const_add c
    exact ((hf _ (in_ t ht)).scomp t h1).hasDerivWithinAt
  have hl := (convex_Ioo 0 e).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := (2 * K).toNNReal) hg fun t ht => by
    have h1 := hb _ (in_ t ht)
    rw [add_sub_cancel_left, Real.sqrt_sq ht.1.le] at h1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    rw [Real.coe_toNNReal _ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (by linarith [ht.1] : 0 ≤ 2 * t)
    have t0 := ht.1.ne'
    calc _ ≤ 2 * t * (K / t) := this
      _ = 2 * K := by field_simp
  have hc : Cauchy (𝓝[>] (0 : ℝ)) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨A, hA⟩ := CompleteSpace.complete (hc.map_of_le hl.uniformContinuousOn (le_principal_iff.2 (Ioo_mem_nhdsGT e0)))
  refine ⟨A, ?_⟩
  have hs : Tendsto (fun r : ℝ => √(r - c)) (𝓝[>] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => √(r - c) := by fun_prop
      have h := (this.tendsto c).mono_left (nhdsWithin_le_nhds (s := Ioi c))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Real.sqrt_pos.2 (sub_pos.2 hr)
  refine ((show Tendsto (fun t => f (c + t ^ 2)) (𝓝[>] 0) (𝓝 A) from hA).comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  show f (c + √(r - c) ^ 2) = f r
  rw [Real.sq_sqrt (sub_nonneg.2 (le_of_lt hr))]; congr 1; ring

/-- **The frequency at the horizon** of the electron with the energy `ω`, the angular momentum `k` and the product of charges `α` (attracting for `α > 0`). -/
def atHole (M a α ω k : ℝ) : ℝ := ω - k * omp M a + α * rp M a / (rp M a ^ 2 + a ^ 2)

variable {M a α ω k μ ℓ : ℝ} {Rm Rp : ℝ → ℂ}

/-- What is left of the phase beside the horizon has no pole. -/
theorem phase_left (ha : 0 ≤ a) (h : a < M) (r : ℝ) : (r ^ 2 + a ^ 2) * ω - a * k + α * r - atHole M a α ω k * (r ^ 2 + a ^ 2) =
    (r - rp M a) * ((k * a * (r + rp M a) + α * (a ^ 2 - rp M a * r)) / (rp M a ^ 2 + a ^ 2)) := by
  have hp : 0 < rp M a := by unfold rp; have : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _; linarith
  have hP : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have ho : omp M a = a / (rp M a ^ 2 + a ^ 2) := rfl
  rw [atHole, ho]; field_simp; ring

/-- The electron's whole size, `|R₋|² + Δ|R₊|²`. -/
def sizeAll (M a : ℝ) (Rm Rp : ℝ → ℂ) (r : ℝ) : ℝ := ‖Rm r‖ ^ 2 + Del M a r * ‖Rp r‖ ^ 2

/-- **The electron at the horizon.** Every wave of a rest mass `μ` and a charge that solves the radial pair of Dirac's equation around the hole becomes, at the horizon, two free waves of the frequency `atHole`, with no mass and no `ℓ` in them. -/
theorem electron_at_horizon (ha : 0 ≤ a) (h : a < M) (dm : ∀ r, rp M a < r → DifferentiableAt ℝ Rm r) (dp : ∀ r, rp M a < r → DifferentiableAt ℝ Rp r)
    (e0 : ∀ r, rp M a < r → radC0 M a α ω k Rm r = (μ * (r : ℝ) + Complex.I * ℓ) * Rp r) (e1 : ∀ r, rp M a < r → radC1 M a α ω k Rp r = (μ * (r : ℝ) - Complex.I * ℓ) * Rm r) :
    ∃ A B : ℂ, Tendsto (fun r => Rm r * Complex.exp (-(Complex.I * (atHole M a α ω k * tort M a r : ℝ)))) (𝓝[>] rp M a) (𝓝 A) ∧
      Tendsto (fun r => (√(Del M a r) : ℂ) * Rp r * Complex.exp (Complex.I * (atHole M a α ω k * tort M a r : ℝ))) (𝓝[>] rp M a) (𝓝 B) ∧
      (∀ r, rp M a < r → ‖Rm r‖ ^ 2 - Del M a r * ‖Rp r‖ ^ 2 = ‖A‖ ^ 2 - ‖B‖ ^ 2) ∧
      ((∃ r, rp M a < r ∧ (Rm r ≠ 0 ∨ Rp r ≠ 0)) → A ≠ 0 ∨ B ≠ 0) := by
  have h2 : a ^ 2 < M ^ 2 := by nlinarith
  set c := rp M a with hc
  set W := atHole M a α ω k with hW
  have hgap : 0 < c - rm M a := by have := horizon_gap h2; linarith
  have hD : ∀ r, c < r → 0 < Del M a r := fun r hr => horizon_pos h2 hr
  have hDf : ∀ r, Del M a r = (r - rm M a) * (r - c) := fun r => horizon_factor h2 r
  have hGd : ∀ r, c < r → HasDerivAt (fun x => ‖Rm x‖ ^ 2) (swapRate μ ℓ Rm Rp r) r := fun r hr => size_m (hD r hr) (dm r hr) (e0 r hr)
  have hPd : ∀ r, c < r → HasDerivAt (fun x => Del M a x * ‖Rp x‖ ^ 2) (swapRate μ ℓ Rm Rp r) r := fun r hr => size_p (hD r hr) (dp r hr) (e1 r hr)
  have hg0 : 0 < √(c - rm M a) := Real.sqrt_pos.2 hgap
  have s0 : ∀ r, c < r → 0 < √(r - c) := fun r hr => Real.sqrt_pos.2 (sub_pos.2 hr)
  have hsD : ∀ r, c < r → √(c - rm M a) * √(r - c) ≤ √(Del M a r) := fun r hr => by
    rw [← Real.sqrt_mul hgap.le, hDf]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have N0 : ∀ r, c < r → 0 ≤ sizeAll M a Rm Rp r := fun r hr => add_nonneg (sq_nonneg _) (mul_nonneg (hD r hr).le (sq_nonneg _))
  have nm : ∀ r, c < r → ‖Rm r‖ ≤ √(sizeAll M a Rm Rp r) := fun r hr => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (mul_nonneg (hD r hr).le (sq_nonneg _)))
  have np : ∀ r, c < r → √(Del M a r) * ‖Rp r‖ ≤ √(sizeAll M a Rm Rp r) := fun r hr => Real.le_sqrt_of_sq_le (by
    rw [mul_pow, Real.sq_sqrt (hD r hr).le]; exact le_add_of_nonneg_left (sq_nonneg _))
  have np' : ∀ r, c < r → ‖Rp r‖ ≤ √(sizeAll M a Rm Rp r) / (√(c - rm M a) * √(r - c)) := fun r hr => by
    rw [le_div_iff₀ (mul_pos hg0 (s0 r hr)), mul_comm]
    exact (mul_le_mul_of_nonneg_right (hsD r hr) (norm_nonneg _)).trans (np r hr)
  -- the whole size neither grows without end nor goes to zero
  have both : ∀ r₁, c < r₁ → ∃ C, 0 ≤ C ∧ ∀ r, c < r → r ≤ r₁ → sizeAll M a Rm Rp r ≤ sizeAll M a Rm Rp r₁ * Real.exp C ∧ sizeAll M a Rm Rp r₁ ≤ sizeAll M a Rm Rp r * Real.exp C := fun r₁ hr₁ => by
    set B : ℝ := |μ| * (|c| + |r₁|) + |ℓ| with hB
    have hB0 : 0 ≤ B := by positivity
    set C : ℝ := 2 * B / √(c - rm M a) with hC
    have hC0 : 0 ≤ C := by positivity
    have rate : ∀ r, c < r → r ≤ r₁ → |2 * swapRate μ ℓ Rm Rp r| ≤ sizeAll M a Rm Rp r * (C / √(r - c)) := fun r hr hr' => by
      have hrB : |μ * r| + |ℓ| ≤ B := by
        have : |r| ≤ |c| + |r₁| := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le c, abs_nonneg r₁]
          · linarith [le_abs_self r₁, abs_nonneg c]
        rw [abs_mul, hB]
        linarith [mul_le_mul_of_nonneg_left this (abs_nonneg μ)]
      have up := swapRate_le (μ := μ) (ℓ := ℓ) (Rm := Rm) (Rp := Rp) r
      have dn := swapRate_le (μ := μ) (ℓ := ℓ) (Rm := fun x => -Rm x) (Rp := Rp) r
      have e2 : swapRate μ ℓ (fun x => -Rm x) Rp r = -swapRate μ ℓ Rm Rp r := by simp only [swapRate, Complex.neg_re, Complex.neg_im]; ring
      rw [e2, norm_neg] at dn
      have ab : |swapRate μ ℓ Rm Rp r| ≤ 2 * B * (‖Rm r‖ * ‖Rp r‖) := abs_le.2 ⟨by nlinarith [mul_nonneg (norm_nonneg (Rm r)) (norm_nonneg (Rp r))], by nlinarith [mul_nonneg (norm_nonneg (Rm r)) (norm_nonneg (Rp r))]⟩
      have am : 2 * (‖Rm r‖ * ‖Rp r‖) * (√(c - rm M a) * √(r - c)) ≤ sizeAll M a Rm Rp r := by
        have h1 : 2 * (‖Rm r‖ * ‖Rp r‖) * (√(c - rm M a) * √(r - c)) ≤ 2 * (‖Rm r‖ * (√(Del M a r) * ‖Rp r‖)) := by
          have := mul_le_mul_of_nonneg_left (hsD r hr) (mul_nonneg (norm_nonneg (Rm r)) (norm_nonneg (Rp r)))
          nlinarith
        have h3 : (√(Del M a r) * ‖Rp r‖) ^ 2 = Del M a r * ‖Rp r‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (hD r hr).le]
        rw [sizeAll, ← h3]
        nlinarith [sq_nonneg (‖Rm r‖ - √(Del M a r) * ‖Rp r‖)]
      have pos := mul_pos hg0 (s0 r hr)
      have am' : 2 * (‖Rm r‖ * ‖Rp r‖) ≤ sizeAll M a Rm Rp r / (√(c - rm M a) * √(r - c)) := (le_div_iff₀ pos).2 am
      rw [abs_mul, abs_two]
      calc 2 * |swapRate μ ℓ Rm Rp r| ≤ 2 * (2 * B * (‖Rm r‖ * ‖Rp r‖)) := by linarith
        _ = 2 * B * (2 * (‖Rm r‖ * ‖Rp r‖)) := by ring
        _ ≤ 2 * B * (sizeAll M a Rm Rp r / (√(c - rm M a) * √(r - c))) := mul_le_mul_of_nonneg_left am' (by positivity)
        _ = _ := by rw [hC]; field_simp
    have hNd : ∀ r, c < r → HasDerivAt (sizeAll M a Rm Rp) (2 * swapRate μ ℓ Rm Rp r) r := fun r hr => by
      have := (hGd r hr).add (hPd r hr); rw [← two_mul] at this; exact this
    have hHd : ∀ σ r, c < r → HasDerivAt (fun r => sizeAll M a Rm Rp r * Real.exp (σ * (2 * C) * √(r - c)))
        ((2 * swapRate μ ℓ Rm Rp r + σ * (sizeAll M a Rm Rp r * (C / √(r - c)))) * Real.exp (σ * (2 * C) * √(r - c))) r := fun σ r hr => by
      have h1 : HasDerivAt (fun x : ℝ => √(x - c)) (1 / (2 * √(r - c))) r := ((hasDerivAt_id' r).sub_const c).sqrt (sub_pos.2 hr).ne'
      refine ((hNd r hr).mul (h1.const_mul (σ * (2 * C))).exp).congr_deriv ?_
      have := (s0 r hr).ne'
      field_simp
    have mono : MonotoneOn (fun r => sizeAll M a Rm Rp r * Real.exp (1 * (2 * C) * √(r - c))) (Ioc c r₁) := monotoneOn_of_deriv_nonneg (convex_Ioc c r₁)
      (fun x hx => (hHd 1 x hx.1).continuousAt.continuousWithinAt) (fun x hx => by rw [interior_Ioc] at hx; exact (hHd 1 x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioc] at hx; rw [(hHd 1 x hx.1).deriv]
        exact mul_nonneg (by have := (abs_le.1 (rate x hx.1 hx.2.le)).1; linarith) (Real.exp_pos _).le)
    have anti : AntitoneOn (fun r => sizeAll M a Rm Rp r * Real.exp (-1 * (2 * C) * √(r - c))) (Ioc c r₁) := antitoneOn_of_deriv_nonpos (convex_Ioc c r₁)
      (fun x hx => (hHd (-1) x hx.1).continuousAt.continuousWithinAt) (fun x hx => by rw [interior_Ioc] at hx; exact (hHd (-1) x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioc] at hx; rw [(hHd (-1) x hx.1).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by have := (abs_le.1 (rate x hx.1 hx.2.le)).2; linarith) (Real.exp_pos _).le)
    refine ⟨2 * C * √(r₁ - c), by positivity, fun r hr hr' => ⟨?_, ?_⟩⟩
    · have h1 := mono ⟨hr, hr'⟩ ⟨hr₁, le_rfl⟩ hr'
      simp only [one_mul] at h1
      refine le_trans (le_mul_of_one_le_right (N0 r hr) (Real.one_le_exp (by positivity))) h1
    · have h1 := anti ⟨hr, hr'⟩ ⟨hr₁, le_rfl⟩ hr'
      have h3 : sizeAll M a Rm Rp r * Real.exp (-1 * (2 * C) * √(r - c)) ≤ sizeAll M a Rm Rp r := mul_le_of_le_one_right (N0 r hr) (Real.exp_le_one_iff.2 (by
        have := mul_nonneg hC0 (Real.sqrt_nonneg (r - c)); linarith))
      have h4 := h1.trans h3
      calc sizeAll M a Rm Rp r₁ = sizeAll M a Rm Rp r₁ * Real.exp (-1 * (2 * C) * √(r₁ - c)) * Real.exp (2 * C * √(r₁ - c)) := by
            rw [mul_assoc, ← Real.exp_add, show -1 * (2 * C) * √(r₁ - c) + 2 * C * √(r₁ - c) = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  -- on one stretch beside the horizon everything is bounded
  obtain ⟨C, -, hC⟩ := both (c + 1) (by linarith)
  set S := √(sizeAll M a Rm Rp (c + 1) * Real.exp C) with hS
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have bm : ∀ r ∈ Ioo c (c + 1), √(sizeAll M a Rm Rp r) ≤ S := fun r hr => Real.sqrt_le_sqrt (hC r hr.1 hr.2.le).1
  set Q : ℝ → ℝ := fun r => (k * a * (r + c) + α * (a ^ 2 - c * r)) / (c ^ 2 + a ^ 2) with hQ
  obtain ⟨Q0, hQ0⟩ : ∃ Q0, ∀ r ∈ Icc c (c + 1), ‖Q r‖ ≤ Q0 := isCompact_Icc.exists_bound_of_continuousOn (by simp only [hQ]; fun_prop)
  have Q00 : 0 ≤ Q0 := (norm_nonneg _).trans (hQ0 c ⟨le_rfl, by linarith⟩)
  obtain ⟨B, hB⟩ : ∃ B, ∀ r ∈ Icc c (c + 1), |μ * r| + |ℓ| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc c (c + 1)) (f := fun r : ℝ => |μ * r| + |ℓ|) (by fun_prop)
    exact ⟨B, fun r hr => (le_abs_self _).trans (hB r hr)⟩
  have B0 : 0 ≤ B := (by positivity : 0 ≤ |μ * c| + |ℓ|).trans (hB c ⟨le_rfl, by linarith⟩)
  have left := fun r => phase_left (α := α) (ω := ω) (k := k) ha h r
  have small : ∀ r ∈ Ioo c (c + 1), √(r - c) ≤ 1 := fun r hr => Real.sqrt_le_one.2 (by linarith [hr.2])
  have coef : ∀ (σ : ℝ), |σ| = 1 → ∀ r, ‖((μ : ℂ) * (r : ℝ) + σ * (Complex.I * ℓ))‖ ≤ |μ * r| + |ℓ| := fun σ hσ r => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real, ← norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hσ, one_mul]
  have hT : ∀ r, c < r → HasDerivAt (fun r => W * tort M a r) (W * ((r ^ 2 + a ^ 2) / Del M a r)) r := fun r hr => (tort_hasDerivAt ha h hr).const_mul W
  -- the wave going in
  obtain ⟨A, hA⟩ := limit_at_edge (c := c) (d := c + 1) (K := Q0 * S / (c - rm M a) + B * S / √(c - rm M a)) (by linarith)
    (f := fun r => Rm r * Complex.exp (-(Complex.I * (W * tort M a r : ℝ))))
    (f' := fun r => (Complex.I * ((Q r / (r - rm M a) : ℝ) : ℂ) * Rm r + (μ * (r : ℝ) + Complex.I * ℓ) * Rp r) * Complex.exp (-(Complex.I * (W * tort M a r : ℝ))))
    (fun r hr => by
      have hD' : ((Del M a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hD r hr.1).ne'
      have h1 := (dm r hr.1).hasDerivAt.mul (((hT r hr.1).ofReal_comp.const_mul Complex.I).neg.cexp)
      refine h1.congr_deriv ?_
      have e' : deriv Rm r = Complex.I * ((((r ^ 2 + a ^ 2) * ω - a * k + α * r) / Del M a r : ℝ) : ℂ) * Rm r + ((μ * r : ℝ) + Complex.I * ℓ) * Rp r := by
        have e := e0 r hr.1
        rw [radC0, rad0] at e
        push_cast
        linear_combination e
      have e2 : ((r ^ 2 + a ^ 2) * ω - a * k + α * r) / Del M a r - W * ((r ^ 2 + a ^ 2) / Del M a r) = Q r / (r - rm M a) := by
        have x1 : r - c ≠ 0 := (sub_pos.2 hr.1).ne'
        have x2 : r - rm M a ≠ 0 := by linarith [hr.1]
        rw [mul_div_assoc', ← sub_div, left r, hDf r]
        show (r - c) * Q r / _ = _
        field_simp
      have e3 := congrArg (fun x : ℝ => (x : ℂ)) e2
      simp only [Complex.ofReal_sub] at e3
      rw [e']
      push_cast at e3 ⊢
      linear_combination (Complex.I * Rm r * Complex.exp (-(Complex.I * (W * tort M a r)))) * e3)
    (fun r hr => by
      have hr2 : r ∈ Icc c (c + 1) := ⟨hr.1.le, hr.2.le⟩
      have n1 : ‖Complex.exp (-(Complex.I * (W * tort M a r : ℝ)))‖ = 1 := by
        rw [show -(Complex.I * ((W * tort M a r : ℝ) : ℂ)) = ((-(W * tort M a r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have p1 := s0 r hr.1
      have g1 : 0 < r - rm M a := by linarith [hr.1]
      have t1 : ‖Complex.I * ((Q r / (r - rm M a) : ℝ) : ℂ) * Rm r‖ ≤ Q0 * S / (c - rm M a) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg g1.le, div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (mul_le_mul (hQ0 r hr2) ((nm r hr.1).trans (bm r hr)) (norm_nonneg _) Q00) hgap (by linarith [hr.1])
      have t2 : ‖((μ : ℂ) * (r : ℝ) + Complex.I * ℓ) * Rp r‖ ≤ B * S / √(c - rm M a) / √(r - c) := by
        have c1 := coef 1 (by simp) r
        rw [Complex.ofReal_one, one_mul] at c1
        rw [norm_mul, div_div, mul_div_assoc]
        exact mul_le_mul (c1.trans (hB r hr2)) ((np' r hr.1).trans (div_le_div_of_nonneg_right (bm r hr) (by positivity))) (norm_nonneg _) B0
      rw [norm_mul, n1, mul_one]
      refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
      rw [add_div]
      have := le_div_self (by positivity : 0 ≤ Q0 * S / (c - rm M a)) p1 (small r hr)
      linarith)
  -- the wave going out
  obtain ⟨B', hB'⟩ := limit_at_edge (c := c) (d := c + 1) (K := Q0 * S / (c - rm M a) + B * S / √(c - rm M a)) (by linarith)
    (f := fun r => (√(Del M a r) : ℂ) * Rp r * Complex.exp (Complex.I * (W * tort M a r : ℝ)))
    (f' := fun r => (-(Complex.I * ((Q r / (r - rm M a) : ℝ) : ℂ) * ((√(Del M a r) : ℂ) * Rp r)) + (μ * (r : ℝ) - Complex.I * ℓ) * Rm r / (√(Del M a r) : ℂ)) * Complex.exp (Complex.I * (W * tort M a r : ℝ)))
    (fun r hr => by
      have hDr := hD r hr.1
      have hD' : ((Del M a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hDr.ne'
      have q0 : √(Del M a r) ≠ 0 := (Real.sqrt_pos.2 hDr).ne'
      have q0' : (√(Del M a r) : ℂ) ≠ 0 := by exact_mod_cast q0
      have hd : HasDerivAt (fun x => Del M a x) (2 * r - 2 * M) r := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * M * x + a ^ 2) (2 * r - 2 * M) r := by
          simpa using ((hasDerivAt_pow 2 r).sub ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2)
        exact h1
      have h1 := ((hd.sqrt hDr.ne').ofReal_comp.mul (dp r hr.1).hasDerivAt).mul (((hT r hr.1).ofReal_comp.const_mul Complex.I).cexp)
      refine h1.congr_deriv ?_
      have e' : ((Del M a r : ℝ) : ℂ) * deriv Rp r = -(Complex.I * (((r ^ 2 + a ^ 2) * ω - a * k + α * r : ℝ) : ℂ) * Rp r) - ((r - M : ℝ) : ℂ) * Rp r + ((μ * r : ℝ) - Complex.I * ℓ) * Rm r := by
        have e := e1 r hr.1
        rw [radC1, rad1] at e
        field_simp at e
        push_cast
        linear_combination e
      have sq' : (√(Del M a r) : ℂ) * (√(Del M a r) : ℂ) = ((Del M a r : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt hDr.le
      have d' : deriv Rp r = (-(Complex.I * (((r ^ 2 + a ^ 2) * ω - a * k + α * r : ℝ) : ℂ) * Rp r) - ((r - M : ℝ) : ℂ) * Rp r + ((μ * r : ℝ) - Complex.I * ℓ) * Rm r) / ((Del M a r : ℝ) : ℂ) := by
        rw [← e', mul_div_cancel_left₀ _ hD']
      have e2 : ((r ^ 2 + a ^ 2) * ω - a * k + α * r) / Del M a r - W * ((r ^ 2 + a ^ 2) / Del M a r) = Q r / (r - rm M a) := by
        have x1 : r - c ≠ 0 := (sub_pos.2 hr.1).ne'
        have x2 : r - rm M a ≠ 0 := by linarith [hr.1]
        rw [mul_div_assoc', ← sub_div, left r, hDf r]
        show (r - c) * Q r / _ = _
        field_simp
      rw [← e2, d']
      simp only [Pi.mul_apply]
      push_cast
      rw [← sq']
      field_simp
      ring)
    (fun r hr => by
      have hr2 : r ∈ Icc c (c + 1) := ⟨hr.1.le, hr.2.le⟩
      have n1 : ‖Complex.exp (Complex.I * (W * tort M a r : ℝ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have p1 := s0 r hr.1
      have g1 : 0 < r - rm M a := by linarith [hr.1]
      have sD : 0 < √(Del M a r) := Real.sqrt_pos.2 (hD r hr.1)
      have t1 : ‖-(Complex.I * ((Q r / (r - rm M a) : ℝ) : ℂ) * ((√(Del M a r) : ℂ) * Rp r))‖ ≤ Q0 * S / (c - rm M a) := by
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg g1.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg sD.le, div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (mul_le_mul (hQ0 r hr2) ((np r hr.1).trans (bm r hr)) (by positivity) Q00) hgap (by linarith [hr.1])
      have t2 : ‖((μ : ℂ) * (r : ℝ) - Complex.I * ℓ) * Rm r / (√(Del M a r) : ℂ)‖ ≤ B * S / √(c - rm M a) / √(r - c) := by
        have c1 := coef (-1) (by simp) r
        rw [show (μ : ℂ) * (r : ℝ) + ((-1 : ℝ) : ℂ) * (Complex.I * ℓ) = (μ : ℂ) * (r : ℝ) - Complex.I * ℓ by push_cast; ring] at c1
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg sD.le, div_div]
        exact div_le_div₀ (by positivity) (mul_le_mul (c1.trans (hB r hr2)) ((nm r hr.1).trans (bm r hr)) (norm_nonneg _) B0) (by positivity) (hsD r hr.1)
      rw [norm_mul, n1, mul_one]
      refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
      rw [add_div]
      have := le_div_self (by positivity : 0 ≤ Q0 * S / (c - rm M a)) p1 (small r hr)
      linarith)
  -- the sizes of the limits
  have lA : Tendsto (fun r => ‖Rm r‖ ^ 2) (𝓝[>] c) (𝓝 (‖A‖ ^ 2)) := (hA.norm.pow 2).congr fun r => by
    rw [norm_mul, show -(Complex.I * ((W * tort M a r : ℝ) : ℂ)) = ((-(W * tort M a r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have lB : Tendsto (fun r => Del M a r * ‖Rp r‖ ^ 2) (𝓝[>] c) (𝓝 (‖B'‖ ^ 2)) := (hB'.norm.pow 2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hD r hr).le])
  refine ⟨A, B', hA, hB', fun r hr => ?_, fun ⟨r, hr, hne⟩ => ?_⟩
  · have hF : ∀ r', c < r' → ‖Rm r'‖ ^ 2 - Del M a r' * ‖Rp r'‖ ^ 2 = ‖Rm r‖ ^ 2 - Del M a r * ‖Rp r‖ ^ 2 := fun r' hr' =>
      isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi c) (f := fun x => ‖Rm x‖ ^ 2 - Del M a x * ‖Rp x‖ ^ 2) isPreconnected_Ioi
        (fun x hx => ((hGd x hx).sub (hPd x hx)).differentiableAt.differentiableWithinAt) (fun x hx => by
          have h3 := ((hGd x hx).sub (hPd x hx)).deriv
          rw [sub_self] at h3
          exact h3) hr' hr
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (lA.sub lB)
    filter_upwards [self_mem_nhdsWithin] with r' hr'
    exact (hF r' hr').symm
  · by_contra hz
    push Not at hz
    have l0 : Tendsto (sizeAll M a Rm Rp) (𝓝[>] c) (𝓝 0) := by
      have h3 := lA.add lB; rw [hz.1, hz.2, norm_zero] at h3; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3; exact h3
    obtain ⟨C', -, hC'⟩ := both r hr
    have Np : 0 < sizeAll M a Rm Rp r := by
      rcases hne with hne | hne
      · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hne) 2) (mul_nonneg (hD r hr).le (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (hD r hr) (pow_pos (norm_pos_iff.2 hne) 2))
    have l1 := l0.mul_const (Real.exp C')
    rw [zero_mul] at l1
    refine absurd (ge_of_tendsto l1 ?_) (not_le.2 Np)
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    exact (hC' x hx.1 hx.2.le).2

/-- **Fermi's law for the electron at a hole**: the packet of the frequency that the electron's waves have at the horizon is filled to `1/(e^{ω̂/T} + 1)`, `T = κ/2π`. The energy, the turning and the charge are in it, the rest mass is not. -/
theorem electron_number (ha : 0 ≤ a) (h : a < M) (α ω k : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => spinHalfNumber (kp M a) (packet φ (atHole M a α ω k) δ)) (𝓝[>] 0)
      (𝓝 (1 / (Real.exp ((ω - k * omp M a + α * rp M a / (rp M a ^ 2 + a ^ 2)) / (kp M a / (2 * Real.pi))) + 1))) := by
  have h1 := spin_half_number (kp_pos ha h) (atHole M a α ω k) hφ hc h0
  have e : 2 * Real.pi * (atHole M a α ω k / kp M a) = (ω - k * omp M a + α * rp M a / (rp M a ^ 2 + a ^ 2)) / (kp M a / (2 * Real.pi)) := by rw [atHole]; field_simp
  rwa [e] at h1

end RH.Pauli

#print axioms RH.Pauli.electron_at_horizon
#print axioms RH.Pauli.electron_number
