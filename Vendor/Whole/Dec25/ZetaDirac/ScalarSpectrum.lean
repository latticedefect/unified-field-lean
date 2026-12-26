import Vendor.Nov01.Polya
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_Phi_pos
import Theorems.Thm_RH_TieOut_Bridge_DeBruijn_realRooted_zero_iff_rh

/-!
# Laugesen's scalar operator is momentum dressed by Pólya's kernel; its eigenvalues and Jordan chains (2026-12-25)

Tom: "look at the newest paper donwloaded", "we have a substainial lean", "see if it comes out and then chase hilbert
polya". The paper is R. S. Laugesen, *Riemann zeta zeros as 1-d Dirac eigenvalues*, arXiv:2612.37040
(`literature/2612.37040v1.pdf`).

**What the module shows.** Laugesen's scalar operator (his (12)), `T w = -(i/2) w' - i q w` with `q = -F'/(2F)` and
`F(x) = 4 Σ (2π²m⁴e^{9x} - 3πm²e^{5x}) e^{-πm²e^{4x}}` (his (2)), is the **momentum operator conjugated by the
kernel**, `T = F ∘ (-(i/2) d/dx) ∘ F⁻¹`, since `F (w/F)' = w' - (F'/F) w`. His kernel is the tree's: `F(x) = 4·Φ(2x)` with
`Φ = RH.Thesis.Polya.Phi`, which is `4·DeBruijnNewman.Phi x` (`phi_two_mul_vendored`). In Pólya's variable `t = 2x` the
operator is `Φ ∘ (-i d/dt) ∘ Φ⁻¹`, and nothing else is needed:

* `eq_of_momentum`: the only solutions of `-i g' = z g` are `g(0) e^{izt}`, for every `z ∈ ℂ`;
* `ell_eig`: the eigenfunction `w_z = Φ e^{izt}` has `∫ w_z = Ξ(z)/2` (`Ξ = xiLine`, `Ξ(z) = ξ(½ + iz)`): Riemann's
  Fourier formula, Laugesen's (1), which is the tree's `HZero.H_zero_eq_half_integral` with `H_zero_vendored`;
* `exists_eigenfunction_iff`: `T` has an eigenfunction at `z` in the domain `∫ w = 0` **iff** `Ξ(z) = 0`;
* `eigenvalue_real`: on Mathlib's `RiemannHypothesis`, every eigenvalue is real (through the tree's
  `RH.TieOut.Bridge.DeBruijn.realRooted_zero_iff_rh`); `OnRH.lean` discharges it with `RH.riemann_hypothesis`;
* `ell_chain`: the first Jordan-chain function `w_{z,1} = i t Φ e^{izt}` (Laugesen's `(2ix) w_z`) has
  `∫ w_{z,1} = Ξ'(z)/2`, by differentiating under the integral (`hasDerivAt_ell_eig`);
* `exists_chain_iff`: at a zero `λ` of `Ξ`, the equation `(T - λ) w = w_λ` has a solution in the domain **iff**
  `Ξ'(λ) = 0`. So the zero is algebraically simple for `T` exactly when it is a simple zero of `Ξ`: the first step of
  Laugesen's "one Jordan block of size `m`".

**What it teaches.** The eigenvalue half of Laugesen's theorem is Pólya's Fourier formula and nothing more: momentum has
every `e^{izt}` as an eigenfunction, the kernel makes each one square-integrable, and the one hyperplane `∫ w = 0` keeps
those `z` at which the Fourier transform of the kernel vanishes. The analytic content of the paper (closedness, compact
resolvent, no spectrum besides these eigenvalues, completeness) sits in the domain, not in the eigenvalue equation, and is
not in this module. The number `Ξ'(λ)/2 = ∫ w_{λ,1}`, which decides the Jordan chain here, is also, up to the factor `-2`,
the indefinite (Krein) norm of the Dirac eigenfunction: Laugesen's `D` satisfies `D* = J D J` for `J = (swap)∘(parity)`,
and `[Y_λ, Y_λ]_J = -Ξ'(λ)` by one integration by parts in his (6) (derived by hand; the Dirac operator is not built here).
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology
open RH.Thesis.Polya

noncomputable section

/-- Laugesen's eigenfunction `w_z(x) = F(x) e^{2izx}` in Pólya's variable `t = 2x`: `w_z(t) = Φ(t) e^{izt}`. -/
def eig (z : ℂ) (t : ℝ) : ℂ := (Phi t : ℂ) * cexp (z * I * t)

/-- Laugesen's integral condition, `ℓ(w) = ∫_ℝ w`. -/
def ell (w : ℝ → ℂ) : ℂ := ∫ t, w t

/-- The first Jordan-chain function, `w_{z,1}(t) = i t Φ(t) e^{izt}` (Laugesen's `(2ix) F(x) e^{2izx}`). -/
def chain (z : ℂ) (t : ℝ) : ℂ := I * t * eig z t

/-- `w ∈ dom T` with `T w = z w`, `w ≠ 0`: `w = Φ g` with `-i g' = z g`, and `∫ w = 0`. -/
def IsEigenfunction (z : ℂ) (w : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Differentiable ℝ g ∧ (∀ t, -I * deriv g t = z * g t) ∧ (∀ t, w t = (Phi t : ℂ) * g t) ∧
    w ≠ 0 ∧ ell w = 0

/-- `w ∈ dom T` with `(T - λ) w = w_λ`: `w = Φ g` with `-i g' = λ g + e^{iλt}`, and `∫ w = 0`. -/
def IsChain (l : ℂ) (w : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Differentiable ℝ g ∧ (∀ t, -I * deriv g t = l * g t + cexp (l * I * t)) ∧
    (∀ t, w t = (Phi t : ℂ) * g t) ∧ ell w = 0

/-! ### Momentum -/

theorem hasDerivAt_wave (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (z * I * s)) (z * I * cexp (z * I * t)) t := by
  have h : HasDerivAt (fun s : ℝ => z * I * (s : ℂ)) (z * I) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (z * I)
  convert h.cexp using 1
  ring

/-- The only solutions of `-i g' = z g` on the line are `g(0) e^{izt}`. -/
theorem eq_of_momentum {z : ℂ} {g : ℝ → ℂ} (hg : Differentiable ℝ g) (h : ∀ t, -I * deriv g t = z * g t) (t : ℝ) :
    g t = g 0 * cexp (z * I * t) := by
  set k : ℝ → ℂ := fun s => g s * cexp (-(z * I * s)) with hk
  have hd : ∀ s, HasDerivAt k 0 s := by
    intro s
    have h1 := (hg s).hasDerivAt
    have h2 : HasDerivAt (fun r : ℝ => cexp (-(z * I * r))) (-(z * I) * cexp (-(z * I * s))) s := by
      have := hasDerivAt_wave (-z) s
      convert this using 1
      · funext r; congr 1; ring
      · congr 1 <;> ring_nf
    have hs : deriv g s = z * I * g s := by
      have := h s
      linear_combination I * this + deriv g s * I_mul_I
    exact (h1.mul h2).congr_deriv (by rw [hs]; ring)
  have hk' : Differentiable ℝ k := fun s => (hd s).differentiableAt
  have hc := is_const_of_deriv_eq_zero hk' (fun s => (hd s).deriv) t 0
  have h0 : k 0 = g 0 := by simp [hk]
  have hkt : g t = k t * cexp (z * I * t) := by
    rw [hk]; dsimp only
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hkt, hc, h0]

/-! ### Riemann's Fourier formula, from the tree's Pólya module -/

/-- `Φ(t) e^{at}` is integrable on the whole line, for every complex `a` (the two half-lines of the tree's
`integral_Phi_exp_split`). -/
theorem integrable_Phi_exp (a : ℂ) : Integrable (fun x : ℝ => (Phi x : ℂ) * cexp (a * (x : ℂ))) := by
  set f : ℝ → ℂ := fun w => (Phi w : ℂ) * cexp (a * (w : ℂ)) with hf
  have hR : IntegrableOn f (Set.Ioi 0) := HZero.integrableOn_Phi_exp a
  have hneg : ∀ x : ℝ, f (-x) = (Phi x : ℂ) * cexp (-a * (x : ℂ)) := by
    intro x
    simp only [hf, HZero.polya_even_vendored, Complex.ofReal_neg]
    congr 2; ring
  have hL' : IntegrableOn (fun x : ℝ => f (-x)) (Set.Ioi 0) :=
    (HZero.integrableOn_Phi_exp (-a)).congr_fun (fun x _ => (hneg x).symm) measurableSet_Ioi
  have hL : IntegrableOn f (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hL'
  have := hL.union hR
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

theorem integrable_eig (z : ℂ) : Integrable (eig z) := integrable_Phi_exp (z * I)

/-- **Laugesen's (1).** `∫ Φ(t) e^{izt} dt = Ξ(z)/2`. -/
theorem ell_eig (z : ℂ) : ell (eig z) = xiLine z / 2 := by
  have h1 := HZero.H_zero_eq_half_integral z
  rw [H_zero_vendored] at h1
  unfold ell eig
  linear_combination (-2 : ℂ) * h1

theorem ell_eig_eq_zero_iff (z : ℂ) : ell (eig z) = 0 ↔ xiLine z = 0 := by
  rw [ell_eig]; constructor <;> intro h
  · linear_combination 2 * h
  · rw [h]; simp

theorem eig_ne_zero (z : ℂ) : eig z ≠ 0 := by
  intro h
  have := congrFun h 0
  simp only [eig, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false] at this
  exact (RH.Hammer.JensenClosed.RH.Jensen.Phi_pos 0).ne' this

/-! ### The eigenvalues -/

/-- `w_z` is an eigenfunction of the dressed momentum at every `z`, before the integral condition. -/
theorem eig_momentum (z : ℂ) (t : ℝ) :
    -I * deriv (fun s : ℝ => cexp (z * I * s)) t = z * cexp (z * I * t) := by
  rw [(hasDerivAt_wave z t).deriv]
  linear_combination (-(z * cexp (z * I * t))) * I_mul_I

/-- **The eigenvalue condition.** Laugesen's scalar operator has an eigenfunction at `z` iff `Ξ(z) = 0`. -/
theorem exists_eigenfunction_iff (z : ℂ) : (∃ w, IsEigenfunction z w) ↔ xiLine z = 0 := by
  constructor
  · rintro ⟨w, g, hg, hmom, hw, hne, hell⟩
    have hform : w = fun t => g 0 * eig z t := by
      funext t; rw [hw t, eq_of_momentum hg hmom t, eig]; ring
    have hg0 : g 0 ≠ 0 := by
      intro h0; apply hne; rw [hform]; funext t; simp [h0]
    rw [hform] at hell
    unfold ell at hell
    rw [integral_const_mul] at hell
    have : ell (eig z) = 0 := by
      rcases mul_eq_zero.mp hell with h | h
      · exact absurd h hg0
      · exact h
    exact (ell_eig_eq_zero_iff z).mp this
  · intro hz
    refine ⟨eig z, fun t => cexp (z * I * t), fun t => (hasDerivAt_wave z t).differentiableAt,
      eig_momentum z, fun t => rfl, eig_ne_zero z, (ell_eig_eq_zero_iff z).mpr hz⟩

/-- **On RH every eigenvalue is real.** -/
theorem eigenvalue_real (hRH : RiemannHypothesis) {z : ℂ} {w : ℝ → ℂ} (h : IsEigenfunction z w) : z.im = 0 := by
  have hz : xiLine z = 0 := (exists_eigenfunction_iff z).mp ⟨w, h⟩
  have hH : H 0 z = 0 := by rw [H_zero_vendored, hz, mul_zero]
  exact RH.TieOut.Bridge.DeBruijn.realRooted_zero_iff_rh hRH z hH

/-! ### The first Jordan step -/

theorem hasDerivAt_eig (t : ℝ) (z : ℂ) : HasDerivAt (fun z => eig z t) (chain z t) z := by
  have h1 : HasDerivAt (fun z : ℂ => z * I * (t : ℂ)) (I * t) z := by
    simpa using ((hasDerivAt_id z).mul_const I).mul_const (t : ℂ)
  refine (h1.cexp.const_mul (Phi t : ℂ)).congr_deriv ?_
  unfold chain eig; ring

theorem measurable_chain (z : ℂ) : Measurable (chain z) := by
  have := Phi_measurable
  unfold chain eig
  fun_prop

theorem norm_chain_le {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) (t : ℝ) :
    ‖chain z t‖ ≤ ‖(Phi t : ℂ) * cexp (((‖z₀‖ + 2 : ℝ) : ℂ) * t)‖ +
      ‖(Phi t : ℂ) * cexp (-((‖z₀‖ + 2 : ℝ) : ℂ) * t)‖ := by
  set c : ℝ := ‖z₀‖ + 2 with hc
  have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' z z₀]
  have hre : (z * I * (t : ℂ)).re ≤ ‖z‖ * |t| := by
    have e : (z * I * (t : ℂ)).re = -z.im * t := by simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    calc -z.im * t ≤ |-z.im * t| := le_abs_self _
      _ = |z.im| * |t| := by rw [abs_mul, abs_neg]
      _ ≤ ‖z‖ * |t| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg t)
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hE1 : ‖(Phi t : ℂ) * cexp ((c : ℂ) * t)‖ = |Phi t| * Real.exp (c * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2; simp
  have hE2 : ‖(Phi t : ℂ) * cexp (-(c : ℂ) * t)‖ = |Phi t| * Real.exp (-(c * t)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2; simp
  have hL : ‖chain z t‖ = |t| * (|Phi t| * Real.exp (z * I * (t : ℂ)).re) := by
    unfold chain eig
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  rw [hE1, hE2, hL]
  have hsplit : Real.exp (c * |t|) ≤ Real.exp (c * t) + Real.exp (-(c * t)) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-(c * t))]
    · rw [h, show c * -t = -(c * t) by ring]; linarith [Real.exp_pos (c * t)]
  have hP : 0 ≤ |Phi t| := abs_nonneg _
  calc |t| * (|Phi t| * Real.exp (z * I * (t : ℂ)).re)
      ≤ Real.exp |t| * (|Phi t| * Real.exp (‖z‖ * |t|)) := by gcongr
    _ = |Phi t| * Real.exp (|t| + ‖z‖ * |t|) := by rw [Real.exp_add]; ring
    _ ≤ |Phi t| * Real.exp (c * |t|) := by
        gcongr
        nlinarith [abs_nonneg t]
    _ ≤ |Phi t| * (Real.exp (c * t) + Real.exp (-(c * t))) := by gcongr
    _ = |Phi t| * Real.exp (c * t) + |Phi t| * Real.exp (-(c * t)) := by ring

/-- Differentiating Laugesen's (1) under the integral: `d/dz ∫ w_z = ∫ w_{z,1}`. -/
theorem chain_facts (z₀ : ℂ) :
    Integrable (chain z₀) ∧ HasDerivAt (fun z => ell (eig z)) (ell (chain z₀)) z₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := (volume : Measure ℝ))
    (s := Metric.ball z₀ 1) (x₀ := z₀) (F := fun z t => eig z t) (F' := fun z t => chain z t)
    (bound := fun t => ‖(Phi t : ℂ) * cexp (((‖z₀‖ + 2 : ℝ) : ℂ) * t)‖ +
      ‖(Phi t : ℂ) * cexp (-((‖z₀‖ + 2 : ℝ) : ℂ) * t)‖)
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun z => (integrable_eig z).aestronglyMeasurable)
    (integrable_eig z₀) (measurable_chain z₀).aestronglyMeasurable
    (Eventually.of_forall fun t z hz => norm_chain_le hz t)
    ((integrable_Phi_exp _).norm.add (integrable_Phi_exp _).norm)
    (Eventually.of_forall fun t z _ => hasDerivAt_eig t z)
  exact ⟨key.1, key.2⟩

/-- **`∫ w_{z,1} = Ξ'(z)/2`.** -/
theorem ell_chain (z : ℂ) : ell (chain z) = deriv xiLine z / 2 := by
  have h := (chain_facts z).2.deriv
  have e : (fun z => ell (eig z)) = fun z => xiLine z / 2 := funext ell_eig
  rw [e, deriv_div_const] at h
  exact h.symm

/-- `g₁(t) = i t e^{iλt}`, so that `w_{λ,1} = Φ g₁`. -/
def wave1 (l : ℂ) (s : ℝ) : ℂ := I * s * cexp (l * I * s)

theorem hasDerivAt_wave1 (l : ℂ) (t : ℝ) :
    HasDerivAt (wave1 l) (I * cexp (l * I * t) + I * t * (l * I * cexp (l * I * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => I * (s : ℂ)) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul I
  exact h1.mul (hasDerivAt_wave l t)

theorem differentiable_wave1 (l : ℂ) : Differentiable ℝ (wave1 l) :=
  fun t => (hasDerivAt_wave1 l t).differentiableAt

/-- The chain function solves `-i g' = λ g + e^{iλt}`. -/
theorem chain_momentum (l : ℂ) (t : ℝ) :
    -I * deriv (wave1 l) t = l * wave1 l t + cexp (l * I * t) := by
  rw [(hasDerivAt_wave1 l t).deriv]
  unfold wave1
  linear_combination (-(cexp (l * I * t) + l * I * t * cexp (l * I * t))) * I_mul_I

/-- **The first Jordan step.** At a zero `λ` of `Ξ`, `(T - λ) w = w_λ` has a solution in Laugesen's domain iff
`Ξ'(λ) = 0`: the eigenvalue is algebraically simple exactly when the zero is simple. -/
theorem exists_chain_iff {l : ℂ} (hl : xiLine l = 0) : (∃ w, IsChain l w) ↔ deriv xiLine l = 0 := by
  have hint := (chain_facts l).1
  have hell0 : ell (eig l) = 0 := (ell_eig_eq_zero_iff l).mpr hl
  constructor
  · rintro ⟨w, g, hg, hmom, hw, hell⟩
    -- `g - g₁` solves the homogeneous equation
    have hh : ∀ t, -I * deriv (fun s => g s - wave1 l s) t = l * (g t - wave1 l t) := by
      intro t
      have hd : HasDerivAt (fun s => g s - wave1 l s)
          (deriv g t - (I * cexp (l * I * t) + I * t * (l * I * cexp (l * I * t)))) t :=
        (hg t).hasDerivAt.sub (hasDerivAt_wave1 l t)
      rw [hd.deriv, mul_sub, hmom t]
      unfold wave1
      linear_combination (cexp (l * I * t) + l * I * t * cexp (l * I * t)) * I_mul_I
    have hform : ∀ t, g t = wave1 l t + (g 0 - wave1 l 0) * cexp (l * I * t) := by
      intro t
      have h' : g t - wave1 l t = (g 0 - wave1 l 0) * cexp (l * I * t) :=
        eq_of_momentum (g := fun s => g s - wave1 l s) (hg.sub (differentiable_wave1 l)) hh t
      linear_combination h'
    have hw' : w = fun t => chain l t + (g 0 - wave1 l 0) * eig l t := by
      funext t; rw [hw t, hform t]; unfold chain eig wave1; ring
    rw [hw'] at hell
    unfold ell at hell
    rw [integral_add hint ((integrable_eig l).const_mul _), integral_const_mul] at hell
    have h2 : ell (chain l) = 0 := by
      have : ∫ t, eig l t = 0 := hell0
      rw [this, mul_zero, add_zero] at hell
      exact hell
    rw [ell_chain] at h2
    linear_combination 2 * h2
  · intro hd
    refine ⟨chain l, wave1 l, differentiable_wave1 l, chain_momentum l, ?_, ?_⟩
    · intro t; unfold chain eig wave1; ring
    · rw [ell_chain, hd]; simp

end

end RH.ZetaDirac
