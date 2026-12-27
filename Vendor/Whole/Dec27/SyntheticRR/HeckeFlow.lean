import Vendor.Whole.Dec27.SyntheticRR.Unconditional
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.P2M.Definitions.Def_Zeta23_Statement_Seam

/-!
# Ramanujan and Hilbert–Pólya on OpenAI's `H¹` (2026-12-27)

Tom, 2026-12-27, after OpenAI's proof of `Spectral.Zeta` was compiled in the tree: "and we know that lines up wtih our
gluing and grassmaninan as well", "and we should be proving rmaamjana and the hilbert polya".

On `Spec ℤ` Frobenius at `q` is the shift by `log q`. On seams it is the flow `(Φ_u p)(t) = e^{−u/2} p(t − u)`
(`flow`; OpenAI's `translateAdd p u` is `p + Φ_u p`), and the tree's Hecke operator on windows,
`heckeW q g = √q (g(· + log q) + g(· − log q))` (`RH.NaturalHodge.heckeW`), is `√q (Φ_{−log q} + Φ_{log q})` on the seam
(`seamOf_heckeW`). On OpenAI's transform `P(z) = ∫ e^{zt} p`:

* `laplace_flow`: `Φ_u` multiplies `P(z)` by `e^{(z − ½)u}`, for every `z`, with no hypothesis;
* `laplace_seamOf_heckeW`, `heckeFactor_eq_cpow`: `T_q` multiplies `P(z)` by `q^z + q^{1−z}`, the tree's exponent ladder
  (`RH.ExponentLadder.pw (q^z) (q^{1−z}) 1`), with Frobenius roots `α = q^z`, `β = q^{1−z}`, `αβ = q`.

The coordinates of `H¹` are the values `P(ρ)` at the zeros (`Spectral.Zeta`: `ℓ H¹ = ½ Σ_ρ m_ρ |P(ρ)|²`). So:

**Hilbert–Pólya.** Each coordinate is an eigenvector of the Frobenius flow with eigenvalue `e^{(ρ − ½)u}`, and the flow is
unitary on `H¹` exactly when every eigenvalue has modulus one, which is RH. `h1_flow_isometry`: on OpenAI's cohomology the
flow preserves the length of `H¹`, its eigenvalue on the zero `ρ = ½ + iγ` being `e^{iuγ}` (`laplace_flow_on_line`): the
ordinates `γ` are the spectrum of its generator. `riemannHypothesis_of_flowInvariant`, with no RH anywhere in its proof: if
the flow preserves the zero sum `Σ_ρ m_ρ |P(ρ)|²` of every smooth compactly supported pulse, every nontrivial zero of `ζ` is
on the line (a zero off it would make `|P(ρ)|² e^{2(σ − ½)u}` unbounded in `u`).

**Ramanujan.** `ramanujan_zero`: at a zero the Hecke eigenvalue `q^ρ + q^{1−ρ}` is the real number `2√q cos(γ log q)`,
`(q^ρ + q^{1−ρ})² ≤ 4q`, and its Frobenius graphs are positive (`RH.BsdRank.ramanujan_iff_graphPositive`, Hasse's bound
for a curve over `𝔽_p` in the same form). `ramanujan_h1`: `ℓ H¹(T_q v) ≤ 4q ℓ H¹(v)` for every window, the Hecke operator
of norm at most `2√q` on `H¹`; `ramanujanAt_of_zeta`: the tree's `RH.BoundGivesHeat.RamanujanAt q` read off `H¹`, whence
RH again through the tree's own door `riemannHypothesis_of_ramanujanAt`.

All of it holds outright with OpenAI's cohomology (`…_unconditional`, `flowInvariant`, `ramanujanAt_sac`).
`riemannHypothesis_sac`: Mathlib's `RiemannHypothesis` from OpenAI's synthetic cohomology, compiled here; their
construction takes RH for Artin `L`-functions as an input, so this is the same theorem by a second compiled route, not a
new proof.
-/

open MeasureTheory CategoryTheory CategoryTheory.Limits
open scoped ContDiff
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.Thesis RH.Plans.FillM3M7

namespace RH.SyntheticRR

-- As in `Unconditional`: the statements read as OpenAI's do.
attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-! ## RH from OpenAI's cohomology -/

/-- `Spectral.Zeta` puts every zero of OpenAI's index set on the line, and that set is Mathlib's: so it is Mathlib's
`RiemannHypothesis`. -/
theorem riemannHypothesis_of_zeta {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) : _root_.RiemannHypothesis :=
  fun s hs htriv hs1 => (hZ.zeros_spec ⟨s, hs, htriv, hs1⟩).1

/-- **RH from OpenAI's synthetic arithmetic cohomology**, compiled in the tree (`BSDSpec.SAC.result`). -/
theorem riemannHypothesis_sac : _root_.RiemannHypothesis := by
  obtain ⟨w, A, i1, i2, R, -, hZ⟩ := exists_cohomology
  exact riemannHypothesis_of_zeta hZ

/-! ## The Frobenius flow on seams -/

/-- The Frobenius flow `(Φ_u p)(t) = e^{−u/2} p(t − u)`: on `Spec ℤ`, Frobenius at `q` is `u = log q`. -/
noncomputable def flow (u : ℝ) (p : ℝ → ℝ) : ℝ → ℝ := fun t => Real.exp (-u / 2) * p (t - u)

/-- OpenAI's `translateAdd` is the seam plus its image under the flow. -/
theorem translateAdd_eq_add_flow (p : ℝ → ℝ) (u : ℝ) : Spectral.translateAdd p u = p + flow u p := by
  funext t
  rfl

theorem flow_contDiff {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (u : ℝ) : ContDiff ℝ ∞ (flow u p) :=
  contDiff_const.mul (hp.comp (contDiff_id.sub contDiff_const))

theorem flow_hasCompactSupport {p : ℝ → ℝ} (hp : HasCompactSupport p) (u : ℝ) : HasCompactSupport (flow u p) := by
  have : HasCompactSupport (fun t => p (t - u)) := hp.comp_homeomorph (Homeomorph.subRight u)
  exact this.mul_left

theorem flow_continuous {p : ℝ → ℝ} (hp : Continuous p) (u : ℝ) : Continuous (flow u p) :=
  continuous_const.mul (hp.comp (continuous_id.sub continuous_const))

/-- **The flow multiplies OpenAI's transform by `e^{(z − ½)u}`**, at every `z`, with no hypothesis on `p`. -/
theorem laplace_flow (u : ℝ) (p : ℝ → ℝ) (z : ℂ) :
    Spectral.laplace (flow u p) z = Complex.exp ((z - 1 / 2) * u) * Spectral.laplace p z := by
  unfold Spectral.laplace flow
  have hfun : (fun t : ℝ => Complex.exp (z * t) * ((Real.exp (-u / 2) * p (t - u) : ℝ) : ℂ)) =
      fun t => (fun s : ℝ => Complex.exp ((z - 1 / 2) * u) * (Complex.exp (z * s) * (p s : ℂ))) (t - u) := by
    funext t
    simp only [Complex.ofReal_mul, Complex.ofReal_exp]
    rw [show Complex.exp (z * ↑t) * (Complex.exp (↑(-u / 2)) * ↑(p (t - u))) =
        Complex.exp (z * ↑t + ↑(-u / 2)) * ↑(p (t - u)) by rw [Complex.exp_add]; ring]
    rw [show Complex.exp ((z - 1 / 2) * ↑u) * (Complex.exp (z * ↑(t - u)) * ↑(p (t - u))) =
        Complex.exp ((z - 1 / 2) * ↑u + z * ↑(t - u)) * ↑(p (t - u)) by rw [Complex.exp_add]; ring]
    congr 2
    push_cast
    ring
  rw [hfun, integral_sub_right_eq_self (fun s : ℝ =>
    Complex.exp ((z - 1 / 2) * u) * (Complex.exp (z * s) * (p s : ℂ))) u, integral_const_mul]

/-- The size of the eigenvalue: `‖P_{Φ_u p}(z)‖ = e^{(Re z − ½)u} ‖P_p(z)‖`. -/
theorem norm_laplace_flow (u : ℝ) (p : ℝ → ℝ) (z : ℂ) :
    ‖Spectral.laplace (flow u p) z‖ = Real.exp ((z.re - 1 / 2) * u) * ‖Spectral.laplace p z‖ := by
  rw [laplace_flow, norm_mul, Complex.norm_exp]
  congr 2
  simp

/-- **On the line the flow is a phase:** at `z = ½ + iγ`, `P_{Φ_u p}(z) = e^{iuγ} P_p(z)`. The ordinate `γ` is the
frequency, the eigenvalue of the generator, of the coordinate `P(z)`. -/
theorem laplace_flow_on_line (u : ℝ) (p : ℝ → ℝ) {z : ℂ} (hz : z.re = 1 / 2) :
    Spectral.laplace (flow u p) z = Complex.exp (Complex.I * (u * z.im)) * Spectral.laplace p z := by
  rw [laplace_flow]
  congr 2
  apply Complex.ext <;> simp [hz]
  ring

theorem norm_laplace_flow_on_line (u : ℝ) (p : ℝ → ℝ) {z : ℂ} (hz : z.re = 1 / 2) :
    ‖Spectral.laplace (flow u p) z‖ = ‖Spectral.laplace p z‖ := by
  rw [norm_laplace_flow, hz, sub_self, zero_mul, Real.exp_zero, one_mul]

/-! ## Hilbert–Pólya: the flow is unitary on `H¹` -/

/-- **The Frobenius flow preserves the length of `H¹`.** For every smooth compactly supported pulse `p` and every `u`, the
seams carrying `p` and `Φ_u p`, with the first width cancelled, have `H¹` of the same length. -/
theorem h1_flow_isometry {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (u : ℝ) :
    ∃ s s' : Seam, Spectral.Carries p s ∧ Spectral.Carries (flow u p) s' ∧
      ∀ A B A' B' : Pole, w.width A = Spectral.p0 p → w.width A' = Spectral.p0 (flow u p) →
        len (R.H (pair A' B' (-s')) 1) = len (R.H (pair A B (-s)) 1) := by
  obtain ⟨-, -, -, s, hs, c, hc, hAB⟩ := hZ.intro_formula p hp hpc
  obtain ⟨-, -, -, s', hs', c', hc', hAB'⟩ :=
    hZ.intro_formula (flow u p) (flow_contDiff hp u) (flow_hasCompactSupport hpc u)
  have hcc : c' = c := by
    refine hc'.unique (hc.congr_fun fun z => ?_)
    rw [norm_laplace_flow_on_line u p (hZ.zeros_spec z).1]
  refine ⟨s, s', hs, hs', fun A B A' B' hA hA' => ?_⟩
  rw [((hAB' A' B').2 hA').1, ((hAB A B).2 hA).1, hcc]

/-- **The flow is unitary on the zero sum**: for every smooth compactly supported pulse and every `u`, the sums
`Σ_ρ m_ρ |P_{Φ_u p}(ρ)|²` and `Σ_ρ m_ρ |P_p(ρ)|²` over the nontrivial zeros of `ζ` converge to the same value. -/
def FlowInvariant : Prop :=
  ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p → ∀ u : ℝ, ∃ c : ℝ,
    HasSum (fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (flow u p) z‖ ^ 2) c ∧
    HasSum (fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) c

theorem flowInvariant_of_zeta {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) : FlowInvariant := by
  intro p hp hpc u
  obtain ⟨-, -, -, s, -, c, hc, -⟩ := hZ.intro_formula p hp hpc
  refine ⟨c, hc.congr_fun fun z => ?_, hc⟩
  rw [norm_laplace_flow_on_line u p (hZ.zeros_spec z).1]

/-- **The Frobenius flow is unitary on the zero sum**, with OpenAI's cohomology. -/
theorem flowInvariant : FlowInvariant := by
  obtain ⟨w, A, i1, i2, R, -, hZ⟩ := exists_cohomology
  exact flowInvariant_of_zeta hZ

/-- A nontrivial zero of `ζ` has positive order (`ζ` is not locally zero on `ℂ ∖ {1}`, `Zeta23`). -/
theorem multiplicity_pos (z : Spectral.zeros) : 0 < Spectral.multiplicity z := by
  obtain ⟨s, hs, -, hs1⟩ := z
  have han : AnalyticAt ℂ riemannZeta s := Zeta23.riemannZeta_analyticOnNhd_compl_one s hs1
  have hne0 : analyticOrderAt riemannZeta s ≠ 0 := han.analyticOrderAt_ne_zero.mpr hs
  have hnetop := Zeta23.analyticOrderAt_riemannZeta_ne_top hs1
  unfold Spectral.multiplicity analyticOrderNatAt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  simp only
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_natCast]
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne0)

theorem integrable_laplace_integrand {p : ℝ → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p) (z : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (z * t) * (p t : ℂ)) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (hpc.comp_left Complex.ofReal_zero).mul_left

/-- Every point is seen by some pulse: there is a smooth compactly supported `p` with `P(ρ) ≠ 0`. With `φ` a normed bump,
`φ e^{−σt} cos γt` and `φ e^{−σt} sin γt` have `Re P(ρ) + Im P(ρ) = ∫ φ (cos² + sin²) = 1`. -/
theorem exists_laplace_ne_zero (ρ : ℂ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ Spectral.laplace p ρ ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℝ → ℝ := b.normed volume
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hφc : HasCompactSupport φ := b.hasCompactSupport_normed
  have hφ1 : ∫ t, φ t = 1 := b.integral_normed
  set σ := ρ.re
  set γ := ρ.im
  let pc : ℝ → ℝ := fun t => φ t * (Real.exp (-σ * t) * Real.cos (γ * t))
  let ps : ℝ → ℝ := fun t => φ t * (Real.exp (-σ * t) * Real.sin (γ * t))
  have hpc : ContDiff ℝ ∞ pc := hφ.mul (by fun_prop)
  have hps : ContDiff ℝ ∞ ps := hφ.mul (by fun_prop)
  have hpcc : HasCompactSupport pc := hφc.mul_right
  have hpsc : HasCompactSupport ps := hφc.mul_right
  by_contra hne
  push Not at hne
  have h0c := hne pc hpc hpcc
  have h0s := hne ps hps hpsc
  have hIc := integrable_laplace_integrand hpc.continuous hpcc ρ
  have hIs := integrable_laplace_integrand hps.continuous hpsc ρ
  have hre : (Spectral.laplace pc ρ).re = ∫ t, φ t * Real.cos (γ * t) ^ 2 := by
    unfold Spectral.laplace
    have hr := integral_re hIc
    simp only [RCLike.re_to_complex] at hr
    rw [← hr]
    congr 1
    funext t
    have : (ρ * (t : ℂ)).re = σ * t := by simp [σ]
    have h2 : (ρ * (t : ℂ)).im = γ * t := by simp [γ]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_re, this, h2]
    simp only [pc]
    have he : Real.exp (σ * t) * Real.exp (-σ * t) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination (φ t * Real.cos (γ * t) ^ 2) * he
  have him : (Spectral.laplace ps ρ).im = ∫ t, φ t * Real.sin (γ * t) ^ 2 := by
    unfold Spectral.laplace
    have hi := integral_im hIs
    simp only [RCLike.im_to_complex] at hi
    rw [← hi]
    congr 1
    funext t
    have : (ρ * (t : ℂ)).re = σ * t := by simp [σ]
    have h2 : (ρ * (t : ℂ)).im = γ * t := by simp [γ]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.exp_im, this, h2]
    simp only [ps]
    have he : Real.exp (σ * t) * Real.exp (-σ * t) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination (φ t * Real.sin (γ * t) ^ 2) * he
  have hsum : (∫ t, φ t * Real.cos (γ * t) ^ 2) + (∫ t, φ t * Real.sin (γ * t) ^ 2) = 1 := by
    rw [← integral_add]
    · rw [← hφ1]
      congr 1
      funext t
      rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hφc.mul_right
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hφc.mul_right
  rw [← hre, ← him, h0c, h0s] at hsum
  simp at hsum

/-- **Hilbert–Pólya's mechanism, with no RH in the proof.** If the Frobenius flow preserves the zero sum of every pulse,
every nontrivial zero of `ζ` is on the critical line: a zero `σ + iγ` with `σ ≠ ½` would give the term
`m |P(ρ)|² e^{2(σ − ½)u}`, unbounded in `u`, below a sum that does not change. -/
theorem riemannHypothesis_of_flowInvariant (h : FlowInvariant) : _root_.RiemannHypothesis := by
  intro s hs htriv hs1
  let z : Spectral.zeros := ⟨s, hs, htriv, hs1⟩
  obtain ⟨p, hp, hpc, hP⟩ := exists_laplace_ne_zero s
  obtain ⟨c0, -, h0⟩ := h p hp hpc 0
  set K := (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p s‖ ^ 2 with hKdef
  have hK : 0 < K := by
    have hm : (0 : ℝ) < Spectral.multiplicity z := by exact_mod_cast multiplicity_pos z
    have : 0 < ‖Spectral.laplace p s‖ := norm_pos_iff.mpr hP
    positivity
  have key : ∀ u : ℝ, K * Real.exp (2 * ((s.re - 1 / 2) * u)) ≤ c0 := by
    intro u
    obtain ⟨c, hcu, hc⟩ := h p hp hpc u
    have hcc : c = c0 := hc.unique h0
    subst hcc
    have hle := le_hasSum hcu z (fun z' _ => by positivity)
    simp only [z] at hle
    rw [norm_laplace_flow, mul_pow, ← Real.exp_nat_mul] at hle
    rw [hKdef]
    calc (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p s‖ ^ 2 * Real.exp (2 * ((s.re - 1 / 2) * u))
        = (Spectral.multiplicity z : ℝ) * (Real.exp (((2 : ℕ) : ℝ) * ((s.re - 1 / 2) * u)) *
            ‖Spectral.laplace p s‖ ^ 2) := by push_cast; ring
      _ ≤ c := hle
  by_contra hne
  have hd : s.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
  set u := (c0 / K + 1) / (2 * (s.re - 1 / 2)) with hu
  have h2d : 2 * (s.re - 1 / 2) ≠ 0 := mul_ne_zero two_ne_zero hd
  have hu2 : 2 * ((s.re - 1 / 2) * u) = c0 / K + 1 := by
    rw [← mul_assoc, hu]; exact mul_div_cancel₀ _ h2d
  have h1 := key u
  rw [hu2] at h1
  have h2 := Real.add_one_le_exp (c0 / K + 1)
  have h3 : K * (c0 / K + 1 + 1) ≤ c0 := le_trans (mul_le_mul_of_nonneg_left h2 hK.le) h1
  have h4 : K * (c0 / K + 1 + 1) = c0 + 2 * K := by field_simp; ring
  linarith

/-! ## Ramanujan: the Hecke operator on `H¹` -/

/-- The Hecke operator on the seam is `√q (Φ_{−log q} + Φ_{log q})`. -/
theorem seamOf_heckeW (q : ℕ) (v : ℝ → ℝ) :
    seamOf (RH.NaturalHodge.heckeW q v) =
      fun t => Real.sqrt q * (flow (-Real.log q) (seamOf v) t + flow (Real.log q) (seamOf v) t) := by
  funext t
  simp only [seamOf, RH.NaturalHodge.heckeW, flow]
  have e1 : Real.exp (-(-Real.log q) / 2) * Real.exp (-(t - -Real.log q) / 2) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-Real.log q / 2) * Real.exp (-(t - Real.log q) / 2) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [show t - -Real.log q = t + Real.log q by ring] at e1 ⊢
  linear_combination (Real.sqrt q * v (t + Real.log q)) * e1.symm + (Real.sqrt q * v (t - Real.log q)) * e2.symm

/-- The Hecke multiplier `√q (e^{−(z − ½) log q} + e^{(z − ½) log q})`. -/
noncomputable def heckeFactor (q : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt q : ℂ) * (Complex.exp (-(z - 1 / 2) * Real.log q) + Complex.exp ((z - 1 / 2) * Real.log q))

/-- **The Hecke operator multiplies OpenAI's transform by `q^z + q^{1−z}`**, at every `z`. -/
theorem laplace_seamOf_heckeW (q : ℕ) {v : ℝ → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v) (z : ℂ) :
    Spectral.laplace (seamOf (RH.NaturalHodge.heckeW q v)) z = heckeFactor q z * Spectral.laplace (seamOf v) z := by
  have hs : Continuous (seamOf v) := (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul hv
  have hsc : HasCompactSupport (seamOf v) := hvc.mul_left
  have hI1 := integrable_laplace_integrand (flow_continuous hs (-Real.log q))
    (flow_hasCompactSupport hsc (-Real.log q)) z
  have hI2 := integrable_laplace_integrand (flow_continuous hs (Real.log q))
    (flow_hasCompactSupport hsc (Real.log q)) z
  rw [seamOf_heckeW]
  have : Spectral.laplace (fun t => Real.sqrt q * (flow (-Real.log q) (seamOf v) t + flow (Real.log q) (seamOf v) t)) z
      = (Real.sqrt q : ℂ) * (Spectral.laplace (flow (-Real.log q) (seamOf v)) z +
          Spectral.laplace (flow (Real.log q) (seamOf v)) z) := by
    unfold Spectral.laplace
    rw [← integral_add hI1 hI2, ← integral_const_mul]
    congr 1
    funext t
    push_cast
    ring
  rw [this, laplace_flow, laplace_flow, heckeFactor]
  push_cast
  ring_nf

/-- `heckeFactor q z = q^z + q^{1−z}`: the exponent ladder at the Frobenius roots `q^z`, `q^{1−z}`. -/
theorem heckeFactor_eq_cpow {q : ℕ} (hq : 0 < q) (z : ℂ) :
    heckeFactor q z = (q : ℂ) ^ z + (q : ℂ) ^ (1 - z) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hlog : Complex.log (q : ℂ) = (Real.log q : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q)]
  have hsq : (Real.sqrt q : ℂ) = Complex.exp ((Real.log q : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast hq), Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [heckeFactor, Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, hlog, hsq, mul_add,
    ← Complex.exp_add, ← Complex.exp_add]
  rw [add_comm]
  congr 2 <;> ring

/-- On the line the Hecke multiplier is the real number `2√q cos(γ log q)`. -/
theorem heckeFactor_on_line (q : ℕ) {z : ℂ} (hz : z.re = 1 / 2) :
    heckeFactor q z = ((2 * Real.sqrt q * Real.cos (z.im * Real.log q) : ℝ) : ℂ) := by
  have hz' : z - 1 / 2 = Complex.I * z.im := by
    apply Complex.ext <;> simp [hz]
  rw [heckeFactor, hz', Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
  rw [show -(Complex.I * (z.im : ℂ)) * (Real.log q : ℂ) = -((z.im : ℂ) * (Real.log q : ℂ)) * Complex.I by ring,
    show Complex.I * (z.im : ℂ) * (Real.log q : ℂ) = (z.im : ℂ) * (Real.log q : ℂ) * Complex.I by ring]
  push_cast
  ring

/-- **Ramanujan at the zeros of `ζ`.** At a zero `ρ = ½ + iγ` the Hecke eigenvalue `a = q^ρ + q^{1−ρ}` is the real number
`2√q cos(γ log q)`, it satisfies `a² ≤ 4q`, and its Frobenius graphs on the tree's `C × C` are positive: Hasse's bound for
a curve over `𝔽_q` in the same form (`RH.BsdRank.ramanujan_iff_graphPositive`). -/
theorem ramanujan_zero {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) (z : Spectral.zeros) {q : ℕ} (hq : 0 < q) :
    (q : ℂ) ^ (z : ℂ) + (q : ℂ) ^ (1 - (z : ℂ)) =
        ((2 * Real.sqrt q * Real.cos ((z : ℂ).im * Real.log q) : ℝ) : ℂ) ∧
      (2 * Real.sqrt q * Real.cos ((z : ℂ).im * Real.log q)) ^ 2 ≤ 4 * q ∧
      RH.BsdRank.GraphPositive (2 * Real.sqrt q * Real.cos ((z : ℂ).im * Real.log q) / Real.sqrt q) := by
  have hre := (hZ.zeros_spec z).1
  have hbound : (2 * Real.sqrt q * Real.cos ((z : ℂ).im * Real.log q)) ^ 2 ≤ 4 * q := by
    have hc := Real.cos_sq_le_one ((z : ℂ).im * Real.log q)
    have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
    nlinarith [sq_nonneg (Real.sqrt q)]
  refine ⟨?_, hbound, (RH.BsdRank.ramanujan_iff_graphPositive hq _).mp hbound⟩
  rw [← heckeFactor_eq_cpow hq, heckeFactor_on_line q hre]

theorem norm_heckeFactor_sq_le {q : ℕ} {z : ℂ} (hz : z.re = 1 / 2) : ‖heckeFactor q z‖ ^ 2 ≤ 4 * q := by
  rw [heckeFactor_on_line q hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc := Real.cos_sq_le_one (z.im * Real.log q)
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  nlinarith [sq_nonneg (Real.sqrt q)]

theorem heckeW_seam_contDiff {x : ℝ} {v : ℝ → ℝ} (hv : IsWindow x v) (q : ℕ) :
    ContDiff ℝ ∞ (seamOf (RH.NaturalHodge.heckeW q v)) := by
  rw [seamOf_heckeW]
  exact contDiff_const.mul ((flow_contDiff (seamOf_contDiff hv) _).add (flow_contDiff (seamOf_contDiff hv) _))

theorem heckeW_seam_hasCompactSupport {x : ℝ} {v : ℝ → ℝ} (hv : IsWindow x v) (q : ℕ) :
    HasCompactSupport (seamOf (RH.NaturalHodge.heckeW q v)) := by
  rw [seamOf_heckeW]
  exact ((flow_hasCompactSupport (seamOf_hasCompactSupport hv) _).add
    (flow_hasCompactSupport (seamOf_hasCompactSupport hv) _)).mul_left

/-- **The Hecke operator has norm at most `2√q` on `H¹`.** For every window `v` and every `q`, with the first widths
cancelled, `ℓ H¹(T_q v) ≤ 4q ℓ H¹(v)`, where `T_q v = √q (v(· + log q) + v(· − log q))`. -/
theorem ramanujan_h1 {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} {v : ℝ → ℝ} (hv : IsWindow x v) (q : ℕ) :
    ∃ s s' : Seam, Spectral.Carries (seamOf v) s ∧ Spectral.Carries (seamOf (RH.NaturalHodge.heckeW q v)) s' ∧
      ∀ A B A' B' : Pole, w.width A = Spectral.p0 (seamOf v) →
        w.width A' = Spectral.p0 (seamOf (RH.NaturalHodge.heckeW q v)) →
        len (R.H (pair A' B' (-s')) 1) ≤ 4 * q * len (R.H (pair A B (-s)) 1) := by
  obtain ⟨-, -, -, s, hs, c, hc, hAB⟩ :=
    hZ.intro_formula (seamOf v) (seamOf_contDiff hv) (seamOf_hasCompactSupport hv)
  obtain ⟨-, -, -, s', hs', c', hc', hAB'⟩ :=
    hZ.intro_formula _ (heckeW_seam_contDiff hv q) (heckeW_seam_hasCompactSupport hv q)
  have hle : c' ≤ 4 * q * c := by
    refine hasSum_le (fun z => ?_) hc' (hc.mul_left (4 * (q : ℝ)))
    rw [laplace_seamOf_heckeW q (win_cont hv) (win_cs hv), norm_mul, mul_pow]
    have h1 := norm_heckeFactor_sq_le (q := q) (hZ.zeros_spec z).1
    have h2 : (0 : ℝ) ≤ Spectral.multiplicity z := Nat.cast_nonneg _
    have h3 : 0 ≤ ‖Spectral.laplace (seamOf v) z‖ ^ 2 := by positivity
    calc (Spectral.multiplicity z : ℝ) * (‖heckeFactor q z‖ ^ 2 * ‖Spectral.laplace (seamOf v) z‖ ^ 2)
        ≤ (Spectral.multiplicity z : ℝ) * (4 * q * ‖Spectral.laplace (seamOf v) z‖ ^ 2) := by gcongr
      _ = 4 * q * ((Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (seamOf v) z‖ ^ 2) := by ring
  refine ⟨s, s', hs, hs', fun A B A' B' hA hA' => ?_⟩
  rw [((hAB' A' B').2 hA').1, ((hAB A B).2 hA).1]
  nlinarith

/-- **The tree's Ramanujan bound at `q`, read off OpenAI's `H¹`.** `RH.BoundGivesHeat.RamanujanAt q` (for every window
whose Hecke image is a window, `W(T_q v) ≤ 4q W(v)`), proved from the zero sums of `H¹` and not from the tree's RH. -/
theorem ramanujanAt_of_zeta {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) (q : ℕ) : RH.BoundGivesHeat.RamanujanAt q := by
  intro y hy v hv hTv _
  have hy0 : 0 < y := by linarith
  have h1 := weilForm_eq_zeroSum hZ hy0 hv
  have h2 := weilForm_eq_zeroSum hZ hy0 hTv
  refine hasSum_le (fun z => ?_) h2 (h1.mul_left (4 * (q : ℝ)))
  rw [laplace_seamOf_heckeW q (win_cont hv) (win_cs hv), norm_mul, mul_pow]
  have h1 := norm_heckeFactor_sq_le (q := q) (hZ.zeros_spec z).1
  have h3 : 0 ≤ ‖Spectral.laplace (seamOf v) z‖ ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ Spectral.multiplicity z := Nat.cast_nonneg _
  calc (Spectral.multiplicity z : ℝ) * (‖heckeFactor q z‖ ^ 2 * ‖Spectral.laplace (seamOf v) z‖ ^ 2)
      ≤ (Spectral.multiplicity z : ℝ) * (4 * q * ‖Spectral.laplace (seamOf v) z‖ ^ 2) := by gcongr
    _ = 4 * q * ((Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (seamOf v) z‖ ^ 2) := by ring

/-! ## Outright, with OpenAI's cohomology -/

/-- **Ramanujan's bound for the Hecke operator on `H¹`, outright.** -/
theorem ramanujan_h1_unconditional :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∀ {x : ℝ} {v : ℝ → ℝ}, IsWindow x v → ∀ q : ℕ,
        ∃ s s' : Seam, Spectral.Carries (seamOf v) s ∧
          Spectral.Carries (seamOf (RH.NaturalHodge.heckeW q v)) s' ∧
          ∀ A B A' B' : Pole, w.width A = Spectral.p0 (seamOf v) →
            w.width A' = Spectral.p0 (seamOf (RH.NaturalHodge.heckeW q v)) →
            len (R.H (pair A' B' (-s')) 1) ≤ 4 * q * len (R.H (pair A B (-s)) 1) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun hv q => ramanujan_h1 hZ hv q⟩

/-- **The Frobenius flow preserves the length of `H¹`, outright.** -/
theorem h1_flow_isometry_unconditional :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∀ {p : ℝ → ℝ}, ContDiff ℝ ∞ p → HasCompactSupport p → ∀ u : ℝ,
        ∃ s s' : Seam, Spectral.Carries p s ∧ Spectral.Carries (flow u p) s' ∧
          ∀ A B A' B' : Pole, w.width A = Spectral.p0 p → w.width A' = Spectral.p0 (flow u p) →
            len (R.H (pair A' B' (-s')) 1) = len (R.H (pair A B (-s)) 1) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun hp hpc u => h1_flow_isometry hZ hp hpc u⟩

/-- **The tree's `RamanujanAt q` at every `q`, from OpenAI's `H¹`.** -/
theorem ramanujanAt_sac (q : ℕ) : RH.BoundGivesHeat.RamanujanAt q := by
  obtain ⟨w, A, i1, i2, R, -, hZ⟩ := exists_cohomology
  exact ramanujanAt_of_zeta hZ q

/-- RH through the tree's own door from the Ramanujan bound at `2`, with the bound read off OpenAI's `H¹`. -/
theorem riemannHypothesis_of_h1_ramanujan : _root_.RiemannHypothesis :=
  RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt Nat.prime_two (ramanujanAt_sac 2)

/-- RH through Hilbert–Pólya's mechanism, with the unitarity of the Frobenius flow read off OpenAI's `H¹`. -/
theorem riemannHypothesis_of_h1_flow : _root_.RiemannHypothesis :=
  riemannHypothesis_of_flowInvariant flowInvariant

end RH.SyntheticRR
