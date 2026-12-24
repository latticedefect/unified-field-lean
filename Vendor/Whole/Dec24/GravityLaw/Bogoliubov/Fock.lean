import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Planck
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The field in the Kruskal vacuum

The Fock representation over the positive Kruskal frequencies, built and not assumed: amplitudes `v(k)` with the form
`⟨g, h⟩ = (1/π) ∫₀^∞ k ḡ(k) h(k) dk` (`pair`), states the polynomials in them, `cr h` the multiplication by `h` and `an h` the
derivation with `an h (v) = ⟨h, v⟩`, the vacuum the polynomial `1` and the vacuum expectation the constant term.

* `ccr`, `an_comm`, `cr_comm`: the canonical commutation relations. `an_vac`, `expect_cr`: the vacuum.
* `b g = an(positive part of g) − cr(conjugate of the negative part of g)`: the annihilator of the mode `g`, the Klein–Gordon product
  of `g` with the field. This is the Bogoliubov transformation.
* `b_ccr`: `[b g, b† g] = kgForm g g`. `mean_number`: `⟨b†b⟩ = negPart g` in the vacuum.
* `hawking_number`: for the packets of frequency `om` outside the hole, `⟨b†b⟩/kgForm → 1/(e^{2π om/κ} − 1)`.

On the proof path: it makes "the mean number of particles" the expectation of a number operator in a state, and not a definition.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The amplitudes: continuous functions of the frequency that are `O(1/(1 + k²))`. -/
def Amp : Submodule ℂ (ℝ → ℂ) where
  carrier := {v | Continuous v ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖v k‖ ≤ C / (1 + k ^ 2)}
  zero_mem' := ⟨continuous_const, 0, le_rfl, fun k => by simp⟩
  add_mem' := by
    rintro v w ⟨hv, C, hC, h1⟩ ⟨hw, D, hD, h2⟩
    exact ⟨hv.add hw, C + D, by positivity, fun k => (norm_add_le _ _).trans (by rw [add_div]; exact add_le_add (h1 k) (h2 k))⟩
  smul_mem' := by
    rintro c v ⟨hv, C, hC, h1⟩
    refine ⟨hv.const_smul c, ‖c‖ * C, by positivity, fun k => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1 k) (norm_nonneg _)

theorem amp_integrable (g h : Amp) : Integrable (fun k : ℝ => (k : ℂ) * (conj (g.1 k) * h.1 k)) := by
  obtain ⟨hg, C, hC, h1⟩ := g.2
  obtain ⟨hh, D, hD, h2⟩ := h.2
  refine (integrable_inv_one_add_sq' (C * D)).mono'
    (Continuous.aestronglyMeasurable (by exact continuous_ofReal.mul ((continuous_conj.comp hg).mul hh))) (Eventually.of_forall fun k => ?_)
  rw [norm_mul, norm_mul, norm_conj, norm_real, Real.norm_eq_abs]
  have hk : |k| ≤ 1 + k ^ 2 := by nlinarith [sq_abs k, sq_nonneg (|k| - 1), abs_nonneg k]
  calc |k| * (‖g.1 k‖ * ‖h.1 k‖) ≤ (1 + k ^ 2) * ((C / (1 + k ^ 2)) * (D / (1 + k ^ 2))) := by
        gcongr
        · exact h1 k
        · exact h2 k
    _ = C * D / (1 + k ^ 2) := by field_simp

/-- The one-particle form `⟨g, h⟩ = (1/π) ∫₀^∞ k ḡ(k) h(k) dk`, linear in `h`. -/
def pair (g : Amp) : Amp →ₗ[ℂ] ℂ where
  toFun h := (1 / Real.pi : ℂ) * ∫ k in Ioi (0 : ℝ), (k : ℂ) * (conj (g.1 k) * h.1 k)
  map_add' h h' := by
    have e := integral_add (μ := volume.restrict (Ioi (0 : ℝ))) (amp_integrable g h).restrict (amp_integrable g h').restrict
    rw [← mul_add, ← e]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c h := by
    have e : ∫ k in Ioi (0 : ℝ), (k : ℂ) * (conj (g.1 k) * (c • h).1 k) =
        c * ∫ k in Ioi (0 : ℝ), (k : ℂ) * (conj (g.1 k) * h.1 k) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, RingHom.id_apply, smul_eq_mul]; ring

theorem pair_self (g : Amp) : pair g g = (((1 / Real.pi) * ∫ k in Ioi (0 : ℝ), k * ‖g.1 k‖ ^ 2 : ℝ) : ℂ) := by
  have : ∀ k : ℝ, (k : ℂ) * (conj (g.1 k) * g.1 k) = ((k * ‖g.1 k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [mul_comm (conj _), mul_conj, normSq_eq_norm_sq]; push_cast; ring
  change (1 / Real.pi : ℂ) * ∫ k in Ioi (0 : ℝ), (k : ℂ) * (conj (g.1 k) * g.1 k) = _
  simp only [this]
  rw [integral_complex_ofReal]; push_cast; ring

/-! ## The Fock representation -/

/-- A linear basis of the amplitudes. -/
def basis := Module.Basis.ofVectorSpace ℂ Amp

/-- The states: polynomials in the amplitudes. -/
abbrev Fock := MvPolynomial (Module.Basis.ofVectorSpaceIndex ℂ Amp) ℂ

/-- An amplitude as a one-particle state. -/
def one : Amp →ₗ[ℂ] Fock := basis.constr ℂ fun i => MvPolynomial.X i

/-- The creation operator of `h`. -/
def cr (h : Amp) : Module.End ℂ Fock := LinearMap.mulLeft ℂ (one h)

/-- The annihilation operator of `h`, as a derivation. -/
def anD (h : Amp) : Derivation ℂ Fock Fock := MvPolynomial.mkDerivation ℂ fun i => MvPolynomial.C (pair h (basis i))

/-- The annihilation operator of `h`. -/
def an (h : Amp) : Module.End ℂ Fock := (anD h : Fock →ₗ[ℂ] Fock)

/-- The vacuum. -/
def vac : Fock := 1

/-- The vacuum expectation `⟨T⟩` of an operator. -/
def expect (T : Module.End ℂ Fock) : ℂ := MvPolynomial.constantCoeff (T vac)

theorem anD_one (g h : Amp) : anD g (one h) = MvPolynomial.C (pair g h) := by
  have : (anD g : Fock →ₗ[ℂ] Fock) ∘ₗ one = (Algebra.linearMap ℂ Fock) ∘ₗ pair g := by
    refine basis.ext fun i => ?_
    simp [one, anD, Module.Basis.constr_basis, MvPolynomial.mkDerivation_X, MvPolynomial.algebraMap_eq]
  exact LinearMap.congr_fun this h

/-- **The canonical commutation relations**: `[a(g), a†(h)] = ⟨g, h⟩`. -/
theorem ccr (g h : Amp) : an g * cr h - cr h * an g = pair g h • (1 : Module.End ℂ Fock) := by
  refine LinearMap.ext fun p => ?_
  change anD g (one h * p) - one h * anD g p = pair g h • p
  rw [Derivation.leibniz, anD_one, smul_eq_mul, smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring

theorem cr_comm (g h : Amp) : cr g * cr h = cr h * cr g := by
  refine LinearMap.ext fun p => ?_
  change one g * (one h * p) = one h * (one g * p); ring

theorem an_comm (g h : Amp) : an g * an h = an h * an g := by
  have : ⁅anD g, anD h⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.commutator_apply]
    simp [anD, MvPolynomial.mkDerivation_X, ← MvPolynomial.algebraMap_eq]
  refine LinearMap.ext fun p => ?_
  have h' := congrArg (fun D => D p) this
  simp only [Derivation.commutator_apply, Derivation.coe_zero, Pi.zero_apply] at h'
  exact sub_eq_zero.1 h'

/-- The vacuum has no Kruskal particle. -/
theorem an_vac (h : Amp) : an h vac = 0 := (anD h).map_one_eq_zero

/-- `⟨0| a†(h) = 0`. -/
theorem expect_cr (h : Amp) (T : Module.End ℂ Fock) : expect (cr h * T) = 0 := by
  have h1 : MvPolynomial.constantCoeff (one h) = 0 := by
    have : (MvPolynomial.constantCoeff (R := ℂ) (σ := Module.Basis.ofVectorSpaceIndex ℂ Amp)).toAddMonoidHom.comp
        one.toAddMonoidHom = 0 := by
      ext v
      have hv := basis.linearCombination_repr v
      change MvPolynomial.constantCoeff (one v) = 0
      rw [one, Module.Basis.constr_apply, Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [MvPolynomial.smul_eq_C_mul]
    exact DFunLike.congr_fun this h
  change MvPolynomial.constantCoeff (one h * T vac) = 0
  rw [map_mul, h1, zero_mul]

/-! ## The mode operators of a packet -/

/-- The positive-frequency amplitudes of `g`. -/
def posAmp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Amp := ⟨ft g, ft_decay hg hc⟩

/-- The complex conjugates of the negative-frequency amplitudes of `g`. -/
def negAmp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Amp :=
  ⟨fun k => conj (ft g (-k)), continuous_conj.comp ((ft_decay hg hc).1.comp continuous_neg), by
    obtain ⟨-, C, hC, h⟩ := ft_decay hg hc
    exact ⟨C, hC, fun k => by simpa using h (-k)⟩⟩

/-- **The Bogoliubov transformation**: the annihilator of the mode `g` in terms of the Kruskal operators,
`b(g) = a(g₊) − a†(ḡ₋)`. -/
def b {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Module.End ℂ Fock := an (posAmp hg hc) - cr (negAmp hg hc)

/-- The creator of the mode `g`: `b†(g) = a†(g₊) − a(ḡ₋)`. -/
def bdag {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Module.End ℂ Fock := cr (posAmp hg hc) - an (negAmp hg hc)

theorem pair_posAmp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pair (posAmp hg hc) (posAmp hg hc) = (posPart g : ℂ) := by rw [pair_self]; rfl

theorem pair_negAmp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pair (negAmp hg hc) (negAmp hg hc) = (negPart g : ℂ) := by
  rw [pair_self]; simp only [negAmp, norm_conj]; rfl

/-- **The mode operators satisfy the canonical relation of their Klein–Gordon form**: `[b(g), b†(g)] = kgForm g g`. -/
theorem b_ccr {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    b hg hc * bdag hg hc - bdag hg hc * b hg hc = kgForm g g • (1 : Module.End ℂ Fock) := by
  have h1 := ccr (posAmp hg hc) (posAmp hg hc)
  have h2 := ccr (negAmp hg hc) (negAmp hg hc)
  have h3 := an_comm (posAmp hg hc) (negAmp hg hc)
  have h4 := cr_comm (posAmp hg hc) (negAmp hg hc)
  rw [pair_posAmp] at h1
  rw [pair_negAmp] at h2
  have h5 := sub_smul (posPart g : ℂ) (negPart g : ℂ) (1 : Module.End ℂ Fock)
  rw [kg_split hg hc, ofReal_sub, h5, ← h1, ← h2, b, bdag]
  simp only [sub_mul, mul_sub]
  rw [h3, h4]
  abel

/-- **The mean number of `g`-particles in the Kruskal vacuum** is the weight of the negative Kruskal frequencies of `g`:
`⟨b†(g) b(g)⟩ = negPart g`. -/
theorem mean_number {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    expect (bdag hg hc * b hg hc) = (negPart g : ℂ) := by
  have e1 : bdag hg hc * b hg hc = cr (posAmp hg hc) * b hg hc - an (negAmp hg hc) * b hg hc := by rw [bdag, sub_mul]
  have e2 : expect (bdag hg hc * b hg hc) = expect (cr (posAmp hg hc) * b hg hc) - expect (an (negAmp hg hc) * b hg hc) := by
    rw [e1]; simp only [expect, LinearMap.sub_apply, map_sub]
  have e3 : (an (negAmp hg hc) * b hg hc) vac = -MvPolynomial.C (pair (negAmp hg hc) (negAmp hg hc)) := by
    change an (negAmp hg hc) (an (posAmp hg hc) vac - cr (negAmp hg hc) vac) = _
    rw [an_vac, zero_sub, map_neg]
    change -anD (negAmp hg hc) (one (negAmp hg hc) * 1) = _
    rw [mul_one, anD_one]
  rw [e2, expect_cr, zero_sub]
  unfold expect
  rw [e3, map_neg, neg_neg, MvPolynomial.constantCoeff_C, pair_negAmp]

/-- The mean number of particles in the mode `g` in the Kruskal vacuum, for the mode normalised by its Klein–Gordon form:
`⟨b†(g) b(g)⟩/kgForm g g` (zero if `g` is not smooth with compact support). -/
def occupation (g : ℝ → ℂ) : ℂ :=
  open Classical in
  if h : ContDiff ℝ ∞ g ∧ HasCompactSupport g then expect (bdag h.1 h.2 * b h.1 h.2) / kgForm g g else 0

theorem occupation_eq {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    occupation (toU κ f) = (meanNumber κ f : ℂ) := by
  obtain ⟨h1, h2⟩ := toU_smooth hκ hf hc
  rw [occupation, dif_pos ⟨h1, h2⟩, mean_number, kg_conserved hκ hf hf hc hc, meanNumber, ofReal_div]
  congr 1
  rw [kg_split hf hc, ofReal_re]

/-- **Hawking's number as an expectation**: for the outgoing packets `φ(δu) e^{−i om u}` outside the horizon, in the vacuum of the
Kruskal coordinate `U = −e^{−κu}`, the expectation of the number operator of the normalised mode tends to
`1/(e^{2π om/κ} − 1)` as the packet sharpens. -/
theorem hawking_number {κ : ℝ} (hκ : 0 < κ) {om : ℝ} (hom : 0 < om) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => occupation (toU κ (packet φ om δ))) (𝓝[>] 0)
      (𝓝 ((1 / (Real.exp (2 * Real.pi * (om / κ)) - 1) : ℝ) : ℂ)) := by
  obtain ⟨A, B, -, hB, -, -, h3⟩ := hawking_limit hκ hom hφ hc h0
  rw [← h3]
  refine ((continuous_ofReal.tendsto B).comp hB).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s1, s2⟩ := packet_smooth hφ hc om (show 0 < δ from hδ)
  exact (occupation_eq hκ s1 s2).symm

end RH.GravityLaw.Bogoliubov
