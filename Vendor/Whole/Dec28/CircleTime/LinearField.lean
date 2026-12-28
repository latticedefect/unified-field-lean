import Vendor.Whole.Dec28.CircleTime.OnePoint
import Vendor.Whole.Dec28.CircleTime.Spectrum

/-!
# The smeared field itself on the vacuum, to first and second order

`ContinuumCore` speaks of `e^{iΦ(h)}`. Here is `Φ(h) vac = ∑_i a h(x_i) f(z_i) vac` for one centred observable `f` at a fixed number of points, with bounds that contain the number of points only
through `l1 h = ∑_i |a h(x_i)|`, the Riemann sum of `|h|`.

* `ptv i = f(z_i) vac`, `fld h = Φ(h) vac`; **`norm_fld_le`**: `‖Φ(h) vac‖ ≤ l1(h) √(1 + M)`, `M` the fourth moment at one point (`fourth_moment`).
* **`expand_le`**: `‖e^{iεΦ(h)} vac − vac − iε Φ(h) vac‖ ≤ 2 ε² l1(h)² √M`.
* **`fld_energy`**: the energy of `Φ(h) vac` is at most `4 C²` times the scale times `∑_i (a h(x_i))²`: it is local, a sum over the points. `energy_l1`: so at most `2 C² g² B l1(h)`.
* `ptv_shift`: the translation carries `ptv i` to `ptv (i + 1)`, and the evolution does not see it (`scale_ptv`).
* **`comm_expand`**: `2ε² Im ⟪Φ(h) vac, e^{iτH} Φ(k) vac⟫` is the commutator of the exponentials `e^{iεΦ(h)}`, `e^{iεΦ(k)}` in the vacuum up to `O(ε³)`: the terms of first order cancel exactly.

Used by name: `phase_form`, `wgt` (`TimesPhase.lean`), `mulOp`, `mulOp_ae` (`CausalLocal.lean`), `heat_hasSum` (`FlipHeat.lean`), `levN` (`GibbsLattice.lean`), `heat_shift`, `RN_vac`
(`Vacuum.lean`), `vacMean` (`FieldModulus.lean`), `Spectrum.lean`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal BoundedContinuousFunction ComplexConjugate

/-! ## 0. A commutator to second order, in any Hilbert space -/

/-- `x₁, x₂, y₁, y₂` are `e^{−iεΦ}o, e^{iεΨ}o, e^{−iεΨ}o, e^{iεΦ}o` up to `δ, δ'`. -/
theorem comm_abstract {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {o x₁ x₂ y₁ y₂ a a' : H} {U U' : H →L[ℂ] H} (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hU' : ∀ x, ‖U' x‖ ≤ ‖x‖) (hUU : ∀ x y, ⟪U x, y⟫_ℂ = ⟪x, U' y⟫_ℂ) (hUU' : ∀ x y, ⟪U' x, y⟫_ℂ = ⟪x, U y⟫_ℂ) (ho : U o = o) (ho' : U' o = o)
    (h1 : ⟪x₁, o⟫_ℂ = ⟪o, y₂⟫_ℂ) (h2 : ⟪o, x₂⟫_ℂ = ⟪y₁, o⟫_ℂ) {ε δ δ' N N' : ℝ} (hε : 0 ≤ ε) (hN : ‖a‖ ≤ N) (hN' : ‖a'‖ ≤ N')
    (r1 : ‖x₁ - o + ((ε : ℂ) * Complex.I) • a‖ ≤ δ) (r2 : ‖x₂ - o - ((ε : ℂ) * Complex.I) • a'‖ ≤ δ')
    (s1 : ‖y₁ - o + ((ε : ℂ) * Complex.I) • a'‖ ≤ δ') (s2 : ‖y₂ - o - ((ε : ℂ) * Complex.I) • a‖ ≤ δ) :
    2 * ε ^ 2 * |(⟪a, U a'⟫_ℂ).im| ≤ ‖⟪x₁, U x₂⟫_ℂ - ⟪y₁, U' y₂⟫_ℂ‖ + (δ * (ε * N' + δ') + ε * N * δ' + (δ' * (ε * N + δ) + ε * N' * δ)) := by
  set c : ℂ := (ε : ℂ) * Complex.I with hc
  have nc : ‖c‖ = ε := by rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε]
  have cc : conj (-c) * c = -((ε ^ 2 : ℝ) : ℂ) := by
    rw [hc, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (ε : ℂ) ^ 2 * Complex.I_mul_I
  have hδ : 0 ≤ δ := (norm_nonneg _).trans r1
  have hδ' : 0 ≤ δ' := (norm_nonneg _).trans r2
  set R1 := x₁ - o + c • a with hR1
  set R2 := x₂ - o - c • a' with hR2
  set S1 := y₁ - o + c • a' with hS1
  set S2 := y₂ - o - c • a with hS2
  have ex1 : x₁ = o + ((-c) • a + R1) := by rw [hR1]; module
  have ex2 : x₂ = o + (c • a' + R2) := by rw [hR2]; module
  have ey1 : y₁ = o + ((-c) • a' + S1) := by rw [hS1]; module
  have ey2 : y₂ = o + (c • a + S2) := by rw [hS2]; module
  -- the general expansion
  have gen : ∀ (V V' : H →L[ℂ] H) (_ : ∀ x y, ⟪V' x, y⟫_ℂ = ⟪x, V y⟫_ℂ) (_ : V o = o) (_ : V' o = o) (p q : H),
      ⟪o + p, V (o + q)⟫_ℂ = ⟪o, o⟫_ℂ + ⟪o, q⟫_ℂ + ⟪p, o⟫_ℂ + ⟪p, V q⟫_ℂ := fun V V' hV hVo hVo' p q => by
    rw [map_add, hVo, inner_add_left, inner_add_right, inner_add_right, ← hV o q, hVo']; ring
  have t1 : ⟪x₁, U x₂⟫_ℂ - ⟪y₁, U' y₂⟫_ℂ = ⟪(-c) • a + R1, U (c • a' + R2)⟫_ℂ - ⟪(-c) • a' + S1, U' (c • a + S2)⟫_ℂ := by
    have e1 := gen U U' hUU' ho ho' ((-c) • a + R1) (c • a' + R2)
    have e2 := gen U' U hUU ho' ho ((-c) • a' + S1) (c • a + S2)
    rw [← ex1, ← ex2] at e1
    rw [← ey1, ← ey2] at e2
    have f1 : ⟪(-c) • a + R1, o⟫_ℂ = ⟪o, c • a + S2⟫_ℂ := by
      have g1 : (-c) • a + R1 = x₁ - o := by rw [hR1]; module
      have g2 : c • a + S2 = y₂ - o := by rw [hS2]; module
      rw [g1, g2, inner_sub_left, inner_sub_right, h1]
    have f2 : ⟪o, c • a' + R2⟫_ℂ = ⟪(-c) • a' + S1, o⟫_ℂ := by
      have g1 : (-c) • a' + S1 = y₁ - o := by rw [hS1]; module
      have g2 : c • a' + R2 = x₂ - o := by rw [hR2]; module
      rw [g1, g2, inner_sub_left, inner_sub_right, h2]
    rw [e1, e2, f1, f2]; ring
  have t2 : ⟪(-c) • a + R1, U (c • a' + R2)⟫_ℂ = -((ε ^ 2 : ℝ) : ℂ) * ⟪a, U a'⟫_ℂ + (⟪R1, U (c • a' + R2)⟫_ℂ + ⟪(-c) • a, U R2⟫_ℂ) := by
    rw [inner_add_left, map_add, inner_add_right ((-c) • a), map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, cc]; ring
  have t3 : ⟪(-c) • a' + S1, U' (c • a + S2)⟫_ℂ = -((ε ^ 2 : ℝ) : ℂ) * conj ⟪a, U a'⟫_ℂ + (⟪S1, U' (c • a + S2)⟫_ℂ + ⟪(-c) • a', U' S2⟫_ℂ) := by
    rw [inner_add_left, map_add, inner_add_right ((-c) • a'), map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, cc, inner_conj_symm, hUU]; ring
  have n1 : ‖(-c) • a‖ ≤ ε * N := by rw [norm_smul, norm_neg, nc]; exact mul_le_mul_of_nonneg_left hN hε
  have n1' : ‖(-c) • a'‖ ≤ ε * N' := by rw [norm_smul, norm_neg, nc]; exact mul_le_mul_of_nonneg_left hN' hε
  have n2 : ‖U (c • a' + R2)‖ ≤ ε * N' + δ' := (hU _).trans ((norm_add_le _ _).trans (add_le_add (by
    rw [norm_smul, nc]; exact mul_le_mul_of_nonneg_left hN' hε) r2))
  have n3 : ‖U' (c • a + S2)‖ ≤ ε * N + δ := (hU' _).trans ((norm_add_le _ _).trans (add_le_add (by
    rw [norm_smul, nc]; exact mul_le_mul_of_nonneg_left hN hε) s2))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hN0' : 0 ≤ N' := (norm_nonneg _).trans hN'
  have m1 : ‖⟪R1, U (c • a' + R2)⟫_ℂ + ⟪(-c) • a, U R2⟫_ℂ‖ ≤ δ * (ε * N' + δ') + ε * N * δ' :=
    (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul r1 n2 (norm_nonneg _) hδ))
      ((norm_inner_le_norm _ _).trans (mul_le_mul n1 ((hU _).trans r2) (norm_nonneg _) (by positivity))))
  have m2 : ‖⟪S1, U' (c • a + S2)⟫_ℂ + ⟪(-c) • a', U' S2⟫_ℂ‖ ≤ δ' * (ε * N + δ) + ε * N' * δ :=
    (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul s1 n3 (norm_nonneg _) hδ'))
      ((norm_inner_le_norm _ _).trans (mul_le_mul n1' ((hU' _).trans s2) (norm_nonneg _) (by positivity))))
  have key : ((2 * ε ^ 2 * (⟪a, U a'⟫_ℂ).im : ℝ) : ℂ) * Complex.I = -(⟪x₁, U x₂⟫_ℂ - ⟪y₁, U' y₂⟫_ℂ) +
      (⟪R1, U (c • a' + R2)⟫_ℂ + ⟪(-c) • a, U R2⟫_ℂ) - (⟪S1, U' (c • a + S2)⟫_ℂ + ⟪(-c) • a', U' S2⟫_ℂ) := by
    rw [t1, t2, t3]
    have z := Complex.sub_conj ⟪a, U a'⟫_ℂ
    push_cast at z ⊢
    linear_combination (-(ε : ℂ) ^ 2) * z
  have nk : ‖((2 * ε ^ 2 * (⟪a, U a'⟫_ℂ).im : ℝ) : ℂ) * Complex.I‖ = 2 * ε ^ 2 * |(⟪a, U a'⟫_ℂ).im| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  rw [← nk, key]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (-(⟪x₁, U x₂⟫_ℂ - ⟪y₁, U' y₂⟫_ℂ)) (⟪R1, U (c • a' + R2)⟫_ℂ + ⟪(-c) • a, U R2⟫_ℂ)
  rw [norm_neg] at this
  linarith

/-! ## 1. The evolution of the lattice in complex time -/

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (n : ℕ)

/-- The energies above the lowest one, in the units of the continuum. -/
def enK (k : ℕ) : ℝ := scaleL L g n * levN T n (epsL g n) k

theorem enK_nonneg (k : ℕ) : 0 ≤ enK T L g n k := mul_nonneg (NNReal.coe_nonneg _) ((levels_lattice T n (epsL_nonneg g n)).nonneg k)

theorem enK_zero : enK T L g n 0 = 0 := by rw [enK, (levels_lattice T n (epsL_nonneg g n)).zero, mul_zero]

/-- The eigenbasis at the coupling `g n`. -/
abbrev bN : HilbertBasis ℕ ℂ (HN (n + 1)) := eigB T (n + 1) (epsL_nonneg g n)

/-- The vacuum. -/
abbrev vN : HN (n + 1) := vac T (n + 1) (epsL_nonneg g n)

/-- **`e^{−ζH}`** for the lattice Hamiltonian. -/
def evoN (ζ : ℂ) : HN (n + 1) →L[ℂ] HN (n + 1) := evo (bN T g n) (enK_nonneg T L g n) ζ

/-- At Euclidean times it is the tree's evolution. -/
theorem evoN_real (t : ℝ≥0) : evoN T L g n ((t : ℝ) : ℂ) = heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t := by
  refine ContinuousLinearMap.ext fun x => Evolution.ext_coef (bN T g n) fun k => ?_
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, evoN, coef_evo, inner_eigB_heat, mult_real _ (NNReal.coe_nonneg t), decay]
  congr 4
  rw [enK, levN]; ring

theorem evoN_vac {ζ : ℂ} (hζ : 0 ≤ ζ.re) : evoN T L g n ζ (vN T g n) = vN T g n := evo_basis_zero _ _ hζ (enK_zero T L g n)

theorem norm_evoN_le (ζ : ℂ) (x : HN (n + 1)) : ‖evoN T L g n ζ x‖ ≤ ‖x‖ := norm_evo_le _ _ ζ x

theorem evoN_adjoint (ζ : ℂ) (x y : HN (n + 1)) : ⟪evoN T L g n ζ x, y⟫_ℂ = ⟪x, evoN T L g n (conj ζ) y⟫_ℂ := evo_adjoint _ _ ζ x y

/-! ## 2. The field on the vacuum -/

variable (f : Obs)

/-- The observable at the point `i` as a bounded function of the configuration. -/
def obsFn {N : ℕ} (i : Fin N) : (Fin N → ℍ) →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (f.1 (z i) : ℂ))
  (Complex.continuous_ofReal.comp (f.1.continuous.comp (continuous_apply i))) ‖f.1‖ fun z => by rw [Complex.norm_real]; exact f.1.norm_coe_le_norm _

/-- The observable at the point `i`, on the vacuum. -/
def ptv (i : Fin (n + 1)) : HN (n + 1) := mulOp (obsFn f i) (vN T g n)

theorem ptv_ae (i : Fin (n + 1)) : (ptv T g n f i : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => (f.1 (z i) : ℂ) * vN T g n z := mulOp_ae _ _

/-- The smeared observable as a function of the configuration. -/
def sm (h : Test L) : C(Fin (n + 1) → ℍ, ℝ) := smear L (fun _ _ => f) n 0 h

theorem sm_apply (h : Test L) (z : Fin (n + 1) → ℍ) : sm L n f h z = ∑ i, wgt L n h i * f.1 (z i) := rfl

/-- **The smeared field on the vacuum.** -/
def fld (h : Test L) : HN (n + 1) := ∑ i, ((wgt L n h i : ℝ) : ℂ) • ptv T g n f i

/-- The exponential of the smeared field on the vacuum. -/
def exv (h : Test L) : HN (n + 1) := phaseOp (sm L n f h) (vN T g n)

theorem coeFn_sum_smul {ι : Type*} [Fintype ι] {N : ℕ} (c : ι → ℂ) (F : ι → HN N) :
    ((∑ i, c i • F i : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ i, c i * F i z := by
  have h1 := Lp.coeFn_finsetSum Finset.univ fun i => c i • F i
  have h2 : ∀ᵐ z ∂muN N, ∀ i, (c i • F i : HN N) z = c i * F i z := ae_all_iff.2 fun i => by
    filter_upwards [Lp.coeFn_smul (c i) (F i)] with z a
    rw [a]; rfl
  filter_upwards [h1, h2] with z a b
  rw [a, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => b i

theorem fld_ae (h : Test L) : (fld T L g n f h : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => (sm L n f h z : ℂ) * vN T g n z := by
  have h1 := coeFn_sum_smul (fun i => ((wgt L n h i : ℝ) : ℂ)) (ptv T g n f)
  have h2 : ∀ᵐ z ∂muN (n + 1), ∀ i, ptv T g n f i z = (f.1 (z i) : ℂ) * vN T g n z := ae_all_iff.2 fun i => ptv_ae T g n f i
  filter_upwards [h1, h2] with z a b
  rw [fld, a, sm_apply]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [b i]; ring

theorem wgt_add (h k : Test L) (i : Fin (n + 1)) : wgt L n (h + k) i = wgt L n h i + wgt L n k i := by
  rw [wgt, wgt, wgt, show (h + k).1 (i * (L / (n + 1))) = h.1 (i * (L / (n + 1))) + k.1 (i * (L / (n + 1))) from rfl]; ring

theorem wgt_smul (c : ℝ) (h : Test L) (i : Fin (n + 1)) : wgt L n (c • h) i = c * wgt L n h i := by
  rw [wgt, wgt, show (c • h).1 (i * (L / (n + 1))) = c * h.1 (i * (L / (n + 1))) from rfl]; ring

theorem fld_sum {ι : Type*} (s : Finset ι) (h : ι → Test L) : fld T L g n f (∑ j ∈ s, h j) = ∑ j ∈ s, fld T L g n f (h j) := by
  have e : ∀ i, wgt L n (∑ j ∈ s, h j) i = ∑ j ∈ s, wgt L n (h j) i := fun i => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [wgt]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wgt_add, ih]
  simp only [fld]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e, Complex.ofReal_sum, Finset.sum_smul]

/-- The Riemann sum of `|h|`. -/
def l1 (h : Test L) : ℝ := ∑ i, |wgt L n h i|

theorem l1_nonneg (h : Test L) : 0 ≤ l1 L n h := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_sq_integral {N : ℕ} (F : HN N) : Integrable (fun z => ‖F z‖ ^ 2) (muN N) ∧ ∫ z, ‖F z‖ ^ 2 ∂muN N = ‖F‖ ^ 2 := by
  refine ⟨(Lp.memLp F).integrable_norm_pow (by norm_num), ?_⟩
  have h1 : (⟪F, F⟫_ℂ).re = ‖F‖ ^ 2 := re_inner_self' F
  have h2 : ⟪F, F⟫_ℂ = ((∫ z, ‖F z‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ⟪F z, F z⟫_ℂ = ((‖F z‖ ^ 2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, Complex.ofReal_re] at h1
  exact h1

section moment

variable {T L g n f} {M : ℝ} (hM : ∀ i : Fin (n + 1), ∫ z, f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2 ∂muN (n + 1) ≤ M)

theorem integrable_four (i : Fin (n + 1)) : Integrable (fun z => f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2) (muN (n + 1)) :=
  (integrable_vac_sq T g n).bdd_mul (c := ‖f.1‖ ^ 4) ((f.1.continuous.comp (continuous_apply i)).pow 4).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (f.1.norm_coe_le_norm (z i)) 4)

include hM

theorem M_nonneg : 0 ≤ M := (integral_nonneg fun z => by positivity).trans (hM 0)

theorem norm_ptv_sq (i : Fin (n + 1)) : ‖ptv T g n f i‖ ^ 2 ≤ 1 + M := by
  rw [← (norm_sq_integral (ptv T g n f i)).2]
  have i1 := integrable_vac_sq T g n
  calc ∫ z, ‖ptv T g n f i z‖ ^ 2 ∂muN (n + 1) ≤ ∫ z, (‖vN T g n z‖ ^ 2 + f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2) ∂muN (n + 1) := by
        refine integral_mono_ae (norm_sq_integral _).1 (i1.add (integrable_four i)) ?_
        filter_upwards [ptv_ae T g n f i] with z a
        show ‖ptv T g n f i z‖ ^ 2 ≤ _
        rw [a, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have : f.1 (z i) ^ 2 ≤ 1 + f.1 (z i) ^ 4 := by nlinarith [sq_nonneg (f.1 (z i) ^ 2 - 1), sq_nonneg (f.1 (z i))]
        calc f.1 (z i) ^ 2 * ‖vN T g n z‖ ^ 2 ≤ (1 + f.1 (z i) ^ 4) * ‖vN T g n z‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = _ := by ring
    _ ≤ _ := by rw [integral_add i1 (integrable_four i), integral_vac_sq]; linarith [hM i]

theorem norm_ptv_le (i : Fin (n + 1)) : ‖ptv T g n f i‖ ≤ √(1 + M) := Real.le_sqrt_of_sq_le (norm_ptv_sq hM i)

/-- **The smeared field on the vacuum is bounded by the integral of the test function.** -/
theorem norm_fld_le (h : Test L) : ‖fld T L g n f h‖ ≤ l1 L n h * √(1 + M) := by
  rw [fld, l1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_ptv_le hM i) (abs_nonneg _)

theorem norm_two_pt (i j : Fin (n + 1)) : ‖mulOp (obsFn f i) (ptv T g n f j)‖ ≤ √M := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← (norm_sq_integral (mulOp (obsFn f i) (ptv T g n f j))).2]
  calc ∫ z, ‖mulOp (obsFn f i) (ptv T g n f j) z‖ ^ 2 ∂muN (n + 1) ≤
        ∫ z, 1 / 2 * (f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2 + f.1 (z j) ^ 4 * ‖vN T g n z‖ ^ 2) ∂muN (n + 1) := by
        refine integral_mono_ae (norm_sq_integral _).1 (((integrable_four i).add (integrable_four j)).const_mul _) ?_
        filter_upwards [mulOp_ae (obsFn f i) (ptv T g n f j), ptv_ae T g n f j] with z a b
        show ‖mulOp (obsFn f i) (ptv T g n f j) z‖ ^ 2 ≤ _
        rw [a, b, show obsFn f i z = (f.1 (z i) : ℂ) from rfl, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        have : f.1 (z i) ^ 2 * f.1 (z j) ^ 2 ≤ 1 / 2 * (f.1 (z i) ^ 4 + f.1 (z j) ^ 4) := by nlinarith [sq_nonneg (f.1 (z i) ^ 2 - f.1 (z j) ^ 2)]
        calc f.1 (z i) ^ 2 * (f.1 (z j) ^ 2 * ‖vN T g n z‖ ^ 2) = f.1 (z i) ^ 2 * f.1 (z j) ^ 2 * ‖vN T g n z‖ ^ 2 := by ring
          _ ≤ 1 / 2 * (f.1 (z i) ^ 4 + f.1 (z j) ^ 4) * ‖vN T g n z‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = _ := by ring
    _ ≤ _ := by rw [integral_const_mul, integral_add (integrable_four i) (integrable_four j)]; linarith [hM i, hM j]

/-- The square of the smeared field on the vacuum. -/
theorem exists_square (h : Test L) : ∃ F : HN (n + 1), (F : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] (fun z => ((sm L n f h z ^ 2 : ℝ) : ℂ) * vN T g n z) ∧
    ‖F‖ ≤ l1 L n h ^ 2 * √M := by
  refine ⟨∑ i, ((wgt L n h i : ℝ) : ℂ) • ∑ j, ((wgt L n h j : ℝ) : ℂ) • mulOp (obsFn f i) (ptv T g n f j), ?_, ?_⟩
  · have h1 := coeFn_sum_smul (fun i => ((wgt L n h i : ℝ) : ℂ)) fun i => ∑ j, ((wgt L n h j : ℝ) : ℂ) • mulOp (obsFn f i) (ptv T g n f j)
    have h2 : ∀ᵐ z ∂muN (n + 1), ∀ i, (∑ j, ((wgt L n h j : ℝ) : ℂ) • mulOp (obsFn f i) (ptv T g n f j) : HN (n + 1)) z =
        ∑ j, ((wgt L n h j : ℝ) : ℂ) * mulOp (obsFn f i) (ptv T g n f j) z :=
      ae_all_iff.2 fun i => coeFn_sum_smul (fun j => ((wgt L n h j : ℝ) : ℂ)) fun j => mulOp (obsFn f i) (ptv T g n f j)
    have h3 : ∀ᵐ z ∂muN (n + 1), ∀ i j, mulOp (obsFn f i) (ptv T g n f j) z = (f.1 (z i) : ℂ) * ((f.1 (z j) : ℂ) * vN T g n z) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
        filter_upwards [mulOp_ae (obsFn f i) (ptv T g n f j), ptv_ae T g n f j] with z a b
        rw [a, b]; rfl
    filter_upwards [h1, h2, h3] with z a b c
    have e0 : ((sm L n f h z ^ 2 : ℝ) : ℂ) = (∑ j, ((wgt L n h j : ℝ) : ℂ) * (f.1 (z j) : ℂ)) * ∑ j, ((wgt L n h j : ℝ) : ℂ) * (f.1 (z j) : ℂ) := by
      rw [sm_apply, pow_two]; push_cast; rfl
    rw [a, e0, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ j, ((wgt L n h j : ℝ) : ℂ) * mulOp (obsFn f i) (ptv T g n f j) z = (f.1 (z i) : ℂ) * ((∑ j, ((wgt L n h j : ℝ) : ℂ) * (f.1 (z j) : ℂ)) * vN T g n z) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [c i j]; ring
    rw [b i, e]; ring
  · have e : l1 L n h ^ 2 * √M = ∑ i, |wgt L n h i| * ∑ j, |wgt L n h j| * √M := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, l1]; ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_two_pt hM i j) (abs_nonneg _)

omit hM in
theorem norm_exp_second (u : ℝ) : ‖Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I‖ ≤ 2 * u ^ 2 := by
  have nu : ‖(u : ℂ) * Complex.I‖ = |u| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total |u| 1 with h | h
  · refine (Complex.norm_exp_sub_one_sub_id_le (by rwa [nu])).trans ?_
    rw [nu, sq_abs]; nlinarith [sq_nonneg u]
  · have h1 : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by rw [mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (norm_sub_le _ _).trans ?_
    rw [nu, ← sq_abs]
    nlinarith

/-- **The exponential to first order**, with the remainder bounded by the square of the integral of the test function. -/
theorem expand_le (h : Test L) (ε : ℝ) : ‖exv T L g n f (ε • h) - vN T g n - ((ε : ℂ) * Complex.I) • fld T L g n f h‖ ≤ 2 * ε ^ 2 * (l1 L n h ^ 2 * √M) := by
  obtain ⟨F, h1, h2⟩ := exists_square hM h
  have k : ‖exv T L g n f (ε • h) - vN T g n - ((ε : ℂ) * Complex.I) • fld T L g n f h‖ ≤ 2 * ε ^ 2 * ‖F‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h1, Lp.coeFn_sub (exv T L g n f (ε • h) - vN T g n) (((ε : ℂ) * Complex.I) • fld T L g n f h), Lp.coeFn_sub (exv T L g n f (ε • h)) (vN T g n),
      phaseOp_ae (sm L n f (ε • h)) (vN T g n), Lp.coeFn_smul ((ε : ℂ) * Complex.I) (fld T L g n f h), fld_ae T L g n f h] with z a b c d e e'
    have hs : sm L n f (ε • h) z = ε * sm L n f h z := by
      rw [sm_apply, sm_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [wgt_smul]; ring
    have d' : exv T L g n f (ε • h) z = Complex.exp ((sm L n f (ε • h) z : ℂ) * Complex.I) * vN T g n z := d
    rw [b, Pi.sub_apply, c, Pi.sub_apply, d', e, Pi.smul_apply, e', a, hs, smul_eq_mul,
      show Complex.exp (((ε * sm L n f h z : ℝ) : ℂ) * Complex.I) * vN T g n z - vN T g n z - (ε : ℂ) * Complex.I * ((sm L n f h z : ℂ) * vN T g n z) =
        (Complex.exp (((ε * sm L n f h z : ℝ) : ℂ) * Complex.I) - 1 - ((ε * sm L n f h z : ℝ) : ℂ) * Complex.I) * vN T g n z by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((norm_exp_second _).trans (le_of_eq (by ring))) (norm_nonneg _)
  exact k.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end moment

/-- The exponential moves the vacuum at most as much as the field does. -/
theorem exv_sub_le (h : Test L) : ‖exv T L g n f h - vN T g n‖ ≤ ‖fld T L g n f h‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (exv T L g n f h) (vN T g n), phaseOp_ae (sm L n f h) (vN T g n), fld_ae T L g n f h] with z a b c
  have b' : exv T L g n f h z = Complex.exp ((sm L n f h z : ℂ) * Complex.I) * vN T g n z := b
  rw [a, Pi.sub_apply, b', c, ← sub_one_mul, norm_mul, norm_mul, Complex.norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Inner products of fields on the vacuum are real. -/
theorem im_fld (h k : Test L) : (⟪fld T L g n f h, fld T L g n f k⟫_ℂ).im = 0 := by
  have e : ⟪fld T L g n f h, fld T L g n f k⟫_ℂ = ((∫ z, sm L n f h z * sm L n f k z * ‖vN T g n z‖ ^ 2 ∂muN (n + 1) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [fld_ae T L g n f h, fld_ae T L g n f k] with z a b
    rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj']; ring
  rw [e, Complex.ofReal_im]

/-- A centred field is orthogonal to the vacuum. -/
theorem inner_vac_fld (h0 : ∀ i, vacMean T g n f i = 0) (h : Test L) : ⟪vN T g n, fld T L g n f h⟫_ℂ = 0 := by
  rw [fld, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : ⟪vN T g n, ptv T g n f i⟫_ℂ = ((vacMean T g n f i : ℝ) : ℂ) := by
    rw [L2.inner_def, vacMean, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ptv_ae T g n f i] with z a
    rw [a, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
    push_cast; rfl
  rw [inner_smul_right, e, h0, Complex.ofReal_zero, mul_zero]

/-! ## 3. The energy of the field -/

/-- One exponential on the vacuum, with the energy as a sum over the points. -/
theorem exv_energy {C : ℝ} (hC : Slope C f) (h : Test L) (s : Finset ℕ) :
    ∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, exv T L g n f h - vN T g n⟫_ℂ‖ ^ 2 ≤ 4 * C ^ 2 * ∑ i, wgt L n h i ^ 2 := by
  obtain ⟨m, m', h1, h2, h3⟩ := phase_form T hC (wgt L n h) (sm L n f h) (sm_apply L n f h)
  obtain ⟨q, e1, e2⟩ := enN_vac T n (epsL_nonneg g n)
  have hq : embN (n + 1) (m q) = exv T L g n f h := by rw [h1, e1]; rfl
  have k1 : enN T n (epsL g n) (m q) ≤ 4 * C ^ 2 * ∑ i, wgt L n h i ^ 2 := by
    have a := h3 (epsL g n) q
    have b := enN_nonneg T n (epsL_nonneg g n) (m' q)
    have n1 : ‖embN (n + 1) (m q)‖ = 1 := by rw [h1, LinearIsometryEquiv.norm_map, e1, norm_vac]
    have n2 : ‖embN (n + 1) (m' q)‖ = 1 := by rw [h2, LinearIsometryEquiv.norm_map, e1, norm_vac]
    rw [enN_eq, n2] at b
    rw [enN_eq, e1, norm_vac] at e2
    rw [e1, norm_vac] at a
    rw [enN_eq, n1]
    linarith
  have k2 := heat_hasSum T n (epsL_nonneg g n) (m q)
  rw [hq] at k2
  refine le_trans (le_trans (le_of_eq ?_) (sum_le_hasSum s (fun k _ => mul_nonneg ((levels_lattice T n (epsL_nonneg g n)).nonneg k) (sq_nonneg _)) k2)) k1
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · rw [(levels_lattice T n (epsL_nonneg g n)).zero, zero_mul, zero_mul]
  · rw [inner_sub_right, show ⟪bN T g n k, vN T g n⟫_ℂ = 0 from (bN T g n).orthonormal.2 hk, sub_zero]

/-- **The energy of the field on the vacuum is a sum over the points.** -/
theorem fld_energy {C M : ℝ} (hM : ∀ i : Fin (n + 1), ∫ z, f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2 ∂muN (n + 1) ≤ M) (hC : Slope C f) (h : Test L) :
    EnergyLe (bN T g n) (enK T L g n) (fld T L g n f h) (scaleL L g n * (4 * C ^ 2 * ∑ i, wgt L n h i ^ 2)) := fun s => by
  have key : ∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, fld T L g n f h⟫_ℂ‖ ^ 2 ≤ 4 * C ^ 2 * ∑ i, wgt L n h i ^ 2 := by
    -- the quotients `(e^{iεΦ} − 1) vac / ε`
    let e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    have he : ∀ m, 0 < e m := fun m => by positivity
    have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let F : ℕ → HN (n + 1) := fun m => ((e m : ℂ) * Complex.I)⁻¹ • (exv T L g n f (e m • h) - vN T g n)
    have hF : Tendsto F atTop (𝓝 (fld T L g n f h)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun m => 2 * e m * (l1 L n h ^ 2 * √M)) atTop (𝓝 0) := by simpa using (he0.const_mul 2).mul_const (l1 L n h ^ 2 * √M)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h0
      have hc : ((e m : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast (he m).ne') Complex.I_ne_zero
      have a := expand_le hM h (e m)
      have b : F m - fld T L g n f h = ((e m : ℂ) * Complex.I)⁻¹ • (exv T L g n f (e m • h) - vN T g n - ((e m : ℂ) * Complex.I) • fld T L g n f h) := by
        show _ - _ = _
        rw [smul_sub _ (exv T L g n f (e m • h) - vN T g n), smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [b, norm_smul, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (he m).le, inv_mul_le_iff₀ (he m)]
      refine a.trans (le_of_eq ?_); ring
    have hlim : Tendsto (fun m => ∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, F m⟫_ℂ‖ ^ 2) atTop
        (𝓝 (∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, fld T L g n f h⟫_ℂ‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ => ((((continuous_const.inner continuous_id).tendsto _).comp hF).norm.pow 2).const_mul _
    refine le_of_tendsto hlim (Eventually.of_forall fun m => ?_)
    have a := exv_energy T L g n f hC (e m • h) s
    have b : ∀ k, ‖⟪bN T g n k, F m⟫_ℂ‖ ^ 2 = (e m ^ 2)⁻¹ * ‖⟪bN T g n k, exv T L g n f (e m • h) - vN T g n⟫_ℂ‖ ^ 2 := fun k => by
      show ‖⟪bN T g n k, _ • _⟫_ℂ‖ ^ 2 = _
      rw [inner_smul_right, norm_mul, mul_pow, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (he m).le, inv_pow]
    have c : ∑ i, wgt L n (e m • h) i ^ 2 = e m ^ 2 * ∑ i, wgt L n h i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [wgt_smul]; ring
    rw [c] at a
    have d : ∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, F m⟫_ℂ‖ ^ 2 =
        (e m ^ 2)⁻¹ * ∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, exv T L g n f (e m • h) - vN T g n⟫_ℂ‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [b]; ring
    rw [d, inv_mul_le_iff₀ (by have := he m; positivity)]
    linarith
  calc ∑ k ∈ s, enK T L g n k * ‖⟪bN T g n k, fld T L g n f h⟫_ℂ‖ ^ 2 =
        scaleL L g n * ∑ k ∈ s, levN T n (epsL g n) k * ‖⟪bN T g n k, fld T L g n f h⟫_ℂ‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [enK]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (NNReal.coe_nonneg _)

/-- The energy against the integral of the test function: `≤ 2 C² g² B l1(h)`. -/
theorem energy_l1 (hL : 0 < L) {C B : ℝ} (h : Test L) (hB : ∀ x, |h.1 x| ≤ B) :
    scaleL L g n * (4 * C ^ 2 * ∑ i, wgt L n h i ^ 2) ≤ 2 * C ^ 2 * g n ^ 2 * B * l1 L n h := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have k : ((n : ℝ) + 1) / L * ∑ i, wgt L n h i ^ 2 ≤ B * l1 L n h := by
    rw [l1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have a : wgt L n h i ^ 2 = L / (n + 1) * |h.1 (i * (L / (n + 1)))| * |wgt L n h i| := by
      rw [wgt, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / ((n : ℝ) + 1)), mul_pow, ← sq_abs (h.1 _)]; ring
    rw [a, ← mul_assoc, ← mul_assoc, div_mul_div_comm, mul_comm L, div_self (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
  rw [scaleL_eq hL]
  calc g n ^ 2 * ((n : ℝ) + 1) / (2 * L) * (4 * C ^ 2 * ∑ i, wgt L n h i ^ 2) = 2 * C ^ 2 * g n ^ 2 * (((n : ℝ) + 1) / L * ∑ i, wgt L n h i ^ 2) := by field_simp; ring
    _ ≤ 2 * C ^ 2 * g n ^ 2 * (B * l1 L n h) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by ring

/-! ## 4. The translation -/

theorem ptv_shift : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, RN (finRotate (n + 1)) (ptv T g n f i) = c • ptv T g n f (finRotate (n + 1) i) := by
  obtain ⟨c, hc, hv⟩ := RN_vac T (n + 1) (epsL_nonneg g n)
  refine ⟨c, hc, fun i => Lp.ext ?_⟩
  have hv' : RN (finRotate (n + 1)) (vN T g n) = c • vN T g n := hv
  have k := RN_ae (finRotate (n + 1)) (vN T g n)
  rw [hv'] at k
  filter_upwards [RN_ae (finRotate (n + 1)) (ptv T g n f i), (mp_perm (finRotate (n + 1))).quasiMeasurePreserving.ae (ptv_ae T g n f i), k, Lp.coeFn_smul c (vN T g n),
    Lp.coeFn_smul c (ptv T g n f (finRotate (n + 1) i)), ptv_ae T g n f (finRotate (n + 1) i)] with z a b c' d e e'
  rw [a, b, ← c', d, e, Pi.smul_apply, Pi.smul_apply, e', smul_eq_mul, smul_eq_mul]
  show (f.1 (z (finRotate (n + 1) i)) : ℂ) * _ = _
  ring

/-- **What happens at one scale is the same at every point.** -/
theorem scale_ptv (s t : ℝ≥0) (i : Fin (n + 1)) : ‖evoN T L g n ((s : ℝ) : ℂ) (ptv T g n f i) - evoN T L g n ((t : ℝ) : ℂ) (ptv T g n f i)‖ =
    ‖evoN T L g n ((s : ℝ) : ℂ) (ptv T g n f 0) - evoN T L g n ((t : ℝ) : ℂ) (ptv T g n f 0)‖ := by
  rw [evoN_real, evoN_real]
  obtain ⟨c, hc, h⟩ := ptv_shift T g n f
  set D : Fin (n + 1) → ℝ := fun i => ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) s (ptv T g n f i) - heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (ptv T g n f i)‖ with hD
  have step : ∀ i, D (finRotate (n + 1) i) = D i := fun i => by
    have a : ∀ r, c • heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) r (ptv T g n f (finRotate (n + 1) i)) =
        RN (finRotate (n + 1)) (heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) r (ptv T g n f i)) := fun r => by rw [← map_smul, ← h, heat_shift]
    have b : ‖c • (heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) s (ptv T g n f (finRotate (n + 1) i)) -
        heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (ptv T g n f (finRotate (n + 1) i)))‖ = D i := by
      rw [smul_sub, a, a, ← map_sub, LinearIsometry.norm_map]
    rwa [norm_smul, hc, one_mul] at b
  show D i = D 0
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have k := step i.castSucc
    rw [finRotate_apply, Fin.coeSucc_eq_succ] at k
    rw [k, ih]

theorem scale_fld_le (s t : ℝ≥0) (h : Test L) : ‖evoN T L g n ((s : ℝ) : ℂ) (fld T L g n f h) - evoN T L g n ((t : ℝ) : ℂ) (fld T L g n f h)‖ ≤
    l1 L n h * ‖evoN T L g n ((s : ℝ) : ℂ) (ptv T g n f 0) - evoN T L g n ((t : ℝ) : ℂ) (ptv T g n f 0)‖ := by
  rw [fld, map_sum, map_sum, ← Finset.sum_sub_distrib, l1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, scale_ptv]

/-! ## 5. The commutator -/

/-- The commutator of `e^{iεΦ(h)}` with `e^{iτH} e^{iεΦ(k)} e^{−iτH}` in the vacuum. -/
def comN (h k : Test L) (τ : ℝ) : ℂ := ⟪exv T L g n f (-h), evoN T L g n (-(τ : ℂ) * Complex.I) (exv T L g n f k)⟫_ℂ -
  ⟪exv T L g n f (-k), evoN T L g n ((τ : ℂ) * Complex.I) (exv T L g n f h)⟫_ℂ

theorem exv_adjoint (h : Test L) : ⟪exv T L g n f (-h), vN T g n⟫_ℂ = ⟪vN T g n, exv T L g n f h⟫_ℂ := by
  have e : sm L n f (-h) = -sm L n f h := smear_neg L (fun _ _ => f) n 0 h
  rw [exv, exv, e, phaseOp_adjoint, neg_neg]

/-- **The commutator of the fields is the commutator of their exponentials to second order.** -/
theorem comm_expand {M : ℝ} (hM : ∀ i : Fin (n + 1), ∫ z, f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2 ∂muN (n + 1) ≤ M) (h k : Test L) (τ : ℝ) {ε a : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : l1 L n h ≤ a) (hb : l1 L n k ≤ a) :
    2 * ε ^ 2 * |(⟪fld T L g n f h, evoN T L g n (-(τ : ℂ) * Complex.I) (fld T L g n f k)⟫_ℂ).im| ≤
      ‖comN T L g n f (ε • h) (ε • k) τ‖ + ε ^ 3 * (8 * (a ^ 3 * (√(1 + M) * √M) + a ^ 4 * √M ^ 2)) := by
  have ha0 : 0 ≤ a := (l1_nonneg L n h).trans ha
  have hR := Real.sqrt_nonneg (1 + M)
  have hS := Real.sqrt_nonneg M
  have cj : conj (-(τ : ℂ) * Complex.I) = (τ : ℂ) * Complex.I := by rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  have cj' : conj ((τ : ℂ) * Complex.I) = -(τ : ℂ) * Complex.I := by rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  -- the expansions
  have ex : ∀ h : Test L, l1 L n h ≤ a → ‖exv T L g n f (ε • h) - vN T g n - ((ε : ℂ) * Complex.I) • fld T L g n f h‖ ≤ 2 * ε ^ 2 * (a ^ 2 * √M) := fun h hh =>
    (expand_le hM h ε).trans (by have := pow_le_pow_left₀ (l1_nonneg L n h) hh 2; gcongr)
  have ex' : ∀ h : Test L, l1 L n h ≤ a → ‖exv T L g n f (-(ε • h)) - vN T g n + ((ε : ℂ) * Complex.I) • fld T L g n f h‖ ≤ 2 * ε ^ 2 * (a ^ 2 * √M) := fun h hh => by
    have k1 := expand_le hM h (-ε)
    rw [show (-ε) • h = -(ε • h) from Subtype.ext (funext fun x => by show -ε * h.1 x = -(ε * h.1 x); ring)] at k1
    have e : exv T L g n f (-(ε • h)) - vN T g n + ((ε : ℂ) * Complex.I) • fld T L g n f h =
        exv T L g n f (-(ε • h)) - vN T g n - (((-ε : ℝ) : ℂ) * Complex.I) • fld T L g n f h := by push_cast; module
    rw [e]
    exact k1.trans (by have := pow_le_pow_left₀ (l1_nonneg L n h) hh 2; rw [neg_sq]; gcongr)
  have nf : ∀ h : Test L, l1 L n h ≤ a → ‖fld T L g n f h‖ ≤ a * √(1 + M) := fun h hh => (norm_fld_le hM h).trans (mul_le_mul_of_nonneg_right hh hR)
  have key := comm_abstract (U := evoN T L g n (-(τ : ℂ) * Complex.I)) (U' := evoN T L g n ((τ : ℂ) * Complex.I)) (norm_evoN_le T L g n _) (norm_evoN_le T L g n _)
    (fun x y => by rw [evoN_adjoint, cj]) (fun x y => by rw [evoN_adjoint, cj']) (evoN_vac T L g n (by simp)) (evoN_vac T L g n (by simp))
    (exv_adjoint T L g n f (ε • h)) (exv_adjoint T L g n f (ε • k)).symm hε (nf h ha) (nf k hb) (ex' h ha) (ex k hb) (ex' k hb) (ex h ha)
  refine key.trans (add_le_add le_rfl ?_)
  have e4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε hε1 (by norm_num)
  have p : 0 ≤ a ^ 4 * √M ^ 2 := by positivity
  calc _ = ε ^ 3 * (8 * (a ^ 3 * (√(1 + M) * √M))) + ε ^ 4 * (8 * (a ^ 4 * √M ^ 2)) := by ring
    _ ≤ ε ^ 3 * (8 * (a ^ 3 * (√(1 + M) * √M))) + ε ^ 3 * (8 * (a ^ 4 * √M ^ 2)) := by gcongr
    _ = _ := by ring

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.comm_abstract
#print axioms RH.GravityLaw.CircleTime.norm_fld_le
#print axioms RH.GravityLaw.CircleTime.expand_le
#print axioms RH.GravityLaw.CircleTime.fld_energy
#print axioms RH.GravityLaw.CircleTime.energy_l1
#print axioms RH.GravityLaw.CircleTime.scale_ptv
#print axioms RH.GravityLaw.CircleTime.comm_expand
