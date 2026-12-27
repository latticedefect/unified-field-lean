import Vendor.Whole.Dec27.SyntheticRR.Density
import Vendor.Whole.Dec25.ZetaDirac.EigenL2
import Vendor.Whole.Dec25.ZetaDirac.OnRH

/-!
# The Hilbert–Pólya operator of OpenAI's `H¹` is Laugesen's Dirac operator on every finite piece (2026-12-27)

Tom, 2026-12-27: "now wire the operator to the Laugesen ZetaDirac operator".

Two Hilbert–Pólya operators are in the tree. `HilbertPolya.lean`: `A`, multiplication by the ordinates on `ℓ²` over the
nontrivial zeros of `ζ`, self-adjoint, generating Frobenius on OpenAI's `H¹` (`generator`, `generator_isSelfAdjoint`,
`h1Vec_flow`), on the completion of `H¹` (`Density.lean`). `Vendor/Whole/Dec25/ZetaDirac` (joins §32): Laugesen's Dirac
operator `D` on pairs `Y = (u, v)` (arXiv:2612.37040), with eigenfunction `Y_λ = (hD λ, vD λ)` at every real `λ`
(`dirac_first`, `dirac_second`), square-integrable exactly at the zeros of `Ξ` (`memLp_vD_iff`), and on finite spans of
real zeros his Krein form, flipped by its sign, a positive metric `B` with `B(Σ a_γ Y_γ, Σ a_γ Y_γ) = Σ |a_γ|² |Ξ′(γ)|`
(`hpForm_span`) for which `D` is symmetric (`hpForm_dirac_symm`).

**One spectrum.** For real `t`: `Ξ(t) = 0` exactly when `½ + it` is a nontrivial zero of `ζ` (`xiLine_eq_zero_iff_mem`, from
`RH.Thesis.Xi.xi_zero_iff`); so `t` is an eigenvalue of `A` iff `Ξ(t) = 0` (`isEigenvalue_iff_xiLine`), iff Laugesen's
scalar operator has an eigenfunction at `t` (`isEigenvalue_iff_scalar`), iff his Dirac eigenfunction at `t` is in `L²`
(`isEigenvalue_iff_dirac`). Every eigenvalue of his scalar operator is an eigenvalue of `A` (`scalar_spectrum_eq`).

**One operator on every finite piece.** For a finite set `F` of simple zeros, send the vector with coordinates `c` on `F` to
`L c = Σ_{ρ ∈ F} c_ρ |Ξ′(γ_ρ)|^{−1/2} Y_{γ_ρ}` (`lapU`, `lapV`). Then
* `lap_hp`: `B(L c, L d) = Σ_{ρ ∈ F} c_ρ conj d_ρ`: `L` carries the inner product of `ℓ²(Z)` to Laugesen's metric
  (`lap_hp_eq_inner`: `B(L f, L g) = ⟪g, f⟫` for vectors supported on `F`), the weights `|Ξ′(γ)|` absorbed by the
  rescaling;
* `dirac_lap`: `D (L c) = L (γ c)`, so `D ∘ L = L ∘ A` (`dirac_lap_generator`);
* `lapU_single`: the unit vector at `ρ` goes to `|Ξ′(γ)|^{−1/2} Y_γ`, eigenvector to eigenvector.

So on the span of the simple zeros of any finite window, `A` and Laugesen's `D` are the same operator, unitarily.

**Where they part.** At a multiple zero Laugesen's metric is null on the eigenfunction (`laugesen_null_at_multiple`, from
`krein_eq_zero_iff`), while `A` keeps its unit eigenvector `δ_ρ` of norm one: in `ℓ²(Z)` the multiplicity is the weight
`√m_ρ` on one coordinate of `H¹`, in Laugesen's metric it is a Jordan block. And the rescaling by `|Ξ′(γ)|^{−1/2}`, which
grows like `e^{π|γ|/8}`, is why his completion is not `L²` (`MetricNotL2`): the completion is `ℓ²(Z)` itself.
-/

open MeasureTheory Filter Topology CategoryTheory CategoryTheory.Limits
open scoped ContDiff lp ComplexConjugate
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

namespace RH.SyntheticRR

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-! ## One spectrum -/

/-- **`Ξ(t) = 0` exactly when `½ + it` is a nontrivial zero of `ζ`**, for real `t`, with no hypothesis. -/
theorem xiLine_eq_zero_iff_mem (t : ℝ) :
    RH.Thesis.Polya.xiLine (t : ℂ) = 0 ↔ (1 / 2 + (t : ℂ) * Complex.I) ∈ Spectral.zeros := by
  unfold RH.Thesis.Polya.xiLine
  rw [RH.Thesis.Xi.xi_zero_iff]
  constructor
  · rintro ⟨h0, -, -⟩
    refine ⟨h0, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro h
      have := congrArg Complex.re h
      norm_num at this
  · rintro ⟨h0, -, -⟩
    exact ⟨h0, by simp, by norm_num⟩

theorem eq_half_add_ordinate (hRH : _root_.RiemannHypothesis) (z : Spectral.zeros) :
    (z : ℂ) = 1 / 2 + (ordinate z : ℂ) * Complex.I := by
  have hre := hRH z z.2.1 z.2.2.1 z.2.2.2
  apply Complex.ext <;> simp [hre, ordinate]

theorem ordinate_injective (hRH : _root_.RiemannHypothesis) : Function.Injective ordinate := by
  intro z z' h
  apply Subtype.ext
  rw [eq_half_add_ordinate hRH z, eq_half_add_ordinate hRH z', h]

theorem xiLine_ordinate (hRH : _root_.RiemannHypothesis) (z : Spectral.zeros) :
    RH.Thesis.Polya.xiLine (ordinate z : ℂ) = 0 := by
  rw [xiLine_eq_zero_iff_mem, ← eq_half_add_ordinate hRH z]
  exact z.2

/-- **The eigenvalues of `A` are the real zeros of `Ξ`.** -/
theorem isEigenvalue_iff_xiLine (hRH : _root_.RiemannHypothesis) (t : ℝ) :
    IsEigenvalue t ↔ RH.Thesis.Polya.xiLine (t : ℂ) = 0 := by
  rw [isEigenvalue_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact xiLine_ordinate hRH z
  · intro h
    refine ⟨⟨_, (xiLine_eq_zero_iff_mem t).mp h⟩, ?_⟩
    simp [ordinate]

/-- **`A` and Laugesen's scalar operator have the same eigenvalues.** -/
theorem isEigenvalue_iff_scalar (hRH : _root_.RiemannHypothesis) (t : ℝ) :
    IsEigenvalue t ↔ ∃ w, RH.ZetaDirac.IsEigenfunction (t : ℂ) w := by
  rw [isEigenvalue_iff_xiLine hRH, RH.ZetaDirac.exists_eigenfunction_iff]

/-- **`t` is an eigenvalue of `A` iff Laugesen's Dirac eigenfunction at `t` is square-integrable.** -/
theorem isEigenvalue_iff_dirac (hRH : _root_.RiemannHypothesis) (t : ℝ) :
    IsEigenvalue t ↔ MemLp (RH.ZetaDirac.vD t) 2 := by
  rw [isEigenvalue_iff_xiLine hRH, RH.ZetaDirac.memLp_vD_iff]

/-- **The whole spectrum of Laugesen's scalar operator is the spectrum of `A`**: every eigenvalue `z ∈ ℂ` is real and an
eigenvalue of `A`, and conversely. -/
theorem scalar_spectrum_eq (hRH : _root_.RiemannHypothesis) (z : ℂ) :
    (∃ w, RH.ZetaDirac.IsEigenfunction z w) ↔ z.im = 0 ∧ IsEigenvalue z.re := by
  constructor
  · rintro ⟨w, hw⟩
    have him := RH.ZetaDirac.eigenvalue_real hRH hw
    have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    refine ⟨him, (isEigenvalue_iff_scalar hRH z.re).mpr ?_⟩
    rw [← hz]
    exact ⟨w, hw⟩
  · rintro ⟨him, h⟩
    have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [hz]
    exact (isEigenvalue_iff_scalar hRH z.re).mp h

/-! ## Simple zeros and Laugesen's weights -/

theorem zOf_eq_ordinate (hRH : _root_.RiemannHypothesis) (z : Spectral.zeros) :
    RH.Plans.FillDeBruijn.zOf (z : ℂ) = (ordinate z : ℂ) := by
  rw [eq_half_add_ordinate hRH z]
  unfold RH.Plans.FillDeBruijn.zOf
  ring_nf
  rw [Complex.I_sq]
  ring

theorem zeta23_of_mem (hRH : _root_.RiemannHypothesis) (z : Spectral.zeros) : Zeta23.IsNontrivialZero (z : ℂ) := by
  have hre := hRH z z.2.1 z.2.2.1 z.2.2.2
  exact ⟨z.2.1, by rw [hre]; norm_num, by rw [hre]; norm_num⟩

/-- A zero is simple exactly when `Ξ′ ≠ 0` at its ordinate. -/
theorem simple_iff (hRH : _root_.RiemannHypothesis) (z : Spectral.zeros) :
    Spectral.multiplicity z = 1 ↔ deriv RH.Thesis.Polya.xiLine (ordinate z : ℂ) ≠ 0 := by
  have h := RH.ZetaDirac.zeroMult_eq_one_iff (zeta23_of_mem hRH z)
  rw [zOf_eq_ordinate hRH z] at h
  exact h

/-- Laugesen's weight `|Ξ′(γ)|`, the size of the Krein norm of `Y_γ`. -/
noncomputable def wt (γ : ℝ) : ℝ := |(RH.ZetaDirac.krein γ).re|

theorem wt_pos (hRH : _root_.RiemannHypothesis) {z : Spectral.zeros} (hs : Spectral.multiplicity z = 1) :
    0 < wt (ordinate z) := by
  unfold wt
  rw [RH.ZetaDirac.krein_re (xiLine_ordinate hRH z)]
  refine abs_pos.mpr fun h => (simple_iff hRH z).mp hs ?_
  rw [RH.ZetaDirac.deriv_xiLine_ofReal, neg_eq_zero.mp h]
  simp

/-! ## The map to Laugesen's eigenfunctions -/

/-- Laugesen's coefficients of the vector with coordinates `c` on `F`: `c_ρ |Ξ′(γ_ρ)|^{−1/2}` at `γ = γ_ρ`. -/
noncomputable def lcoef (F : Finset Spectral.zeros) (c : Spectral.zeros → ℂ) (γ : ℝ) : ℂ :=
  (∑ z ∈ F.filter (fun z => ordinate z = γ), c z) / (Real.sqrt (wt γ) : ℂ)

/-- The first component of `L c = Σ_{ρ ∈ F} c_ρ |Ξ′(γ_ρ)|^{−1/2} Y_{γ_ρ}`. -/
noncomputable def lapU (F : Finset Spectral.zeros) (c : Spectral.zeros → ℂ) : ℝ → ℂ :=
  RH.ZetaDirac.spanU (F.image ordinate) (lcoef F c)

/-- Its second component. -/
noncomputable def lapV (F : Finset Spectral.zeros) (c : Spectral.zeros → ℂ) : ℝ → ℂ :=
  RH.ZetaDirac.spanV (F.image ordinate) (lcoef F c)

theorem filter_ordinate (hRH : _root_.RiemannHypothesis) {F : Finset Spectral.zeros} {z : Spectral.zeros}
    (hz : z ∈ F) : F.filter (fun w => ordinate w = ordinate z) = {z} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩; exact ordinate_injective hRH h
  · rintro rfl; exact ⟨hz, rfl⟩

theorem lcoef_ordinate (hRH : _root_.RiemannHypothesis) {F : Finset Spectral.zeros} {z : Spectral.zeros}
    (hz : z ∈ F) (c : Spectral.zeros → ℂ) :
    lcoef F c (ordinate z) = c z / (Real.sqrt (wt (ordinate z)) : ℂ) := by
  rw [lcoef, filter_ordinate hRH hz, Finset.sum_singleton]

/-- **`L` carries the inner product of `ℓ²(Z)` to Laugesen's Hilbert–Pólya metric**, on any finite set of simple zeros:
`B(L c, L d) = Σ_{ρ ∈ F} c_ρ conj d_ρ`, with `B(Y, Z) = [C Y, Z]_J`. -/
theorem lap_hp (hRH : _root_.RiemannHypothesis) (F : Finset Spectral.zeros)
    (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1) (c d : Spectral.zeros → ℂ) :
    RH.ZetaDirac.kreinForm
        (RH.ZetaDirac.spanU (F.image ordinate) fun γ => RH.ZetaDirac.kreinSign γ * lcoef F c γ)
        (RH.ZetaDirac.spanV (F.image ordinate) fun γ => RH.ZetaDirac.kreinSign γ * lcoef F c γ)
        (lapU F d) (lapV F d) =
      ∑ z ∈ F, c z * conj (d z) := by
  have hS : ∀ γ ∈ F.image ordinate, RH.Thesis.Polya.xiLine (γ : ℂ) = 0 := by
    intro γ hγ
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hγ
    exact xiLine_ordinate hRH z
  unfold lapU lapV
  rw [RH.ZetaDirac.kreinForm_span _ hS, Finset.sum_image fun z _ z' _ h => ordinate_injective hRH h]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hk := RH.ZetaDirac.kreinSign_mul (xiLine_ordinate hRH z)
  have hw := wt_pos hRH (hsimple z hz)
  rw [lcoef_ordinate hRH hz, lcoef_ordinate hRH hz]
  have hsq : (Real.sqrt (wt (ordinate z)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hw).ne'
  have hsq2 : (Real.sqrt (wt (ordinate z)) : ℂ) * (Real.sqrt (wt (ordinate z)) : ℂ) = (wt (ordinate z) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
  calc RH.ZetaDirac.kreinSign (ordinate z) * (c z / (Real.sqrt (wt (ordinate z)) : ℂ)) *
        conj (d z / (Real.sqrt (wt (ordinate z)) : ℂ)) * RH.ZetaDirac.krein (ordinate z)
      = c z * conj (d z) * ((RH.ZetaDirac.kreinSign (ordinate z) * RH.ZetaDirac.krein (ordinate z)) /
          ((Real.sqrt (wt (ordinate z)) : ℂ) * (Real.sqrt (wt (ordinate z)) : ℂ))) := by
        rw [map_div₀, Complex.conj_ofReal]
        field_simp
    _ = c z * conj (d z) := by
        rw [hk, hsq2]
        have : (wt (ordinate z) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
        unfold wt at this ⊢
        rw [div_self this, mul_one]

/-- `L` read on vectors of `ℓ²(Z)` supported on `F`: `B(L f, L g) = ⟪g, f⟫`, and `B(L f, L f) = ‖f‖²`. -/
theorem lap_hp_eq_inner (hRH : _root_.RiemannHypothesis) (F : Finset Spectral.zeros)
    (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1) (f g : HZ) (hf : ∀ z ∉ F, (f : HZ) z = 0)
    (hg : ∀ z ∉ F, (g : HZ) z = 0) :
    RH.ZetaDirac.kreinForm
        (RH.ZetaDirac.spanU (F.image ordinate) fun γ => RH.ZetaDirac.kreinSign γ * lcoef F (fun z => (f : HZ) z) γ)
        (RH.ZetaDirac.spanV (F.image ordinate) fun γ => RH.ZetaDirac.kreinSign γ * lcoef F (fun z => (f : HZ) z) γ)
        (lapU F fun z => (g : HZ) z) (lapV F fun z => (g : HZ) z) =
      inner ℂ g f := by
  rw [lap_hp hRH F hsimple, lp.inner_eq_tsum, tsum_eq_sum (s := F) (fun z hz => by rw [hg z hz]; simp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [RCLike.inner_apply]

/-- **`D (L c) = L (γ c)`**: Laugesen's Dirac operator on `L c` is `L` of the vector multiplied by the ordinates. -/
theorem dirac_lap (F : Finset Spectral.zeros) (c : Spectral.zeros → ℂ) :
    RH.ZetaDirac.diracD1 (lapU F c) = lapU F (fun z => (ordinate z : ℂ) * c z) ∧
      RH.ZetaDirac.diracD2 (lapU F c) (lapV F c) = lapV F (fun z => (ordinate z : ℂ) * c z) := by
  have hco : (fun γ : ℝ => (γ : ℂ) * lcoef F c γ) = lcoef F (fun z => (ordinate z : ℂ) * c z) := by
    funext γ
    unfold lcoef
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    show (γ : ℂ) * c z = (ordinate z : ℂ) * c z
    rw [(Finset.mem_filter.mp hz).2]
  obtain ⟨h1, h2⟩ := RH.ZetaDirac.dirac_span (F.image ordinate) (lcoef F c)
  unfold lapU lapV
  rw [h1, h2, hco]
  exact ⟨rfl, rfl⟩

/-- **`D ∘ L = L ∘ A`** on the vectors of the generator's domain. -/
theorem dirac_lap_generator (F : Finset Spectral.zeros) (f : generator.domain) :
    RH.ZetaDirac.diracD1 (lapU F fun z => (f : HZ) z) = lapU F (fun z => (generator f : HZ) z) ∧
      RH.ZetaDirac.diracD2 (lapU F fun z => (f : HZ) z) (lapV F fun z => (f : HZ) z) =
        lapV F (fun z => (generator f : HZ) z) := by
  simp only [generator_apply]
  exact dirac_lap F _

/-- **The unit vector at a zero goes to Laugesen's eigenfunction**, scaled by `|Ξ′(γ)|^{−1/2}`. -/
theorem lapU_single (hRH : _root_.RiemannHypothesis) {F : Finset Spectral.zeros} {z₀ : Spectral.zeros}
    (hz₀ : z₀ ∈ F) :
    (lapU F (Pi.single z₀ 1) = fun x => (Real.sqrt (wt (ordinate z₀)) : ℂ)⁻¹ * RH.ZetaDirac.hD (ordinate z₀) x) ∧
      (lapV F (Pi.single z₀ 1) = fun x => (Real.sqrt (wt (ordinate z₀)) : ℂ)⁻¹ * RH.ZetaDirac.vD (ordinate z₀) x) := by
  have hc : ∀ γ ∈ F.image ordinate, lcoef F (Pi.single z₀ 1) γ =
      if γ = ordinate z₀ then (Real.sqrt (wt (ordinate z₀)) : ℂ)⁻¹ else 0 := by
    intro γ hγ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hγ
    rw [lcoef_ordinate hRH hz]
    by_cases h : z = z₀
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, zero_div, if_neg fun h' => h (ordinate_injective hRH h')]
  have hmem : ordinate z₀ ∈ F.image ordinate := Finset.mem_image_of_mem _ hz₀
  constructor
  · funext x
    unfold lapU RH.ZetaDirac.spanU
    rw [Finset.sum_congr rfl fun γ hγ => by rw [hc γ hγ]]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ _ _, if_pos hmem]
  · funext x
    unfold lapV RH.ZetaDirac.spanV
    rw [Finset.sum_congr rfl fun γ hγ => by rw [hc γ hγ]]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ _ _, if_pos hmem]

/-! ## Where they part: multiple zeros -/

/-- **At a multiple zero Laugesen's metric is null on the eigenfunction**: every `a Y_γ` has Krein norm zero, while `A`'s
eigenvector `δ_ρ` has norm one in `ℓ²(Z)`. -/
theorem laugesen_null_at_multiple (hRH : _root_.RiemannHypothesis) {z : Spectral.zeros}
    (hm : Spectral.multiplicity z ≠ 1) (a : ℝ → ℂ) :
    RH.ZetaDirac.kreinForm (RH.ZetaDirac.spanU {ordinate z} a) (RH.ZetaDirac.spanV {ordinate z} a)
        (RH.ZetaDirac.spanU {ordinate z} a) (RH.ZetaDirac.spanV {ordinate z} a) = 0 ∧
      ‖(lp.single 2 z 1 : HZ)‖ = 1 := by
  have hk : RH.ZetaDirac.krein (ordinate z) = 0 := by
    have h := (RH.ZetaDirac.krein_eq_zero_iff (zeta23_of_mem hRH z)).mpr hm
    rw [zOf_eq_ordinate hRH z, Complex.ofReal_re] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [RH.ZetaDirac.kreinForm_span _ (by simp [xiLine_ordinate hRH z]), Finset.sum_singleton, hk, mul_zero]
  · rw [lp.norm_single (by norm_num)]
    simp

/-! ## Outright -/

theorem isEigenvalue_iff_dirac_sac (t : ℝ) : IsEigenvalue t ↔ MemLp (RH.ZetaDirac.vD t) 2 :=
  isEigenvalue_iff_dirac riemannHypothesis_sac t

theorem scalar_spectrum_eq_sac (z : ℂ) :
    (∃ w, RH.ZetaDirac.IsEigenfunction z w) ↔ z.im = 0 ∧ IsEigenvalue z.re :=
  scalar_spectrum_eq riemannHypothesis_sac z

theorem lap_hp_sac (F : Finset Spectral.zeros) (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1)
    (c d : Spectral.zeros → ℂ) :
    RH.ZetaDirac.kreinForm
        (RH.ZetaDirac.spanU (F.image ordinate) fun γ => RH.ZetaDirac.kreinSign γ * lcoef F c γ)
        (RH.ZetaDirac.spanV (F.image ordinate) fun γ => RH.ZetaDirac.kreinSign γ * lcoef F c γ)
        (lapU F d) (lapV F d) =
      ∑ z ∈ F, c z * conj (d z) :=
  lap_hp riemannHypothesis_sac F hsimple c d

end RH.SyntheticRR
