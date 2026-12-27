import Vendor.Whole.Dec27.SyntheticRR.GenericHP
import Vendor.Whole.Dec27.SyntheticRR.HeckeFlow

/-!
# The Hilbert–Pólya operator for every Artin `L`-function, from OpenAI's formula (2026-12-27)

Tom, 2026-12-27: "and with artin do we have the F series now", "so both they should meet".

OpenAI's `Spectral.Formula w K` (part of their proof `BSDSpec.SAC.result`, compiled here) holds for every Galois number
field `K`: a regular family of pulses `p : Gal(K/ℚ) → ℝ → ℝ`, presented as a seam `s`, has
`2·energy(s) = Σ_{χ, v} mult(χ, ½ + iv) · Σ_{i,j} |entry_{ij}(χ, v)|²`, the sum over the irreducible characters `χ` of
`Gal(K/ℚ)` and the ordinates `v` of the zeros of `L(s, χ)`, with `entry` the matrix coefficients of OpenAI's Fourier matrix
in a unitary model of `χ` and `mult = 0` off the critical line.

**The space.** `ℓ²` over `artinIdx`: triples `(χ, v, (i, j))` with `mult(χ, ½ + iv) ≠ 0` and `(i, j)` an entry of the model
(`artinIdx`), ordinate `v` (`artinOrd`). A regular family goes to `U p = (√mult · entry_{ij})` (`artinVec`), and
**`‖U p‖² = 2·energy = 2 ℓ H¹`** (`norm_artinVec_sq`, `two_len_eq_norm_sq_artin`, through OpenAI's two-axis Riemann–Roch).

**The operator.** `artinGen`, multiplication by `v`: self-adjoint (`artinGen_isSelfAdjoint`), its eigenvalues exactly the
ordinates of the zeros of the Artin `L`-functions of `K` (**`artin_isEigenvalue_iff`**, using that every model of an
irreducible character has positive dimension, `model_d_pos`). The Frobenius flow on each pulse multiplies every entry by
`e^{iuv}` (`entry_flow`), so it is `e^{iu·artinGen}` on `U p` (**`artinVec_flow`**), and `artinGen` is its generator
(`hasDerivAt_gFlow`). Outright from OpenAI's proof: `artin_hilbertPolya_sac`.
-/

open MeasureTheory Filter Topology CategoryTheory CategoryTheory.Limits
open scoped ContDiff lp ComplexConjugate
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.SyntheticRR.Generic

namespace RH.SyntheticRR

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The zeros of the Artin `L`-functions of `K`: an irreducible character and an ordinate of positive multiplicity. -/
abbrev ArtinZero (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :=
  {x : Spectral.Character K × ℝ // Spectral.mult x.1 (Spectral.critical x.2) ≠ 0}

/-- The index of the Artin `ℓ²`: a zero and a matrix entry of the chosen model. -/
abbrev artinIdx (M : ∀ χ : Spectral.Character K, Spectral.Model χ) :=
  Σ x : ArtinZero K, Fin (M x.1.1).d × Fin (M x.1.1).d

/-- The ordinate of an index. -/
def artinOrd (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (x : artinIdx M) : ℝ := x.1.1.2

/-- **The Artin Hilbert–Pólya operator**: multiplication by the ordinates. -/
noncomputable def artinGen (M : ∀ χ : Spectral.Character K, Spectral.Model χ) :=
  gGen (artinOrd M)

theorem artinGen_isSelfAdjoint (M : ∀ χ : Spectral.Character K, Spectral.Model χ) :
    IsSelfAdjoint (artinGen M) :=
  gGen_isSelfAdjoint (artinOrd M)

/-- A unitary model of an irreducible character has positive dimension: `d = χ(1) = dim V > 0`. -/
theorem model_d_pos (χ : Spectral.Character K) (M : Spectral.Model χ) : 0 < M.d := by
  obtain ⟨V, _, _, _, ρ, hirr, hchar⟩ := χ.ok
  have h1 := M.trace 1
  rw [map_one, Matrix.trace_one, Fintype.card_fin, ← hchar, Representation.character, map_one,
    LinearMap.trace_one] at h1
  have hnt : Nontrivial V := by
    have hs := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hirr
    have : Nontrivial ρ.asModule := @IsSimpleModule.nontrivial _ _ _ _ _ hs
    exact this
  have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos
  have : (M.d : ℂ) = (Module.finrank ℂ V : ℂ) := h1
  exact_mod_cast (show (M.d : ℕ) = Module.finrank ℂ V by exact_mod_cast this) ▸ hpos

/-- **The eigenvalues of the Artin operator are the ordinates of the zeros of the Artin `L`-functions of `K`.** -/
theorem artin_isEigenvalue_iff (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (t : ℝ) :
    GIsEigenvalue (artinOrd M) t ↔ ∃ χ : Spectral.Character K, Spectral.mult χ (Spectral.critical t) ≠ 0 := by
  rw [gIsEigenvalue_iff]
  constructor
  · rintro ⟨⟨⟨⟨χ, v⟩, hm⟩, ij⟩, rfl⟩
    exact ⟨χ, hm⟩
  · rintro ⟨χ, hm⟩
    have hd := model_d_pos χ (M χ)
    exact ⟨⟨⟨⟨χ, t⟩, hm⟩, (⟨0, hd⟩, ⟨0, hd⟩)⟩, rfl⟩

/-! ## The pulses' vectors -/

/-- The terms of the Artin zero sum, on the index. -/
noncomputable def artinTerm (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (p : Gal(K/ℚ) → ℝ → ℝ)
    (x : artinIdx M) : ℝ :=
  (Spectral.mult x.1.1.1 (Spectral.critical x.1.1.2) : ℝ) * ‖Spectral.entry (M x.1.1.1) p x.1.1.2 x.2.1 x.2.2‖ ^ 2

/-- **The `H¹` coordinates of a family of pulses**: `√mult · entry_{ij}(χ, v)`. -/
noncomputable def artinVec (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (p : Gal(K/ℚ) → ℝ → ℝ)
    (hs : Summable (artinTerm M p)) : HI (artinIdx M) :=
  ⟨fun x => (Real.sqrt (Spectral.mult x.1.1.1 (Spectral.critical x.1.1.2)) : ℂ) *
      Spectral.entry (M x.1.1.1) p x.1.1.2 x.2.1 x.2.2, by
    show Memℓp (fun x : artinIdx M => (Real.sqrt (Spectral.mult x.1.1.1 (Spectral.critical x.1.1.2)) : ℂ) *
      Spectral.entry (M x.1.1.1) p x.1.1.2 x.2.1 x.2.2) 2
    rw [memℓp_gen_iff (by norm_num)]
    refine hs.congr fun x => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), artinTerm]⟩

theorem norm_artinVec_sq' (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (p : Gal(K/ℚ) → ℝ → ℝ)
    (hs : Summable (artinTerm M p)) : ‖artinVec M p hs‖ ^ 2 = ∑' x, artinTerm M p x := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have := lp.norm_rpow_eq_tsum h2 (artinVec M p hs)
  norm_num at this
  rw [this]
  refine tsum_congr fun x => ?_
  show ‖(Real.sqrt (Spectral.mult x.1.1.1 (Spectral.critical x.1.1.2)) : ℂ) *
    Spectral.entry (M x.1.1.1) p x.1.1.2 x.2.1 x.2.2‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), artinTerm]

/-- **OpenAI's Artin formula on the index**: the zero sum over `(χ, v, i, j)` converges to `2·energy`. -/
theorem hasSum_artinTerm {w : Weights} (hF : Spectral.Formula w K) (M : ∀ χ : Spectral.Character K, Spectral.Model χ)
    (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam) (h : Presents j p s) :
    HasSum (artinTerm M p) (2 * w.energy s) := by
  have hE := (hF.energy j p s h).2 M
  -- restrict to the support, where `mult ≠ 0`
  have hsub : Function.support (fun z : Spectral.Character K × ℝ =>
      (Spectral.mult z.1 (Spectral.critical z.2) : ℝ) * Spectral.hs (M z.1) p z.2) ⊆
      {z | Spectral.mult z.1 (Spectral.critical z.2) ≠ 0} := by
    intro z hz
    by_contra h0
    apply hz
    simp only [Set.mem_setOf_eq, not_not] at h0
    simp [h0]
  have hZ : HasSum (fun z : ArtinZero K => (Spectral.mult z.1.1 (Spectral.critical z.1.2) : ℝ) *
      Spectral.hs (M z.1.1) p z.1.2) (2 * w.energy s) :=
    (hasSum_subtype_iff_of_support_subset hsub).mpr hE
  -- spread each term over the finitely many matrix entries
  have hfib : ∀ z : ArtinZero K, HasSum (fun ij : Fin (M z.1.1).d × Fin (M z.1.1).d =>
      artinTerm M p ⟨z, ij⟩) ((Spectral.mult z.1.1 (Spectral.critical z.1.2) : ℝ) * Spectral.hs (M z.1.1) p z.1.2) := by
    intro z
    have := hasSum_fintype (fun ij : Fin (M z.1.1).d × Fin (M z.1.1).d => artinTerm M p ⟨z, ij⟩)
    convert this using 1
    simp only [artinTerm, Spectral.hs, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hnn : ∀ x, 0 ≤ artinTerm M p x := fun x => by unfold artinTerm; positivity
  have hsum : Summable (artinTerm M p) := by
    rw [summable_sigma_of_nonneg hnn]
    exact ⟨fun z => (hfib z).summable, by
      simpa only [(hfib _).tsum_eq] using hZ.summable⟩
  have := hsum.hasSum.sigma (fun z => (hfib z))
  rw [hZ.unique this]
  exact hsum.hasSum

/-- **`‖U p‖² = 2·energy`** for a presented family. -/
theorem norm_artinVec_sq {w : Weights} (hF : Spectral.Formula w K) (M : ∀ χ : Spectral.Character K, Spectral.Model χ)
    (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam) (h : Presents j p s) :
    ∃ hs : Summable (artinTerm M p), ‖artinVec M p hs‖ ^ 2 = 2 * w.energy s := by
  have hE := hasSum_artinTerm hF M j p s h
  exact ⟨hE.summable, by rw [norm_artinVec_sq', hE.tsum_eq]⟩

/-- **The norm of the Artin vector is twice the length of OpenAI's `H¹`**, on two axes with the first width cancelled. -/
theorem two_len_eq_norm_sq_artin {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {W : Pole ⥤ C} {R : Cohomology C} (hRR : RiemannRoch w W R) (hF : Spectral.Formula w K)
    (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam)
    (h : Presents j p s) :
    ∃ hs : Summable (artinTerm M p), ∀ A B : Pole, w.width A = -w.μ s →
      2 * len (R.H (pair A B s) 1) = ‖artinVec M p hs‖ ^ 2 := by
  obtain ⟨hs, hn⟩ := norm_artinVec_sq hF M j p s h
  refine ⟨hs, fun A B hA => ?_⟩
  obtain ⟨T, -, hT⟩ := hRR.two_axes s
  have hc := (hT A B).2.1 (by rw [hA]; simp)
  rw [hc.1, hn, hA]
  ring

/-! ## The flow -/

/-- The Frobenius flow on each pulse of the family. -/
noncomputable def flowFam (u : ℝ) (p : Gal(K/ℚ) → ℝ → ℝ) : Gal(K/ℚ) → ℝ → ℝ := fun g => flow u (p g)

/-- **The flow multiplies every Fourier entry by `e^{iuv}`.** -/
theorem entry_flow {χ : Spectral.Character K} (Mχ : Spectral.Model χ) (u : ℝ) (p : Gal(K/ℚ) → ℝ → ℝ) (v : ℝ)
    (i j : Fin Mχ.d) :
    Spectral.entry Mχ (flowFam u p) v i j = Complex.exp (Complex.I * (u * v)) * Spectral.entry Mχ p v i j := by
  unfold Spectral.entry flowFam
  have hc : ∀ g, Spectral.laplace (flow u (p g)) (Spectral.critical v) =
      Complex.exp (Complex.I * (u * v)) * Spectral.laplace (p g) (Spectral.critical v) := by
    intro g
    rw [laplace_flow]
    congr 2
    unfold Spectral.critical
    ring
  simp_rw [hc, mul_assoc]
  rw [tsum_mul_left, mul_div_assoc]

theorem artinTerm_flow (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (u : ℝ) (p : Gal(K/ℚ) → ℝ → ℝ) :
    artinTerm M (flowFam u p) = artinTerm M p := by
  funext x
  unfold artinTerm
  rw [entry_flow, norm_mul, Complex.norm_exp]
  simp

/-- **The Frobenius flow is `e^{iu·artinGen}` on the Artin vectors.** -/
theorem artinVec_flow (M : ∀ χ : Spectral.Character K, Spectral.Model χ) (u : ℝ) (p : Gal(K/ℚ) → ℝ → ℝ)
    (hs : Summable (artinTerm M p)) :
    artinVec M (flowFam u p) (by rw [artinTerm_flow]; exact hs) = gFlow (artinOrd M) u (artinVec M p hs) := by
  apply lp.ext; funext x
  show (Real.sqrt (Spectral.mult x.1.1.1 (Spectral.critical x.1.1.2)) : ℂ) *
      Spectral.entry (M x.1.1.1) (flowFam u p) x.1.1.2 x.2.1 x.2.2 =
    Complex.exp (Complex.I * (u * artinOrd M x)) * ((Real.sqrt (Spectral.mult x.1.1.1 (Spectral.critical x.1.1.2)) : ℂ) *
      Spectral.entry (M x.1.1.1) p x.1.1.2 x.2.1 x.2.2)
  rw [entry_flow]
  unfold artinOrd
  ring

/-! ## Outright -/

/-- **Hilbert–Pólya for every Artin `L`-function, outright**: with OpenAI's cohomology, for every Galois number field `K`
there are models of its irreducible characters for which the Artin operator is self-adjoint, its eigenvalues are the
ordinates of the zeros of the Artin `L`-functions of `K`, and every presented family has `‖U p‖² = 2 ℓ H¹`. -/
theorem artin_hilbertPolya_sac (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧ Spectral.Formula w K ∧
      ∀ M : ∀ χ : Spectral.Character K, Spectral.Model χ,
        IsSelfAdjoint (artinGen M) ∧
        (∀ t : ℝ, GIsEigenvalue (artinOrd M) t ↔ ∃ χ : Spectral.Character K,
          Spectral.mult χ (Spectral.critical t) ≠ 0) ∧
        ∀ (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam), Presents j p s →
          ∃ hs : Summable (artinTerm M p), ∀ A B : Pole, w.width A = -w.μ s →
            2 * len (R.H (pair A B s) 1) = ‖artinVec M p hs‖ ^ 2 := by
  obtain ⟨w, A, hA⟩ := result
  obtain ⟨i1, i2, R, hRR, -, -, -, -, -⟩ := hA.cohomology
  have hF := hA.energy K
  exact ⟨w, A, i1, i2, R, hRR, hF, fun M =>
    ⟨artinGen_isSelfAdjoint M, artin_isEigenvalue_iff M, fun j p s h => two_len_eq_norm_sq_artin hRR hF M j p s h⟩⟩

end RH.SyntheticRR
