import Vendor.Whole.Dec30.TreeStitch.Rank32Gln
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder

/-!
# Rank 24: the eleven constituents of the Niemeier parameters, from constantterm/gln and the published theorems

Tom, 2026-12-31: "Do rank 24".

`RH.GaloisBlocks.globalHolonomy_rank24` (Dec18) gives the Frobenius equation of the rank-24 genus from eleven constituents'
representations at one `ℓ` and Chenevier and Lannes's identification of the 24 eigen-systems with their parameters. Of the eleven,
seven are supplied here and four are published:

* **the five `GL₂` constituents** `Δ₁₁, Δ₁₅, Δ₁₇, Δ₁₉, Δ₂₁`, the normalised cusp forms `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` of weights 12 to 22:
  one lemma for every normalised level-one Hecke eigenform (`isEigenform_gen`, `repAtDet_of_gln`), on constantterm/gln's two
  statements, with the Hecke relations of the one-dimensional weights (`RH.SixteenEuler.isHecke_six`) and rational coefficients from
  `E₄`, `E₆` and `Δ` (`a18`, `a20`, `a22`, from `RH.LadderRing`);
* **`Sym² Δ₁₁`**: the symmetric square of `Δ`'s representation, built here as a map `GL₂ → GL₃` (`symSqMat`, `symSqHom`), with
  trace `τ(p)² − p¹¹` from the trace and the determinant `p¹¹` of `Δ`'s Frobenius (`repAt_symSq`);
* **published, named here**: Weissauer's 4-dimensional representations of the four Siegel forms of genus 2, `Δ₁₉,₇, Δ₂₁,₅, Δ₂₁,₉,
  Δ₂₁,₁₃` (`WeissauerSiegel`), and Chenevier and Lannes's Théorème E (their Theorem IX.4.10, on Arthur's classification): every
  eigen-system of the Niemeier genus is the block trace of its parameter, Table I.2 (`ChenevierLannesE`).

`globalHolonomy_rank24_of_published`: **the Frobenius equation of the rank-24 genus**, on gln's statements and those two published
theorems.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace RH.TreeStitch.Rank24Gln

open NumberField Filter Complex CongruenceSubgroup Finset
open UpperHalfPlane hiding I
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
  RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Recip (IsWeil IsCompatible polynomial)
open RH.GluedGenus (IsFrobeniusAt)
open RH.GLnGalois
open RH.GLnWaves (Kind IsEigenform)
open RH.HeckeTau (heckeT heckeCoeff hasSum_heckeT up down coe_up coe_down hS_of)
open scoped MatrixGroups Real

attribute [local instance 10000] instDecidableEqFin instDecidableEqProd instDecidableEqSum

/-! ## 1. A normalised level-one eigenform has gln's representation, with its determinant -/

/-- A normalised Hecke eigenform of level one and weight `w + 1`, with rational coefficients. -/
structure Normalised (w : ℕ) where
  F : CuspForm 𝒮ℒ ((w + 1 : ℕ) : ℤ)
  c : ℕ → ℚ
  hc : ∀ n, (c n : ℂ) = (qExpansion 1 ⇑F).coeff n
  hecke : RH.SixteenEuler.IsHecke (k := w + 1) F

/-- The eigenvalues in the unitary normalisation, `c(p)/p^{w/2}`. -/
def aU {w : ℕ} (c : ℕ → ℚ) (p : ℕ) : ℂ := (c p : ℂ) / (√(p : ℝ) : ℂ) ^ w

theorem cuspForm_of_eq_gen {w : ℕ} (F : CuspForm 𝒮ℒ ((w + 1 : ℕ) : ℤ)) {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (hΓ : Γ = 𝒮ℒ) (hk : k = ((w + 1 : ℕ) : ℤ)) : ∃ g : CuspForm Γ k, ⇑g = ⇑F := by
  subst hΓ hk
  exact ⟨F, rfl⟩

/-- `T_p F = c(p) F` as functions on `ℍ`. -/
theorem heckeT_gen {w : ℕ} (N : Normalised w) (p : ℕ) [Fact p.Prime] (z : ℍ) :
    heckeT p (w + 1) ⇑N.F z = (N.c p : ℂ) * N.F z := by
  have h1 := hasSum_heckeT (p := p) (k := w + 1) N.F z
  have h2 := (ModularForm.hasSum_qExpansion N.F one_pos one_mem_strictPeriods_SL z).mul_left (N.c p : ℂ)
  have hc : ∀ m, heckeCoeff p (w + 1) N.F m = (N.c p : ℂ) * PowerSeries.coeff m (qExpansion 1 ⇑N.F) := fun m => by
    have h := N.hecke.eigen p Fact.out m
    simp only [RH.SixteenEuler.coef] at h
    unfold RH.HeckeTau.heckeCoeff
    rw [N.hc]
    exact h
  exact h1.unique (h2.congr_fun fun m => by rw [hc m, smul_eq_mul]; ring)

/-- **A normalised level-one eigenform of weight `w + 1` is an eigenform of constantterm/gln's kind `.hol w`.** -/
theorem isEigenform_gen {w : ℕ} (N : Normalised w) :
    IsEigenform (.hol w) (1 : DirichletCharacter ℂ 1) ⇑N.F (aU (w := w) N.c) where
  pos := one_pos
  form := by
    refine ⟨cuspForm_of_eq_gen N.F gamma1_one (by push_cast; ring), fun γ _ z => ?_⟩
    rw [Subsingleton.elim (((γ 1 1 : ℤ)) : ZMod 1) 1, map_one, one_mul]
    exact hS_of (k := w + 1) N.F γ z
  ne h := RH.ZetaLadder.cuspForm_ne_zero_of_coeff_one N.F (by simpa [RH.SixteenEuler.coef] using N.hecke.one)
    (DFunLike.ext _ _ fun z => congrFun h z)
  eigen p hp _ := by
    have : Fact p.Prime := ⟨hp⟩
    funext z
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have e1 : (ofComplex ((p : ℂ) * z) : ℍ) = up p z := by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp0 z.im_pos)]
      rfl
    have e2 : ∀ j : ℕ, (ofComplex (((z : ℂ) + j) / p) : ℍ) = down p (j : ℤ) z := fun j => by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa [Complex.div_natCast_im] using div_pos z.im_pos hp0)]
      simp [coe_down]
    have h := heckeT_gen N p z
    rw [heckeT, Nat.add_sub_cancel] at h
    rw [RH.GLnWaves.hecke, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one, one_mul, e1]
    simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul, aU]
    rw [show ((w : ℕ) : ℤ) + 1 - 1 = ((w : ℕ) : ℤ) by ring, zpow_natCast, zpow_natCast,
      show ((N.c p : ℂ) / (√(p : ℝ) : ℂ) ^ w) * N.F z = ((N.c p : ℂ) * N.F z) / (√(p : ℝ) : ℂ) ^ w by ring, ← h]
    congr 1
    rw [div_eq_inv_mul]

/-- The Frobenius polynomial of weight `w`: its middle coefficient is `−c(p)` and its constant one `p^w`. -/
theorem polynomial_coeffs_gen {w : ℕ} {c : ℕ → ℚ} {a : Pl ℚ → Multiset ℂ} {v : Pl ℚ} {p : ℕ} (hp : p.Prime)
    (hv : Ideal.absNorm v.asIdeal = p) (ha : ∃ α β : ℂ, a v = {α, β} ∧ α + β = aU (w := w) c p ∧ α * β = 1) :
    (polynomial a w v).coeff 1 = ((-c p : ℚ) : ℂ) ∧ (polynomial a w v).coeff 0 = (((p : ℚ) ^ w : ℚ) : ℂ) := by
  obtain ⟨α, β, h, hs, hm⟩ := ha
  have hq : q v = (p : ℝ) := by rw [q, hv]
  have hs0 : (√(p : ℝ) : ℂ) ^ w ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne')
  have hexp : polynomial a w v = Polynomial.X ^ 2 - Polynomial.C ((√(p : ℝ) : ℂ) ^ w * (α + β)) * Polynomial.X +
      Polynomial.C ((√(p : ℝ) : ℂ) ^ w * α * ((√(p : ℝ) : ℂ) ^ w * β)) := by
    rw [polynomial, h, hq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      Polynomial.C_mul, Polynomial.C_add]
    ring
  have hsq : ((√(p : ℝ) : ℂ) ^ w) * ((√(p : ℝ) : ℂ) ^ w) = (p : ℂ) ^ w := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]
    push_cast
    rfl
  constructor
  · rw [hexp, hs, aU, mul_div_cancel₀ _ hs0]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, Polynomial.coeff_C]
    push_cast
    norm_num
  · rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
    have : (√(p : ℝ) : ℂ) ^ w * α * ((√(p : ℝ) : ℂ) ^ w * β) = ((√(p : ℝ) : ℂ) ^ w * (√(p : ℝ) : ℂ) ^ w) * (α * β) := by ring
    rw [this, hsq, hm]
    push_cast
    norm_num

/-- A representation at `ℓ` with prescribed trace and determinant at the Frobenius elements off a finite set. -/
def RepAtDet (ℓ : ℕ) [Fact ℓ.Prime] (t d : ℕ → ℚ) : Prop :=
  ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (t p) ∧
      Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (d p)

theorem repAt_of_repAtDet {ℓ : ℕ} [Fact ℓ.Prime] {t d : ℕ → ℚ} (h : RepAtDet ℓ t d) : RH.GaloisBlocks.RepAt ℓ (Fin 2) t := by
  obtain ⟨ρ, S, hc, hρ⟩ := h
  exact ⟨ρ, S, hc, fun p hp hpS σ hσ => (hρ p hp hpS σ hσ).1⟩

/-- **The representation from a compatible system of weight `w`**, with trace `c(p)` and determinant `p^w`. -/
theorem repAtDet_of_compatible {w : ℕ} {c : ℕ → ℚ} {a : Pl ℚ → Multiset ℂ} (h : IsCompatible a 2 w)
    (ha : ∀ v : Pl ℚ, ∃ α β : ℂ, a v = {α, β} ∧ α + β = aU (w := w) c (Ideal.absNorm v.asIdeal) ∧ α * β = 1)
    (ℓ : ℕ) [Fact ℓ.Prime] : RepAtDet ℓ c (fun p => (p : ℚ) ^ w) := by
  obtain ⟨E, f, hE, hf, hr⟩ := h
  let μ : E →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom
  obtain ⟨r, hrv⟩ := hr ℓ μ
  have hfin : {v : Pl ℚ | ¬ ((f v).map E.subtype = polynomial a w v ∧ HasPolynomial r v ((f v).map μ))}.Finite :=
    (hf.and hrv)
  refine ⟨r.toMonoidHom, hfin.toFinset.image fun v => Ideal.absNorm v.asIdeal, Units.continuous_val.comp r.continuous_toFun,
    fun p hp hpS σ hσ => ?_⟩
  obtain ⟨v, hpv, hv⟩ := exists_place hp
  have hgood : (f v).map E.subtype = polynomial a w v ∧ HasPolynomial r v ((f v).map μ) := by
    by_contra hbad
    exact hpS (Finset.mem_image.2 ⟨v, hfin.mem_toFinset.2 hbad, hv⟩)
  obtain ⟨𝔓, h𝔓, hover, hfrob⟩ := exists_prime_of_isFrobeniusAt hp hσ hpv hv
  have hchar := (hgood.2 𝔓 h𝔓 hover σ).2 hfrob
  have hco := polynomial_coeffs_gen (c := c) hp hv (hv ▸ ha v)
  have hE1 : (f v).coeff 1 = ((-c p : ℚ) : E) := by
    apply E.subtype.injective
    rw [← Polynomial.coeff_map, hgood.1, hco.1, map_ratCast]
  have hE0 : (f v).coeff 0 = (((p : ℚ) ^ w : ℚ) : E) := by
    apply E.subtype.injective
    rw [← Polynomial.coeff_map, hgood.1, hco.2, map_ratCast]
  constructor
  · have htr : (r σ).val.trace = -((f v).map μ).coeff 1 := by
      rw [← hchar, Matrix.trace_eq_neg_charpoly_coeff]
      rfl
    show (r σ).val.trace = _
    rw [htr, Polynomial.coeff_map, hE1, map_ratCast]
    push_cast
    rw [neg_neg, eq_ratCast]
  · have hdet : (r σ).val.det = ((f v).map μ).coeff 0 := by
      rw [Matrix.det_eq_sign_charpoly_coeff, ← hchar]
      simp
    show (r σ).val.det = _
    rw [hdet, Polynomial.coeff_map, hE0, map_ratCast, eq_ratCast]

/-- **gln's representation of a normalised level-one eigenform at every `ℓ`**, with trace `c(p)` and determinant `p^w`. -/
theorem repAtDet_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) {w : ℕ} (N : Normalised w) (ℓ : ℕ)
    [Fact ℓ.Prime] : RepAtDet ℓ N.c (fun p => (p : ℚ) ^ w) := by
  obtain ⟨M, χ, g, b, e, et, hS⟩ := hR _ _ _ _ _ (isEigenform_gen N)
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨σ, hn, he, hv⟩ := hS.representation
  refine repAtDet_of_compatible (compatible_of_cuspidal hG hn w fun τ => by simpa [kindS] using he τ).2 (fun v => ?_) ℓ
  obtain ⟨α, β, h, hs, hm⟩ := roots_pair χ b (Ideal.absNorm v.asIdeal)
  have hpr := absNorm_prime v
  exact ⟨α, β, (hv v).1.trans h, hs.trans (hS.eigenvalues _ hpr fun hd => hpr.one_lt.ne' (Nat.dvd_one.1 hd)).symm, hm⟩

/-! ## 2. The five forms, with rational coefficients -/

/-- `Δ`'s coefficients, `(E₄³ − E₆²)/1728`. -/
def cD (n : ℕ) : ℚ := ((RH.LadderRing.cube4 n - RH.LadderRing.sq6 n : ℤ) : ℚ) / 1728

theorem cD_cast (n : ℕ) : ((cD n : ℚ) : ℂ) = (qExpansion 1 ⇑CuspForm.discriminant).coeff n := by
  rw [CuspForm.coe_discriminant, RH.LadderRing.qExpansion_discriminant_coeff_vendored, cD]
  push_cast
  ring

/-- `E₆Δ`'s coefficients. -/
def a18 (n : ℕ) : ℚ := ∑ x ∈ antidiagonal n, cD x.1 * (RH.LadderRing.e6c x.2 : ℚ)

/-- `E₄²Δ`'s coefficients. -/
def a20 (n : ℕ) : ℚ :=
  ∑ x ∈ antidiagonal n, cD x.1 * ∑ y ∈ antidiagonal x.2, (RH.LadderRing.e4c y.1 : ℚ) * (RH.LadderRing.e4c y.2 : ℚ)

/-- `E₄E₆Δ`'s coefficients. -/
def a22 (n : ℕ) : ℚ :=
  ∑ x ∈ antidiagonal n, cD x.1 * ∑ y ∈ antidiagonal x.2, (RH.LadderRing.e4c y.1 : ℚ) * (RH.LadderRing.e6c y.2 : ℚ)

theorem a18_cast (n : ℕ) : ((a18 n : ℚ) : ℂ) = (qExpansion 1 ⇑RH.Rank24Ladder.f18).coeff n := by
  rw [RH.Rank24Ladder.ofMulDiscriminant_coeff, a18]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cD_cast, RH.LadderRing.qExpansion_E6_coeff_vendored]
  rfl

theorem a20_cast (n : ℕ) : ((a20 n : ℚ) : ℂ) = (qExpansion 1 ⇑RH.Rank24Ladder.f20).coeff n := by
  rw [RH.Rank24Ladder.ofMulDiscriminant_coeff, a20]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cD_cast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RH.LadderRing.qExpansion_E4_coeff_vendored, RH.LadderRing.qExpansion_E4_coeff_vendored]

theorem a22_cast (n : ℕ) : ((a22 n : ℚ) : ℂ) = (qExpansion 1 ⇑RH.Rank24Ladder.f22).coeff n := by
  rw [RH.Rank24Ladder.ofMulDiscriminant_coeff, a22]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cD_cast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RH.LadderRing.qExpansion_E4_coeff_vendored, RH.LadderRing.qExpansion_E6_coeff_vendored]

/-- The five normalised eigenforms of weights 12, 16, 18, 20, 22. -/
def nD : Normalised 11 := ⟨CuspForm.discriminant, cD, cD_cast, RH.SixteenEuler.isHecke_six.1⟩
def n16 : Normalised 15 := ⟨RH.LeechLock.f16, RH.Rank32Node.a16, RH.Rank32Node.a16_cast, RH.SixteenEuler.isHecke_six.2.1⟩
def n18 : Normalised 17 := ⟨RH.Rank24Ladder.f18, a18, a18_cast, RH.SixteenEuler.isHecke_six.2.2.1⟩
def n20 : Normalised 19 := ⟨RH.Rank24Ladder.f20, a20, a20_cast, RH.SixteenEuler.isHecke_six.2.2.2.1⟩
def n22 : Normalised 21 := ⟨RH.Rank24Ladder.f22, a22, a22_cast, RH.SixteenEuler.isHecke_six.2.2.2.2.1⟩

/-! ## 3. The symmetric square -/

section SymSq

variable {R : Type*} [CommRing R]

/-- The symmetric square of a `2 × 2` matrix, on the basis `e₁², e₁e₂, e₂²`. -/
def symSqMat (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2;
     2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1;
     M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]

theorem symSqMat_one : symSqMat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symSqMat]

theorem symSqMat_mul (M N : Matrix (Fin 2) (Fin 2) R) : symSqMat (M * N) = symSqMat M * symSqMat N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symSqMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem trace_symSqMat (M : Matrix (Fin 2) (Fin 2) R) : (symSqMat M).trace = M.trace ^ 2 - M.det := by
  rw [Matrix.det_fin_two]
  simp [symSqMat, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- The symmetric square as a monoid map. -/
def symSqHom : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin 3) (Fin 3) R where
  toFun := symSqMat
  map_one' := symSqMat_one
  map_mul' := symSqMat_mul

end SymSq

theorem continuous_symSqMat {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (symSqMat : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 3) (Fin 3) K) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [symSqMat] <;> fun_prop

/-- **The symmetric square of a representation with trace `t(p)` and determinant `d(p)`** has trace `t(p)² − d(p)`. -/
theorem repAt_symSq {ℓ : ℕ} [Fact ℓ.Prime] {t d : ℕ → ℚ} (h : RepAtDet ℓ t d) :
    RH.GaloisBlocks.RepAt ℓ (Fin 3) (fun p => t p ^ 2 - d p) := by
  obtain ⟨ρ, S, hc, hρ⟩ := h
  refine ⟨(Units.map (symSqHom (R := PadicAlgCl ℓ))).comp ρ, S, ?_, fun p hp hpS σ hσ => ?_⟩
  · exact continuous_symSqMat.comp hc
  · obtain ⟨ht, hd⟩ := hρ p hp hpS σ hσ
    show (symSqMat (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))).trace = _
    rw [trace_symSqMat, ht, hd]
    push_cast
    rfl

/-! ## 4. The rank-24 genus -/

/-- The four Siegel forms' Hecke eigenvalues: `Δ₁₉,₇, Δ₂₁,₅, Δ₂₁,₉, Δ₂₁,₁₃` (Chenevier and Lannes, §IX.1). -/
structure Siegel where
  s19_7 : ℕ → ℚ
  s21_5 : ℕ → ℚ
  s21_9 : ℕ → ℚ
  s21_13 : ℕ → ℚ

/-- The eleven constituents: the five forms' coefficients and the four Siegel forms' eigenvalues. -/
def formsOf (s : Siegel) : RH.GaloisBlocks.Forms := ⟨cD, RH.Rank32Node.a16, a18, a20, a22, s.s19_7, s.s21_5, s.s21_9, s.s21_13⟩

/-- **Weissauer's theorem** (published; not in Lean), at `ℓ`: the Siegel eigenforms of genus 2 have 4-dimensional `ℓ`-adic
representations with traces their Hecke eigenvalues. -/
def WeissauerSiegel (ℓ : ℕ) [Fact ℓ.Prime] (s : Siegel) : Prop :=
  RH.GaloisBlocks.RepAt ℓ (Fin 4) s.s19_7 ∧ RH.GaloisBlocks.RepAt ℓ (Fin 4) s.s21_5 ∧
    RH.GaloisBlocks.RepAt ℓ (Fin 4) s.s21_9 ∧ RH.GaloisBlocks.RepAt ℓ (Fin 4) s.s21_13

/-- **Chenevier and Lannes's Théorème E** (published, their Theorem IX.4.10; not in Lean), for a table of odd neighbour counts:
the tree's 24 eigenvectors are eigenvectors of the genus, and each eigen-system is the block trace of its parameter (Table I.2) off
a finite set of primes. -/
def ChenevierLannesE (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (s : Siegel) : Prop :=
  ∃ (a : Fin 24 → ℕ → ℚ) (T : Finset ℕ),
    (∀ k, RH.GluedGenus.IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) (a k)) ∧
    ∀ k p, p.Prime → p ∉ T → a k p = RH.GaloisBlocks.blocksTrace (RH.GaloisBlocks.params (formsOf s) k) p

/-- **The seven constituents that are not Siegel forms have their representations, on constantterm/gln.** -/
theorem constituents_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) (ℓ : ℕ) [Fact ℓ.Prime] :
    RH.GaloisBlocks.RepAt ℓ (Fin 2) cD ∧ RH.GaloisBlocks.RepAt ℓ (Fin 2) RH.Rank32Node.a16 ∧
      RH.GaloisBlocks.RepAt ℓ (Fin 2) a18 ∧ RH.GaloisBlocks.RepAt ℓ (Fin 2) a20 ∧ RH.GaloisBlocks.RepAt ℓ (Fin 2) a22 ∧
      RH.GaloisBlocks.RepAt ℓ (Fin 3) (fun p => cD p ^ 2 - (p : ℚ) ^ 11) :=
  ⟨repAt_of_repAtDet (repAtDet_of_gln hG hR nD ℓ), repAt_of_repAtDet (repAtDet_of_gln hG hR n16 ℓ),
    repAt_of_repAtDet (repAtDet_of_gln hG hR n18 ℓ), repAt_of_repAtDet (repAtDet_of_gln hG hR n20 ℓ),
    repAt_of_repAtDet (repAtDet_of_gln hG hR n22 ℓ), repAt_symSq (repAtDet_of_gln hG hR nD ℓ)⟩

/-- **The Frobenius equation of the rank-24 genus**, on constantterm/gln's statements, Weissauer's theorem and Chenevier and
Lannes's Théorème E. -/
theorem globalHolonomy_rank24_of_published (hG : LanglandsGroup) (hR : EigenformRepresentation)
    (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (s : Siegel) (hW : WeissauerSiegel 2 s) (hCL : ChenevierLannesE nbrOdd s) :
    RH.GluedGenus.GlobalHolonomy (RH.ShtukaThree.rank24 nbrOdd) := by
  obtain ⟨h11, h15, h17, h19, h21, hsym⟩ := constituents_of_gln hG hR 2
  obtain ⟨a, T, ha, hT⟩ := hCL
  exact RH.GaloisBlocks.globalHolonomy_rank24 2 nbrOdd (formsOf s) h11 h15 h17 h19 h21 hsym hW.1 hW.2.1 hW.2.2.1 hW.2.2.2
    a ha T hT

end RH.TreeStitch.Rank24Gln

#print axioms RH.TreeStitch.Rank24Gln.isEigenform_gen
#print axioms RH.TreeStitch.Rank24Gln.repAtDet_of_gln
#print axioms RH.TreeStitch.Rank24Gln.a18_cast
#print axioms RH.TreeStitch.Rank24Gln.a20_cast
#print axioms RH.TreeStitch.Rank24Gln.a22_cast
#print axioms RH.TreeStitch.Rank24Gln.symSqMat_mul
#print axioms RH.TreeStitch.Rank24Gln.trace_symSqMat
#print axioms RH.TreeStitch.Rank24Gln.repAt_symSq
#print axioms RH.TreeStitch.Rank24Gln.constituents_of_gln
#print axioms RH.TreeStitch.Rank24Gln.globalHolonomy_rank24_of_published
