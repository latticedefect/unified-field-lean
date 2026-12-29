import Vendor.Whole.Dec29.GLnGalois.Delta
import Vendor.Dec12.GluedGenus
import Definitions.Def_U64_Rank16Defs

/-!
# Deligne's representation of `Δ` from constantterm/gln's Langlands group

Tom, 2026-12-29: "The τ representation. Match its Galois representations to DeligneDelta, the open rank 16 input; no port".

`RH.Rank16Holonomy.DeligneDelta ℓ` asks for a continuous `ρ : Gal(ℚ̄/ℚ) → GL₂(ℚ̄_ℓ)` with `tr ρ(Frob_p) = τ(p)` outside a finite set. Here it
follows, for every `ℓ`, from two statements of constantterm/gln (`Statement.lean`), hypotheses here:

1. `Δ` is their eigenform of weight 12 (`isEigenform_delta`, proved), so it has a cuspidal representation `σ` of `GL₂` with exponents
   `±11/2` at infinity and the roots of `X² − τ(p)p^{−11/2}X + 1` at `p` (`EigenformRepresentation`).
2. `σ` has a parameter on their Langlands group. Exponents `±11/2` are weight 11 (`hasWeight_of_exponents`, proved: on `u ∈ ℂˣ`,
   `|u|¹¹(e^{11iθ} + e^{−11iθ}) = u¹¹ + ū¹¹`), and a parameter of weight 11 has `ℓ`-adic representations for every `ℓ` (`LanglandsGroup`).
3. Their Frobenius polynomial at `p` is `X² − τ(p)X + p¹¹`, and their Frobenius elements are the tree's (`deligneDelta_of_compatible`,
   proved).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace RH.GLnGalois

open NumberField Filter Complex
open RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.MainStatements₂.Recip (IsWeil IsCompatible polynomial)
open RH.GluedGenus (Zbar restrictToZbar IsFrobeniusAt isFrobeniusAt_iff_vendored algebraMap_restrictToZbar_vendored)
open RH.HeckeTau (tau)
open scoped ComplexConjugate

/-! ## 1. Weight from exponents -/

/-- Over `ℚ` every element of the group fixes the base. -/
theorem mem_sub_rat (L : Langlands) (ε : ℚ →+* Qbar) (g : L.Z) : g ∈ L.sub ε := by
  rw [Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf]
  intro a
  rw [MulAction.mem_stabilizer_iff, Subsingleton.elim ε (algebraMap ℚ Qbar)]
  exact (L.gal g).commutes a

/-- `|u| e^{i arg u} = u` and its conjugate, to the power `w`. -/
theorem weight_identity (w : ℕ) {u : ℂ} (hu : u ≠ 0) :
    (‖u‖ : ℂ) ^ w * (exp (conj ((w : ℂ) / 2) * log u - (w : ℂ) / 2 * conj (log u)) +
      exp (conj (-((w : ℂ) / 2)) * log u - -((w : ℂ) / 2) * conj (log u))) = u ^ w + conj u ^ w := by
  have hc : conj ((w : ℂ) / 2) = (w : ℂ) / 2 := by rw [map_div₀, map_natCast, map_ofNat]
  have hs : log u - conj (log u) = 2 * (arg u * I) := by
    rw [Complex.sub_conj, Complex.log_im]; push_cast; ring
  have h1 : exp (conj ((w : ℂ) / 2) * log u - (w : ℂ) / 2 * conj (log u)) = exp (arg u * I) ^ w := by
    rw [← Complex.exp_nat_mul, hc]
    congr 1
    linear_combination (w : ℂ) / 2 * hs
  have h2 : exp (conj (-((w : ℂ) / 2)) * log u - -((w : ℂ) / 2) * conj (log u)) = exp (-(arg u * I)) ^ w := by
    rw [← Complex.exp_nat_mul, map_neg, hc]
    congr 1
    linear_combination -(w : ℂ) / 2 * hs
  have h3 : (‖u‖ : ℂ) * exp (arg u * I) = u := Complex.norm_mul_exp_arg_mul_I u
  have h4 : (‖u‖ : ℂ) * exp (-(arg u * I)) = conj u := by
    conv_rhs => rw [← h3]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [h1, h2, mul_add, ← mul_pow, ← mul_pow, h3, h4]

/-- **Exponents `±w/2` are weight `w`**: a parameter of rank two with those exponents at infinity has weight `w`. -/
theorem hasWeight_of_exponents {L : Langlands} {ε : ℚ →+* Qbar} {d : ℕ} (hd : d = 2) {ρ : UnitaryRep (L.sub ε) d} (w : ℕ)
    {l : (ℚ →+* ℂ) → Multiset ℂ} (hl : ∀ τ, l τ = {(w : ℂ) / 2, -((w : ℂ) / 2)}) (h : HasExponents ρ l) : HasWeight ρ w := by
  subst hd
  intro x
  refine ⟨![w, 0], fun i => by fin_cases i <;> simp, fun w₀ u hu => ?_⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact w₀.1.ne_zero (by rw [hu]; rfl)
  refine ⟨⟨x * L.inf w₀ * x⁻¹, mem_sub_rat L ε _⟩, rfl, ?_⟩
  have he := h x⁻¹ w₀ (log u) ⟨x * L.inf w₀ * x⁻¹, mem_sub_rat L ε _⟩ (by rw [Complex.exp_log hu0]; exact hu)
    (by simp [mul_assoc])
  rw [hl, unitaryMatrixEigenvalues] at he
  rw [Matrix.trace_eq_sum_roots_charpoly, he]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  rw [weight_identity w hu0]
  simp [Fin.sum_univ_two]

/-- **A cuspidal representation of `GL₂` over `ℚ` with exponents `±w/2` has its `ℓ`-adic representations**, and its roots are Weil numbers
of weight `w`, on their Langlands group. -/
theorem compatible_of_cuspidal (hG : LanglandsGroup) {σ : CuspidalRep ℚ} (hn : σ.n = 2) (w : ℕ)
    (he : ∀ τ, σ.exponents τ = {(w : ℂ) / 2, -((w : ℂ) / 2)}) : IsWeil σ.roots w ∧ IsCompatible σ.roots 2 w := by
  obtain ⟨L, hL⟩ := hG
  have h := hL ℚ (algebraMap ℚ Qbar)
  obtain ⟨ρ, -, hs⟩ := h.cuspidal σ hn.le
  have hw := (h.compatible σ.roots σ.n w).1 ⟨ρ, hasWeight_of_exponents hn w he (h.exponents σ _ ρ hs), hs⟩
  rw [hn] at hw
  exact hw

/-! ## 2. Hecke polynomials -/

/-- The roots of `X² − tX + d`. -/
theorem two_pair (t d : ℂ) : ∃ α β : ℂ, RH.GLnWaves.two t d = {α, β} ∧ α + β = t ∧ α * β = d := by
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α ^ 2 - t * α + d = 0 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) two_pos
    exact ⟨(t + r) / 2, by linear_combination hr / 4⟩
  refine ⟨α, t - α, ?_, by ring, by linear_combination -hα⟩
  have hf : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (t - α)) := by
    have h1 : d = α * (t - α) := by linear_combination hα
    conv_lhs => rw [h1]
    simp only [Polynomial.C_mul, Polynomial.C_sub]
    ring
  rw [RH.GLnWaves.two, hf, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

theorem roots_pair (χ : DirichletCharacter ℂ 1) (b : ℕ → ℂ) (p : ℕ) :
    ∃ α β : ℂ, RH.GLnWaves.roots χ b p = {α, β} ∧ α + β = b p ∧ α * β = 1 := by
  obtain ⟨α, β, h, hs, hm⟩ := two_pair (b p) 1
  refine ⟨α, β, ?_, hs, hm⟩
  have hα : α ≠ 0 := left_ne_zero_of_mul (hm ▸ one_ne_zero)
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hm ▸ one_ne_zero)
  rw [RH.GLnWaves.roots, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one, h, Multiset.filter_eq_self.2 (by simp [hα, hβ])]

/-- The middle coefficient of their Frobenius polynomial of weight 11 is `−τ(p)`. -/
theorem polynomial_coeff_one {a : Pl ℚ → Multiset ℂ} {v : Pl ℚ} {p : ℕ} (hp : p.Prime) (hv : Ideal.absNorm v.asIdeal = p)
    (ha : ∃ α β : ℂ, a v = {α, β} ∧ α + β = aDelta p ∧ α * β = 1) :
    (polynomial a 11 v).coeff 1 = ((-RH.Rank16Holonomy.tau p : ℤ) : ℂ) := by
  obtain ⟨α, β, h, hs, -⟩ := ha
  have hq : q v = (p : ℝ) := by rw [q, hv]
  have hs0 : (√(p : ℝ) : ℂ) ^ 11 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne')
  have hexp : polynomial a 11 v = Polynomial.X ^ 2 - Polynomial.C ((√(p : ℝ) : ℂ) ^ 11 * (α + β)) * Polynomial.X +
      Polynomial.C ((√(p : ℝ) : ℂ) ^ 11 * α * ((√(p : ℝ) : ℂ) ^ 11 * β)) := by
    rw [polynomial, h, hq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      Polynomial.C_mul, Polynomial.C_add]
    ring
  rw [hexp, hs, aDelta, mul_div_cancel₀ _ hs0]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
    Polynomial.coeff_C]
  rw [Int.cast_neg, tau_cast hp]
  norm_num

/-! ## 3. Places of `ℚ` and Frobenius elements -/

theorem absNorm_span (p : ℕ) : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) p by simp, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]

/-- The place of `ℚ` at a prime. -/
theorem exists_place {p : ℕ} (hp : p.Prime) :
    ∃ v : Pl ℚ, v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} ∧ Ideal.absNorm v.asIdeal = p := by
  have hpr : Prime (p : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff (Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ)]
    simpa using Nat.prime_iff_prime_int.1 hp
  exact ⟨⟨Ideal.span {(p : 𝓞 ℚ)}, (Ideal.span_singleton_prime hpr.ne_zero).2 hpr, by simpa using hpr.ne_zero⟩, rfl, absNorm_span p⟩

/-- The norm of a place of `ℚ` is a prime. -/
theorem absNorm_prime (v : Pl ℚ) : (Ideal.absNorm v.asIdeal).Prime := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  obtain ⟨w, hw, hwn⟩ := exists_place hp
  have hle : w.asIdeal ≤ v.asIdeal := by
    rw [hw, Ideal.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_of_equiv _ _).1 ((Rat.HeightOneSpectrum.natGenerator_dvd_iff v).1 dvd_rfl)
    rwa [← (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (hxe.trans (map_natCast _ _).symm)]
  rw [← w.isMaximal.eq_of_le v.isPrime.ne_top hle, hwn]
  exact hp

/-- The algebraic integers in the two notations. -/
def toZbar : 𝓞 (AlgebraicClosure ℚ) →+* Zbar where
  toFun x := ⟨(x : AlgebraicClosure ℚ), x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toZbar_smul (σ : GaloisGroup ℚ) (x : 𝓞 (AlgebraicClosure ℚ)) :
    toZbar (σ • x) = restrictToZbar σ (toZbar x) := by
  apply Subtype.ext
  exact (algebraMap_restrictToZbar_vendored σ (toZbar x)).symm

/-- **The tree's Frobenius elements are theirs.** -/
theorem exists_prime_of_isFrobeniusAt {σ : GaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    {v : Pl ℚ} (hsp : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)}) (hv : Ideal.absNorm v.asIdeal = p) :
    ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧
      ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓 := by
  obtain ⟨Q, hQ, hu, hF⟩ := (isFrobeniusAt_iff_vendored hp).1 hσ
  have hP : (Q.comap toZbar).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨Q.comap toZbar, hP, ⟨?_⟩, fun x => ?_⟩
  · have hpQ : ((p : ℤ) : Zbar) ∈ Q := by
      have : (p : ℤ) ∈ Q.under ℤ := hu ▸ Ideal.mem_span_singleton_self _
      simpa [Ideal.under, Ideal.mem_comap] using this
    have hle : v.asIdeal ≤ (Q.comap toZbar).under (𝓞 ℚ) := by
      rw [hsp, Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap, Ideal.mem_comap]
      simpa using hpQ
    exact v.isMaximal.eq_of_le (Ideal.IsPrime.under (𝓞 ℚ) _).ne_top hle
  · rw [Ideal.mem_comap, map_sub, map_pow, toZbar_smul, hv]
    exact hF _

/-! ## 4. `DeligneDelta` -/

/-- **`DeligneDelta ℓ` from a compatible system of weight 11 with `Δ`'s Hecke polynomials.** -/
theorem deligneDelta_of_compatible {a : Pl ℚ → Multiset ℂ} (h : IsCompatible a 2 11)
    (ha : ∀ v : Pl ℚ, ∃ α β : ℂ, a v = {α, β} ∧ α + β = aDelta (Ideal.absNorm v.asIdeal) ∧ α * β = 1)
    (ℓ : ℕ) [Fact ℓ.Prime] : RH.Rank16Holonomy.DeligneDelta ℓ := by
  obtain ⟨E, f, hE, hf, hr⟩ := h
  let μ : E →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom
  obtain ⟨r, hrv⟩ := hr ℓ μ
  have hfin : {v : Pl ℚ | ¬ ((f v).map E.subtype = polynomial a 11 v ∧ HasPolynomial r v ((f v).map μ))}.Finite :=
    (hf.and hrv)
  refine ⟨r.toMonoidHom, hfin.toFinset.image fun v => Ideal.absNorm v.asIdeal, Units.continuous_val.comp r.continuous_toFun,
    fun p hp hpS σ hσ => ?_⟩
  obtain ⟨v, hpv, hv⟩ := exists_place hp
  have hgood : (f v).map E.subtype = polynomial a 11 v ∧ HasPolynomial r v ((f v).map μ) := by
    by_contra hbad
    exact hpS (Finset.mem_image.2 ⟨v, hfin.mem_toFinset.2 hbad, hv⟩)
  obtain ⟨𝔓, h𝔓, hover, hfrob⟩ := exists_prime_of_isFrobeniusAt hp hσ hpv hv
  have hchar := (hgood.2 𝔓 h𝔓 hover σ).2 hfrob
  have hE1 : (f v).coeff 1 = ((-RH.Rank16Holonomy.tau p : ℤ) : E) := by
    apply E.subtype.injective
    rw [← Polynomial.coeff_map, hgood.1, polynomial_coeff_one hp hv (hv ▸ ha v), map_intCast]
  have htr : (r σ).val.trace = -((f v).map μ).coeff 1 := by
    rw [← hchar, Matrix.trace_eq_neg_charpoly_coeff]
    rfl
  show (r σ).val.trace = _
  rw [htr, Polynomial.coeff_map, hE1, map_intCast]
  push_cast
  rw [neg_neg, map_intCast]

/-- **Deligne's representation of `Δ` at every `ℓ`**, on constantterm/gln's theorems. -/
theorem deligneDelta_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) (ℓ : ℕ) [Fact ℓ.Prime] :
    RH.Rank16Holonomy.DeligneDelta ℓ := by
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hR _ _ _ _ _ isEigenform_delta
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨σ, hn, he, hv⟩ := hS.representation
  refine deligneDelta_of_compatible (compatible_of_cuspidal hG hn 11 fun τ => by simpa [kindS] using he τ).2 (fun v => ?_) ℓ
  obtain ⟨α, β, h, hs, hm⟩ := roots_pair χ b (Ideal.absNorm v.asIdeal)
  have hpr := absNorm_prime v
  exact ⟨α, β, (hv v).1.trans h, hs.trans (hS.eigenvalues _ hpr fun hd => hpr.one_lt.ne' (Nat.dvd_one.1 hd)).symm, hm⟩

end RH.GLnGalois
