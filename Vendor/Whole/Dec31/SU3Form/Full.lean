import Vendor.Whole.Dec31.SU3Form.Monomial
import Vendor.Whole.Dec31.GLnSatoTate.Wilson

/-!
# Loeffler's form has the whole of `SU(3)`, and its primes sample the `SU(3)` plaquette

Tom, 2026-12-31: "Go for SU(3)".

On constantterm/gln's accepted theorems (`LanglandsTate`, `Functoriality`) and Loeffler's published form (`LoefflerCusp`):

* `not_quadratic`: an element of `SU(3)` that preserves a quadratic form up to a factor has `tr³` real. At `2` the trace is `(−7 + √−259)/16`, whose cube is not.
* **`loeffler_image`**: the image of the form's representation is exactly the matrices of determinant one. By the classification the group is monomial, or preserves a quadratic form, or is full; `not_monomial` and `not_quadratic` exclude the first two.
* **`loeffler_equidistributed`**: so the roots of the form at the primes of `ℚ(√−7)` are distributed as the eigenvalues of Haar's measure on `SU(3)`.
* **`loeffler_wilson`**: weighted by Wilson's weight, its primes sample the one-plaquette law of the `SU(3)` lattice theory at every coupling. `RH.LoefflerSU3.wilson_of_loeffler` had this on `SatoTateSU3`, a statement recorded as open.

It is one plaquette: nothing here is about the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Form

open NumberField Filter Topology Matrix MeasureTheory
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Sato2 (Monomial Full Lacunary)
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Group (Normalised IsFrobenius)
open StatementsV3 (SUN sunHaar)
open RH.TransferOperator (plaq)

variable {L : Langlands}

/-! ## 1. Frobenius elements -/

section
variable {K : Type} [Field K] [NumberField K] {ε : K →+* Qbar}

theorem roots_single (π : CuspidalRep K) (v : Pl K) : Isobaric.roots {π} v = π.roots v := by simp [Isobaric.roots]

theorem satake_self {π : CuspidalRep K} {v : Pl K} (h : π.conductor v = 0) : Satake {π} v (π.roots v) := ⟨by simp [Isobaric.conductor, h], roots_single π v⟩

theorem trace_frobenius (hR : ∀ ε : K →+* Qbar, ReciprocityClauses L K ε) {π : CuspidalRep K} {d : ℕ} {ρ : UnitaryRep (L.sub ε) d} (hP : L.IsParameter ε {π} ρ) {v : Pl K} (hv : π.conductor v = 0) {z : L.sub ε} (hz : IsFrobenius L ε v z) :
    (ρ z).val.trace = (π.roots v).sum := by
  obtain ⟨p, hp, x, g, hpl, hd, hx⟩ := hz
  have h := ((hR _).satake p v {π} hpl (π.roots v)).1 (satake_self hv) g 1 (hx ▸ conj_mem_sub z.2 x) hd
  rw [← hx] at h
  have h1 := ((hR ε).bijection.move {π} x z.val).symm.trans h
  rw [hP z] at h1
  rw [h1]; simp [powerSum]

open scoped ComplexOrder in
theorem eq_one_of_trace {d : ℕ} {U : ComplexUnitaryGroup₂ d} (h : U.val.trace = d) : U = 1 := by
  have h1 : (U.val - 1)ᴴ * (U.val - 1) = 1 - U.valᴴ - U.val + 1 := by
    have e : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, e]; noncomm_ring
  have h2 : ((U.val - 1)ᴴ * (U.val - 1)).trace = 0 := by
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose, h, Matrix.trace_one, Fintype.card_fin]
    simp
  exact Subtype.ext (sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h2))

/-- A representation is unramified where its form has conductor `0`. -/
theorem unramified (hR : ∀ ε : K →+* Qbar, ReciprocityClauses L K ε) {π : CuspidalRep K} {d : ℕ} {ρ : UnitaryRep (L.sub ε) d} (hP : L.IsParameter ε {π} ρ) {v : Pl K} (hv : π.conductor v = 0) : UnramifiedAt ρ v := by
  intro p _ x g z hpl hd hx
  have h0 := ((hR _).satake p v {π} hpl (π.roots v)).1 (satake_self hv)
  have h1 := h0 g 0 (hx ▸ conj_mem_sub z.2 x) hd
  have h2 := h0 1 0 (by rw [map_one]; exact one_mem _) (by simp [HasDegree])
  rw [hx] at h1
  have h3 := (((hR ε).bijection.move {π} x z.val).symm.trans h1).trans h2.symm
  rw [map_one] at h3
  have h4 := (hR ε).bijection.move {π} x 1
  rw [mul_one, mul_inv_cancel] at h4
  rw [show L.χ ((L.gal x : Qbar →+* Qbar).comp ε) {π} 1 = L.χ ε {π} 1 from h4, hP z, show L.χ ε {π} 1 = (ρ 1).val.trace from hP 1, map_one] at h3
  exact eq_one_of_trace (h3.trans (by show (1 : Matrix _ _ ℂ).trace = _; rw [Matrix.trace_one, Fintype.card_fin]))

end

variable {ε : E →+* Qbar}

/-! ## 2. No quadratic form -/

/-- A form whose trace `t` at one prime has `t³` not real keeps no quadratic form, not even up to a factor. -/
theorem not_quadratic {s B : ComplexUnitaryGroup₂ 3} {c : ℂ} (hs : s.val.det = 1) (h : s.valᵀ * B.val * s.val = c • B.val) : s.val.trace ^ 3 = star s.val.trace ^ 3 := by
  have hs1 : s.val * s.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 s.2
  have hB1 : B.val * B.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 B.2
  have hB2 : B.valᴴ * B.val = 1 := Matrix.mem_unitaryGroup_iff'.1 B.2
  have hdB : B.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hB1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hc : c ^ 3 = 1 := by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hs, one_mul, mul_one, Matrix.det_smul, Fintype.card_fin] at h1
    exact (mul_right_cancel₀ hdB (by rw [one_mul]; exact h1)).symm
  have h2 : s.valᵀ * B.val = c • (B.val * s.valᴴ) := by
    have h3 := congrArg (· * s.valᴴ) h
    simp only [Matrix.mul_assoc, hs1, Matrix.mul_one, Matrix.smul_mul] at h3
    simpa [Matrix.mul_assoc] using h3
  have h4 : s.val.trace = c * star s.val.trace := by
    have h5 := congrArg (fun M => (M * B.valᴴ).trace) h2
    simp only [Matrix.mul_assoc, hB1, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul] at h5
    refine h5.trans ?_
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hB2, Matrix.mul_one, Matrix.trace_conjTranspose]
  calc s.val.trace ^ 3 = (c * star s.val.trace) ^ 3 := by rw [← h4]
    _ = _ := by rw [mul_pow, hc, one_mul]

/-- The cube of the trace at 2, `(−7 + √−259)/16`, is not real. -/
theorem loeffler_cube : ((-7 + (Real.sqrt 259 : ℂ) * Complex.I) / 16) ^ 3 ≠ star ((-7 + (Real.sqrt 259 : ℂ) * Complex.I) / 16) ^ 3 := fun h => by
  have h259 : (Real.sqrt 259 : ℂ) ^ 2 = 259 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 259 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 259)).ne'
  have e : star ((-7 + (Real.sqrt 259 : ℂ) * Complex.I) / 16) = (-7 - (Real.sqrt 259 : ℂ) * Complex.I) / 16 := by
    rw [Complex.star_def, map_div₀, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_ofNat]; ring
  rw [e] at h
  have h1 : (Real.sqrt 259 : ℂ) * Complex.I = 0 := by
    linear_combination (-128 / 7 : ℂ) * h + (Complex.I * (Real.sqrt 259 : ℂ) ^ 3 / 112) * Complex.I_sq - (Complex.I * (Real.sqrt 259 : ℂ) / 112) * h259
  exact (mul_ne_zero hne Complex.I_ne_zero) h1

/-! ## 3. The primes of `E` -/

theorem finite_primes (x : ℝ) : {v : Pl E | q v ≤ x}.Finite := by
  have h : {I : Ideal (𝓞 E) | Ideal.absNorm I ≤ ⌊x⌋₊}.Finite := Ideal.finite_setOfPred_absNorm_le _
  refine (h.preimage (f := fun v : Pl E => v.asIdeal) fun v _ w _ e => IsDedekindDomain.HeightOneSpectrum.ext e).subset fun v hv => ?_
  exact Nat.le_floor hv

instance infinite_primes : Infinite (Pl E) := by
  have h : ∀ p : Nat.Primes, ∃ v : Pl E, ((p : ℕ) : 𝓞 E) ∈ v.asIdeal := fun p => by
    have hne : Ideal.span {((p : ℕ) : 𝓞 E)} ≠ ⊤ := fun h => by
      have h1 := absNorm_int ((p : ℕ) : ℤ) 0
      have e : (((p : ℕ) : ℤ) : 𝓞 E) + ((0 : ℤ) : 𝓞 E) * θ = ((p : ℕ) : 𝓞 E) := by push_cast; ring
      have e' : (((p : ℕ) : ℤ) ^ 2 + ((p : ℕ) : ℤ) * 0 + 2 * 0 ^ 2).natAbs = (p : ℕ) ^ 2 := by
        rw [show ((p : ℕ) : ℤ) ^ 2 + ((p : ℕ) : ℤ) * 0 + 2 * 0 ^ 2 = (((p : ℕ) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [e, h, Ideal.absNorm_top, e'] at h1
      nlinarith [p.2.two_le]
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hp : ((p : ℕ) : 𝓞 E) ∈ M := hle (Ideal.mem_span_singleton_self _)
    exact ⟨⟨M, hM.isPrime, fun h0 => by rw [h0, Ideal.mem_bot] at hp; exact p.2.ne_zero (by exact_mod_cast hp)⟩, hp⟩
  choose f hf using h
  refine Infinite.of_injective f fun p p' e => ?_
  by_contra hne
  have hc : IsCoprime ((p : ℕ) : ℤ) ((p' : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes p.2 p'.2).2 fun h => hne (Subtype.ext h))
  obtain ⟨a, b, hab⟩ := hc
  refine (f p).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have h1 : (1 : 𝓞 E) = (a : 𝓞 E) * ((p : ℕ) : 𝓞 E) + (b : 𝓞 E) * ((p' : ℕ) : 𝓞 E) := by exact_mod_cast (congrArg (Int.cast : ℤ → 𝓞 E) hab).symm
  rw [h1]
  exact add_mem (Ideal.mul_mem_left _ _ (hf p)) (Ideal.mul_mem_left _ _ (e ▸ hf p'))

theorem card_primes : Tendsto (fun x : ℝ => (({v : Pl E | q v ≤ x}.ncard : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => ?_)
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (Pl E) n
  filter_upwards [eventually_ge_atTop (∑ v ∈ T, q v)] with x hx
  rw [← hT, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun v hv => ?_) (finite_primes x)
  exact (Finset.single_le_sum (f := fun v : Pl E => q v) (fun v _ => Nat.cast_nonneg _) hv).trans hx

/-- A function that vanishes away from `√−7` has mean `0`. -/
theorem mean_zero {f : Pl E → ℂ} (h : ∀ v ≠ lam, f v = 0) : Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl E | q v ≤ x}, f v) / {v : Pl E | q v ≤ x}.ncard) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) ((tendsto_const_nhds (x := ‖f lam‖)).div_atTop card_primes)
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_primes x)]
  refine (norm_sum_le _ _).trans ?_
  classical
  calc ∑ v ∈ (finite_primes x).toFinset, ‖f v‖ ≤ ∑ v ∈ insert lam (finite_primes x).toFinset, ‖f v‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun _ _ _ => norm_nonneg _
    _ = ‖f lam‖ := Finset.sum_eq_single lam (fun v _ hv => by rw [h v hv, norm_zero]) fun h' => absurd (Finset.mem_insert_self _ _) h'

/-! ## 4. The image -/

variable (Λ : LoefflerCusp)

theorem LoefflerCusp.normalised : Normalised Λ.π := fun φ hφ z _ _ _ _ g => Λ.central φ hφ z g

/-- **The image of Loeffler's representation is `SU(3)`**, on constantterm/gln's theorems. -/
theorem loeffler_image (hF : Functoriality) (hC : CharacterClauses L) (hR : ∀ ε : E →+* Qbar, ReciprocityClauses L E ε) (hS : SpectralClauses L E ε) :
    ∃ ρ : UnitaryRep (L.sub ε) 3, L.IsParameter ε {Λ.π} ρ ∧ ∀ s : ComplexUnitaryGroup₂ 3, s ∈ img ρ ↔ s.val.det = 1 := by
  have hrk : Isobaric.rank ({Λ.π} : Isobaric E) = 3 := by simp [Isobaric.rank, Λ.rank]
  have hex := (hR ε).bijection.parameter {Λ.π}
  rw [hrk] at hex
  obtain ⟨ρ, hP⟩ := hex
  have hs : Simple fun z => (ρ z).val := ((hR ε).bijection.cuspidal {Λ.π} 3 ρ hP).1 (Multiset.card_singleton _)
  have hu : ∀ v ≠ lam, UnramifiedAt ρ v := fun v hv => unramified hR hP (Λ.level v hv)
  -- determinant one
  have hdet : ∀ s ∈ img ρ, s.val.det = 1 := by
    obtain ⟨hcomp, hlaw⟩ := hS.law Λ.π 3 ρ hP Λ.normalised
    let : MeasurableSpace (img ρ) := borel _
    have : BorelSpace (img ρ) := ⟨rfl⟩
    let μ : Measure (img ρ) := Measure.haarMeasure ⊤
    have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := img ρ) (K₀ := ⊤)⟩
    have h1 := hlaw μ (fun m => ((‖m.prod - 1‖ ^ 2 : ℝ) : ℂ)) (by
      have e : (fun α : Fin 3 → ℂ => (((‖(Finset.univ.val.map α).prod - 1‖ ^ 2 : ℝ)) : ℂ)) = fun α => ((‖(∏ i, α i) - 1‖ ^ 2 : ℝ) : ℂ) := rfl
      rw [e]; fun_prop)
    have h2 := tendsto_nhds_unique h1 (mean_zero fun v hv => by rw [Λ.det v hv]; simp)
    have h3 : ∀ g : img ρ, (unitaryMatrixEigenvalues g.val).prod = g.val.val.det := fun g => (Matrix.det_eq_prod_roots_charpoly _).symm
    simp only [h3] at h2
    rw [integral_complex_ofReal] at h2
    have h4 : (∫ g : img ρ, ‖g.val.val.det - 1‖ ^ 2 ∂μ) = 0 := by exact_mod_cast h2
    have hcont : Continuous fun g : img ρ => ‖g.val.val.det - 1‖ ^ 2 := (((continuous_subtype_val.comp continuous_subtype_val).matrix_det).sub continuous_const).norm.pow 2
    intro s hs'
    by_contra hne
    have h5 := hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (HasCompactSupport.of_compactSpace _) (fun g => sq_nonneg _) (x := ⟨s, hs'⟩) (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
    exact h5.ne' h4
  -- the classification
  obtain ⟨v₂, h2, htr⟩ := Λ.two
  have hv₂ : v₂ ≠ lam := by
    rintro rfl
    exact not_mem_lam_of (n := 2) (by norm_num) (by exact_mod_cast h2)
  have ht : ∀ z, IsFrobenius L ε v₂ z → (ρ z).val.trace = (-7 + (Real.sqrt 259 : ℂ) * Complex.I) / 16 := fun z hz => (trace_frobenius hR hP (Λ.level v₂ hv₂) hz).trans htr
  have ha : (-7 + (Real.sqrt 259 : ℂ) * Complex.I) / 16 ≠ 0 := fun h0 => loeffler_cube (by rw [h0]; simp)
  have hN := hS.named Λ.π 3 ρ hP Λ.normalised
  have hsim : IsSimple L ε Λ.π.n Λ.π.roots := by
    rw [Λ.rank]
    have h := system_of_parameter hF hR {Λ.π} hP
    rw [show Isobaric.roots ({Λ.π} : Isobaric E) = Λ.π.roots from funext (roots_single _)] at h
    exact ⟨ρ, hs, h⟩
  have hsp := (hS.nonscalar Λ.π hsim).2 Λ.exponents
  have hnl : ¬Lacunary Λ.π.roots := fun hl => not_monomial hC hR hs hu ⟨v₂, h2, fun z hz => by rw [ht z hz]; exact ha⟩ (hN.prime Nat.prime_three hl hsp)
  have hfull : Full (img ρ) := by
    rcases hN.three rfl hnl with h | ⟨B, -, -, hB⟩
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hC.frobenius E ε v₂
      obtain ⟨c, hc⟩ := hB (ρ z) ⟨z, rfl⟩
      have : (ρ z).val.trace ^ 3 = star (ρ z).val.trace ^ 3 := not_quadratic (hdet _ ⟨z, rfl⟩) hc
      rw [ht z hz] at this
      exact loeffler_cube this
  exact ⟨ρ, hP, fun s => ⟨hdet s, hfull s⟩⟩

/-! ## 5. The law -/

/-- **The roots of Loeffler's form are distributed as the eigenvalues of Haar's measure on `SU(3)`.** -/
theorem loeffler_equidistributed (hG : LanglandsTate) (hF : Functoriality) {Φ : Multiset ℂ → ℂ} (hΦ : Continuous fun α : Fin 3 → ℂ => Φ (Finset.univ.val.map α)) :
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl E | q v ≤ x}, Φ (Λ.π.roots v)) / {v : Pl E | q v ≤ x}.ncard) atTop (𝓝 (∫ U : SUN 3, Φ U.val.charpoly.roots ∂sunHaar 3)) := by
  obtain ⟨L, hC, hL⟩ := hG
  let ε : E →+* Qbar := (IsAlgClosed.lift (R := ℚ) (S := E) (M := Qbar)).toRingHom
  obtain ⟨ρ, hP, hI⟩ := loeffler_image Λ hF hC (fun ε => (hL E ε).1) (hL E ε).2
  obtain ⟨hcomp, hlaw⟩ := (hL E ε).2.law Λ.π 3 ρ hP Λ.normalised
  let e : SUN 3 ≃ₜ* img ρ :=
    { toFun := fun U => ⟨⟨U.val, U.2.1⟩, (hI _).2 U.2.2⟩
      invFun := fun g => ⟨g.val.val, g.val.2, (hI _).1 g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let : MeasurableSpace (img ρ) := borel _
  have : BorelSpace (img ρ) := ⟨rfl⟩
  have h1 : ((sunHaar 3).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have h2 : IsProbabilityMeasure ((sunHaar 3).map e) := Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have h3 := hlaw ((sunHaar 3).map e) Φ hΦ
  have h4 : (∫ g, Φ (unitaryMatrixEigenvalues g.val) ∂(sunHaar 3).map e) = ∫ U : SUN 3, Φ U.val.charpoly.roots ∂sunHaar 3 :=
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding.integral_map (g := fun g : img ρ => Φ (unitaryMatrixEigenvalues g.val))
  rwa [h4] at h3

/-- The normalised Hecke eigenvalue of the form at `v`: the trace of its class. -/
def LoefflerCusp.t (v : Pl E) : ℂ := (Λ.π.roots v).sum

theorem loeffler_trace (hG : LanglandsTate) (hF : Functoriality) {f : ℂ → ℝ} (hf : Continuous f) :
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl E | q v ≤ x}, f (Λ.t v)) / ({v : Pl E | q v ≤ x}.ncard : ℝ)) atTop (𝓝 (∫ U : SUN 3, f U.val.trace ∂sunHaar 3)) := by
  have h := loeffler_equidistributed Λ hG hF (Φ := fun m => (f m.sum : ℂ)) (by
    have e : (fun α : Fin 3 → ℂ => (f (Finset.univ.val.map α).sum : ℂ)) = fun α => (f (∑ i, α i) : ℂ) := rfl
    rw [e]; exact Complex.continuous_ofReal.comp (hf.comp (by fun_prop)))
  simp only [← Matrix.trace_eq_sum_roots_charpoly] at h
  rw [integral_complex_ofReal] at h
  have h1 := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h1
  refine h1.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_primes x), finsum_mem_eq_finite_toFinset_sum _ (finite_primes x), ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  rfl

/-- **The primes of `ℚ(√−7)`, through Loeffler's form, sample Wilson's one-plaquette law of `SU(3)` at every coupling.** -/
theorem loeffler_wilson (hG : LanglandsTate) (hF : Functoriality) (β : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl E | q v ≤ x}, f (Λ.t v) * Real.exp (-(β * (1 - (Λ.t v).re / 3)))) / ∑ᶠ v ∈ {v : Pl E | q v ≤ x}, Real.exp (-(β * (1 - (Λ.t v).re / 3)))) atTop
      (𝓝 ((∫ U : SUN 3, f U.val.trace * Real.exp (-(β * plaq 3 U)) ∂sunHaar 3) / ∫ U : SUN 3, Real.exp (-(β * plaq 3 U)) ∂sunHaar 3)) := by
  have hw : Continuous fun t : ℂ => Real.exp (-(β * (1 - t.re / 3))) := by fun_prop
  have h1 := loeffler_trace Λ hG hF (hf.mul hw)
  have h2 := loeffler_trace Λ hG hF hw
  have hp : ∀ U : SUN 3, Real.exp (-(β * (1 - U.val.trace.re / 3))) = Real.exp (-(β * plaq 3 U)) := fun U => by unfold RH.TransferOperator.plaq; norm_num
  simp only [hp] at h1 h2
  have hc : Continuous fun U : SUN 3 => Real.exp (-(β * plaq 3 U)) := Real.continuous_exp.comp ((continuous_const.mul (RH.TransferOperator.continuous_plaq 3)).neg)
  have hpos : 0 < ∫ U : SUN 3, Real.exp (-(β * plaq 3 U)) ∂sunHaar 3 :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun U => (Real.exp_pos _).le) (x := 1) (Real.exp_pos _).ne'
  refine (h1.div h2 hpos.ne').congr' ?_
  filter_upwards [card_primes.eventually_gt_atTop 0] with x hx
  exact div_div_div_cancel_right₀ hx.ne' _ _

/-- **The `SU(3)` plaquette energy from Loeffler's eigenvalues alone**, at every coupling. -/
theorem loeffler_energy (hG : LanglandsTate) (hF : Functoriality) (β : ℝ) :
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl E | q v ≤ x}, (1 - (Λ.t v).re / 3) * Real.exp (-(β * (1 - (Λ.t v).re / 3)))) / ∑ᶠ v ∈ {v : Pl E | q v ≤ x}, Real.exp (-(β * (1 - (Λ.t v).re / 3)))) atTop
      (𝓝 ((∫ U : SUN 3, plaq 3 U * Real.exp (-(β * plaq 3 U)) ∂sunHaar 3) / ∫ U : SUN 3, Real.exp (-(β * plaq 3 U)) ∂sunHaar 3)) := by
  have h := loeffler_wilson Λ hG hF β (f := fun t => 1 - t.re / 3) (by fun_prop)
  have hp : ∀ U : SUN 3, 1 - U.val.trace.re / 3 = plaq 3 U := fun U => by unfold RH.TransferOperator.plaq; norm_num
  simpa only [hp] using h

end RH.SU3Form

end

#print axioms RH.SU3Form.loeffler_image
#print axioms RH.SU3Form.loeffler_equidistributed
#print axioms RH.SU3Form.loeffler_wilson
#print axioms RH.SU3Form.loeffler_energy
