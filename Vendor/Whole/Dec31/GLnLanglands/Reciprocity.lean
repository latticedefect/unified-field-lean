import Vendor.Whole.Dec31.GLnLanglands.Statement

/-!
# Reciprocity for `GL_n` at every rank, and the lifts of the billiard's waves

Tom, 2026-12-31: "Cite and connect them".

* `eq_of_powerSum` (no hypothesis): a multiset of complex numbers is determined by its power sums.
* **`system_of_parameter`**: an isobaric sum `P` and its representation `ρ` of `L` agree at the primes: at almost every place the eigenvalues of `ρ` on every Frobenius element are the local roots of `P`.
* **`reciprocity`**: on constantterm/gln's theorems, one group `L` such that for every number field `K`, with no bound on the rank: every isobaric sum of cuspidal representations has a representation of `L`, irreducible exactly when it is cuspidal, and every representation of `L` comes from exactly one;
  if it has weight `k` at infinity it has `ℓ`-adic Galois representations for every `ℓ`; and a system of Galois representations of weight `k` is that of cusp forms. The tree had the first of these for rank at most two (`GroupClauses.cuspidal`).
* **`waves_lift`**: `s` waves of the billiard have at each prime `p` the links `diag(e^{iθ_p}, e^{−iθ_p})`, one for each wave. For any unitary representation `r` of `U(2)^s` there is an automorphic form over `ℚ`, unramified at every prime, whose Satake parameters at `p` are the eigenvalues of `r` on those `s` links.
  So every observable `tr r(U₁, …, U_s)` of the links is, at each prime, the Hecke eigenvalue of one form (`waves_lift_trace`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open NumberField Filter Topology Matrix
open RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.MainStatements₂.Shape (Frob)
open GeneralLinearForms.MainStatements₂.Recip (IsWeil IsCompatible)
open RH.BilliardBound RH.PrimeLayer

/-! ## 1. Power sums -/

theorem sum_eval_eq {a b : Multiset ℂ} (h : ∀ j, powerSum j a = powerSum j b) (f : Polynomial ℂ) : (a.map fun z => f.eval z).sum = (b.map fun z => f.eval z).sum := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add, Multiset.sum_map_add, hf, hg]
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left]
    exact congrArg (c * ·) (h n)

/-- **A multiset is determined by its power sums.** -/
theorem eq_of_powerSum {a b : Multiset ℂ} (h : ∀ j, powerSum j a = powerSum j b) : a = b := by
  classical
  ext z
  set S := (a + b).toFinset with hS
  set f : Polynomial ℂ := ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) with hf
  have hz : f.eval z ≠ 0 := by
    rw [hf, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simpa [sub_ne_zero] using (Finset.ne_of_mem_erase hw).symm
  have h0 : ∀ w ∈ S, w ≠ z → f.eval w = 0 := fun w hw hne => by
    rw [hf, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hw⟩) (by simp)
  have key : ∀ c : Multiset ℂ, c ≤ a + b → (c.map fun w => f.eval w).sum = c.count z * f.eval z := fun c hc => by
    rw [Finset.sum_multiset_map_count]
    by_cases hzc : z ∈ c
    · rw [Finset.sum_eq_single z]
      · rw [nsmul_eq_mul]
      · intro w hw hne
        rw [h0 w (Multiset.mem_toFinset.2 (Multiset.mem_of_le hc (Multiset.mem_toFinset.1 hw))) hne, smul_zero]
      · intro hn; exact absurd (Multiset.mem_toFinset.2 hzc) hn
    · rw [Multiset.count_eq_zero_of_notMem hzc, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw' := Multiset.mem_toFinset.1 hw
      rw [h0 w (Multiset.mem_toFinset.2 (Multiset.mem_of_le hc hw')) (fun e => hzc (e ▸ hw')), smul_zero]
  have e := sum_eval_eq h f
  rw [key a (Multiset.le_add_right _ _), key b (Multiset.le_add_left _ _)] at e
  exact_mod_cast mul_right_cancel₀ hz e

/- The next two lemmas are AxiomMath's, copied from `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/WeightsFromTraceGrowth.lean`: importing that file would bring in the port's changes of reducibility. -/
section TracePow

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On the generalized eigenspace of `f` for `μ`, the trace of `f ^ n` is `μ ^ n` times the
dimension. -/
theorem trace_pow_restrict_maxGenEigenspace (f : Module.End K V) (μ : K) (n : ℕ)
    (h : Set.MapsTo (f ^ n) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ)) :
    LinearMap.trace K _ ((f ^ n).restrict h) =
      (Module.finrank K (f.maxGenEigenspace μ) : K) * μ ^ n := by
  have hf := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  rw [← Module.End.pow_restrict n hf]
  have hnil := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ
        ((Commute.refl (f.restrict hf)).pow_left n) hnil,
      ih ((f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right n) μ))]
    ring

/-- The trace of `f ^ n`, for an endomorphism `f` of a finite-dimensional vector space over an
algebraically closed field, is the `n`-th power sum of the roots of the characteristic
polynomial of `f`, counted with multiplicity. -/
theorem trace_pow_eq_sum_roots_pow [IsAlgClosed K] (f : Module.End K V) (n : ℕ) :
    LinearMap.trace K V (f ^ n) = (f.charpoly.roots.map (· ^ n)).sum := by
  classical
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have hfin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have hmaps : ∀ μ, Set.MapsTo (f ^ n) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    fun μ => f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right n) μ
  rw [LinearMap.trace_eq_sum_trace_restrict' hds hfin hmaps, Finset.sum_multiset_map_count]
  have hset : hfin.toFinset = f.charpoly.roots.toFinset := by
    ext μ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset, ← Multiset.count_pos,
      Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, Nat.pos_iff_ne_zero,
      Ne, Ne, Submodule.finrank_eq_zero]
  rw [hset]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [trace_pow_restrict_maxGenEigenspace, LinearMap.finrank_maxGenEigenspace_eq,
    Polynomial.count_roots, nsmul_eq_mul]

end TracePow

theorem powerSum_eigenvalues {d : ℕ} (U : ComplexUnitaryGroup₂ d) (j : ℕ) : powerSum j (unitaryMatrixEigenvalues U) = (U ^ j).val.trace := by
  have h := trace_pow_eq_sum_roots_pow (Matrix.toLin' U.val) j
  rw [Matrix.charpoly_toLin', ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq] at h
  rw [powerSum, unitaryMatrixEigenvalues, ← h]
  rfl

/-! ## 2. A form and its representation agree at the primes -/

variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar}

omit [NumberField K] in
theorem conj_mem_sub {u : L.Z} (hu : u ∈ L.sub ε) (x : L.Z) : x * u * x⁻¹ ∈ L.sub ((L.gal x : Qbar →+* Qbar).comp ε) := by
  rw [Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf] at hu ⊢
  intro a
  have h := MulAction.mem_stabilizer_iff.1 (hu a)
  rw [MulAction.mem_stabilizer_iff]
  change L.gal (x * u * x⁻¹) (L.gal x (ε a)) = L.gal x (ε a)
  change L.gal u (ε a) = ε a at h
  rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have e : (L.gal x)⁻¹ (L.gal x (ε a)) = ε a := (L.gal x).symm_apply_apply _
  rw [e, h]

theorem conductor_eventually (hF : Functoriality) (P : Isobaric K) : ∀ᶠ v in cofinite, P.conductor v = 0 := by
  induction P using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun v => rfl
  | cons π P ih =>
    filter_upwards [hF.conductor K π, ih] with v h1 h2
    have : Isobaric.conductor (π ::ₘ P) v = π.conductor v + Isobaric.conductor P v := by simp [Isobaric.conductor]
    rw [this, h1, h2]

/-- **An isobaric sum and its representation of `L` agree at the primes.** -/
theorem system_of_parameter (hF : Functoriality) (hL : ∀ ε : K →+* Qbar, ReciprocityClauses L K ε) (P : Isobaric K) {d : ℕ} {ρ : UnitaryRep (L.sub ε) d} (hρ : L.IsParameter ε P ρ) : HasSystem ρ P.roots := by
  filter_upwards [conductor_eventually hF P] with v hv u hu
  obtain ⟨-, p, hp, x, w, hpl, hdeg, hx⟩ := hu
  refine eq_of_powerSum fun j => ?_
  have hfin : L.fin p (w ^ j, 1) = x * (u : L.Z) ^ j * x⁻¹ := by
    rw [show ((w ^ j, 1) : WeilDeligne p) = (w, 1) ^ j by rw [Prod.pow_mk, one_pow], map_pow, hx, conj_pow]
  have hmem := conj_mem_sub (ε := ε) (pow_mem u.2 j) x
  have hd : HasDegree v ((w ^ j, 1) : WeilDeligne p) j := by
    unfold HasDegree at hdeg ⊢
    rw [pow_one] at hdeg
    have e : (((w ^ j : Weil p)).val.2).toAdd = (w.val.2).toAdd * (j : ℤ) := by
      rw [SubmonoidClass.coe_pow, Prod.pow_snd, toAdd_pow, nsmul_eq_mul, mul_comm]
    show (p : ℝ) ^ (((w ^ j : Weil p)).val.2).toAdd = _
    rw [e, _root_.zpow_mul, zpow_natCast]
    exact congrArg (· ^ j) hdeg
  have h1 := ((hL _).satake p v P hpl (P.roots v)).1 ⟨hv, rfl⟩ (w ^ j, 1) j (hfin ▸ hmem) hd
  rw [hfin, (hL ε).bijection.move P x, show (u : L.Z) ^ j = ((u ^ j : L.sub ε) : L.Z) from rfl, hρ (u ^ j)] at h1
  rw [powerSum_eigenvalues, ← h1, map_pow]

/-- **Reciprocity for `GL_n`, every rank and every number field**, on constantterm/gln's theorems. -/
theorem reciprocity (hG : Reciprocity) (hF : Functoriality) : ∃ L : Langlands, ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar),
    (∀ P : Isobaric K, ∃ ρ : UnitaryRep (L.sub ε) P.rank, L.IsParameter ε P ρ ∧ HasSystem ρ P.roots ∧ (P.card = 1 ↔ Simple fun z => (ρ z).val)) ∧
    (∀ (d : ℕ) (ρ : UnitaryRep (L.sub ε) d), ∃! P : Isobaric K, L.IsParameter ε P ρ) ∧
    (∀ (P : Isobaric K) (d k : ℕ) (ρ : UnitaryRep (L.sub ε) d), L.IsParameter ε P ρ → HasWeight ρ k → IsWeil P.roots k ∧ IsCompatible P.roots d k) ∧
    ∀ (a : Pl K → Multiset ℂ) (d k : ℕ), IsWeil a k → IsCompatible a d k → Fields2.Automorphic a := by
  obtain ⟨L, hL⟩ := hG
  refine ⟨L, fun K _ _ ε => ⟨fun P => ?_, (hL K ε).bijection.automorphic, fun P d k ρ h1 h2 => ?_, fun a d k h1 h2 => ?_⟩⟩
  · obtain ⟨ρ, hρ⟩ := (hL K ε).bijection.parameter P
    exact ⟨ρ, hρ, system_of_parameter hF (hL K) P hρ, (hL K ε).bijection.cuspidal P _ ρ hρ⟩
  · exact ((hL K ε).group.compatible _ d k).1 ⟨ρ, h2, system_of_parameter hF (hL K) P h1⟩
  · obtain ⟨ρ, -, h3⟩ := ((hL K ε).group.compatible a d k).2 ⟨h1, h2⟩
    exact ((hL K ε).automorphic a).1 ⟨d, ρ, h3⟩

/-! ## 3. The waves of the billiard -/

/-- A wave of the billiard is a cuspidal representation of `GL₂` over `ℚ`, unramified at every prime, with roots `e^{± iθ_p}`. -/
theorem wave_cuspidal (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ σ.roots = wavePhases lam ∧ ∀ v, σ.conductor v = 0 := by
  have hcone := ramanujanPetersson_of_representation hR hT ψ s lam h
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hR _ _ _ _ _ (RH.GLnWaves.isEigenform h)
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨σ, hn, -, hv⟩ := hS.representation
  refine ⟨σ, hn, funext fun v => ?_, fun v => by rw [(hv v).2, Nat.factorization_one]; rfl⟩
  rw [(hv v).1, wavePhases]
  exact wave_roots h hcone (fun p hp => (hS.eigenvalues p hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)).symm) (placePrime v)

/-- The link `diag(e^{iθ}, e^{−iθ})`. -/
def link (θ : ℝ) : ComplexUnitaryGroup₂ 2 := ⟨!![Complex.exp (θ * Complex.I), 0; 0, Complex.exp (-(θ * Complex.I))], by
  have hc : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hc' : star (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by rw [← hc, star_star]
  have e : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -Complex.star_def, hc, hc', e, mul_comm (Complex.exp (-(θ * Complex.I)))]⟩

theorem link_eigenvalues (θ : ℝ) : unitaryMatrixEigenvalues (link θ) = {Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))} := by
  have h1 : (link θ).val = !![Complex.exp (θ * Complex.I), 0; 0, Complex.exp (-(θ * Complex.I))] := rfl
  have h2 : (link θ).val.trace = Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) := by rw [h1, Matrix.trace_fin_two]; rfl
  have h3 : (link θ).val.det = Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) := by rw [h1, Matrix.det_fin_two_of]; ring
  rw [unitaryMatrixEigenvalues, Matrix.charpoly_fin_two, h2, h3, ← two_eq, RH.GLnWaves.two]

theorem transport {s m : ℕ} {n : Fin s → ℕ} (hn : n = fun _ => 2) (r : UnitaryRep (∀ _ : Fin s, ComplexUnitaryGroup₂ 2) m) : ∃ r' : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m,
    ∀ U : Fin s → ComplexUnitaryGroup₂ 2, ∃ U' : ∀ i, ComplexUnitaryGroup₂ (n i), (∀ i, unitaryMatrixEigenvalues (U' i) = unitaryMatrixEigenvalues (U i)) ∧ r' U' = r U := by
  subst hn; exact ⟨r, fun U => ⟨U, fun _ => rfl, rfl⟩⟩

/-- **The waves have every lift**: for `s` waves and any unitary representation `r` of `U(2)^s` there is an automorphic form over `ℚ`, unramified at every prime, whose Satake parameters at `p` are the eigenvalues of `r` on the waves' links at `p`. -/
theorem waves_lift (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (hF : Functoriality) {s m : ℕ} {ψ : Fin s → ℂ → ℂ} {z : Fin s → ℂ} {lam : Fin s → ℕ → ℂ} (h : ∀ i, HeckeWave (ψ i) (z i) (lam i))
    (r : UnitaryRep (∀ _ : Fin s, ComplexUnitaryGroup₂ 2) m) : ∃ P : Isobaric ℚ, ∀ v, Satake P v (unitaryMatrixEigenvalues (r fun i => link (satakeAngle (lam i) (placePrime v)))) := by
  choose σ h1 h2 h3 using fun i => wave_cuspidal hR hT (h i)
  obtain ⟨r', hr'⟩ := transport (n := fun i => (σ i).n) (funext h1) r
  obtain ⟨P, hP, -⟩ := hF.lift ℚ s m σ r'
  refine ⟨P, fun v => ?_⟩
  obtain ⟨U', h4, h5⟩ := hr' fun i => link (satakeAngle (lam i) (placePrime v))
  rw [← h5]
  refine hP v U' fun i => ⟨by simp [Isobaric.conductor, h3 i v], ?_⟩
  rw [h4 i, link_eigenvalues]
  simp [Isobaric.roots, h2 i, wavePhases]

/-- **Every observable of the links is a Hecke eigenvalue**: `tr r(U₁(p), …, U_s(p))` is the sum of the roots at `p` of one automorphic form. -/
theorem waves_lift_trace (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (hF : Functoriality) {s m : ℕ} {ψ : Fin s → ℂ → ℂ} {z : Fin s → ℂ} {lam : Fin s → ℕ → ℂ} (h : ∀ i, HeckeWave (ψ i) (z i) (lam i))
    (r : UnitaryRep (∀ _ : Fin s, ComplexUnitaryGroup₂ 2) m) : ∃ P : Isobaric ℚ, ∀ v, P.conductor v = 0 ∧ (P.roots v).sum = (r fun i => link (satakeAngle (lam i) (placePrime v))).val.trace := by
  obtain ⟨P, hP⟩ := waves_lift hR hT hF h r
  exact ⟨P, fun v => ⟨(hP v).1, by rw [(hP v).2, unitaryMatrixEigenvalues, ← Matrix.trace_eq_sum_roots_charpoly]⟩⟩

end RH.GLnGalois

end

#print axioms RH.GLnGalois.eq_of_powerSum
#print axioms RH.GLnGalois.system_of_parameter
#print axioms RH.GLnGalois.reciprocity
#print axioms RH.GLnGalois.waves_lift
#print axioms RH.GLnGalois.waves_lift_trace
