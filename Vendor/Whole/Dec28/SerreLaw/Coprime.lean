import Vendor.Whole.Dec28.SerreLaw.Joins
import Vendor.FLT.P2M.Sol.S_ModularCurve_nonempty_modularPolynomialData_of_squarefree

/-!
# The Hecke relation at coprime levels, and Serre's law for two primes at once

Tom, 2026-12-28: "Prove it" (the Hecke relation at coprime levels, for the trace products `T_{q^a} T_{r^b}`).

* **`resultant_coprime`**: for coprime `M`, `N`, `Res_Z(Φ_M(X, Z), Φ_N(Z, Y)) = Φ_{MN}(X, Y)` in `ℤ[X][Y]`:
  `T_M T_N = T_{MN}` for the modular polynomials. No coset can backtrack, so the FLT body's divisibility
  (`dvd_resultant_of_mul`) and the degree `ψ(M)ψ(N) = ψ(MN)` (`dedekindPsi_mul_of_coprime`) settle it.
* **`ss_roots_pow`**: in characteristic `p`, every root of `Φ_{q^a}(j, Y)` at a supersingular `j` is supersingular, for a
  prime `q ≠ p`: by induction through `HeckeRelation.resultant_eq`, from the FLT body's prime case
  (`mem_ssJSet_of_mem_roots_fibrePoly`).
* **`nmat_mul`**: on the supersingular places the root-multiplicity matrices multiply, `N_N N_M = N_{MN}` for coprime `M`, `N`
  (`resultant_coprime` read at `j(x)` and counted at `j(y)`, as `HeckeMatrix.nmat_rel`).
* **`trace_nmat_le`**: `Tr N_n ≤ ψ(n) · deg Φ_n(X, X)` at every level `p ≥ 5` above the diagonal's leading coefficient.
* **`cycMat_mul_eq`**: on the network at a level `p > q, r`, `c_a(T_q) c_b(T_r) = N_{q^a r^b}ᵀ`
  (`EntryMult.entry_eq_rootMult`, `HeckeMatrix.nmat_eq_cycMat`).
* **`pairTrace`**: for primes `q ≠ r`, `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]` on the supersingular networks. The cyclic
  matrices `c_a(T_q) = T_{q^a} − T_{q^{a−2}}` are the thesis's `V_{q^a}` (`RHClose.BrandtVEdgeTrace.vHeckeMatrix`), so this is
  the content of its `ss_fixedPair_limit` (an `EXTERNAL INPUT`, `sorry`, in `RHClose/SupersingularTowerInput.lean`) at
  `q ≠ r`, with the normalization `1/h` for its `12/(p − 1)`.
-/
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open AlgebraicCurve ModularCurve Polynomial IntermediateField Filter Topology
open P2MW.S_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag_of_not_isSquare.ModularCurve.W1 (TS
  iota_jq cycUnit cycUnit_spec)

namespace RH.SerreLaw

open RH.PastExtremal RH.PastExtremal.HeckeRelation

/-- **The Hecke relation at coprime levels**: `Res_Z(Φ_M(X, Z), Φ_N(Z, Y)) = Φ_{MN}(X, Y)`. -/
theorem resultant_coprime {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M * N)] (hMN : Nat.Coprime M N)
    (dM : ModularPolynomialData M) (dN : ModularPolynomialData N) (dMN : ModularPolynomialData (M * N)) :
    (dM.Φ.map (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))).resultant
        (dN.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ)))) (Polynomial.C Polynomial.X)) =
      dMN.Φ := by
  set K := CyclotomicField M ℚ
  have hζ : IsPrimitiveRoot ((cycUnit M : Kˣ) : K) M := cycUnit_spec M
  set J : LaurentSeries K := TS K M 1
  set R := (dM.Φ.map (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))).resultant
    (dN.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ)))) (Polynomial.C Polynomial.X))
  haveI : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  haveI : Infinite (LaurentSeries K) :=
    Infinite.of_injective (algebraMap K (LaurentSeries K)) (algebraMap K (LaurentSeries K)).injective
  have hfM := roots_fib (cycUnit M) hζ dM (RingHom.id _)
  rw [RingHom.id_apply] at hfM
  have hsp : (fibrePoly dM.Φ J).Splits := hfM ▸ splits_prod_prod
  set σ : ℚ⟮jq⟯ →+* LaurentSeries K := ((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ))
  have hσJ : σ jGen = J := by
    show (coeffEmb K) ((qExpand ℚ M) ((algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) jGen)) = TS K M 1
    exact iota_jq M
  set R' := R.map evalAtJGen with hR'def
  have hR'σ : R'.map σ = fibrePoly R J := by rw [map_evalAtJGen, hσJ]
  have hRprod := fib_resultant dM dN J hsp
  have hRm : (fibrePoly R J).Monic := by
    rw [hRprod]
    exact monic_multiset_prod_of_monic _ _ fun z _ => (fibrePoly_monic dN z).1
  have hcard : (fibrePoly dM.Φ J).roots.card = dedekindPsi M := by
    rw [← hsp.natDegree_eq_card_roots, (fibrePoly_monic dM J).2]
  have hRdeg : (fibrePoly R J).natDegree = dedekindPsi M * dedekindPsi N := by
    rw [hRprod, natDegree_multiset_prod_of_monic _ fun f hf => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hf; exact (fibrePoly_monic dN z).1]
    rw [Multiset.map_map]
    have : (fibrePoly dM.Φ J).roots.map (Polynomial.natDegree ∘ fun z => fibrePoly dN.Φ z) =
        (fibrePoly dM.Φ J).roots.map fun _ => dedekindPsi N :=
      Multiset.map_congr rfl fun z _ => (fibrePoly_monic dN z).2
    rw [this, Multiset.map_const', Multiset.sum_replicate, hcard, smul_eq_mul]
  have hσinj : Function.Injective σ := σ.injective
  have hR'm : R'.Monic := by
    have h := hRm
    rw [← hR'σ, Monic, leadingCoeff_map_of_injective hσinj] at h
    exact (hσinj.eq_iff' (map_one σ)).1 h
  have hR'deg : R'.natDegree = dedekindPsi M * dedekindPsi N := by
    rw [← natDegree_map_eq_of_injective hσinj, hR'σ, hRdeg]
  have hdvdℤ : dMN.Φ ∣ R := ModularPolynomialData.dvd_resultant_of_mul M N dM dN dMN
  obtain ⟨Q, hQ⟩ := Polynomial.map_dvd evalAtJGen hdvdℤ
  rw [← hR'def] at hQ
  have hPN : dMN.Φ.map evalAtJGen = dMN.toAdjoin := rfl
  rw [hPN] at hQ
  have hQm : Q.Monic := dMN.toAdjoin_monic.of_mul_monic_left (hQ ▸ hR'm)
  have hpsi : dedekindPsi (M * N) = dedekindPsi M * dedekindPsi N :=
    P2MW.S_ModularCurve_nonempty_modularPolynomialData_of_squarefree.ModularCurve.dedekindPsi_mul_of_coprime M N hMN
  have hQdeg : Q.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hQ
    rw [dMN.toAdjoin_monic.natDegree_mul hQm, ModularPolynomialData.toAdjoin, dMN.monic.natDegree_map,
      dMN.natDegree_eq, hpsi, hR'deg] at h
    omega
  have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQm hQdeg
  rw [hQ1, mul_one] at hQ
  exact Polynomial.map_injective evalAtJGen
    P2MW.S_ModularCurve_ModularPolynomialData_dvd_resultant_of_mul.P2MKcResPhi.evalAtJGen_injective (hQ.trans rfl)

/-! ## The roots of `Φ_{q^a}(j, Y)` at a supersingular `j` -/

section Places

open RH.PastExtremal.HeckeMatrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p]

/-- **Every root of `Φ_{q^a}(j, Y)` at a supersingular `j` is supersingular**, for a prime `q ≠ p`: by induction through
`resultant_eq`, a root of `Φ_{q^{m+2}}(j, Y)` being a root of `Φ_{q^{m+1}}(z, Y)` for a root `z` of `Φ_q(j, Z)`. -/
theorem ss_roots_pow {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) (a : ℕ) :
    ∀ {j y : K}, j ∈ ssJSet p K →
      (haveI : NeZero (q ^ a) := ⟨pow_ne_zero a hq.ne_zero⟩; y ∈ (fibrePoly (pd (q ^ a)).Φ j).roots) →
        y ∈ ssJSet p K := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hpow : ∀ k, NeZero (q ^ k) := fun k => ⟨pow_ne_zero k hq.ne_zero⟩
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro j y hj hy
    match a, ih, hy with
    | 0, _, hy =>
      haveI := hpow 0
      have e : (pd (q ^ 0)).Φ = (pd 1).Φ := phi_congr (pow_zero q) _ _
      rw [e, fibrePoly_one, roots_X_sub_C, Multiset.mem_singleton] at hy
      rw [hy]
      exact hj
    | 1, _, hy =>
      haveI := hpow 1
      have e : (pd (q ^ 1)).Φ = (pd q).Φ := phi_congr (pow_one q) _ _
      rw [e] at hy
      exact mem_ssJSet_of_mem_roots_fibrePoly p hqp (pd q) hj hy
    | m + 2, ih, hy =>
      haveI := hpow (m + 1)
      haveI := hpow (m + 1 + 1)
      haveI := hpow (m + 1 - 1)
      have hres := congrArg (fun R => fibrePoly R j)
        (resultant_eq hq (by omega : 1 ≤ m + 1) (pd q) (pd (q ^ (m + 1))) (pd (q ^ (m + 1 + 1)))
          (pd (q ^ (m + 1 - 1))))
      rw [fib_resultant (pd q) (pd (q ^ (m + 1))) j (IsAlgClosed.splits _)] at hres
      have hy0 : (fibrePoly (pd (q ^ (m + 1 + 1))).Φ j).eval y = 0 :=
        (mem_roots (fibrePoly_ne_zero _ _)).1 hy
      have hR : (((fibrePoly (pd q).Φ j).roots.map fun z => fibrePoly (pd (q ^ (m + 1))).Φ z).prod).eval y = 0 := by
        rw [hres]
        simp only [fibrePoly, Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow] at hy0 ⊢
        rw [hy0, zero_mul]
      rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hR
      obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.1 hR
      have hzss : z ∈ ssJSet p K := mem_ssJSet_of_mem_roots_fibrePoly p hqp (pd q) hj hz
      exact ih (m + 1) (by omega) hzss ((mem_roots (fibrePoly_ne_zero _ _)).2 hzy)

/-- **A sum over the roots of `Φ_k(j(x), Y)` is a sum over the supersingular places**, weighted by `N_k`, when every root
is supersingular (`HeckeMatrix.sum_roots` at a level `k` that need not be prime). -/
theorem sum_roots_of [Fintype ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) {k : ℕ} [NeZero k] (d : ModularPolynomialData k)
    (x : ↥(ssPlaces p 1 K)) (hss : ∀ r ∈ (fibrePoly d.Φ (jv x)).roots, r ∈ ssJSet p K) (f : K → ℝ) :
    ((fibrePoly d.Φ (jv x)).roots.map f).sum = ∑ x', Nmat p K d x' x * f (jv x') := by
  classical
  set P := fibrePoly d.Φ (jv x)
  have hP : P ≠ 0 := fibrePoly_ne_zero d _
  rw [Finset.sum_multiset_map_count]
  have hinj : Set.InjOn (fun x' : ↥(ssPlaces p 1 K) => jv x') (Finset.univ : Finset ↥(ssPlaces p 1 K)) :=
    fun a _ b _ h => Subtype.ext (TraceBound.ss_evalAt_injOn hp5 a.2 b.2 h)
  have hR : ∑ x', Nmat p K d x' x * f (jv x') =
      ∑ r ∈ Finset.univ.image (fun x' : ↥(ssPlaces p 1 K) => jv x'), (P.rootMultiplicity r : ℝ) * f r := by
    rw [Finset.sum_image fun a ha b hb h => hinj ha hb h]
    rfl
  rw [hR, Finset.sum_congr rfl fun r _ => by rw [count_roots, nsmul_eq_mul]]
  apply Finset.sum_subset
  · intro r hr
    obtain ⟨x', hx'⟩ := exists_ssPlace hp5 (hss r (Multiset.mem_toFinset.1 hr))
    exact Finset.mem_image.2 ⟨x', Finset.mem_univ _, hx'⟩
  · intro r _ hr
    have : P.rootMultiplicity r = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro h
      exact absurd (Multiset.mem_toFinset.2 ((mem_roots hP).2 h)) hr
    rw [this, Nat.cast_zero, zero_mul]

/-- **The Hecke relation at coprime levels on the supersingular places**: `N_N N_M = N_{MN}`, when the roots of
`Φ_M(j(x), Y)` are supersingular (for `M = q^a`, `ss_roots_pow`). -/
theorem nmat_mul [Fintype ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M * N)]
    (hMN : Nat.Coprime M N) (dM : ModularPolynomialData M) (dN : ModularPolynomialData N)
    (dMN : ModularPolynomialData (M * N))
    (hss : ∀ x : ↥(ssPlaces p 1 K), ∀ r ∈ (fibrePoly dM.Φ (jv x)).roots, r ∈ ssJSet p K) :
    Nmat p K dN * Nmat p K dM = Nmat p K dMN := by
  ext y x
  rw [Matrix.mul_apply]
  have hres := congrArg (fun R => fibrePoly R (jv x)) (resultant_coprime hMN dM dN dMN)
  rw [fib_resultant dM dN (jv x) (IsAlgClosed.splits _)] at hres
  have h := congrArg (rootMultiplicity (jv y)) hres
  rw [rootMult_prod _ (fun f hf => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hf; exact fibrePoly_ne_zero dN z), Multiset.map_map] at h
  have key : ((fibrePoly dM.Φ (jv x)).roots.map fun z => ((fibrePoly dN.Φ z).rootMultiplicity (jv y) : ℝ)).sum =
      ((fibrePoly dMN.Φ (jv x)).rootMultiplicity (jv y) : ℝ) := by
    have e : ((fibrePoly dM.Φ (jv x)).roots.map fun z => ((fibrePoly dN.Φ z).rootMultiplicity (jv y) : ℝ)).sum =
        ((((fibrePoly dM.Φ (jv x)).roots.map (rootMultiplicity (jv y) ∘ fun z => fibrePoly dN.Φ z)).sum : ℕ) : ℝ) := by
      rw [Nat.cast_multiset_sum, Multiset.map_map]
      rfl
    rw [e, h]
  rw [sum_roots_of hp5 dM x (hss x)] at key
  unfold Nmat
  rw [← key]
  exact Finset.sum_congr rfl fun x' _ => mul_comm _ _

/-! ## The trace at level `n` is bounded independently of `p` -/

theorem nmat_diag_le {n : ℕ} [NeZero n] (d : ModularPolynomialData n) (x : ↥(ssPlaces p 1 K)) :
    Nmat p K d x x ≤ dedekindPsi n := by
  unfold Nmat
  have h1 : (fibrePoly d.Φ (jv x)).rootMultiplicity (jv x) ≤ dedekindPsi n := by
    rw [← count_roots]
    calc (fibrePoly d.Φ (jv x)).roots.count (jv x) ≤ (fibrePoly d.Φ (jv x)).roots.card := Multiset.count_le_card _ _
      _ ≤ (fibrePoly d.Φ (jv x)).natDegree := card_roots' _
      _ = dedekindPsi n := (fibrePoly_monic d _).2
  exact_mod_cast h1

theorem trace_nmat_nonneg [Fintype ↥(ssPlaces p 1 K)] {n : ℕ} [NeZero n] (d : ModularPolynomialData n) :
    0 ≤ (Nmat p K d).trace := by
  unfold Matrix.trace Matrix.diag Nmat
  exact Finset.sum_nonneg fun x _ => Nat.cast_nonneg _

/-- **The trace of `N_n` is at most `ψ(n) · deg Φ_n(X, X)`** at every level `p ≥ 5` above the diagonal's leading
coefficient: a diagonal entry is a root multiplicity of a polynomial of degree `ψ(n)`, nonzero only where `j(x)` is a root
of `Φ_n(X, X)`. -/
theorem trace_nmat_le [Fintype ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (d : ModularPolynomialData n) (hlc : (TraceBound.diagPoly d).leadingCoeff.natAbs < p) :
    (Nmat p K d).trace ≤ ((dedekindPsi n * (TraceBound.diagPoly d).natDegree : ℕ) : ℝ) := by
  classical
  obtain ⟨hD0, hDdeg⟩ := SquareDiag.diagPoly_map_of_lt hn d K p hlc
  set S := Finset.univ.filter fun x : ↥(ssPlaces p 1 K) => Nmat p K d x x ≠ 0 with hSdef
  have hmaps : ∀ x ∈ S, jv x ∈ ((TraceBound.diagPoly d).map (Int.castRingHom K)).roots.toFinset := by
    intro x hx
    have hne : Nmat p K d x x ≠ 0 := (Finset.mem_filter.1 hx).2
    have hpos : 0 < (fibrePoly d.Φ (jv x)).rootMultiplicity (jv x) := by
      have : ((fibrePoly d.Φ (jv x)).rootMultiplicity (jv x) : ℝ) ≠ 0 := hne
      exact Nat.pos_of_ne_zero (by exact_mod_cast this)
    have hroot := (rootMultiplicity_pos (fibrePoly_ne_zero d _)).1 hpos
    refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hD0).2 ?_)
    show ((TraceBound.diagPoly d).map (Int.castRingHom K)).eval (jv x) = 0
    rw [TraceBound.diagPoly_eval]
    rw [IsRoot, fibrePoly, eval_map] at hroot
    convert hroot using 2
    all_goals first
      | rfl
      | (refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_; simp [jv])
  have hinj : Set.InjOn (fun x : ↥(ssPlaces p 1 K) => jv x) S :=
    fun x _ y _ h => Subtype.ext (TraceBound.ss_evalAt_injOn hp5 x.2 y.2 h)
  have hS : S.card ≤ (TraceBound.diagPoly d).natDegree :=
    calc S.card ≤ ((TraceBound.diagPoly d).map (Int.castRingHom K)).roots.toFinset.card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ ((TraceBound.diagPoly d).map (Int.castRingHom K)).roots.card := Multiset.toFinset_card_le _
      _ ≤ ((TraceBound.diagPoly d).map (Int.castRingHom K)).natDegree := Polynomial.card_roots' _
      _ = (TraceBound.diagPoly d).natDegree := hDdeg
  have htr : (Nmat p K d).trace = ∑ x ∈ S, Nmat p K d x x := by
    rw [hSdef, Finset.sum_filter_ne_zero]
    rfl
  rw [htr]
  calc ∑ x ∈ S, Nmat p K d x x ≤ ∑ _x ∈ S, (dedekindPsi n : ℝ) := Finset.sum_le_sum fun x _ => nmat_diag_le d x
    _ = S.card * (dedekindPsi n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (TraceBound.diagPoly d).natDegree * (dedekindPsi n : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)
    _ = ((dedekindPsi n * (TraceBound.diagPoly d).natDegree : ℕ) : ℝ) := by push_cast; ring

end Places

/-! ## Two primes at once on the networks -/

section Networks

open RH.PastExtremal.HeckeMatrix RH.PastExtremal.SupersingularSerre RH.PastExtremal.EntryMult

/-- The supersingular step at `ℓ` on the network at the `j`-th level for `L` (`level L j`, the least prime
`≥ j + L + 5`). -/
def ssStep (L ℓ : ℕ) [NeZero ℓ] (j : ℕ) : Matrix (vert L j) (vert L j) ℝ :=
  ssCnt (level L j) (fld L j) ℓ (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (fld L j) 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (fld L j) 1 ℓ)

/-- **The step at `ℓ` is the transpose of the root-multiplicity matrix `N_ℓ`** (`EntryMult.entry_eq_rootMult`). -/
theorem step_eq (L ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (j : ℕ) (hℓ : ℓ ≠ level L j) :
    ssStep L ℓ j = (Nmat (level L j) (fld L j) (pd ℓ)).transpose := by
  ext i k
  show (ssHeckeMatrixC (level L j) (fld L j) 1 ℓ _ _ k i : ℝ) =
    ((fibrePoly (pd ℓ).Φ (jv i)).rootMultiplicity (jv k) : ℝ)
  exact_mod_cast entry_eq_rootMult (level_prime L j) (vring L j) (vring_spec L j) hℓ
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (fld L j) 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (fld L j) 1 ℓ) (pd ℓ) i k

theorem card_vert_tendsto (L : ℕ) : Tendsto (fun j => (Fintype.card (vert L j) : ℝ)) atTop atTop := by
  have hlev : Tendsto (level L) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans ((Nat.le_add_right j L).trans (Nat.le_add_right _ 5)) (le_level L j))
      tendsto_id
  refine tendsto_atTop_mono (fun j => card_ssPlaces_ge (le_trans (by omega) (le_level L j)) (fld L j)) ?_
  have : Tendsto (fun j => ((level L j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hlev
  have h0 := (tendsto_atTop_add_const_right atTop (-1 : ℝ) this).atTop_div_const (by norm_num : (0 : ℝ) < 12)
  refine h0.congr fun j => ?_
  ring

/-- **The two-prime product is `N_{q^a r^b}`**: on the network at level `p > q, r`, `c_a(T_q) c_b(T_r) = N_{q^a r^b}ᵀ`. -/
theorem cycMat_mul_eq (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) (L : ℕ) (a b j : ℕ) (hp5 : 5 ≤ level L j)
    (hqp : (q : ℕ) ≠ level L j) (hrp : (r : ℕ) ≠ level L j) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    haveI : NeZero ((q : ℕ) ^ a * (r : ℕ) ^ b) := ⟨mul_ne_zero (pow_ne_zero _ q.2.ne_zero) (pow_ne_zero _ r.2.ne_zero)⟩
    cycMat ((q : ℕ) : ℝ) (ssStep L q j) a * cycMat ((r : ℕ) : ℝ) (ssStep L r j) b =
      (Nmat (level L j) (fld L j) (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).transpose := by
  haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  haveI : Fact (r : ℕ).Prime := ⟨r.2⟩
  haveI : NeZero ((q : ℕ) ^ a) := ⟨pow_ne_zero _ q.2.ne_zero⟩
  haveI : NeZero ((r : ℕ) ^ b) := ⟨pow_ne_zero _ r.2.ne_zero⟩
  haveI : NeZero ((q : ℕ) ^ a * (r : ℕ) ^ b) := ⟨mul_ne_zero (pow_ne_zero _ q.2.ne_zero) (pow_ne_zero _ r.2.ne_zero)⟩
  have hcop : Nat.Coprime ((q : ℕ) ^ a) ((r : ℕ) ^ b) := Nat.Coprime.pow a b ((Nat.coprime_primes q.2 r.2).2 hqr)
  rw [step_eq L q j hqp, step_eq L r j hrp, cycMat_transpose, cycMat_transpose,
    ← nmat_eq_cycMat (K := fld L j) hp5 q.2 hqp a, ← nmat_eq_cycMat (K := fld L j) hp5 r.2 hrp b,
    ← Matrix.transpose_mul,
    nmat_mul (K := fld L j) hp5 hcop (pd ((q : ℕ) ^ a)) (pd ((r : ℕ) ^ b)) (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))
      (fun x y hy => ss_roots_pow q.2 hqp a (jv_mem x) hy)]

/-- **Serre's law for two primes at once**: for primes `q ≠ r`, on the supersingular networks at the levels for `q r`,
`(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]`. The cyclic matrices `c_a(T_q) = T_{q^a} − T_{q^{a−2}}` are the thesis's
`V_{q^a}` (`BrandtVEdgeTrace.vHeckeMatrix`), so this is the content of its `ss_fixedPair_limit` at `q ≠ r`, with the
normalization `1/h`. -/
theorem pairTrace (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) (a b : ℕ) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    Tendsto (fun j => (Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ *
        (cycMat ((q : ℕ) : ℝ) (ssStep ((q : ℕ) * r) q j) a * cycMat ((r : ℕ) : ℝ) (ssStep ((q : ℕ) * r) r j) b).trace)
      atTop (𝓝 (if a = 0 ∧ b = 0 then 1 else 0)) := by
  haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
  haveI : NeZero ((q : ℕ) ^ a * (r : ℕ) ^ b) := ⟨mul_ne_zero (pow_ne_zero _ q.2.ne_zero) (pow_ne_zero _ r.2.ne_zero)⟩
  set L := (q : ℕ) * r with hL
  have hq2 := q.2.two_le
  have hr2 := r.2.two_le
  have hLq : (q : ℕ) ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hLr : (r : ℕ) ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have hlev : Tendsto (level L) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans ((Nat.le_add_right j L).trans (Nat.le_add_right _ 5)) (le_level L j))
      tendsto_id
  have hcard := card_vert_tendsto L
  have htr : ∀ j, (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a * cycMat ((r : ℕ) : ℝ) (ssStep L r j) b).trace =
      (Nmat (level L j) (fld L j) (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).trace := fun j => by
    have hj := le_level L j
    rw [cycMat_mul_eq q r hqr L a b j (by omega) (by omega) (by omega), Matrix.trace_transpose]
  split_ifs with hab
  · obtain ⟨rfl, rfl⟩ := hab
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcard.eventually_gt_atTop 0] with j hj
    have hp5 : 5 ≤ level L j := le_trans (by omega) (le_level L j)
    rw [htr j, nmat_congr (p := level L j) (K := fld L j) (show (q : ℕ) ^ 0 * (r : ℕ) ^ 0 = 1 by simp) _ (pd 1),
      nmat_one (K := fld L j) hp5, Matrix.trace_one]
    show (1 : ℝ) = (Fintype.card (vert L j) : ℝ)⁻¹ * (Fintype.card (vert L j) : ℝ)
    rw [inv_mul_cancel₀ hj.ne']
  · have h1 : 1 ≤ (q : ℕ) ^ a := Nat.one_le_pow _ _ (by omega)
    have h1' : 1 ≤ (r : ℕ) ^ b := Nat.one_le_pow _ _ (by omega)
    have hn2 : 2 ≤ (q : ℕ) ^ a * (r : ℕ) ^ b := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
        have h2 : 2 ≤ (r : ℕ) ^ b := le_trans hr2 (Nat.le_self_pow hb _)
        exact le_trans (by norm_num) (Nat.mul_le_mul h1 h2)
      · have h2 : 2 ≤ (q : ℕ) ^ a := le_trans hq2 (Nat.le_self_pow ha _)
        exact le_trans (by norm_num) (Nat.mul_le_mul h2 h1')
    have hup : Tendsto (fun j => ((dedekindPsi ((q : ℕ) ^ a * (r : ℕ) ^ b) *
        (TraceBound.diagPoly (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).natDegree : ℕ) : ℝ) *
          (Fintype.card (vert L j) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (hcard.inv_tendsto_atTop).const_mul ((dedekindPsi ((q : ℕ) ^ a * (r : ℕ) ^ b) *
        (TraceBound.diagPoly (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).natDegree : ℕ) : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with j
      rw [htr j]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (trace_nmat_nonneg _)
    · filter_upwards [hlev.eventually_gt_atTop
        ((TraceBound.diagPoly (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).leadingCoeff.natAbs)] with j hj
      rw [htr j]
      have hp5 : 5 ≤ level L j := le_trans (by omega) (le_level L j)
      calc (Fintype.card (vert L j) : ℝ)⁻¹ * (Nmat (level L j) (fld L j) (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).trace
          = (Nmat (level L j) (fld L j) (pd ((q : ℕ) ^ a * (r : ℕ) ^ b))).trace * (Fintype.card (vert L j) : ℝ)⁻¹ :=
            mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (trace_nmat_le (K := fld L j) hp5 hn2 _ hj) (inv_nonneg.2 (Nat.cast_nonneg _))

end Networks

end RH.SerreLaw

#print axioms RH.SerreLaw.resultant_coprime
#print axioms RH.SerreLaw.ss_roots_pow
#print axioms RH.SerreLaw.nmat_mul
#print axioms RH.SerreLaw.trace_nmat_le
#print axioms RH.SerreLaw.cycMat_mul_eq
#print axioms RH.SerreLaw.pairTrace
