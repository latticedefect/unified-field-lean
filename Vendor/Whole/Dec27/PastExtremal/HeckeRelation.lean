import Vendor.Whole.Dec27.PastExtremal.SquareDiag
import Vendor.Whole.Dec27.PastExtremal.HeckeCoset
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_dvd_resultant_of_mul
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_prime_pow

/-!
# The Hecke relation for the modular polynomials

Tom, 2026-12-27: "Build them" (the Hecke relation).

For a prime `ℓ` and `m ≥ 1`, with `R_m(X, Y) = Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y))` (the FLT body's
`ModularPolynomialData.dvd_resultant_of_mul` shape):

  **`resultant_eq`**: `R_m = Φ_{ℓ^{m+1}} · Φ_{ℓ^{m−1}}^c` in `ℤ[X][Y]`, `c = ℓ + 1` for `m = 1` and `c = ℓ` for `m ≥ 2`.

This is `T_ℓ T_{ℓ^m} = T_{ℓ^{m+1}} + ℓ T_{ℓ^{m−1}}` on the roots. The proof:

* the FLT body gives `Φ_{ℓ^{m+1}} ∣ R_m` (`dvd_resultant_of_mul`);
* at `X = j(q)`, sent to `K((q))` by `q ↦ q^{ℓ^{m+1}}` (`K` the `ℓ^{m+1}`-th cyclotomic field), every `Φ_k(j, Y)`, `k ∣ ℓ^{m+1}`,
  splits over the cosets (`ModularCurve.minpoly_jqN_map_eq_prod_slots`, `roots_fib`), and so does `R_m(j, Y)`, as the
  product of `Φ_{ℓ^m}(z, Y)` over the roots `z` of `Φ_ℓ(j, Z)` (`fib_resultant`, by `resultant_eq_prod_eval`);
* every root of `R_m(j, Y)` is a coset of level `ℓ^{m+1}` or of level `ℓ^{m−1}` (`HeckeCoset.compose`);
* `Φ_k(j, Y)` is irreducible over `ℚ(j)` (the minimal polynomial of `j(q^k)`, `minpoly_jqN_eq`), so the quotient
  `R_m / Φ_{ℓ^{m+1}}` is a power of `Φ_{ℓ^{m−1}}` (`pow_of_dvd`), and the degrees give the exponent.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open ModularCurve Polynomial IntermediateField
open P2MW.S_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag_of_not_isSquare.ModularCurve.W1 (TS TS_injective
  iota_jq cycUnit cycUnit_spec qTwist_TS qExpand_TS TS_congr)

namespace RH.PastExtremal.HeckeRelation

open RH.PastExtremal.HeckeCoset

/-! ## Fibres through a ring map -/

theorem map_evalAtJGen (Φ : Polynomial (Polynomial ℤ)) {S : Type*} [Field S] (φ : ℚ⟮jq⟯ →+* S) :
    (Φ.map evalAtJGen).map φ = fibrePoly Φ (φ jGen) := by
  rw [Polynomial.map_map, fibrePoly]
  congr 1
  refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  simp [evalAtJGen]

theorem toAdjoin_map {k : ℕ} [NeZero k] (data : ModularPolynomialData k) {S : Type*} [Field S] (φ : ℚ⟮jq⟯ →+* S) :
    data.toAdjoin.map φ = fibrePoly data.Φ (φ jGen) :=
  map_evalAtJGen data.Φ φ

theorem fibrePoly_map {S T : Type*} [Field S] [Field T] (Φ : Polynomial (Polynomial ℤ)) (z : S) (ψ : S →+* T) :
    (fibrePoly Φ z).map ψ = fibrePoly Φ (ψ z) := by
  rw [fibrePoly, fibrePoly, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  simp

theorem fibrePoly_monic {S : Type*} [Field S] {k : ℕ} [NeZero k] (data : ModularPolynomialData k) (z : S) :
    (fibrePoly data.Φ z).Monic ∧ (fibrePoly data.Φ z).natDegree = dedekindPsi k := by
  refine ⟨data.monic.map _, ?_⟩
  rw [fibrePoly, data.monic.natDegree_map, data.natDegree_eq]

/-! ## The cosets as roots -/

/-- **`Φ_k(j, Y)` over the cosets, after any ring map of `K((q))`.** -/
theorem roots_fib {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ} [NeZero k] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) k)
    (data : ModularPolynomialData k) (ψ : LaurentSeries K →+* LaurentSeries K) :
    fibrePoly data.Φ (ψ (TS K k 1)) = ∏ a ∈ k.divisors,
      ∏ b ∈ (Finset.range (k / a)).filter (fun b => Nat.gcd (Nat.gcd a b) (k / a) = 1),
        (X - C (ψ (if h : a = 0 then 0 else letI : NeZero a := ⟨h⟩;
          qExpand K (a * a) (qTwist (ζ ^ (b * a)) (coeffEmb K jq))))) := by
  have hall : ∀ d : ℕ, d ∣ k → ∀ [NeZero d],
      Module.finrank (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
          (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
            ({jqN d} : Set (LaurentSeries ℚ))) = dedekindPsi d ∧
        modularFunctionField d = modularFunctionFieldFull d :=
    fun d _ _ => ⟨finrank_adjoin_jqN_eq_dedekindPsi d, modularFunctionField_eq_full d⟩
  have hslot := minpoly_jqN_map_eq_prod_slots k ζ hζ hall
  rw [data.minpoly_jqN_eq (phiIrreducible_all k data)] at hslot
  have h := congrArg (Polynomial.map ψ) hslot
  rw [Polynomial.map_map, toAdjoin_map] at h
  have hJ : (ψ.comp (((coeffEmb K).comp (qExpand ℚ k)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))) jGen = ψ (TS K k 1) := by
    simp only [RingHom.comp_apply]
    rw [← iota_jq k]
    rfl
  rw [hJ] at h
  rw [h]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

theorem eval_prod_prod_eq_zero_iff {L : Type*} [Field L] {s : Finset ℕ} {t : ℕ → Finset ℕ} {f : ℕ → ℕ → L} (y : L) :
    (∏ a ∈ s, ∏ b ∈ t a, (X - C (f a b))).eval y = 0 ↔ ∃ a ∈ s, ∃ b ∈ t a, y = f a b := by
  simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem splits_prod_prod {L : Type*} [Field L] {s : Finset ℕ} {t : ℕ → Finset ℕ} {f : ℕ → ℕ → L} :
    (∏ a ∈ s, ∏ b ∈ t a, (X - C (f a b))).Splits :=
  Splits.prod fun a _ => Splits.prod fun b _ => Splits.X_sub_C _

/-- The coset value at `(a, b)`, `a ≠ 0`. -/
theorem slot_eq {K : Type*} [Field K] [Algebra ℚ K] (ζ : Kˣ) {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    (if h : a = 0 then 0 else letI : NeZero a := ⟨h⟩; qExpand K (a * a) (qTwist (ζ ^ (b * a)) (coeffEmb K jq))) =
      (haveI : NeZero a := ⟨ha⟩; TS K (a * a) (ζ ^ (b * a))) := by
  rw [dif_neg ha]
  rfl

/-! ## The resultant at `j(q)` -/

/-- **The resultant's fibre is the product of the fibres over the roots.** -/
theorem fib_resultant {L : Type*} [Field L] [Infinite L] {ℓ M : ℕ} [NeZero ℓ] [NeZero M]
    (dℓ : ModularPolynomialData ℓ) (dM : ModularPolynomialData M) (J : L) (hsp : (fibrePoly dℓ.Φ J).Splits) :
    fibrePoly ((dℓ.Φ.map (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))).resultant
        (dM.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ)))) (Polynomial.C Polynomial.X))) J =
      ((fibrePoly dℓ.Φ J).roots.map (fun z => fibrePoly dM.Φ z)).prod := by
  set B := Polynomial (Polynomial ℤ)
  set f : Polynomial B := dℓ.Φ.map (Polynomial.C : Polynomial ℤ →+* B)
  set g : Polynomial B := dM.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom B)) (Polynomial.C Polynomial.X)
  apply Polynomial.funext
  intro y
  set ψ : B →+* L := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom L) J) y
  have hlhs : (fibrePoly (f.resultant g) J).eval y = ψ (f.resultant g) := by
    rw [fibrePoly, eval_map]
    rfl
  have hf : f.map ψ = fibrePoly dℓ.Φ J := by
    rw [Polynomial.map_map, fibrePoly]
    congr 1
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    show ψ (Polynomial.C Polynomial.X) = _
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
  have hg : g.map ψ = dM.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom L)) (Polynomial.C y) := by
    rw [← Polynomial.coe_mapRingHom, Polynomial.hom_eval₂]
    congr 1
    · refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
      simp
    · rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
      congr 1
      exact Polynomial.eval₂_X _ _
  have hdeg : f.natDegree = (fibrePoly dℓ.Φ J).natDegree := by
    rw [(fibrePoly_monic dℓ J).2, Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective), dℓ.natDegree_eq]
  rw [hlhs, ← resultant_map_map, hf, hg, hdeg, resultant_eq_prod_eval _ _ _ (by rw [← hg]; exact natDegree_map_le) hsp,
    (fibrePoly_monic dℓ J).1.leadingCoeff, one_pow, one_mul, eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp, fibrePoly, eval_map]
  rw [← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂, Polynomial.coe_evalRingHom, eval_C]
  congr 1
  refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
  simp

/-! ## Irreducibility -/

theorem toAdjoin_irreducible {k : ℕ} [NeZero k] (data : ModularPolynomialData k) : Irreducible data.toAdjoin := by
  have hmin := data.minpoly_jqN_eq (phiIrreducible_all k data)
  have hint : IsIntegral ℚ⟮jq⟯ (jqN k) := by
    rw [← minpoly.ne_zero_iff, hmin]
    exact data.toAdjoin_monic.ne_zero
  rw [← hmin]
  exact minpoly.irreducible hint

/-- **A common root with an irreducible fibre forces divisibility.** -/
theorem dvd_of_root {L : Type*} [Field L] (σ : ℚ⟮jq⟯ →+* L) {P G : Polynomial ℚ⟮jq⟯} (hP : Irreducible P) (hPm : P.Monic)
    {w : L} (hPw : (P.map σ).eval w = 0) (hGw : (G.map σ).eval w = 0) : P ∣ G := by
  letI := σ.toAlgebra
  have h1 : Polynomial.aeval w P = 0 := by rw [Polynomial.aeval_def, ← eval_map]; exact hPw
  have h2 : Polynomial.aeval w G = 0 := by rw [Polynomial.aeval_def, ← eval_map]; exact hGw
  rw [minpoly.eq_of_irreducible_of_monic hP h1 hPm]
  exact minpoly.dvd ℚ⟮jq⟯ w h2

/-- **A monic divisor all of whose roots are roots of one irreducible `P` is a power of `P`.** -/
theorem pow_of_dvd {L : Type*} [Field L] (σ : ℚ⟮jq⟯ →+* L) {P Q : Polynomial ℚ⟮jq⟯} (hP : Irreducible P) (hPm : P.Monic)
    (hQs : (Q.map σ).Splits) (hQ0 : Q ≠ 0)
    (hroot : ∀ w : L, (Q.map σ).eval w = 0 → (P.map σ).eval w = 0) :
    ∀ G : Polynomial ℚ⟮jq⟯, G.Monic → G ∣ Q → ∃ e : ℕ, G = P ^ e := by
  intro G
  induction hn : G.natDegree using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    intro hGm hGQ
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨0, by rw [pow_zero]; exact eq_one_of_monic_natDegree_zero hGm (hn ▸ h0)⟩
    · have hGs : (G.map σ).Splits := Splits.of_dvd hQs (Polynomial.map_ne_zero hQ0) (Polynomial.map_dvd σ hGQ)
      have hdeg : (G.map σ).degree ≠ 0 := by
        rw [degree_map, degree_eq_natDegree hGm.ne_zero, hn]
        exact_mod_cast hpos.ne'
      obtain ⟨w, hw⟩ := hGs.exists_eval_eq_zero hdeg
      have hQw : (Q.map σ).eval w = 0 := by
        obtain ⟨H, hH⟩ := hGQ
        rw [hH, Polynomial.map_mul, eval_mul, hw, zero_mul]
      have hPG : P ∣ G := dvd_of_root σ hP hPm (hroot w hQw) hw
      obtain ⟨G₁, hG₁⟩ := hPG
      have hG₁m : G₁.Monic := by
        rw [hG₁] at hGm
        exact hPm.of_mul_monic_left hGm
      have hdP : 0 < P.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hP)
      have hlt : G₁.natDegree < n := by
        rw [← hn, hG₁, hPm.natDegree_mul hG₁m]
        omega
      obtain ⟨e, he⟩ := ih _ hlt G₁ rfl hG₁m (dvd_trans ⟨P, by rw [hG₁]; ring⟩ hGQ)
      exact ⟨e + 1, by rw [hG₁, he, pow_succ']⟩

/-! ## Units and roots of unity -/

theorem pow_eq_of_modEq {K : Type*} [Field K] {ζ : Kˣ} {N : ℕ} (hζ : IsPrimitiveRoot (ζ : K) N) {s t : ℕ}
    (h : s ≡ t [MOD N]) : ζ ^ s = ζ ^ t := by
  have hu : IsPrimitiveRoot ζ N := IsPrimitiveRoot.coe_units_iff.1 hζ
  rw [pow_eq_pow_iff_modEq, ← hu.eq_orderOf]
  exact h

theorem prim_pow {K : Type*} [Field K] {ζ : Kˣ} {N p : ℕ} (hζ : IsPrimitiveRoot (ζ : K) N) (hp : p ≠ 0)
    (hpN : p ∣ N) : IsPrimitiveRoot ((ζ ^ p : Kˣ) : K) (N / p) := by
  rw [Units.val_pow_eq_pow_val]
  exact hζ.pow_of_dvd hp hpN

theorem phi_congr {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (h : N₁ = N₂) (d₁ : ModularPolynomialData N₁)
    (d₂ : ModularPolynomialData N₂) : d₁.Φ = d₂.Φ := by
  subst h
  rw [ModularPolynomialData.eq_all N₁ d₁ d₂]

/-! ## Every root of the resultant is a coset of level `ℓ^{m+1}` or `ℓ^{m−1}` -/

/-- **The roots of the resultant's fibre at `j(q)`.** With `J = j(q^{ℓ^{m+1}})` in `K((q))`: `Φ_ℓ(J, Z)` splits, so does
each `Φ_{ℓ^m}(z, Y)` over its roots `z`, and every root of one of these is a root of `Φ_{ℓ^{m+1}}(J, Y)` or of
`Φ_{ℓ^{m−1}}(J, Y)`. -/
theorem root_class {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 1 ≤ m) [NeZero ℓ] [NeZero (ℓ ^ m)] [NeZero (ℓ ^ (m + 1))]
    [NeZero (ℓ ^ (m - 1))] (dℓ : ModularPolynomialData ℓ) (dM : ModularPolynomialData (ℓ ^ m))
    (dN : ModularPolynomialData (ℓ ^ (m + 1))) (dD : ModularPolynomialData (ℓ ^ (m - 1))) :
    (fibrePoly dℓ.Φ (TS (CyclotomicField (ℓ ^ (m + 1)) ℚ) (ℓ ^ (m + 1)) 1)).Splits ∧
    (∀ z ∈ (fibrePoly dℓ.Φ (TS (CyclotomicField (ℓ ^ (m + 1)) ℚ) (ℓ ^ (m + 1)) 1)).roots,
      (fibrePoly dM.Φ z).Splits ∧ ∀ y, (fibrePoly dM.Φ z).eval y = 0 →
        (fibrePoly dN.Φ (TS (CyclotomicField (ℓ ^ (m + 1)) ℚ) (ℓ ^ (m + 1)) 1)).eval y = 0 ∨
        (fibrePoly dD.Φ (TS (CyclotomicField (ℓ ^ (m + 1)) ℚ) (ℓ ^ (m + 1)) 1)).eval y = 0) := by
  set N := ℓ ^ (m + 1) with hN
  set M := ℓ ^ m with hM
  set D := ℓ ^ (m - 1) with hD
  set K := CyclotomicField N ℚ
  set ζ : Kˣ := cycUnit N
  have hζ : IsPrimitiveRoot (ζ : K) N := cycUnit_spec N
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hNM : M * ℓ = N := by rw [hM, hN, pow_succ]
  have hNl : ℓ * M = N := by rw [mul_comm, hNM]
  have hND : ℓ * ℓ * D = N := by
    rw [hD, hN, show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  have hζℓ : IsPrimitiveRoot ((ζ ^ M : Kˣ) : K) ℓ := by
    have := prim_pow hζ (pow_ne_zero m hℓ0) ⟨ℓ, hNM.symm⟩
    have hd : N / M = ℓ := by rw [← hNM, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (pow_ne_zero m hℓ0))]
    rwa [hd] at this
  have hζM : IsPrimitiveRoot ((ζ ^ ℓ : Kˣ) : K) M := by
    have := prim_pow hζ hℓ0 ⟨M, hNl.symm⟩
    have hd : N / ℓ = M := by rw [← hNl, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ0)]
    rwa [hd] at this
  have hζD : IsPrimitiveRoot ((ζ ^ (ℓ * ℓ) : Kˣ) : K) D := by
    have := prim_pow hζ (mul_ne_zero hℓ0 hℓ0) ⟨D, hND.symm⟩
    have hd : N / (ℓ * ℓ) = D := by rw [← hND, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero hℓ0 hℓ0))]
    rwa [hd] at this
  haveI : NeZero (ℓ * ℓ) := ⟨mul_ne_zero hℓ0 hℓ0⟩
  -- the three fibres at `J`
  have hJℓ : qExpand K M (TS K ℓ 1) = TS K N 1 := by rw [qExpand_TS]; exact TS_congr hNM 1
  have hJD : qExpand K (ℓ * ℓ) (TS K D 1) = TS K N 1 := by rw [qExpand_TS]; exact TS_congr hND 1
  have hfℓ := roots_fib (ζ ^ M) hζℓ dℓ (qExpand K M)
  rw [hJℓ] at hfℓ
  have hfN := roots_fib ζ hζ dN (RingHom.id _)
  rw [RingHom.id_apply] at hfN
  have hfD := roots_fib (ζ ^ (ℓ * ℓ)) hζD dD (qExpand K (ℓ * ℓ))
  rw [hJD] at hfD
  refine ⟨hfℓ ▸ splits_prod_prod, fun z hz => ?_⟩
  -- the root `z` is a level-`ℓ` coset
  have hz0 : (fibrePoly dℓ.Φ (TS K N 1)).eval z = 0 :=
    (Polynomial.mem_roots (fibrePoly_monic dℓ _).1.ne_zero).1 hz
  rw [hfℓ, eval_prod_prod_eq_zero_iff] at hz0
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hz0
  have ha₁0 : a₁ ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors ha₁)
  haveI : NeZero a₁ := ⟨ha₁0⟩
  rw [slot_eq _ ha₁0]
  set v : Kˣ := ζ ^ (b₁ * a₁)
  set θ : LaurentSeries K →+* LaurentSeries K := (qExpand K (a₁ * a₁)).comp (qTwist v)
  have hθ : θ (TS K M 1) = qExpand K M (TS K (a₁ * a₁) ((ζ ^ M) ^ (b₁ * a₁))) := by
    simp only [θ, RingHom.comp_apply]
    rw [qTwist_TS, qExpand_TS, qExpand_TS, mul_one, zpow_natCast]
    rw [TS_congr (mul_comm (a₁ * a₁) M)]
    congr 1
    simp only [v, ← pow_mul]
    ring_nf
  rw [← hθ]
  have hfM := roots_fib (ζ ^ ℓ) hζM dM θ
  refine ⟨hfM ▸ splits_prod_prod, fun y hy => ?_⟩
  rw [hfM, eval_prod_prod_eq_zero_iff] at hy
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hy
  have ha₂0 : a₂ ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors ha₂)
  haveI : NeZero a₂ := ⟨ha₂0⟩
  rw [slot_eq _ ha₂0]
  have hy : θ (TS K (a₂ * a₂) ((ζ ^ ℓ) ^ (b₂ * a₂))) =
      TS K (a₁ * a₁ * (a₂ * a₂)) (ζ ^ (b₁ * a₁ * (a₂ * a₂) + ℓ * (b₂ * a₂))) := by
    simp only [θ, RingHom.comp_apply]
    rw [qTwist_TS, qExpand_TS, zpow_natCast]
    congr 1
    simp only [v, ← pow_mul, ← pow_add]
  rw [hy]
  have hc₁ : IsCoset ℓ a₁ b₁ := ⟨ha₁, hb₁⟩
  have hc₂ : IsCoset M a₂ b₂ := ⟨ha₂, hb₂⟩
  rcases compose hℓ hm hc₁ hc₂ with ⟨a, b, ⟨ha, hb⟩, haa, hmod⟩ | ⟨a, b, ⟨ha, hb⟩, haa, hmod⟩
  · left
    rw [hfN, eval_prod_prod_eq_zero_iff]
    refine ⟨a, ha, b, hb, ?_⟩
    have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors ha)
    haveI : NeZero a := ⟨ha0⟩
    rw [RingHom.id_apply, slot_eq _ ha0, TS_congr haa.symm, pow_eq_of_modEq hζ hmod.symm]
  · right
    rw [hfD, eval_prod_prod_eq_zero_iff]
    refine ⟨a, ha, b, hb, ?_⟩
    have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors ha)
    haveI : NeZero a := ⟨ha0⟩
    rw [slot_eq _ ha0, qExpand_TS, ← pow_mul, TS_congr haa.symm, pow_eq_of_modEq hζ hmod.symm]

/-! ## The relation -/

theorem psi_rel {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 1 ≤ m) :
    (if m = 1 then ℓ + 1 else ℓ) * dedekindPsi (ℓ ^ (m - 1)) + dedekindPsi (ℓ ^ (m + 1)) =
        (ℓ + 1) * dedekindPsi (ℓ ^ m) ∧
      dedekindPsi (ℓ ^ (m + 1)) > (if m = 1 then ℓ + 1 else ℓ) * dedekindPsi (ℓ ^ (m - 1)) ∧
      0 < dedekindPsi (ℓ ^ (m - 1)) := by
  have h2 := hℓ.two_le
  rw [dedekindPsi_prime_pow ℓ (m + 1) hℓ (by omega), dedekindPsi_prime_pow ℓ m hℓ (by omega)]
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    simp only [if_true, Nat.sub_self, pow_zero, ModularCurve.dedekindPsi_one]
    have e1 : ℓ ^ (1 + 1) = ℓ * ℓ := by ring
    have e2 : ℓ ^ (1 + 1 - 1) = ℓ := by norm_num
    rw [e1, e2]
    refine ⟨by ring, by nlinarith, by norm_num⟩
  · rw [if_neg (by omega), dedekindPsi_prime_pow ℓ (m - 1) hℓ (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have e1 : k + 2 + 1 = k + 3 := rfl
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, show k + 2 + 1 - 1 = k + 2 by omega,
      show k + 2 - 1 = k + 1 by omega]
    have hs : 0 < ℓ ^ k := pow_pos (by omega) k
    refine ⟨by ring, ?_, by positivity⟩
    have : ℓ * (ℓ ^ (k + 1) + ℓ ^ k) < ℓ ^ (k + 2 + 1) + ℓ ^ (k + 2) := by
      rw [show ℓ ^ (k + 2 + 1) = ℓ * ℓ * ℓ * ℓ ^ k by ring, show ℓ ^ (k + 2) = ℓ * ℓ * ℓ ^ k by ring,
        show ℓ ^ (k + 1) = ℓ * ℓ ^ k by ring]
      have hll : 1 < ℓ * ℓ := by nlinarith
      have h1 : ℓ * ℓ ^ k < ℓ * ℓ * ℓ * ℓ ^ k := by
        calc ℓ * ℓ ^ k = 1 * (ℓ * ℓ ^ k) := by ring
          _ < (ℓ * ℓ) * (ℓ * ℓ ^ k) := Nat.mul_lt_mul_of_pos_right hll (by positivity)
          _ = ℓ * ℓ * ℓ * ℓ ^ k := by ring
      nlinarith [h1]
    exact this

/-- **The Hecke relation for the modular polynomials**: `Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y)) = Φ_{ℓ^{m+1}} Φ_{ℓ^{m−1}}^c`,
`c = ℓ + 1` for `m = 1` and `ℓ` for `m ≥ 2`. -/
theorem resultant_eq {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 1 ≤ m) [NeZero ℓ] [NeZero (ℓ ^ m)] [NeZero (ℓ ^ (m + 1))]
    [NeZero (ℓ ^ (m - 1))] (dℓ : ModularPolynomialData ℓ) (dM : ModularPolynomialData (ℓ ^ m))
    (dN : ModularPolynomialData (ℓ ^ (m + 1))) (dD : ModularPolynomialData (ℓ ^ (m - 1))) :
    (dℓ.Φ.map (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))).resultant
        (dM.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ)))) (Polynomial.C Polynomial.X)) =
      dN.Φ * dD.Φ ^ (if m = 1 then ℓ + 1 else ℓ) := by
  obtain ⟨hrel, hgt, hDpos⟩ := psi_rel hℓ hm
  set N := ℓ ^ (m + 1) with hN
  set K := CyclotomicField N ℚ
  set J : LaurentSeries K := TS K N 1
  set R := (dℓ.Φ.map (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))).resultant
    (dM.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ)))) (Polynomial.C Polynomial.X))
  set c := if m = 1 then ℓ + 1 else ℓ
  obtain ⟨hsℓ, hcls⟩ := root_class hℓ hm dℓ dM dN dD
  haveI : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  haveI : Infinite (LaurentSeries K) :=
    Infinite.of_injective (algebraMap K (LaurentSeries K)) (algebraMap K (LaurentSeries K)).injective
  set σ : ℚ⟮jq⟯ →+* LaurentSeries K := ((coeffEmb K).comp (qExpand ℚ N)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ))
  have hσJ : σ jGen = J := by
    show (coeffEmb K) ((qExpand ℚ N) ((algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) jGen)) = TS K N 1
    exact iota_jq N
  set R' := R.map evalAtJGen with hR'def
  have hR'σ : R'.map σ = fibrePoly R J := by rw [map_evalAtJGen, hσJ]
  have hRprod := fib_resultant dℓ dM J hsℓ
  -- the fibre of the resultant: monic, split, of degree `(ℓ + 1) ψ(ℓ^m)`
  have hRm : (fibrePoly R J).Monic := by
    rw [hRprod]
    exact monic_multiset_prod_of_monic _ _ fun z _ => (fibrePoly_monic dM z).1
  have hcard : (fibrePoly dℓ.Φ J).roots.card = ℓ + 1 := by
    rw [← hsℓ.natDegree_eq_card_roots, (fibrePoly_monic dℓ J).2, ← pow_one ℓ,
      dedekindPsi_prime_pow ℓ 1 hℓ one_ne_zero, pow_one, pow_zero]
  have hRdeg : (fibrePoly R J).natDegree = (ℓ + 1) * dedekindPsi (ℓ ^ m) := by
    rw [hRprod, natDegree_multiset_prod_of_monic _ fun f hf => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hf; exact (fibrePoly_monic dM z).1]
    rw [Multiset.map_map]
    have : (fibrePoly dℓ.Φ J).roots.map (Polynomial.natDegree ∘ fun z => fibrePoly dM.Φ z) =
        (fibrePoly dℓ.Φ J).roots.map fun _ => dedekindPsi (ℓ ^ m) :=
      Multiset.map_congr rfl fun z _ => (fibrePoly_monic dM z).2
    rw [this, Multiset.map_const', Multiset.sum_replicate, hcard, smul_eq_mul]
  have hRs : (fibrePoly R J).Splits := by
    rw [hRprod]
    exact Splits.multisetProd fun f hf => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hf
      exact (hcls z hz).1
  -- `R'` over `ℚ(j)`
  have hσinj : Function.Injective σ := σ.injective
  have hR'm : R'.Monic := by
    have h := hRm
    rw [← hR'σ, Monic, leadingCoeff_map_of_injective hσinj] at h
    exact (hσinj.eq_iff' (map_one σ)).1 h
  have hR'deg : R'.natDegree = (ℓ + 1) * dedekindPsi (ℓ ^ m) := by
    rw [← natDegree_map_eq_of_injective hσinj, hR'σ, hRdeg]
  -- `Φ_{ℓ^{m+1}} ∣ R`
  haveI : NeZero (ℓ * ℓ ^ m) := ⟨mul_ne_zero hℓ.ne_zero (pow_ne_zero _ hℓ.ne_zero)⟩
  obtain ⟨dN'⟩ := nonempty_modularPolynomialData (ℓ * ℓ ^ m)
  have hdvdℤ : dN.Φ ∣ R := by
    rw [phi_congr (show ℓ ^ (m + 1) = ℓ * ℓ ^ m by rw [pow_succ']) dN dN']
    exact ModularPolynomialData.dvd_resultant_of_mul ℓ (ℓ ^ m) dℓ dM dN'
  obtain ⟨Q, hQ⟩ := Polynomial.map_dvd evalAtJGen hdvdℤ
  rw [← hR'def] at hQ
  have hPN : dN.Φ.map evalAtJGen = dN.toAdjoin := rfl
  rw [hPN] at hQ
  have hQm : Q.Monic := dN.toAdjoin_monic.of_mul_monic_left (hQ ▸ hR'm)
  have hQdeg : Q.natDegree + dedekindPsi (ℓ ^ (m + 1)) = (ℓ + 1) * dedekindPsi (ℓ ^ m) := by
    rw [← hR'deg, hQ, dN.toAdjoin_monic.natDegree_mul hQm, ModularPolynomialData.toAdjoin,
      dN.monic.natDegree_map, dN.natDegree_eq]
    ring
  -- `Φ_{ℓ^{m+1}} ∤ Q`
  have hnot : ¬ dN.toAdjoin ∣ Q := by
    intro h
    have hle := Polynomial.natDegree_le_of_dvd h hQm.ne_zero
    rw [ModularPolynomialData.toAdjoin, dN.monic.natDegree_map, dN.natDegree_eq] at hle
    linarith
  -- `Q` is a power of `Φ_{ℓ^{m−1}}`
  have hR's : (R'.map σ).Splits := by rw [hR'σ]; exact hRs
  have hQs : (Q.map σ).Splits :=
    Splits.of_dvd hR's (Polynomial.map_ne_zero hR'm.ne_zero) (Polynomial.map_dvd σ ⟨dN.toAdjoin, by rw [hQ, mul_comm]⟩)
  have hroot : ∀ w, (Q.map σ).eval w = 0 → (dD.toAdjoin.map σ).eval w = 0 := by
    intro w hw
    have hRw : (fibrePoly R J).eval w = 0 := by
      rw [← hR'σ, hQ, Polynomial.map_mul, eval_mul, hw, mul_zero]
    rw [hRprod, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hRw
    obtain ⟨z, hz, hzw⟩ := Multiset.mem_map.1 hRw
    rcases (hcls z hz).2 w hzw with hNw | hDw
    · exfalso
      exact hnot (dvd_of_root σ (toAdjoin_irreducible dN) dN.toAdjoin_monic (by rw [toAdjoin_map, hσJ]; exact hNw) hw)
    · rw [toAdjoin_map, hσJ]; exact hDw
  obtain ⟨e, he⟩ := pow_of_dvd σ (toAdjoin_irreducible dD) dD.toAdjoin_monic hQs hQm.ne_zero hroot Q hQm dvd_rfl
  have hdegD : dD.toAdjoin.natDegree = dedekindPsi (ℓ ^ (m - 1)) := by
    rw [ModularPolynomialData.toAdjoin, dD.monic.natDegree_map, dD.natDegree_eq]
  have hec : e = c := by
    have h1 : Q.natDegree = e * dedekindPsi (ℓ ^ (m - 1)) := by
      rw [he, dD.toAdjoin_monic.natDegree_pow, hdegD]
    have h2 : e * dedekindPsi (ℓ ^ (m - 1)) = c * dedekindPsi (ℓ ^ (m - 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hDpos h2
  rw [hec] at he
  have hR'eq : R' = (dN.Φ * dD.Φ ^ c).map evalAtJGen := by
    rw [Polynomial.map_mul, Polynomial.map_pow, hQ, he]
    rfl
  exact Polynomial.map_injective evalAtJGen
    P2MW.S_ModularCurve_ModularPolynomialData_dvd_resultant_of_mul.P2MKcResPhi.evalAtJGen_injective hR'eq

end RH.PastExtremal.HeckeRelation

#print axioms RH.PastExtremal.HeckeRelation.root_class
#print axioms RH.PastExtremal.HeckeRelation.resultant_eq
