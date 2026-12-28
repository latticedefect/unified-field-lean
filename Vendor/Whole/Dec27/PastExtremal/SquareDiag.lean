import Vendor.Whole.Dec27.PastExtremal.TraceBound
import Vendor.FLT.P2M.Sol.S_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag_of_not_isSquare
import Vendor.FLT.Theorems.Thm_ModularCurve_minpoly_jqN_map_eq_prod_slots
import Vendor.FLT.Theorems.Thm_ModularCurve_finrank_adjoin_jqN_eq_dedekindPsi
import Vendor.FLT.Theorems.Thm_ModularCurve_modularFunctionField_eq_full
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_minpoly_jqN_eq
import Vendor.FLT.Theorems.Thm_ModularCurve_phiIrreducible_all

/-!
# The diagonal of the modular curve at every level, the square levels included

Tom, 2026-12-27: "Build them" (the square levels).

`TraceBound.lean` used that the diagonal `Φ_N(X, X)` keeps its degree mod every `p` when `N` is not a square
(`ModularPolynomialData.isUnit_leadingCoeff_diag`: its leading coefficient is `±1`). At a square `N = ℓ^{2a}` the leading
coefficient is not a unit, but the diagonal is still a nonzero integer polynomial:

* **`diagPoly_ne_zero`**: `Φ_N(X, X) ≠ 0` in `ℤ[X]` for every `N ≥ 2`. Evaluated at `j(q)`, the factorization of
  `Φ_N(j, Y)` over the cosets (`ModularCurve.minpoly_jqN_map_eq_prod_slots`, with `q ↦ q^N` and an `N`-th root of unity
  `ζ`) would make `j(q^N) = j(ζ^{ab} q^{a²})` for one coset `(a, b)`. The two Laurent series begin with `q^{−N}` and
  `ζ^{−ab} q^{−a²}` (the FLT proof's `TS_injective`), so `N = a²` and `ζ^{ab} = 1`, hence `a ∣ b < a`, `b = 0`, and the
  coset condition `gcd(a, b, a) = 1` forces `a = 1`, `N = 1`.
* **`diagPoly_map_of_lt`**: so for every prime `p` above the leading coefficient's size, in every field of characteristic
  `p` the diagonal stays nonzero with its degree.
-/

set_option autoImplicit false

noncomputable section

open ModularCurve Polynomial IntermediateField
open P2MW.S_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag_of_not_isSquare.ModularCurve.W1 (TS TS_injective
  iota_jq cycUnit cycUnit_spec)

namespace RH.PastExtremal.SquareDiag

open RH.PastExtremal.TraceBound (diagPoly)

/-- `Φ_N(t, t)` at `t = j(q)`, through the adjoined generator. -/
theorem toAdjoin_eval_jGen {N : ℕ} [NeZero N] (data : ModularPolynomialData N) :
    data.toAdjoin.eval jGen = evalAtJGen (diagPoly data) := by
  rw [ModularPolynomialData.toAdjoin, eval_map, diagPoly, hom_eval₂, RingHom.comp_id]
  congr 1
  simp [evalAtJGen]

/-- **The diagonal of the modular curve is a nonzero integer polynomial at every level `N ≥ 2`.** -/
theorem diagPoly_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) (data : ModularPolynomialData N) : diagPoly data ≠ 0 := by
  intro h0
  set K := CyclotomicField N ℚ
  have hζ : IsPrimitiveRoot ((cycUnit N : Kˣ) : K) N := cycUnit_spec N
  have hall : ∀ d : ℕ, d ∣ N → ∀ [NeZero d],
      Module.finrank (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
          (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
            ({jqN d} : Set (LaurentSeries ℚ))) = dedekindPsi d ∧
        modularFunctionField d = modularFunctionFieldFull d :=
    fun d _ _ => ⟨finrank_adjoin_jqN_eq_dedekindPsi d, modularFunctionField_eq_full d⟩
  have hslot := minpoly_jqN_map_eq_prod_slots N (cycUnit N) hζ hall
  rw [data.minpoly_jqN_eq (phiIrreducible_all N data)] at hslot
  set σ := ((coeffEmb K).comp (qExpand ℚ N)).comp (algebraMap (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
    (LaurentSeries ℚ)) with hσ
  have hev : (data.toAdjoin.map σ).eval (σ jGen) = 0 := by
    rw [eval_map, eval₂_hom, toAdjoin_eval_jGen, h0, map_zero, map_zero]
  rw [hslot, eval_prod] at hev
  obtain ⟨a, ha, hab⟩ := Finset.prod_eq_zero_iff.1 hev
  rw [eval_prod] at hab
  obtain ⟨b, hb, hbz⟩ := Finset.prod_eq_zero_iff.1 hab
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hbz
  have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors ha)
  haveI : NeZero a := ⟨ha0⟩
  rw [dif_neg ha0] at hbz
  have hJ : σ jGen = TS K N 1 := by
    rw [hσ, RingHom.comp_apply, RingHom.comp_apply]
    exact iota_jq N
  have hs : qExpand K (a * a) (qTwist ((cycUnit N) ^ (b * a)) (coeffEmb K jq)) = TS K (a * a) ((cycUnit N) ^ (b * a)) :=
    rfl
  rw [hJ, hs] at hbz
  obtain ⟨hNa, h1⟩ := TS_injective hbz
  have hNa' : N / a = a := by rw [hNa, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ha0)]
  obtain ⟨hbr, hg⟩ := Finset.mem_filter.1 hb
  rw [Finset.mem_range, hNa'] at hbr
  rw [hNa'] at hg
  have hpow : ((cycUnit N : Kˣ) : K) ^ (b * a) = 1 := by
    have := congrArg (fun u : Kˣ => (u : K)) h1.symm
    simpa using this
  have hdvd : N ∣ b * a := hζ.pow_eq_one_iff_dvd _ |>.1 hpow
  rw [hNa] at hdvd
  have hab' : a ∣ b := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero ha0) hdvd
  have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt hab' hbr
  subst hb0
  rw [Nat.gcd_zero_right, Nat.gcd_self] at hg
  rw [hg] at hNa
  omega

/-- A nonzero integer has no prime divisor above its size. -/
theorem not_dvd_of_natAbs_lt {c : ℤ} (hc : c ≠ 0) {p : ℕ} (hp : c.natAbs < p) : ¬ (p : ℤ) ∣ c := by
  intro h
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hc) (Int.natCast_dvd.1 h)
  omega

/-- **Mod a prime above its leading coefficient the diagonal stays nonzero with its degree**, at every level `N ≥ 2`. -/
theorem diagPoly_map_of_lt {N : ℕ} [NeZero N] (hN : 2 ≤ N) (data : ModularPolynomialData N) (L : Type*) [Field L]
    (p : ℕ) [CharP L p] (hp : (diagPoly data).leadingCoeff.natAbs < p) :
    (diagPoly data).map (Int.castRingHom L) ≠ 0 ∧
      ((diagPoly data).map (Int.castRingHom L)).natDegree = (diagPoly data).natDegree := by
  have hc : (diagPoly data).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (diagPoly_ne_zero hN data)
  have hl : (Int.castRingHom L) (diagPoly data).leadingCoeff ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff L p]
    exact not_dvd_of_natAbs_lt hc hp
  refine ⟨fun h => ?_, natDegree_map_of_leadingCoeff_ne_zero _ hl⟩
  have h2 := leadingCoeff_map_of_leadingCoeff_ne_zero (Int.castRingHom L) hl
  rw [h, leadingCoeff_zero] at h2
  exact hl h2.symm

end RH.PastExtremal.SquareDiag

#print axioms RH.PastExtremal.SquareDiag.diagPoly_ne_zero
#print axioms RH.PastExtremal.SquareDiag.diagPoly_map_of_lt
