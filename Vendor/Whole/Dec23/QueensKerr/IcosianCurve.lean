import Vendor.Whole.Dec23.QueensKerr.IcosianLevels
import Vendor.Nov19.RamanujanFromWeil
import Vendor.P2M.Theorems.Thm_WeilConjectures_weil_conjectures_curves

/-!
# The door: Ramanujan at every icosian level from the Riemann hypothesis of a curve over `𝔽₉`

The bound of Ramanujan for the Hecke operator at `3` on the icosian levels (`IcoLevel.family`) is `PairWithin 9` on the
family's Satake exponents, the predicate `RH.BoundGivesHeat.rh_iff_pairsWithin` puts on ζ's zeros. The exponents at `3` are
the Frobenius eigenvalues of a curve over the residue field `𝔽₉`, so the bound is the Riemann hypothesis for that curve. This
file plugs the tree's proof of it, `WeilConjectures.weil_conjectures_curves`, into the Eichler–Shimura door
`RH.FLTRamanujan.ramanujan_of_eichlerShimura_weil`.

* **Weil as a polynomial for Frobenius** (`exists_weilPoly`): every smooth projective geometrically irreducible curve over a
  finite field `k` has a numerator `Q` of its zeta function (`IsLPoly`: `Z(t)(1 − t)(1 − |k|t) = Q(t)`). The reverse of
  `Q` is monic, and every complex root of it has norm `√|k|`.
* **The door** (`IcoLevel.ramanujan_of_curve`): at every level, take a curve over a field of nine elements, and an abelian
  group with endomorphisms `σ` (Frobenius, onto) and `T` (the Hecke operator at `3`). Three inputs then give the level's bound
  of Ramanujan:
  - the reverse of the curve's zeta numerator kills `σ` (`hfrob`: `σ` is the curve's Frobenius);
  - `σ² − Tσ + 9 = 0` (`hES`: Eichler–Shimura at `3`);
  - every integer polynomial that kills `T` kills the family's counts on the mass-zero vectors (`htransfer`: the level's
    classes carried into the group).
* **The gap from the curve** (`IcoLevel.gap_of_curve`): under the same inputs, every matter eigenvalue is `6 cos θ` and stays
  `4` below the vacuum's touch.

On the proof path: the named input of `IcoLevel.gap` replaced by Weil's theorem, which is proved, and Eichler–Shimura at `3`
for a Shimura curve over `ℚ(√5)` with the transfer of the level's classes, which are open.
-/

set_option autoImplicit false

namespace RH.QueensKerr

open AlgebraicGeometry CategoryTheory Polynomial WeilConjectures YangMills RH.TouchStep
open scoped Matrix

/-- **`Q` is the numerator of the zeta function of the curve `f` over `k`**: `Z(t)(1 − t)(1 − |k| t) = Q(t)`. -/
def IsLPoly (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] {Cv : Scheme.{0}}
    (f : Cv ⟶ Spec (.of k)) (Q : ℤ[X]) : Prop :=
  zetaFunction p f * ((((1 - X : ℤ[X]).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) *
    (((1 - C ((Nat.card k : ℤ) ^ 1) * X : ℤ[X]).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ)) =
    ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ)

/-- **Weil, as a polynomial for Frobenius**: a smooth projective geometrically irreducible curve over a finite field `k` has a
numerator `Q` of its zeta function whose reverse is monic with every complex root of norm `√|k|`. -/
theorem exists_weilPoly (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (Cv : Scheme.{0})
    (f : Cv ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f] (hproj : IsProjectiveOver k f) :
    ∃ Q : ℤ[X], IsLPoly p f Q ∧ Q.reverse.Monic ∧
      ∀ z : ℂ, (Q.reverse.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt (Nat.card k) := by
  obtain ⟨P, α, hz, hP0, hP2, hfac, -, -, hnorm⟩ := weil_conjectures_curves p k Cv f hproj
  obtain ⟨hprod, -⟩ := hfac 1 le_rfl (by norm_num)
  have h0 : (P 1).coeff 0 = 1 := by
    have h := congrArg (Polynomial.eval 0) hprod
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_multiset_prod, Multiset.map_map] at h
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow] at h
    have h' : ((P 1).coeff 0 : ℂ) = 1 := by simpa using h
    exact_mod_cast h'
  refine ⟨P 1, ?_, ?_, ?_⟩
  · have he : (Finset.range (2 * 1 + 1)).filter Even = {0, 2} := by decide
    have ho : (Finset.range (2 * 1 + 1)).filter Odd = {1} := by decide
    rw [he, ho, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton, hP0, hP2] at hz
    exact hz
  · rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by rw [h0]; norm_num), h0]
  · intro z hz0
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hz0
    have hz : z ≠ 0 := by
      rintro rfl
      rw [Polynomial.eval₂_at_zero, coeff_zero_reverse] at hz0
      have hQ : P 1 ≠ 0 := fun h => by simp [h] at h0
      exact (leadingCoeff_ne_zero.2 hQ) (by simpa using hz0)
    have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
    have h1 : eval₂ (Int.castRingHom ℂ) (⅟ z⁻¹) (P 1).reverse = 0 := by rw [invOf_eq_inv, inv_inv]; exact hz0
    have h2 := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z⁻¹ (P 1)).1 h1
    rw [← Polynomial.eval_map, hprod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at h2
    obtain ⟨a, ha, hae⟩ := h2
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hae
    have haz : a = z := (mul_inv_eq_one₀ hz).1 (by linear_combination -hae)
    rw [← haz, hnorm 1 le_rfl (by norm_num) a ha, Real.sqrt_eq_rpow, Nat.cast_one]

theorem prime_three_fact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

attribute [local instance] prime_three_fact

/-- **The door: the bound of Ramanujan at every icosian level from a curve over `𝔽₉`.** Take a level `L`, a smooth projective
geometrically irreducible curve `f` over a field `k` of nine elements, and an abelian group `G` with `σ` onto and `T`. If
the reverse of the curve's zeta numerator kills `σ` (`hfrob`), `σ² − Tσ + 9 = 0` (`hES`), and every integer polynomial that
kills `T` kills the level's counts on the mass-zero vectors (`htransfer`), the level satisfies the bound of Ramanujan.
Weil's half, that the reverse's roots have norm `3`, is `exists_weilPoly`. -/
theorem IcoLevel.ramanujan_of_curve {R : Type} [CommRing R] [Finite R] (L : IcoLevel R)
    (k : Type) [Field k] [Finite k] [CharP k 3] (hk : Nat.card k = 9) (Cv : Scheme.{0}) (f : Cv ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f] (hproj : IsProjectiveOver k f)
    {G : Type} [AddCommGroup G] (σ T : Module.End ℤ G) (hσ : Function.Surjective σ)
    (hfrob : ∀ Q : ℤ[X], IsLPoly 3 f Q → ∀ x, aeval σ Q.reverse x = 0)
    (hES : ∀ x, σ (σ x) - T (σ x) + 9 • x = 0)
    (htransfer : ∀ P : ℤ[X], (∀ x, aeval T P x = 0) → ∀ u : L.steps.Cls → ℝ, ∑ i, L.family.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (L.family.count i j : ℝ)) (P.map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    L.family.Ramanujan := by
  obtain ⟨Q, hQ, hmon, hroots⟩ := exists_weilPoly 3 k Cv f hproj
  exact RH.FLTRamanujan.ramanujan_of_eichlerShimura_weil_vendored L.family Q.reverse hmon
    (by rw [IcoLevel.family_q]; norm_num) (fun z hz => by rw [hroots z hz, hk]; rfl) σ T hσ (fun x => hES x)
    (hfrob Q hQ) htransfer

/-- **The gap from the curve**: under the inputs of `IcoLevel.ramanujan_of_curve`, every matter eigenvalue of the operator at
`3` at the level is `6 cos θ` at a real angle and stays `(√9 − 1)² = 4` below the vacuum's touch. -/
theorem IcoLevel.gap_of_curve {R : Type} [CommRing R] [Finite R] (L : IcoLevel R)
    (k : Type) [Field k] [Finite k] [CharP k 3] (hk : Nat.card k = 9) (Cv : Scheme.{0}) (f : Cv ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f] (hproj : IsProjectiveOver k f)
    {G : Type} [AddCommGroup G] (σ T : Module.End ℤ G) (hσ : Function.Surjective σ)
    (hfrob : ∀ Q : ℤ[X], IsLPoly 3 f Q → ∀ x, aeval σ Q.reverse x = 0)
    (hES : ∀ x, σ (σ x) - T (σ x) + 9 • x = 0)
    (htransfer : ∀ P : ℤ[X], (∀ x, aeval T P x = 0) → ∀ u : L.steps.Cls → ℝ, ∑ i, L.family.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (L.family.count i j : ℝ)) (P.map (Int.castRingHom ℝ)) *ᵥ u = 0)
    {v : L.steps.Cls → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (L.family.count i j : ℝ) * v j = lam * v i)
    (hperp : ∑ i, L.family.mass i * v i = 0) (hne : v ≠ 0) :
    (∃ θ : ℝ, lam = 6 * Real.cos θ) ∧
      2 * √(L.family.q : ℝ) * (Real.cosh (touch ((L.family.q : ℝ) + 1)) - 1) ≤
        2 * √(L.family.q : ℝ) * Real.cosh (touch ((L.family.q : ℝ) + 1)) - |lam| ∧
      2 * √(L.family.q : ℝ) * (Real.cosh (touch ((L.family.q : ℝ) + 1)) - 1) = 4 :=
  L.gap (L.ramanujan_of_curve k hk Cv f hproj σ T hσ hfrob hES htransfer) hv hperp hne

end RH.QueensKerr
