import Vendor.Whole.Dec27.PastExtremal.TraceBound
import Vendor.Whole.Dec18.TurokCmHartnollMp.KroneckerVanishing

/-!
# The diagonal of the modular polynomial has degree `2p`

Tom, 2026-12-29: "we have the modular".

The fixed points of the Hecke correspondence `T_p` on the `j`-line are the roots of `Φ_p(X, X)`. Kronecker's proof of
the class number relation `Σ_{t² < 4p} H(4p − t²) = 2p` reads the left side as the sum of the multiplicities of these
roots, and the right side as the degree.

* `diagPoly_map_zmod`: mod `p`, the diagonal is `−(X^p − X)²`. This is Kronecker's congruence
  `Φ_p(X, Y) ≡ (Y^p − X)(Y − X^p)` (`RH.KroneckerVanishing.kroneckerCongruence`) put on the diagonal;
* **`natDegree_diagPoly`**: `deg Φ_p(X, X) = 2p` over `ℤ`. Its leading coefficient is `±1`
  (`ModularPolynomialData.isUnit_leadingCoeff_diag`, through `RH.PastExtremal.TraceBound.diagPoly_map_ne_zero`), so the
  degree survives reduction mod `p`;
* **`card_roots_diagPoly`**: over every algebraically closed field, `Φ_p(X, X)` has `2p` roots
  with multiplicity.
-/

set_option autoImplicit false

noncomputable section

open Polynomial ModularCurve RH.PastExtremal.TraceBound

namespace RH.DeuringCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Mod `p` the diagonal of `Φ_p` is `−(X^p − X)²`.** -/
theorem diagPoly_map_zmod (data : ModularPolynomialData p) :
    (diagPoly data).map (Int.castRingHom (ZMod p)) = -((X ^ p - X) ^ 2) := by
  have hK := RH.KroneckerVanishing.kroneckerCongruence data
  unfold KroneckerCongruence at hK
  have e : (diagPoly data).map (Int.castRingHom (ZMod p)) =
      (reduceModBivar p data.Φ).eval₂ (RingHom.id (Polynomial (ZMod p))) X := by
    rw [diagPoly, reduceModBivar, coe_mapRingHom, eval₂_map, ← coe_mapRingHom, hom_eval₂]
    simp
  rw [e, hK]
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, RingHom.id_apply]
  ring

/-- **`deg Φ_p(X, X) = 2p`.** -/
theorem natDegree_diagPoly (data : ModularPolynomialData p) : (diagPoly data).natDegree = 2 * p := by
  have h := (diagPoly_map_ne_zero hp.out data (ZMod p)).2
  rw [← h, diagPoly_map_zmod, natDegree_neg, natDegree_pow]
  have hp1 : 1 < p := hp.out.one_lt
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hp1), natDegree_X_pow]

/-- **`Φ_p(X, X)` has `2p` roots with multiplicity** over every algebraically closed field. -/
theorem card_roots_diagPoly (data : ModularPolynomialData p) (L : Type*) [Field L] [IsAlgClosed L] :
    Multiset.card ((diagPoly data).map (Int.castRingHom L)).roots = 2 * p := by
  have h := diagPoly_map_ne_zero hp.out data L
  rw [IsAlgClosed.card_roots_eq_natDegree, h.2, natDegree_diagPoly]

end RH.DeuringCount
