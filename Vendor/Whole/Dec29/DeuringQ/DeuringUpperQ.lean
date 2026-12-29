import Vendor.Whole.Dec29.DeuringQ.Lattice

/-!
# Deuring's upper bound over `𝔽_{pᵏ}` for every trace prime to `p`

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`, step 3 (upper half); plan:
`dag/plans/2026-12-29_towershape_deuringq_found.md`.

For every prime `p ≥ 5`, every finite field `F` of characteristic `p` with `q` elements, and every `t` with `t² < 4q` and
`p ∤ t`, the short Weierstrass models over `F` with trace of Frobenius `t` number at most `(q − 1)/2 · H(4q − t²)`
(**`deuringUpperF`**). At `F = 𝔽_{pᵏ}` (`GaloisField p k`, with the instances of `RH.TowerCancellation.towerSum`) this is
**`deuringUpperQ`**, in the shape of the hypothesis `hU` of the assembly (`RH.TowerShape.curve_side`, `exact_of_mass`):
`modelsQ p k t` is the same term as `RH.TowerShape.models p k t`.

The proof is the `𝔽_p` proof of `RH.DeuringCount` with `ZMod p` replaced by `F` and the `p`-power Frobenius by the
`q`-power one: FLT's Deuring lifting of `π_q + n` at one fixed place of `Ω` over `W(𝔽̄_p)` (`exists_liftAtF`), the
comparison and Frobenius descent to `F` (`cls_eq_of_liftIsoF`), the multiplier, which is `n` modulo the maximal ideal
(`multiplierMemMaximalF`), so one multiplier serves every class of a trace prime to `p` (no swap is needed), the reduced
form of the lattice and `formAut ≤ #Aut_F` (`formAut_le_card_autF`). The embedding `F → 𝔽̄_p` is `IsAlgClosed.lift`; the
statement does not depend on it.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open RH.WeilES
open RH.DeuringCount (kbar)

namespace RH.DeuringQ

/-- **Deuring's upper bound over every finite field of characteristic `p ≥ 5`, at the traces prime to `p`.** -/
theorem deuringUpperF {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] : DeuringUpperF p F := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let ι : F →ₐ[ZMod p] kbar p := IsAlgClosed.lift
  letI : Algebra F (kbar p) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower (ZMod p) F (kbar p) := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  haveI : Algebra.IsAlgebraic F (kbar p) := Algebra.IsAlgebraic.tower_top (K := ZMod p) F
  exact deuringUpperF_of_deuringInjectionF p F h5 (deuringInjectionF p F h5)

/-- The models `(A, B) ∈ 𝔽_{pᵏ}²`, `4A³ + 27B² ≠ 0`, with trace `t`, with the instances of
`RH.TowerCancellation.towerSum` (`Fintype.ofFinite`, `Classical.decEq`): the same term as `RH.TowerShape.models p k t`. -/
def modelsQ (p k : ℕ) [Fact p.Prime] (t : ℤ) : Finset (GaloisField p k × GaloisField p k) :=
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p k) := Classical.decEq _
  modelsWithTraceF (GaloisField p k) t

/-- **Deuring's upper bound over `𝔽_{pᵏ}`** at the traces prime to `p`. -/
def DeuringUpperQ (p k : ℕ) [Fact p.Prime] : Prop :=
  ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ k →
    ((modelsQ p k t).card : ℚ) ≤ ((p : ℚ) ^ k - 1) / 2 * hurwitzH (4 * ((p ^ k : ℕ) : ℤ) - t ^ 2).toNat

/-- **Deuring's upper bound over `𝔽_{pᵏ}`, proved**: for every prime `p ≥ 5`, `k ≥ 1` and every `t` with `p ∤ t`,
`t² < 4pᵏ`, at most `(pᵏ − 1)/2 · H(4pᵏ − t²)` models over `𝔽_{pᵏ}` have trace `t`. -/
theorem deuringUpperQ {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) {k : ℕ} (hk : k ≠ 0) : DeuringUpperQ p k := by
  intro t hpt ht
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p k) := Classical.decEq _
  have hq : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk]
  have hqZ : (Fintype.card (GaloisField p k) : ℤ) = (p : ℤ) ^ k := by rw [hq]; push_cast; ring
  have hqQ : (Fintype.card (GaloisField p k) : ℚ) = (p : ℚ) ^ k := by rw [hq]; push_cast; ring
  have h := deuringUpperF h5 (GaloisField p k) t (by rw [hqZ]; exact ht) hpt
  have e1 : 4 * (Fintype.card (GaloisField p k) : ℤ) - t ^ 2 = 4 * ((p ^ k : ℕ) : ℤ) - t ^ 2 := by rw [hq]
  rw [hqQ, e1] at h
  exact h

end RH.DeuringQ
