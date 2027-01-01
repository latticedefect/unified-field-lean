import Vendor.Whole.Dec31.RootTriangle.FirstWave
import Vendor.Whole.Dec23.DeuringBridge.CMSplit
import Vendor.Whole.Dec23.DeuringBridge.EpochSupersingular
import Vendor.Whole.Dec27.PastExtremal.HeckeMatrix

/-!
# Which curve the one node is, at `5`, `7` and `13`

Tom, 2026-12-31: "Prove them", the node's symmetries left open in `FirstWave.lean`.

At a silent level the network has one node (`one_node_tfae`), and its weight is `1/w` with `w` half the number of turns of its curve, so
`1/w = (p − 1)/12` asks for `6`, `4`, `2` turns at `5`, `7`, `13` (`mass_check`). Here the node itself:

* **`node_five`**: at `5` the node is `j = 0`, the curve `y² = x³ + 1`, which carries the third turn `(x, y) ↦ (ζx, y)`, `ζ² + ζ + 1 = 0`
  (`RH.OggShtuka.exists_flux_rho`); with `−1` that is the sixfold symmetry.
* **`node_seven`**: at `7` the node is `j = 1728`, the curve `y² = x³ − x`, which carries the quarter turn `(x, y) ↦ (−x, iy)`
  (`RH.OggShtuka.exists_sch_iota`): the fourfold symmetry.
* **`node_thirteen`**: at `13` the node is neither `j = 0` nor `j = 1728`: both curves are ordinary there (`13 ≡ 1` mod `3` and mod `4`), so
  the node is a curve with no turn beyond `−1`.

**Used by name.** Deuring's criteria of `Dec23/DeuringBridge`: `fluxE_supersingular`, `schCurve_supersingular` (inert), `fluxE_ordinary`,
`schCurve_ordinary` (split), `noTorsion_of_j_eq`; `RH.PastExtremal.HeckeMatrix.exists_ssPlace` and `TraceBound.ss_evalAt_injOn`.

**What it teaches.** The three silent levels above `3` are the three kinds of point of the `j`-line: the corner with the sixfold turn, the corner
with the fourfold turn, and a plain point. `5` is inert for `ℚ(√−3)` and split for `ℚ(i)`, `7` the other way round, `13` split for both.

**Not here.** That the turn groups have exactly `6`, `4`, `2` elements (Mathlib has no automorphism group of a curve to count). The node's `j` at
`13` is `5` (computed: `y² = x³ + x + 4` has `j ≡ 5` and Hasse coefficient `2b² + 7a³ ≡ 0 mod 13`); not in Lean. The levels `2` and `3`, where
the curve `j = 0 = 1728` has `24` and `12` turns.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace RH.RootTriangle

open AlgebraicCurve ModularCurve RH.OggShtuka

/-- **The weights match the turns**: `2/6`, `2/4`, `2/2` are `(p − 1)/12` at `5`, `7`, `13`. -/
theorem mass_check : (2 : ℚ) / 6 = (5 - 1) / 12 ∧ (2 : ℚ) / 4 = (7 - 1) / 12 ∧ (2 : ℚ) / 2 = (13 - 1) / 12 := by norm_num

theorem j_of {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] {c : K} (h : W.c₄ ^ 3 = c * W.Δ) : W.j = c := by
  have hΔ : W.Δ ≠ 0 := by rw [← WeierstrassCurve.coe_Δ']; exact W.Δ'.ne_zero
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', h, mul_comm c, ← mul_assoc,
    inv_mul_cancel₀ hΔ, one_mul]

theorem flux_j {K : Type} [Field K] [(fluxE K).IsElliptic] : (fluxE K).j = 0 :=
  (fluxE K).j_eq_zero (by simp only [fluxE, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring)

theorem sch_j {K : Type} [Field K] [(schCurve K).IsElliptic] : (schCurve K).j = 1728 :=
  j_of _ (by simp [schCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num)

section

variable (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K]

/-- The `j` of a node. -/
abbrev jOf {p : ℕ} (x : ↥(ssPlaces p 1 K)) : K := x.1.evalAt (jGeomGen K 1)

theorem the_node {p : ℕ} [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) (h1 : Nat.card ↥(ssPlaces p 1 K) = 1) {a : K}
    (ha : a ∈ ssJSet p K) (x : ↥(ssPlaces p 1 K)) : jOf K x = a := by
  obtain ⟨x₀, hx₀⟩ := RH.PastExtremal.HeckeMatrix.exists_ssPlace hp5 ha
  haveI := (Nat.card_eq_one_iff_unique.1 h1).1
  rw [Subsingleton.elim x x₀]
  exact hx₀

/-- **At `5` the one node is `j = 0`, the curve `y² = x³ + 1` with its third turn.** -/
theorem node_five [Fact (Nat.Prime 5)] [CharP K 5] [Algebra (ZMod 5) K] [Algebra.IsAlgebraic (ZMod 5) K] :
    Nat.card ↥(ssPlaces 5 1 K) = 1 ∧ (∀ x : ↥(ssPlaces 5 1 K), jOf K x = 0) ∧
      ∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧ ∃ ρ : (fluxE K).toAffine.Point ≃+ (fluxE K).toAffine.Point,
        ∀ (x y : K) (h : (fluxE K).toAffine.Nonsingular x y),
          ∃ h' : (fluxE K).toAffine.Nonsingular (ζ * x) y, ρ (.some x y h) = .some _ _ h' := by
  have h1 : Nat.card ↥(ssPlaces 5 1 K) = 1 := ((one_node_tfae 5 K).out 0 4).2 (by decide)
  haveI : (fluxE K).IsElliptic := fluxE_isElliptic (p := 5) (by norm_num) (by norm_num)
  have h0 : (0 : K) ∈ ssJSet 5 K := fun W _ hj =>
    noTorsion_of_j_eq W (fluxE K) (hj.trans flux_j.symm) (fluxE_supersingular (p := 5) (by norm_num) (by norm_num))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) two_pos
  have h2 : (2 : K) ≠ 0 := fun h => by
    have := (CharP.cast_eq_zero_iff K 5 2).1 (by exact_mod_cast h)
    norm_num at this
  set ζ : K := (w - 1) / 2
  have hζ' : ζ ^ 2 + ζ + 1 = 0 := by
    simp only [ζ]; field_simp; linear_combination hw
  exact ⟨h1, the_node K (by norm_num) h1 h0, ζ, hζ', exists_flux_rho ζ hζ'⟩

/-- **At `7` the one node is `j = 1728`, the curve `y² = x³ − x` with its quarter turn.** -/
theorem node_seven [Fact (Nat.Prime 7)] [CharP K 7] [Algebra (ZMod 7) K] [Algebra.IsAlgebraic (ZMod 7) K] :
    Nat.card ↥(ssPlaces 7 1 K) = 1 ∧ (∀ x : ↥(ssPlaces 7 1 K), jOf K x = 1728) ∧
      ∃ i : K, i ^ 2 = -1 ∧ ∃ ι : (schCurve K).toAffine.Point ≃+ (schCurve K).toAffine.Point,
        ∀ (x y : K) (h : (schCurve K).toAffine.Nonsingular x y),
          ∃ h' : (schCurve K).toAffine.Nonsingular (-x) (i * y), ι (.some x y h) = .some _ _ h' := by
  have h1 : Nat.card ↥(ssPlaces 7 1 K) = 1 := ((one_node_tfae 7 K).out 0 4).2 (by decide)
  haveI : (schCurve K).IsElliptic := schCurve_isElliptic (p := 7) (by norm_num)
  have h0 : (1728 : K) ∈ ssJSet 7 K := fun W _ hj =>
    noTorsion_of_j_eq W (schCurve K) (hj.trans sch_j.symm) (schCurve_supersingular (p := 7) (by norm_num))
  obtain ⟨i, hi'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  exact ⟨h1, the_node K (by norm_num) h1 h0, i, hi', exists_sch_iota i hi'⟩

/-- **At `13` the one node is a plain point**: its `j` is neither `0` nor `1728`, since both corners are ordinary at `13`. -/
theorem node_thirteen [Fact (Nat.Prime 13)] [CharP K 13] [Algebra (ZMod 13) K] :
    Nat.card ↥(ssPlaces 13 1 K) = 1 ∧ ∀ x : ↥(ssPlaces 13 1 K), jOf K x ≠ 0 ∧ jOf K x ≠ 1728 := by
  refine ⟨((one_node_tfae 13 K).out 0 4).2 (by decide), fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · haveI : (fluxE K).IsElliptic := fluxE_isElliptic (p := 13) (by norm_num) (by norm_num)
    have hx : jOf K x ∈ ssJSet 13 K := x.2.2.2
    rw [h] at hx
    obtain ⟨T, hT0, hT⟩ := fluxE_ordinary (p := 13) (by norm_num) K
    exact hT0 (hx (fluxE K) flux_j T hT)
  · haveI : (schCurve K).IsElliptic := schCurve_isElliptic (p := 13) (by norm_num)
    have hx : jOf K x ∈ ssJSet 13 K := x.2.2.2
    rw [h] at hx
    obtain ⟨T, hT0, hT⟩ := schCurve_ordinary (p := 13) (by norm_num) K
    exact hT0 (hx (schCurve K) sch_j T hT)

end

end RH.RootTriangle
