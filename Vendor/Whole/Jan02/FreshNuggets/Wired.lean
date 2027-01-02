import Vendor.Whole.Jan02.FreshNuggets.Small
import Vendor.Whole.Jan02.FreshNuggets.Clock
import Vendor.Whole.Jan02.FreshNuggets.FanoTwo
import Vendor.Whole.Jan01.HoleNetwork.Network
import Vendor.Whole.Jan01.PlaneSeven.Seven

/-!
# The nuggets wired in: the clocks and the ergoregion at every prime level, and the seven colours drawn straight

Tom, 2027-01-02: "do they do anything or just sitting there", "Wire them in".

**At every prime level.** `RH.HoleNetwork.holes_every_level` gives, at every prime `p` and every prime `ℓ ≠ p`, the network of the
supersingular places with the `ℓ`-isogenies (counts `ssHeckeMatrixC`, rows `ℓ + 1`) and `λ² ≤ 4ℓ` for every wave other than the
photon's, from `RH.FltInputs.ramanujan_every_level` with no hypothesis.
* **`clocks_every_level`**: the Kuramoto–Sakaguchi clocks on that network beat as one at `−(ℓ + 1)K sin α`, and every wave falls back at
  `K cos α (ℓ + 1 − λ)`, at least `K cos α (√ℓ − 1)²`: the slowest return of the clocks is Ramanujan's gap, the gap of
  `RH.ThesisCh9.tower_gap`, at every level. (`Clock.clock_decay` had `λ ≤ 2√q` as a hypothesis; here it is a theorem.)
* **`ergo_every_level`**: every such wave puts the ergosurface of the hole of `ℓ` at `λ/(2√ℓ)` at or outside its outer horizon
  (`RH.ErgoTemp.ergo_outside_iff_ramanujan`): the matter sits in the ergoregion at every level, where `Small.matter_in_ergoregion` had
  it at 167 and `ℓ = 2`.

**The seven colours.** `RH.PlaneSeven.corners_are_fano` relabels the seven colours of the plane so that the corner triples
`{c + 1, c + 2, c + 4}` become the tree's Fano lines.
* **`corners_not_straight`**: no seven points of the real projective plane, one for each colour, are collinear exactly on the corner
  triples (`fano_iff_two` with `2 ≠ 0` in ℝ). **`corners_straight_mod_two`**: over any field with `2 = 0` they can be.
  So the corners of the Hadwiger–Nelson colouring form the Fano plane combinatorially, and that plane has no straight drawing in the
  plane the colouring lives in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FreshNuggets

open Real Finset Matrix ModularCurve YangMills

theorem sq_le_four_mul {lam q : ℝ} (hq : 0 ≤ q) (h : lam ^ 2 ≤ 4 * q) : lam ≤ 2 * √q := by
  have h1 : |lam| ≤ √(4 * q) := Real.abs_le_sqrt h
  rw [show (4 : ℝ) * q = 2 ^ 2 * q by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
  exact (le_abs_self lam).trans h1

/-- **The clocks at every prime level fall back at Ramanujan's gap.** -/
theorem clocks_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) (K α : ℝ) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ θ₀ t i, HasDerivAt (fun t => θ₀ - ((ℓ : ℝ) + 1) * K * sin α * t)
        (kuramoto K α (fun i j => (F.count i j : ℝ)) (fun _ => θ₀ - ((ℓ : ℝ) + 1) * K * sin α * t) i) t) ∧
      (∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam c : ℝ), u ≠ 0 →
        (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) → lam ≠ (ℓ : ℝ) + 1 →
          (∀ i, HasDerivAt (fun s => kuramoto K α (fun i j => (F.count i j : ℝ)) (fun j => c + s * u j) i)
            (-(K * cos α * ((ℓ : ℝ) + 1 - lam) * u i)) 0) ∧
          (√(ℓ : ℝ) - 1) ^ 2 ≤ (ℓ : ℝ) + 1 - lam) := by
  obtain ⟨F, hq, hc, -, -, -, -, hmode, -⟩ := RH.HoleNetwork.holes_every_level p hp A hA ℓ hℓp hαc hβc
  have hqr : (F.q : ℝ) = (ℓ : ℝ) := by exact_mod_cast hq
  have hward : ∀ i, ∑ j, (F.count i j : ℝ) = (ℓ : ℝ) + 1 := fun i => by
    rw [← hqr]; exact_mod_cast F.ward i
  have hl : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  refine ⟨F, hq, hc, fun θ₀ t i => clock_sync K α (ℓ : ℝ) θ₀ _ hward t i, fun u lam c hu he hne => ?_⟩
  have hw : (fun i j => (F.count i j : ℝ)) *ᵥ u = lam • u := by
    funext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; exact he i
  have hsq := (hmode u lam hu he hne).1
  refine ⟨fun i => (clock_decay K α c (ℓ : ℝ) lam _ hward u hw i).1, ?_⟩
  have h2 := sq_le_four_mul hl hsq
  have hs := sq_sqrt hl
  nlinarith

/-- **The matter sits in the ergoregion at every prime level**: every wave of the `ℓ`-isogeny network other than the photon's puts
the ergosurface of the hole of `ℓ` at `λ/(2√ℓ)` at or outside its outer horizon. -/
theorem ergo_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ), u ≠ 0 →
        (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) → lam ≠ (ℓ : ℝ) + 1 →
          (((ℓ : ℝ) + 1) / 4) ^ 2 - (√(ℓ : ℝ) / 2) ^ 2 * (lam / (2 * √(ℓ : ℝ))) ^ 2 ≥
            (((ℓ : ℝ) + 1) / 4) ^ 2 - (√(ℓ : ℝ) / 2) ^ 2) := by
  obtain ⟨F, hq, hc, -, -, -, -, hmode, -⟩ := RH.HoleNetwork.holes_every_level p hp A hA ℓ hℓp hαc hβc
  have hl : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast ℓ.2.pos
  exact ⟨F, hq, hc, fun u lam hu he hne =>
    (RH.ErgoTemp.ergo_outside_iff_ramanujan hl lam).2 (hmode u lam hu he hne).1⟩

/-! ## The seven colours have no straight drawing in the real plane -/

/-- The corner triples of the first hand, as a predicate on three colours. -/
def IsCorner (a b d : ZMod 7) : Prop := ∃ c, ({a, b, d} : Finset (ZMod 7)) = RH.PlaneSeven.squares c

instance (a b d : ZMod 7) : Decidable (IsCorner a b d) := by unfold IsCorner; infer_instance

/-- The relabelling of `corners_are_fano` carries the corner triples to the xor lines. -/
theorem corner_iff_line : ∀ a b d : ZMod 7, a ≠ b → b ≠ d → a ≠ d →
    (IsCorner a b d ↔ IsLine (RH.PlaneSeven.relabel a) (RH.PlaneSeven.relabel b) (RH.PlaneSeven.relabel d)) := by
  decide

/-- **No straight drawing of the seven colours in the real plane**: no seven vectors of ℝ³, one for each colour, are dependent
exactly on the corner triples. -/
theorem corners_not_straight : ¬ ∃ v : ZMod 7 → Fin 3 → ℝ, ∀ a b d : ZMod 7, a ≠ b → b ≠ d → a ≠ d →
    (det3 (v a) (v b) (v d) = 0 ↔ IsCorner a b d) := by
  rintro ⟨v, hv⟩
  obtain ⟨hbij, -, -, -⟩ := RH.PlaneSeven.corners_are_fano
  set e := Equiv.ofBijective _ hbij
  have hw : Realises (fun i => v (e.symm i)) := by
    intro i j k a b c
    have a' : e.symm i ≠ e.symm j := fun h => a (e.symm.injective h)
    have b' : e.symm j ≠ e.symm k := fun h => b (e.symm.injective h)
    have c' : e.symm i ≠ e.symm k := fun h => c (e.symm.injective h)
    rw [hv _ _ _ a' b' c', corner_iff_line _ _ _ a' b' c']
    have hi : RH.PlaneSeven.relabel (e.symm i) = i := e.apply_symm_apply i
    have hj : RH.PlaneSeven.relabel (e.symm j) = j := e.apply_symm_apply j
    have hk : RH.PlaneSeven.relabel (e.symm k) = k := e.apply_symm_apply k
    rw [hi, hj, hk]
  have h2 : (2 : ℝ) = 0 := (fano_iff_two.1 ⟨_, hw⟩)
  norm_num at h2

/-- **Over a field with `2 = 0` the seven colours can be drawn straight.** -/
theorem corners_straight_mod_two {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    ∃ v : ZMod 7 → Fin 3 → K, ∀ a b d : ZMod 7, a ≠ b → b ≠ d → a ≠ d → (det3 (v a) (v b) (v d) = 0 ↔ IsCorner a b d) := by
  obtain ⟨w, hw⟩ := labels_realise h2
  refine ⟨fun a => w (RH.PlaneSeven.relabel a), fun a b d hab hbd had => ?_⟩
  obtain ⟨hbij, -, -, -⟩ := RH.PlaneSeven.corners_are_fano
  rw [hw _ _ _ (fun h => hab (hbij.1 h)) (fun h => hbd (hbij.1 h)) (fun h => had (hbij.1 h)), corner_iff_line a b d hab hbd had]

end RH.FreshNuggets

end
