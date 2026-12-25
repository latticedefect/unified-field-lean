import Vendor.Whole.Dec25.TorusJoins.CoverQuaternion
import Vendor.Whole.Dec25.EichlerLink.Link
import Vendor.Whole.Dec25.IcosianEveryLevel.IcosianEveryLevel
import Vendor.Whole.Dec24.GravityLaw.CoverPlanck

/-!
# Three Hecke sums at a prime, side by side

The second half of C3 (`dag/plans/2026-12-25_big_picture.md` §5): with the bijection of `CoverQuaternion.lean` between the Hurwitz
quaternions of norm `ℓ` up to units and the `ℓ + 1` covers of degree `ℓ`, the three Hecke sums of the tree at an odd prime `ℓ` are placed
side by side. Only (a) and the split in (b) mention the index set, and the split in (b) holds for any map `cls`. Clause (c) does
not mention `cls`, `ℙ¹(𝔽_ℓ)` or the quaternions: it shares only the number `ℓ + 1`. The `ℓ + 1` covers are **not** matched with the
`ℓ + 1` Brandt neighbours here (found by an independent check, 2026-12-25); that join is still to make.

**Used by name.** `RH.TorusJoins.hurwitz_covers`, `coverPt` (`CoverQuaternion.lean`); `RH.GravityLaw.HoleLattice.wave_coverOp`
(`Vendor/Whole/Dec24/GravityLaw/CoverSum.lean`); `RH.EichlerHurwitz.heckeTr`, `htr` (`Vendor/Whole/Dec25/EichlerHurwitz/HurwitzRep.lean`)
and `RH.EichlerLink.eichler_link_prime` (`Vendor/Whole/Dec25/EichlerLink/Link.lean`); `RH.IcosianEveryLevel.mass_hecke` and
`icosian_every_level` (`Vendor/Whole/Dec25/IcosianEveryLevel/IcosianEveryLevel.lean`, the supersingular Hecke step at `ℓ` on a
`HalfStepFamily` with `F.q = ℓ`, at every prime level); `RH.GravityLaw.HoleLattice.gowdyPt_deg`, `degP`, `degQ`
(`CoverGowdy.lean`); `RH.GravityLaw.CoverPlanck.flow_degree` (`CoverPlanck.lean`).

**New here.**
* **`three_hecke_sums`**: for every odd prime `ℓ` and `n ≥ 1`, with one map `cls` from the quaternions of norm `ℓ` to `ℙ¹(𝔽_ℓ)`:
  (a) the wave's Hecke equation is `Σ_{N x = ℓ} ψ(coverPt ℓ (cls x) z) = 24 λ_ℓ ψ(z)`;
  (b) the level-2 trace `heckeTr n ℓ = Σ_{N x = ℓ} h_n(tr x, ℓ)` splits over the `ℓ + 1` covers,
  `heckeTr n ℓ = Σ_{o ∈ ℙ¹(𝔽_ℓ)} Σ_{cls x = o} h_n(tr x, ℓ)`, and it is `24 Σ_i a_{g_i}(ℓ)` for `invDim n` normalized eigenforms of
  weight `n + 2` on `Γ₀(2)`;
  (c) the supersingular step at `ℓ` sends the mass to `ℓ + 1` times itself: each class has `ℓ + 1` neighbours, counted with mass.
* **`quaternion_planck`** (speculative reading, proved as stated): each Hurwitz quaternion `x` of norm `ℓ` names a cover `(a, b, d)`,
  `ad = ℓ`, of the symmetry torus of every Gowdy space-time, whose shape is `coverPt ℓ (cls x)` of the shape `log ℓ` later; and the
  quantised Gowdy theory on that cover, `(ℓ L, ℓ ħ)`, evolves as the original `(L, ħ)` read `log ℓ` later (`flow_degree` at
  `N = N x`). The `ħ` clause depends on `x` only through its norm and does not involve the cover that `x` names; no action of
  the quaternions (nothing about products) is stated.

**Triviality check.** (a) is `quaternion_cover_sum` with `wave_coverOp`; (b)'s split is the fibre decomposition of a finite sum
over the bijection, and its value is Eichler's link; (c) is `mass_hecke` restated. The content of this file is three existing theorems
side by side, not a new estimate and not one index set for all three. `quaternion_planck` is the conjunction of `gowdyPt_deg` and `flow_degree` along the
bijection; the reading "a quaternion multiplies `ħ` by its norm" is an interpretation, the Lean statement is only that conjunction.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.TorusJoins

open RH.DLadder.Four Finset ModularFormClass UpperHalfPlane

/-- **Three Hecke sums at an odd prime `ℓ`, over one index set.** -/
theorem three_hecke_sums {ℓ : ℕ} [hℓf : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ cls : ℌ → Option (ZMod ℓ),
      (∀ x ∈ S ℓ, ∀ x' ∈ S ℓ, cls x = cls x' ↔ ∃ c : ℌ, nrm c = 1 ∧ x' = c * x) ∧
      (∀ {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}, RH.BilliardBound.HeckeWave ψ s lam → ∀ z : ℂ, 0 < z.im →
        ∑ x ∈ S ℓ, ψ (@coverPt ℓ (cls x) z) = 24 * lam ℓ * ψ z) ∧
      (RH.EichlerHurwitz.heckeTr n ℓ =
        ∑ o : Option (ZMod ℓ), ∑ x ∈ S ℓ with cls x = o, RH.LefschetzTau.symTrace n (RH.EichlerHurwitz.htr x) ℓ) ∧
      (∃ g : Fin (RH.EichlerHurwitz.invDim n) → CuspForm (CongruenceSubgroup.Gamma0 2) ((n : ℤ) + 2),
        (∀ i, RH.EichlerLink.IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
        (RH.EichlerHurwitz.heckeTr n ℓ : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff ℓ) ∧
      ∀ {ι : Type} [Fintype ι] (F : YangMills.HalfStepFamily ι), F.q = ℓ → ∀ u : ι → ℝ,
        ∑ i, F.mass i * RH.ThetaLifts.hecke F u i = ((ℓ : ℝ) + 1) * ∑ i, F.mass i * u i := by
  have hℓ : ℓ.Prime := hℓf.out
  obtain ⟨Φ, cls, -, -, hiff, -, hsum⟩ := hurwitz_covers (p := ℓ) hℓ2
  refine ⟨cls, hiff, fun {ψ s lam} h z hz => ?_, ?_, ?_, fun F hF u => ?_⟩
  · rw [hsum, RH.GravityLaw.HoleLattice.wave_coverOp h hℓ hz]; ring
  · unfold RH.EichlerHurwitz.heckeTr
    exact (Finset.sum_fiberwise (S ℓ) cls _).symm
  · obtain ⟨g, hg, hc⟩ := RH.EichlerLink.eichler_link_prime n hn
    exact ⟨g, hg, hc ℓ hℓ⟩
  · rw [RH.IcosianEveryLevel.mass_hecke, hF]

open RH.GravityLaw RH.GravityLaw.Root RH.GravityLaw.HoleLattice RH.GravityLaw.ManyPoints in
/-- **What a Hurwitz quaternion of norm `ℓ` does to the quantised Gowdy theory.** Each `x` of norm `ℓ` names a cover `(a, b, d)` of
degree `ad = ℓ` of the symmetry torus of every Gowdy space-time, with shape `coverPt ℓ (cls x)` of the shape at the point moved by
`log ℓ`; and on that cover the quantised theory `(ℓ L, ℓ ħ)` evolves as `(L, ħ)` read `log ℓ` later. -/
theorem quaternion_planck {ℓ : ℕ} [hℓf : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    ∃ cls : ℌ → Option (ZMod ℓ),
      (∀ x ∈ S ℓ, ∀ x' ∈ S ℓ, cls x = cls x' ↔ ∃ c : ℌ, nrm c = 1 ∧ x' = c * x) ∧
      ∀ x ∈ S ℓ, (∃ (a d : ℕ) (b : ℝ), 0 < a ∧ 0 < d ∧ a * d = ℓ ∧ ∀ (P Q : Coord 2 → ℝ) (r : Coord 2),
          ((gowdyPt (degP P a d) (degQ Q a d b) r : UpperHalfPlane) : ℂ) =
            @coverPt ℓ (cls x) ((gowdyPt P Q (zoom (Real.log ℓ) r) : UpperHalfPlane) : ℂ)) ∧
        ∀ {κ : Type*} {T : WaveSystem κ} {ħ L : ℝ}, 0 < ħ → 0 < L → ∀ {m : ℕ}
          {V : ℝ → ℝ → HN (m + 1) ≃ₗᵢ[ℂ] HN (m + 1)}, IsLatticeFlow T L (gCl ħ) (cCl ħ) m V →
          IsLatticeFlow T ((nrm x : ℝ) * L) (gCl ((nrm x : ℝ) * ħ)) (cCl ((nrm x : ℝ) * ħ)) m
            fun τ σ => V (τ + Real.log (nrm x)) (σ + Real.log (nrm x)) := by
  have hℓ : ℓ.Prime := hℓf.out
  obtain ⟨Φ, cls, -, -, hiff, -, -⟩ := hurwitz_covers (p := ℓ) hℓ2
  refine ⟨cls, hiff, fun x hx => ⟨?_, fun {κ} {T} {ħ} {L} hħ hL {m} {V} hV => ?_⟩⟩
  · have hl0 : 0 < ℓ := hℓ.pos
    cases hc : cls x with
    | none =>
      refine ⟨ℓ, 1, 0, hl0, one_pos, mul_one ℓ, fun P Q r => ?_⟩
      rw [gowdyPt_deg P Q hl0 one_pos 0 r]
      simp [coverPt]
    | some j =>
      refine ⟨1, ℓ, (j.val : ℝ), one_pos, hl0, one_mul ℓ, fun P Q r => ?_⟩
      rw [gowdyPt_deg P Q one_pos hl0 _ r]
      simp only [coverPt, Nat.cast_one, one_mul, Complex.ofReal_natCast]
  · exact RH.GravityLaw.CoverPlanck.flow_degree hħ hL (by rw [mem_S.1 hx]; exact hℓ.pos) hV

end RH.TorusJoins

#print axioms RH.TorusJoins.three_hecke_sums
#print axioms RH.TorusJoins.quaternion_planck
