module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M91836.lean`, readable `P/AbcPolynomialMethod/ArtinHasseExponentials/LiftIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M92145  -- PORT: their `P.M92145`
public import AlpogeP05.P.M23357  -- PORT: their `P.M23357`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

theorem v118388 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K] : ∃ π e, v411299 p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : v174850 (w088082 dep) →₀ E), w710721 p K t → (∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) →
      ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := w262928 (p := p)
  obtain ⟨π, hπ⟩ := w955033 (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht w469651 => v768555 hc D ht w469651⟩

end w357961.w560388.w846893

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
