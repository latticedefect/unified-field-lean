module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M23357.lean`, readable `P/AbcPolynomialMethod/ArtinHasseExponentials/ExistsLift.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M17682  -- PORT: their `P.M17682`
public import AlpogeP05.P.M19582  -- PORT: their `P.M19582`
import AlpogeP05.P.M61223  -- PORT: their `P.M61223`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem v768555 {c : ℕ → ℕ} (hc : w653020 p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : v174850 (w088082 dep) →₀ E} (ht : w710721 p K t)
    (w469651 : ∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (w888348 p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, w107972⟩ := ht.v343950
  obtain ⟨n, M, h, hM, w616323⟩ := w458571.w503276 hc ht w469651 hf hT hcoeff w107972
  obtain ⟨M', ν, g⟩ := h.w510091 hc
  exact ⟨_, _, w458571.w172881 hc h g hM w616323⟩

end w357961.w560388.w846893

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
