module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M77502.lean`, readable `P/Framework/FlatPrimeFunctionals/UltrafilterLimits/ExistsUltrafilterMatrix.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M30288  -- PORT: their `P.M30288`
import AlpogeP05.P.M21999  -- PORT: their `P.M21999`
import AlpogeP05.P.M47178  -- PORT: their `P.M47178`
import AlpogeP05.P.M76109  -- PORT: their `P.M76109`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

theorem w525525.w081485 {F : Flat} (Z : w525525 F) (I : Finset w656522) (E : Finset ℝ) :
    w597304 I E (w445076 Z.F) := fun s s' hs hs' => w357961.w081485 Z.mass _ Z.F s s' hs hs'

theorem w525525.w084032 {F : Flat} (Z : w525525 F) (I : Finset w656522) (E : Finset ℝ) :
    w700316 I E (w445076 Z.F) := fun x β hx => by
  refine (w694990 Z.F _).trans ((w933597 Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [w260951.w211986 Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem w903411 (J : w473935 w656522)
    (h : ∀ (I : Finset w656522) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → w473935 w656522,
      (∀ ℓ ∈ P, w079664 I E (Δ ℓ) J ℓ ∧ w597304 I E (Δ ℓ) ∧ w700316 I E (Δ ℓ)) ∧ w679511 I E J P Δ) :
    ∃ Δ, w988133 w142571.v887503 J Δ := by
  let U : Ultrafilter (Finset w656522 × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have w053006 : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : w260951.w063742 U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (w053006 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (w053006 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ w767405 star using fun a : Finset w656522 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, w260951.w156307 ex (fun ℓ hℓ => (w053006 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) w767405 star⟩

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
