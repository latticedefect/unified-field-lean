module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M32845.lean`, readable `P/Framework/DyadicCycleBound/SortingByKeys/ColInl.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M58773  -- PORT: their `P.M58773`
public import AlpogeP05.P.M72641  -- PORT: their `P.M72641`
public import AlpogeP05.P.M77173  -- PORT: their `P.M77173`
public import AlpogeP05.P.M88508  -- PORT: their `P.M88508`
import AlpogeP05.P.M59099  -- PORT: their `P.M59099`
import AlpogeP05.P.M14036  -- PORT: their `P.M14036`
import AlpogeP05.P.M80739  -- PORT: their `P.M80739`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem w300727 (J w613442 Kg : Type) [Fintype J] [Fintype w613442] [Fintype Kg] (σ η : ℕ) (w513829 : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J × Fin η → F,
      w523590 (10 ^ 12 * card J * (card w613442 + card Kg + σ + 1) ^ 5) col ∧ ∀ c, w071100 (fun j k => c (j, .inl k)) →
        (∀ i j, v244647 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, w917848, h⟩ := v335278.w492865 (w613442 := w613442) (Kg := Kg) w513829 η
  ⟨col, v335278.w512910 w917848 (v335278.w857892 hη), h⟩

theorem w860697 (T η : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv]
    (w513829 : card J ≤ 2 ^ (2 * η)) :
    w777142 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card w613442 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card w613442 + η + 1)) (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Q × Bool × v188849 η) (J := Fin 3 × v188849 η) (w613442 := Fin η) (Kv := Kv)) :=
  w092135.w620823 w300727 T η Q J w613442 Kv w513829

theorem w287353 (T N : ℕ) (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (w513829 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card w613442 + T) ^ 8 ≤ 2 ^ T) :
    w777142 (100 * N * (card Kv + (card w613442 + T) ^ 12)) (N * (card w613442 + T) ^ 10) (100 * N * (card Kv + card w613442 + T))
      (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Fin 3) (J := Fin (16 * N)) (w613442 := Fin T) (Kv := Kv)) :=
  w092135.w278707 w300727 T N J w613442 Kv hT w513829 h1 h2

end
end w357961.v810778

end AlpogeP05  -- PORT: see the namespace line
