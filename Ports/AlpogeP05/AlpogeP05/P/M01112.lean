-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M01112.lean`, readable `P/AbcPolynomialMethod/NullSpaceVanishing/CardConstantSizeCCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M35199  -- PORT: their `P.M35199`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

theorem w782495 (k : ℕ) : 1 ≤ w468242 k := Nat.one_le_two_pow

def w965529 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List w673368, (∀ T ∈ 𝒯, T.v855993 ∧ k < T.k ∧ T.k ≤ w468242 k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * w468242 k : ℕ) : ℝ) ≤ J → w776062 s k ((Q + 1) * w468242 k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.w828347 p N y (fun v l => v023688 (y v l) / J) → w071004 n s k p z ρ u g τ γ

theorem w976558 (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), w965529 ι κ φ n s k) :
    w574104 w468242 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 w911673
  obtain ⟨𝒯, hwf, w561876⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 w911673
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M w513829 hz hρ hu hM w138088
  have w510383 := w782495 k
  have w005454 : J₀ ≤ (J₀ + Q + 1) * w468242 k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) w510383
    omega
  have w153900 : (Q + 1) * w468242 k ≤ (J₀ + Q + 1) * w468242 k := Nat.mul_le_mul_right _ (by omega)
  have w632629 : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast w005454) w513829
  have w417636 : (((Q + 1) * w468242 k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast w153900) w513829
  have w037644 : (0 : ℝ) ≤ J := le_trans (by positivity) w417636
  obtain ⟨T, hT, y, hV, hK⟩ := w561876 Q J z ρ u g τ γ w417636 ⟨hz, hρ, hu⟩
  obtain ⟨_, w602379, _⟩ := hwf T hT
  have w432489 : v023688 M ≤ T.k * J :=
    le_trans w138088 (mul_le_mul_of_nonneg_right (by exact_mod_cast w602379.le) w037644)
  obtain ⟨p, hp, N, w729626, w337249, hN, w360284, hr⟩ := hH T hT J w632629 y hV M hM w432489
  exact ⟨p, hp, w729626, lt_trans w602379 w337249, hK p N w337249 hN w360284 hr⟩

end w439130.w949381

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
