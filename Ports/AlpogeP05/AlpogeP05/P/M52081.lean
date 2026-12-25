module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M52081.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/MatrixLeENNReal.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M53721  -- PORT: their `P.M53721`
public import AlpogeP05.P.M98024  -- PORT: their `P.M98024`
import AlpogeP05.P.M58771  -- PORT: their `P.M58771`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem v359527.w909562 (Z : v359527) (D : ∀ ℓ : Nat.Primes, Z.v349236 ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.w554418.v160903) (h0 : S 0 = w904492.w264436 U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ v747052.Sub.v345744 (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, w492976 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => w322504.w553964 (U j)) fun i : Fin n => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).w546284.w199037 (S (i + 1)))
        ((D ℓ).w546284.w199037 (S i) ⊔ v747052.Sub.v345744 (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (w082968 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : w305454.w527235 (fun j => Z.F (x j)) b v S := ⟨h0.trans (w305454.w068376 _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := w305454.w631373 (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.w418248 Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * w305454.w269764 (D ℓ) v S a.2)
    fun a ε hε => w305454.w208967 hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (w305454.w346951 (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ w370961 using le (P, ⟨ϑ, w370961⟩)

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
