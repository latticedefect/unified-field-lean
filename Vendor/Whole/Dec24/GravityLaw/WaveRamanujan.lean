import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOne
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.SymSq
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Erh

/-!
# The two named inputs inside the wave theorems

The odd Hecke waves of Hartnoll–Yang's table (`RH.BilliardBound.HeckeWave`): what is proved of their eigenvalues and
`L`-functions, and the exact statements that stay open, each a `Prop` of this namespace.

* `Door`: Unterberger's bound at a point is Ramanujan at `p` for every wave (`unterberger84_iff_ramanujan`);
  `RamanujanPetersson` and its corollaries (`wave_adelic_of_rp`, `hy_level_waves`, `symTrivial_two_rp`).
* `Zeros`: `WaveZerosOnLine`; the ERH route `zeros_on_line_of_factor` with its input `DedekindFactor`; `wave_L_inputs`.
* `SymSq`: `symSq_extend` (the completed symmetric square holomorphic at `0`, `1` and off the zeros of `ξ`); `SymSqEntire`.
* `MultOne`: `proportional`, `exists_lam_ne`, `exists_lam_ne_seq`; `MultiplicityOne`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound
open UpperHalfPlane hiding I

/-- **The wave door in one statement.** For every odd Hecke wave: at every prime and every point where the wave is nonzero,
Unterberger's bound is `(Re λ_p)² ≤ 4p`; under `RamanujanPetersson` that bound holds and so does the trivial bound on the
symmetric square; a second wave with the same `s` and eigenvalues is a nonzero multiple. -/
theorem wave_door {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    (∀ (p : ℕ) [Fact p.Prime] (z₀ : ℍ), ψ z₀ ≠ 0 →
      (Unterberger84 p (fun z : ℍ => ψ z) z₀ ↔ (lam p).re ^ 2 ≤ 4 * p)) ∧
    (RamanujanPetersson → ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) ∧
    (∀ ψ' : ℂ → ℂ, HeckeWave ψ' s lam → ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ' z = c * ψ z) :=
  ⟨fun p _ _ h0 => unterberger84_iff_ramanujan h p h0, fun hRP => hRP ψ s lam h,
    fun _ h' => proportional h h'⟩

end RH.GravityLaw.WaveRamanujan
