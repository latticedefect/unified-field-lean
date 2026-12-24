import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOne
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOneFull
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.SymSq
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Erh
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.ZeroFree

/-!
# The two named inputs inside the wave theorems

The odd Hecke waves of Hartnoll–Yang's table (`RH.BilliardBound.HeckeWave`): what is proved of their eigenvalues and
`L`-functions, and the exact statements that stay open, each a `Prop` of this namespace.

* `Door`: Unterberger's bound at a point is Ramanujan at `p` for every wave (`unterberger84_iff_ramanujan`);
  `RamanujanPetersson` and its corollaries (`wave_adelic_of_rp`, `hy_level_waves`, `symTrivial_two_rp`).
* `Zeros`: `WaveZerosOnLine`; the ERH route `zeros_on_line_of_factor` with its input `DedekindFactor`; `wave_L_inputs`
  (entire `Λ`, functional equation, Euler product, absolute convergence, Rankin–Selberg with its pole); `dedekindFactor_half`.
* `ZeroFree`: `Λ(w) ≠ 0` for `Re w > 3/2` (`L_ne_zero`, the Euler product) and for `Re w < ½` (`lambda_ne_zero_left`);
  `zeros_in_strip`; `zeros_on_line_of_edge`.
* `SymSq`: `symSq_extend` (the completed symmetric square holomorphic at `0`, `1` and off the zeros of `ξ`); `SymSqEntire`.
* `MultOne`: `proportional`, `exists_lam_ne`, `not_proportional_of_orth`; `MultiplicityOne`.
* `MultOneFull`: `multiplicityOne` (the `λ_p` fix `s` up to `1 − s`, from the two functional equations and the Gamma
  factors), `exists_lam_ne_full` (non-proportional waves differ in some `λ_p`), `exists_lam_ne_basis` (distinct waves of
  the orthogonal family differ in some `λ_p`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound
open UpperHalfPlane hiding I

/-- **The wave door in one statement.** For every odd Hecke wave: at every prime and every point where the wave is nonzero,
Unterberger's bound is `(Re λ_p)² ≤ 4p`; under `RamanujanPetersson` that bound holds; a second wave with the same
eigenvalues at every prime is a nonzero multiple of it on `ℍ`. -/
theorem wave_door {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    (∀ (p : ℕ) [Fact p.Prime] (z₀ : ℍ), ψ z₀ ≠ 0 →
      (Unterberger84 p (fun z : ℍ => ψ z) z₀ ↔ (lam p).re ^ 2 ≤ 4 * p)) ∧
    (RamanujanPetersson → ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) ∧
    (∀ (ψ' : ℂ → ℂ) (s' : ℂ) (lam' : ℕ → ℂ), HeckeWave ψ' s' lam' → (∀ p : ℕ, p.Prime → lam' p = lam p) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ' z = c * ψ z) := by
  refine ⟨fun p _ _ h0 => unterberger84_iff_ramanujan h p h0, fun hRP => hRP ψ s lam h, fun ψ' s' lam' h' hl => ?_⟩
  have h'' : HeckeWave ψ' s lam := by
    have hl' : HeckeWave ψ' s' lam := heckeWave_congr_lam h' hl
    rcases multiplicityOne ψ ψ' s s' lam lam h hl' fun _ _ => rfl with rfl | rfl
    · exact hl'
    · exact heckeWave_of_one_sub hl'
  exact proportional h h''

end RH.GravityLaw.WaveRamanujan
