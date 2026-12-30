import Vendor.Whole.Dec30.TwinLink.LadderPhase
import Vendor.Whole.Dec30.TwinLink.CoxeterGolden
import Vendor.Nov02.DLadderFour
import Vendor.Nov02.DLadder
import Vendor.Whole.Dec18.TurokCmHartnollMp.CayleyDickson

/-!
# The Coxeter turn in the twin chain, and the Cayley–Dickson ladder counted by the twin middle

Tom, 2026-12-30: "wire the Coxeter turn into the twin chain", "there is a ton of coxter and cayle dixon algenebrat to mine".

`E₈`'s Coxeter element `C` turns by `2π/30` (`coxeter_thirty`); its sixth power is a turn of order 5, and the golden element
`G = C⁶ + C⁻⁶` has exactly the eigenvalues `1/φ` and `−φ`, each on four dimensions (`coxeter_golden`). Those are the traces of the twin
chain's two turns: `2 cos 72°` and `2 cos 144°`, the pentagon step and the pentagram step of shell 55. On the other side of the ladder of
algebras, the Cayley–Dickson doublings `ℤ[i] ⊂` Hurwitz `⊂` octavians `⊂` sedenions count their elements of norm `p` by the twin middle
`K = p + 1`.

**What was there**, used by name: `coxeter_thirty`, `coxeter_golden` (from `RH.Connect.E8Fold`: `coxE8_pow_thirty_vendored`,
`c6_pow_five_vendored`, `fG_golden_vendored`, `golden_split_vendored`); `rung_seven_coxeter`, `ladder_phases` (join 465); the twin chain's
turns `cos_72`, `inv_phi`, `RH.PentagonFour.cos_144`, `pentagon_step`, `pentagram_step`, `eleven_from_vieta` (join 431), `wave_twin_link`,
`icoSet`; `RH.GoldenLadder.split_count`; the Cayley–Dickson ladder `RH.CayleyDickson.photon_four`, `photon_eight`, `oct_alternative`,
`oct_not_assoc`, `sed_not_alternative` (rank 16 is where the doubling breaks alternativity), with `RH.ShtukaFamily.photonCount` (the points
of the split quadric of rank `n` over `𝔽_p`); Jacobi's count `RH.DLadder.Four.card_S_prime'` (`24 (p + 1)` Hurwitz quaternions of norm
`p`); the theta of `E₈`, `RH.DLadder.rE8_eq_vendored` (`240 σ₃(n)` vectors of norm `2n`).

* **`coxeter_steps`**: the eigenvalues of `C⁶ + C⁻⁶` are `2 cos 72°` and `2 cos 144°`; the steps of shell 55 have squared lengths
  `5 + 2λ` over them, `3 + 2φ` and `5 − 2φ`, and their product is 11.
* **`cayley_dickson_twin`**: at every odd prime `p`, with `K = p + 1`: the rank-4 quadric has `K² = p (p + 2) + 1` points, the twin square;
  there are `24 K` Hurwitz quaternions of norm `p`; `E₈` has `240 (1 + p³)` vectors of norm `2p`; the rank-8 quadric has
  `K (1 + p²)(1 + p³)` points; and at a split `p` the icosians of squared length `p` number `120 K²`.
* **`coxeter_twin_chain`**: for every table wave: the Coxeter turn and its golden split, the two turn traces and shell 55's steps with
  product 11, rung 7's phase at minus one Coxeter turn, the twin link at `K² − 1`, the Cayley–Dickson counts by `K` at every odd prime, and
  the doubling rules (octavians alternative and not associative, their double not alternative).

**What it teaches.** The Coxeter turn of `E₈` carries the twin chain's two turns inside it: six Coxeter turns are a pentagon turn, and the
golden element splits `ℝ⁸` into two four-dimensional halves on which it acts by the pentagon trace and by the pentagram trace, the
two steps whose product is the lower twin 11. The Cayley–Dickson doublings count by the same middle `K`: once (`24 K`) for the Hurwitz
quaternions, squared (`K²`) for the points of the rank-4 quadric and for the icosians at a split prime, and with the cube `1 + p³` for
`E₈`. The twin square `p (p + 2) + 1` is the quaternion rung's quadric, at every prime.

**Triviality check.** `coxeter_steps` reads `golden_split_vendored`'s eigenvalues as the turn traces of join 431; `cayley_dickson_twin`
rewrites the tree's counts in `K`. That the Coxeter element of `E₈` and the icosians' fifth units are the same pentagon turn under the fold
is read here through their traces, not proved as an identity of maps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- **The eigenvalues of the Coxeter golden element are the twin chain's turn traces**: `1/φ = 2 cos 72°`, `−φ = 2 cos 144°`; the steps of
shell 55 have squared lengths `5 + 2λ` over them, and their product is 11. -/
theorem coxeter_steps :
    CoxeterGolden ∧
    φ⁻¹ = 2 * Real.cos (2 * π / 5) ∧ -φ = 2 * Real.cos (4 * π / 5) ∧
    Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) = 5 + 2 * φ⁻¹ ∧
    Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I)) = 5 + 2 * (-φ) ∧
    (5 + 2 * φ⁻¹) * (5 + 2 * (-φ)) = 11 := by
  have hi := inv_phi
  refine ⟨coxeter_golden, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cos_72, hi]; ring
  · rw [RH.PentagonFour.cos_144]; ring
  · rw [pentagon_step, hi]; ring
  · rw [pentagram_step]; ring
  · apply eleven_from_vieta
    · rw [hi]; ring
    · rw [hi]; linear_combination (-1 : ℝ) * goldenRatio_sq

/-- **The Cayley–Dickson ladder counted by the twin middle `K = p + 1`**, at every odd prime `p`. -/
theorem cayley_dickson_twin {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RH.ShtukaFamily.photonCount 4 p = (p + 1) ^ 2 ∧
    RH.ShtukaFamily.photonCount 4 p = p * (p + 2) + 1 ∧
    (RH.DLadder.Four.S p).card = 24 * (p + 1) ∧
    RH.DLadder.rE8 p = 240 * (1 + p ^ 3) ∧
    (RH.ShtukaFamily.photonCount 8 p : ℚ) = (p + 1) * (1 + p ^ 2) * (1 + p ^ 3) ∧
    (p % 5 = 1 ∨ p % 5 = 4 → (icoSet p).ncard = 120 * (p + 1) ^ 2) := by
  have h4 : RH.ShtukaFamily.photonCount 4 p = (p + 1) ^ 2 := by
    have := RH.CayleyDickson.photon_four p
    have h' : ((RH.ShtukaFamily.photonCount 4 p : ℕ) : ℚ) = (((p + 1) ^ 2 : ℕ) : ℚ) := by rw [this]; push_cast; ring
    exact_mod_cast h'
  have hs3 : ArithmeticFunction.sigma 3 p = 1 + p ^ 3 := by
    rw [← pow_one p, ArithmeticFunction.sigma_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
  refine ⟨h4, by rw [h4, twin_square], RH.DLadder.Four.card_S_prime' hp hp2, ?_, ?_, fun h5 => ?_⟩
  · rw [RH.DLadder.rE8_eq_vendored p hp.one_lt.le, hs3]
  · rw [RH.CayleyDickson.photon_eight]; ring
  · haveI : Fact p.Prime := ⟨hp⟩
    exact RH.GoldenLadder.split_count p h5

/-- **The Coxeter turn in the twin chain.** For every table wave: `E₈`'s Coxeter element has order 30 and its golden element splits `ℝ⁸`
at the two turn traces `2 cos 72°`, `2 cos 144°`; the steps of shell 55 over them multiply to 11; rung 7's Kuznetsov phase is minus one
Coxeter turn; the twin link reads the wave at `K² − 1`; at every odd prime the Cayley–Dickson ladder counts by `K = p + 1` (`24 K` Hurwitz
quaternions, `K²` points of the rank-4 quadric, `240 (1 + p³)` vectors of `E₈`); and the doublings change the rules: the octavians are
alternative and not associative, their double is not alternative. -/
theorem coxeter_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    CoxeterThirty ∧ CoxeterGolden ∧
    (φ⁻¹ = 2 * Real.cos (2 * π / 5) ∧ -φ = 2 * Real.cos (4 * π / 5) ∧ (5 + 2 * φ⁻¹) * (5 + 2 * (-φ)) = 11) ∧
    (lucas 7 + 1 = 30 ∧
      120 * π - 2 * π / 30 - π / 27000 ≤ 4 * π * √(29 * 31) ∧ 4 * π * √(29 * 31) ≤ 120 * π - 2 * π / 30) ∧
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → RH.ShtukaFamily.photonCount 4 p = p * (p + 2) + 1 ∧
      (RH.DLadder.Four.S p).card = 24 * (p + 1) ∧ RH.DLadder.rE8 p = 240 * (1 + p ^ 3)) ∧
    (∀ x y : YangMills.E8Block.Oct ℤ,
      YangMills.E8Block.Oct.mul x (YangMills.E8Block.Oct.mul x y) = YangMills.E8Block.Oct.mul (YangMills.E8Block.Oct.mul x x) y) ∧
    (YangMills.E8Block.Oct.mul (YangMills.E8Block.Oct.mul (RH.CayleyDickson.e 1) (RH.CayleyDickson.e 2)) (RH.CayleyDickson.e 4) =
      RH.CayleyDickson.e 7) ∧
    RH.CayleyDickson.sedMul ⟨RH.CayleyDickson.e 1, RH.CayleyDickson.e 2⟩
        (RH.CayleyDickson.sedMul ⟨RH.CayleyDickson.e 1, RH.CayleyDickson.e 2⟩ ⟨RH.CayleyDickson.e 4, RH.CayleyDickson.e 0⟩) ≠
      RH.CayleyDickson.sedMul (RH.CayleyDickson.sedMul ⟨RH.CayleyDickson.e 1, RH.CayleyDickson.e 2⟩
        ⟨RH.CayleyDickson.e 1, RH.CayleyDickson.e 2⟩) ⟨RH.CayleyDickson.e 4, RH.CayleyDickson.e 0⟩ := by
  obtain ⟨hg, h72, h144, -, -, h11⟩ := coxeter_steps
  obtain ⟨h30, hC, hph⟩ := rung_seven_coxeter
  obtain ⟨b, hb, hbl, hlink⟩ := wave_twin_link hw
  refine ⟨hC, hg, ⟨h72, h144, h11⟩, ⟨h30, hph⟩, ⟨b, hb, hbl, hlink⟩, fun p hp hp2 => ?_,
    fun x y => RH.CayleyDickson.oct_alternative x y, RH.CayleyDickson.oct_not_assoc.1, RH.CayleyDickson.sed_not_alternative⟩
  obtain ⟨-, h4, hS, hE, -, -⟩ := cayley_dickson_twin hp hp2
  exact ⟨h4, hS, hE⟩

end RH.TwinLink
