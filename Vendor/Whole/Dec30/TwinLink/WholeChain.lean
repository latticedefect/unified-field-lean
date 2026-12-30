import Vendor.Whole.Dec30.TwinLink.OneChain
import Vendor.Whole.Dec30.TwinLink.EveryPrimeTwin
import Vendor.Whole.Dec30.TwinLink.TwinLadder
import Vendor.Whole.Dec30.TwinLink.LadderPhase
import Vendor.Whole.Dec30.TwinLink.SixthChain
import Vendor.Whole.Dec30.TwinLink.CoxeterChain
import Vendor.Whole.Dec30.TwinLink.IcosianChain
import Vendor.Whole.Dec30.TwinLink.OrbitChain
import Vendor.Whole.Dec30.TwinLink.TwelveChain
import Vendor.Whole.Dec30.TwinLink.FramesChain
import Vendor.Whole.Dec30.TwinLink.ThirteenChain
import Vendor.Whole.Dec30.TwinLink.BetweenChain
import Vendor.Whole.Dec30.TwinLink.KuznetsovTerms
import Vendor.Whole.Dec30.TwinLink.PhaseCoxeter
import Vendor.Whole.Dec30.TwinLink.RungCoxeter
import Vendor.Whole.Dec30.TwinLink.LevelHoles

/-!
# The twin link, all of it: from a pair of primes to the holes of its level, to the twin square, to `E₈`

Tom, 2026-12-30: "so wrie it all toegther now lets go".

Sixteen modules of this folder were built today by several sessions, each with its own chain. This file joins them through the one statement
that ties the holes to the icosians, and states the whole as one theorem.

**The join** (new here). At a level `pq`, `p, q = m ∓ r`, the vacuum's hole and the pair's hole are the two holes of the level
(`semiprime_holes`), and their masses are tied by
`M_vac = M_pair² − (r² − 1)/4` (**`vacuum_vs_pair`**). So **`twin_iff_vacuum_is_pair_sq`**: the vacuum's mass is the square of the pair's mass
exactly when `q = p + 2`. At a twin pair (**`twin_level_holes`**) the pair's mass is `K/2` and the vacuum's `(K/2)²`, with `K = p + 1` the
middle: twice the pair's mass is free light's value at the lower twin (`middle_is_vacuum`), four times the vacuum's mass is the twin square
`K² = p(p + 2) + 1` (`twin_square`). At `(11, 13)` (**`eleven_thirteen_holes`**) the pair's mass is 6 and the vacuum's 36: `2 · 6 = 12`
pentagon steps and twelve pentagram steps of shell 55 (`steps_are_vacuum`), and `120 · 4 · 36 = 17,280` icosians of squared length 11
(`shell_is_twin_square`).

**The whole** (**`whole_chain`**), each conjunct a theorem of the folder, by name:
1. *The rung.* `rung_chain`: a pair `m ∓ r` stands `r²` below `m²`, its strip has `2r − 1` members; every table wave reads it at `m² − r²`;
   it is light in the band, `4r²` over Ramanujan's bound; Kuznetsov's phase is `−2πr²/m`.
2. *The pair as a hole.* `pair_hole_chain`: horizons on the primes, `r` apart; the inversion swaps them; the phase is `8π(M − a)`; the codes'
   holes are over-extremal. `pair_joins_chain`: the pair sum, the heat `r²/pq`, de Bruijn's launched pair, the beam, the window, the three holes
   of one spin.
3. *The level.* `level_holes_chain`, `vacuum_is_rung_hole`, `level_sigma_touch`, `level_swap`: every divisor pair of a level is a hole, the
   vacuum is the tree's rung hole, `σ(N)` is `√N` times the sum of the holes' `cosh` of touch, and the swap of the horizons is Frobenius and
   Fricke.
4. *The join.* `twin_iff_vacuum_is_pair_sq`, `eleven_thirteen_holes`.
5. *The twin link and the icosians.* `twin_chain` (the twin link, Kuznetsov's phase, the window, shell 55's steps, Penrose's rhombs),
   `twin_chain_every_prime` (the count `120(Nπ + 1)` at every prime of `ℤ[φ]`), `twin_chain_sixth` (the twin square is the sixth shell,
   `F(12)`), `between_twin_chain` (143, 144, 147).
6. *The golden ladder.* `ladder_twin_chain` (twin rungs 5, 7, 13), `ladder_phases` (their phases `−2π/(L_m + 1)`), `rung_coxeter_chain`.
7. *`E₈`.* `coxeter_twin_chain`, `icosian_twin_chain`, `orbit_twin_chain`, `twelve_twin_chain`, `frames_twin_chain`, `thirteen_twin_chain`: the
   steps are the Coxeter element's, the twelve is an orbit of the fifth turn, the frames are the seed's, 13 is an exponent of `E₈`.
8. *Kuznetsov's terms.* `phase_coxeter_chain`, `kuznetsov_terms_chain`.

**What it teaches.** The twin link has two halves that were built apart: on one side the waves, Kuznetsov's phase and the holes; on the other
the icosians, shell 55, the golden ladder and `E₈`'s Coxeter element. The join is one identity. A pair of primes and the vacuum are the two holes
of their level, and the vacuum weighs the square of the pair, less `(r² − 1)/4`. Only twins make the two equal, and then the square is the twin
square: it counts the 600-cells of shell 55, and its root counts the steps. So the icosian half of the chain is what `M_vac = M_pair²` says
about a pair, and it belongs to rung 1 alone. The rest of the chain holds at every rung.

**Open, as each module records.** Ramanujan–Petersson for the table's waves (`twin_chain_beam` reads each frequency as a beam under it);
Kuznetsov's formula itself (the link's agreement with the LMFDB is computed, `compute/pair_primes_2026-12-29/`); that `p + 2` is prime.

**Triviality check.** `vacuum_vs_pair` is an identity; `twin_iff_vacuum_is_pair_sq` is `(q − p)² = 4`; `eleven_thirteen_holes` reads the tree's
counts. `whole_chain` assembles the folder's chains by name; its statement is the conjunction of their statements (`type_of%`), so it says
exactly what they say together.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real

/-! ## The join: the vacuum weighs the square of the pair -/

/-- **The vacuum's mass and the pair's**: at the level `(m − r)(m + r)`, `M_vac = M_pair² − (r² − 1)/4`, with `M_vac = ErgoHecke.mass (pq)`,
`M_pair = (p + q)/4`. -/
theorem vacuum_vs_pair (m r : ℝ) :
    ErgoHecke.mass ((m - r) * (m + r)) = (((m - r) + (m + r)) / 4) ^ 2 - (r ^ 2 - 1) / 4 := by
  unfold ErgoHecke.mass; ring

/-- **Twins are the pairs whose vacuum weighs the square of the pair**: for `p < q`, `ErgoHecke.mass (pq) = ((p + q)/4)²` exactly when
`q = p + 2`. -/
theorem twin_iff_vacuum_is_pair_sq {p q : ℝ} (hpq : p < q) : ErgoHecke.mass (p * q) = ((p + q) / 4) ^ 2 ↔ q = p + 2 := by
  unfold ErgoHecke.mass
  constructor
  · intro h
    have h1 : (q - p - 2) * (q - p + 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith
  · rintro rfl; ring

/-- **The two holes of a twin level**: the pair's mass is `(p + 1)/2`, the vacuum's `((p + 1)/2)²`; twice the first is free light's value at `p`,
four times the second is the twin square `p(p + 2) + 1`. -/
theorem twin_level_holes {p : ℕ} (hp : 1 < p) :
    ((p : ℝ) + (p + 2)) / 4 = ((p : ℝ) + 1) / 2 ∧ ErgoHecke.mass ((p : ℝ) * (p + 2)) = (((p : ℝ) + 1) / 2) ^ 2 ∧
      2 * (((p : ℝ) + (p + 2)) / 4) = (p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ) ∧
      4 * ErgoHecke.mass ((p : ℝ) * (p + 2)) = ((p * (p + 2) + 1 : ℕ) : ℝ) := by
  have hv := middle_is_vacuum hp
  push_cast at hv
  refine ⟨by ring, by unfold ErgoHecke.mass; ring, by rw [hv]; ring, by unfold ErgoHecke.mass; push_cast; ring⟩

/-- **At `(11, 13)`**: the pair's mass is 6 and the vacuum's 36 `= 6²`; `2 · 6` is the number of pentagon steps and of pentagram steps of shell 55
(`steps_are_vacuum`), and `120 · (4 · 36) = 17,280` icosians have squared length 11 (`shell_is_twin_square`). -/
theorem eleven_thirteen_holes :
    ((11 : ℝ) + 13) / 4 = 6 ∧ ErgoHecke.mass ((11 : ℝ) * 13) = 36 ∧ (36 : ℝ) = 6 ^ 2 ∧
      RH.SeedShell.stepA.length = 2 * 6 ∧ RH.SeedShell.stepB.length = 2 * 6 ∧
      {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (4 * 36) := by
  refine ⟨by norm_num, by unfold ErgoHecke.mass; norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [steps_are_vacuum.1]
  · rw [steps_are_vacuum.2.1]
  · rw [shell_is_twin_square.1]

/-! ## The whole -/

/-- **The twin link, all of it.** The conjunction of the folder's chains, each by name: the rung (`rung_chain`); the pair as a hole
(`pair_hole_chain`) and the tree's other pairs (`pair_joins_chain`); the holes of a level (`level_holes_chain`), the vacuum as the tree's rung hole
(`vacuum_is_rung_hole`), `σ(N)` by touch (`level_sigma_touch`), the swap as Frobenius and Fricke (`level_swap`); the join, twins exactly when the
vacuum weighs the square of the pair (`twin_iff_vacuum_is_pair_sq`), at `(11, 13)` the 12 steps and the 17,280 icosians (`eleven_thirteen_holes`);
the twin link (`twin_chain`), at every prime of `ℤ[φ]` (`twin_chain_every_prime`), at the sixth shell (`twin_chain_sixth`), with 143, 144, 147
(`between_twin_chain`); the golden ladder's twin rungs (`ladder_twin_chain`), their phases (`ladder_phases`) and Coxeter middles
(`rung_coxeter_chain`); `E₈`'s Coxeter element (`coxeter_twin_chain`, `icosian_twin_chain`, `orbit_twin_chain`, `twelve_twin_chain`,
`frames_twin_chain`, `thirteen_twin_chain`); and Kuznetsov's terms (`phase_coxeter_chain`, `kuznetsov_terms_chain`). -/
theorem whole_chain :
    (type_of% @rung_chain) ∧ (type_of% @pair_hole_chain) ∧ (type_of% @pair_joins_chain) ∧
    (type_of% @level_holes_chain) ∧ (type_of% @vacuum_is_rung_hole) ∧ (type_of% @level_sigma_touch) ∧ (type_of% @level_swap) ∧
    (type_of% @twin_iff_vacuum_is_pair_sq) ∧ (type_of% @eleven_thirteen_holes) ∧
    (type_of% @twin_chain) ∧ (type_of% @twin_chain_every_prime) ∧ (type_of% @twin_chain_sixth) ∧ (type_of% @between_twin_chain) ∧
    (type_of% @ladder_twin_chain) ∧ (type_of% @ladder_phases) ∧ (type_of% @rung_coxeter_chain) ∧
    (type_of% @coxeter_twin_chain) ∧ (type_of% @icosian_twin_chain) ∧ (type_of% @orbit_twin_chain) ∧ (type_of% @twelve_twin_chain) ∧
    (type_of% @frames_twin_chain) ∧ (type_of% @thirteen_twin_chain) ∧
    (type_of% @phase_coxeter_chain) ∧ (type_of% @kuznetsov_terms_chain) :=
  ⟨@rung_chain, @pair_hole_chain, @pair_joins_chain, @level_holes_chain, @vacuum_is_rung_hole, @level_sigma_touch, @level_swap,
    @twin_iff_vacuum_is_pair_sq, @eleven_thirteen_holes, @twin_chain, @twin_chain_every_prime, @twin_chain_sixth, @between_twin_chain,
    @ladder_twin_chain, @ladder_phases, @rung_coxeter_chain, @coxeter_twin_chain, @icosian_twin_chain, @orbit_twin_chain,
    @twelve_twin_chain, @frames_twin_chain, @thirteen_twin_chain, @phase_coxeter_chain, @kuznetsov_terms_chain⟩

end RH.TwinLink
