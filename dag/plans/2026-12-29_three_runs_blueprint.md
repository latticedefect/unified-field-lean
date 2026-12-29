# Three runs: a blueprint for the charged twist on three-run patterns (2026-12-29)

Tom: "Three runs. Extend Simons to three runs in the kernel: the twist is nontrivial for every charged three-run pattern", then
"it should be elegant and base don the physics". This is the mechanical route, written down with its constants; it is not built.
What is left of the cycle half is `RH.CollatzWindow.ChargedTwist` (join 294), and every pattern of one or two runs is done.

## The route, four steps

Write `aᵢ = 2^{kᵢ}`, `aᵢ' = 2^{lᵢ}`, `sᵢ = 3^{kᵢ}`, `P = 2^K`, `G = P − 3^m`, `ρᵢ = sᵢ/(aᵢ aᵢ')` (the run multipliers, `ρ₁ρ₂ρ₃ < 1`),
`u, v, w` the three starts plus one, `Aᵢ = aᵢ(aᵢ' − 1)`.

1. **The run equations solved** (as `tworun_gap_mul`): `G u = 3^{k₂+k₃} A₁ + 3^{k₃} 2^{K₁} A₂ + 2^{K₁+K₂} A₃` and its two rotations.
   Divided by `P`: `G u/P = (1 − 1/a₃') + ρ₃(1 − 1/a₂') + ρ₃ρ₂(1 − 1/a₁') < 1 + ρ₃ + ρ₃ρ₂ =: B₁`, and `B₂`, `B₃` by rotation.
   Checked at stdout on 20,000 random splits; on `1 → 2 → 1` thrice `G u = 74 = 2·37`.
2. **The seventh-power bound.** With `u ≥ a₁`, `v ≥ a₂`, `w ≥ a₃` (each run starts at `−1 mod 2^k`) and `ρᵢ ≤ aᵢ/aᵢ' ≤ aᵢ`
   (`3^k ≤ 4^k`), split by which `ρᵢ ≥ 1` (not all three, since `∏ρᵢ < 1`):
   * none: `Bⱼ < 3`, so `G³ a₁a₂a₃ < 27 P³`;
   * one, `ρ₁`: `B₁ < 3`, `B₂, B₃ ≤ 3a₁`, so `(Ga₁)³(Ga₂)(Ga₃)` gives `G⁵ a₁a₂a₃ < 3⁵ P⁵`;
   * two, `ρ₁, ρ₂`: `B₁ < 3`, `B₂ ≤ 3a₁`, `B₃ ≤ 3a₁a₂`, so `(Ga₁)⁴(Ga₂)²(Ga₃)` gives `G⁷ a₁a₂a₃ < 3⁷ P⁷`.
   In every case **`G⁷ 2^m < 3⁷ (2^K)⁷`**. (Simons's cube for two runs is the same argument with one fewer bracket; the third
   bracket is what costs the exponent.)
3. **The real form and the windows.** For `m ≥ 75`, `G/P < 3·2^{−m/7} < 0.0018`, so `(K − mα)⁷ 2^m < 5⁷` (`α = log₂ 3`; the
   constant computed is `2.88·10⁴ < 5⁷ = 78125`). Below `q_{j+1}` every `|K − mα| ≥ |p_j − q_j α|` (`best_approx`), and
   `|p_j − q_j α|⁷ 2^{c_j} ≥ 5⁷` at the thresholds `c_j` below; the windows `[c_j, q_{j+1})` chain from `j` with `q_j = 53`:

   | q_j | q_{j+1} | c_j |
   |---|---|---|
   | 53 | 306 | 75 |
   | 306 | 665 | 83 |
   | 665 | 15601 | 114 |
   | 15601 | 31867 | 123 |
   | … | … | … |
   | 52449289519716 | 431166034846567 | 358 |

   (every `c_{j+1} ≤ q_{j+1}`; the partial quotient 55 costs nothing). The two-log floor (`twoLog_lower`) with
   `(K − mα)⁷ 2^m < 5⁷` gives `m < 3.03·10⁷ L⁴ + 21`, about `4.5·10¹³ < q₂₉`, as `tworun_bound` does for two runs.
4. **The small range, by the edge and the kernel, for any number of runs.** For `m ≤ 74`, `cycle_gap` gives
   `n₀ ≤ (m 2^K/(2^K − 3^m) − 1)/3 ≤ 1198.8` (worst at `K = 65`, `m = 41`, the convergent `65/41`); a `decide +kernel` check that
   every `n ≤ 1199` reaches `1` then excludes every nontrivial cycle with `m ≤ 74`, whatever its runs. (For `m ≤ 94` the bound is
   `3357.7`, at `149/94`.)

## What it would give, and what it is not

`ChargedTwist` for every three-run pattern, so a second cycle would need four or more runs; and, from step 4 alone, no nontrivial
cycle with at most 74 odd steps. It is the Simons–de Weger method with the tree's floors: steps 2 and 3 grow with the number of
runs (exponent `2r + 1`), so it does not reach `ChargedTwist` in general. Tom asked for the proof to be elegant and to come from the
physics; this route is neither, and it is recorded so that the constants are not computed again.

## The physics forms of what is left, for the other route

* **Interference.** At `D = 2^K − 3^m` the twist is `t = Σ_{odd j} τⱼ` in `ℤ/D`, `τⱼ = 2^j 3^{−c(j)−1}` (`cycle_heights_mod` at each
  prime); a cycle is total destructive interference of these phases at every prime power of the gap.
* **Time reversal inverts the phases.** The corner of the pattern read backwards is `3^m Σ 3^{c(j)} 2^{−j−1} = 3^m Σ (6τⱼ)⁻¹`
  modulo `D`: reversing the billiard orbit conjugates each phase, which is why the turn's order can change under reversal (485 and
  97, `pair_loop`, join 276).
* **The loop point as a Boltzmann sum.** With `eᵢ` the excess of even over odd steps before the `i`-th odd step (the walk ends at
  `−c`, `c = 2m − K` the charge), `S = Σᵢ 4^i 3^{m−1−i} 2^{eᵢ}` and `D = 2^{−c} 4^m − 3^m`, so the loop point is
  `2^c/4 · Σₛ (3/4)^s 2^{e_{m−1−s}} / (1 − 2^c (3/4)^m)`: the heights of the walk summed over its past with the factor
  `(3/4)^s = e^{−s log(4/3)}`, the temperature of the heat ceiling. The ground state has every `eᵢ = 0`.
