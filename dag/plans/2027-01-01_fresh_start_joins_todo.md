# fresh_start items 1–3: what they join to, and what is left (2027-01-01)

Tom: "what else and to join", after joins 887–889 (`LevelTheta/FrickeSplit`, `CavityPrimes`, `NetworkTrees`; commit `96252b6cc`).
The ledger of the reading is `2027-01-01_fresh_start_second_reading.md`.

## A. Joins in Lean (this round)

1. **[done, join 891] The trees are the mass, for every network in detailed balance** (`NetworkTrees/MassTrees.lean`). With
   `RH.ShtukaMassLaw.cuspDet_eq_const_mul`, `mass_dvd_cuspDet_of_reciprocal`, `massNum_dvd_cuspDet` and `matrix_tree`: the
   trees toward `j` are `c · m_j` for one `c` (the Markov chain tree theorem: the stationary law of the walk), and the
   numerator of the mass `Σ 1/|Aut|` divides the number of rooted spanning trees.
2. **[done, join 891] At every prime level** (`NetworkTrees/EveryLevel.lean`): on the tree's network at every prime `p` and every prime
   `ℓ ≠ p` (`RH.FltInputs.ramanujan_every_level`, counts `ssHeckeMatrixC`, masses `1/placeWidthChar`, `ward`, `balance`), the
   numerator of `Σ 1/width` divides the number of spanning trees of the `ℓ`-isogeny network.
3. **[done, join 891] Mazur's index at 167** (`Trees167`): `deg(photon c167) = numerator((167 − 1)/12) = 83`
   (`RH.FillM8.BrandtCert.Eisenstein.mazur167`) is the trees over `1089`.
4. **[done, join 891] The α backbone's 144** (`CavityPrimes/Alpha.lean`): `RH.AlphaDigits.NB6 = Tr(p₆(B₂(167))) = 144` is Eichler's sum
   `eichlerSumP 167 64`, `(167 − 1)/12` plus class numbers; `137 = NB6 − b` (`RH.AlphaDigits.backbone`); the same 144 at 431.
5. **[done, join 891] The eleven** (`LevelTheta/FrickeSplit` or a join file): `h(−167) = 11` is the number of Fricke-fixed cells, of
   orders with an element of norm 167 (`norm167_iff_fixed`), of the weight-3 theta series of `independent_167`, and `|tr W|` at
   weights 2 and 4; the golden plane is `W = −1` at weight 2 (`RH.ThesisCh4.frob_on_golden`) as the 26 is at weight 4.

## B. Left from the reading (not built)

6. The mod-12 asymmetry table of `B₂(p)` for every prime `p ≥ 13` (ledger item 6; replaces the lookup table `chiralCount`).
7. The FCC defect threshold `V_c = 12/W = 8.924` (item 4; the crystal form of `TreeTrapping.bound_state_iff_green`).
8. [done, join 894: `JitterbugSprings`] Springs on the jitterbug: Poisson's ratio `1/3` at the cuboctahedron, `1/(d + 1)` on a 4-design (item 5; derivation chain §9.2.5).
9. [done, join 894: `StrongCP`] Strong CP from reflection: `θ ∈ {0, π}` (item 7; derivation-chain work list item 12).
10. [done, join 894: `HorizonFluid`] Damour's horizon fluid, `η/s = 1/4π` from Raychaudhuri (item 8).
11. [built, join 917: `RH.Sunrise`] The equal-mass sunrise as the `X₁(6)` family (item 9).
12. [partly done, join 894: genus 14 `GenusFourteen`, the two 168s `FanoFrames`, no rank-24 theta eigenform `ThetaNotEigen`] The small ones of item 10 (no rank-24 theta eigenform; A₂ modes not blocked; genus 14 iff `{167, 173, 181}`; Fano only in
    characteristic 2; the two 168s one; PG(m, 2); Knill–Laflamme empty; every split of E₈; su(3) Killing fields of the cell;
    ½(Bose ± Fermi); Kerr orbits at every spin; the jitterbug's volume; `Tr M = 1, Tr M² = −2`; no subfield of `ℚ(α)`).

## C. Left inside items 1–3

13. Item 1: `W` and the weight-4 Brandt matrices as operators (the connecting ideals `I_i I_j⁻¹`); the theta span at the corner orders.
14. [golden at 431 done, join 894: `CavityPrimes/Level431`] Item 2: `Tr B(64) = Tr p₆(B(2))` at every level (`ℓ² → ℓ⁶` from `brandt_trace_sq`); the golden sector at 431 (a certificate of `B₂(431)`).
15. Item 3: `Σ 1/width = (p − 1)/12` on the supersingular places at every level (the tree has it on the quaternion side,
    `RH.EichlerTrace.mass_formula`), which would make item A.2 read "Mazur's numerator of `(p − 1)/12` divides the trees".
