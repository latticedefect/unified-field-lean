# Jacquet–Langlands on the network, and the modes of its edges

[The record](README.md) · [Networks of curves, and Hecke waves](networks-and-waves.md) · [The front page](../../README.md) ·
[The network at 167 against the forms](https://latticedefect.github.io/unified-field-lean/jl167.html)

Joins 705, 715, 724, 731, 740, 754 (31 December 2026). Every theorem below has no hypothesis, and `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

## In brief

| | What is proved | Lean |
|---|---|---|
| 1 | At 167, `T₂` on the forms has the network's fourteen tones: `charpoly(T₂) = (X² + X − 1)·Q_b` | `jl167_charpoly_explicit` |
| 2 | At 167, the same for every `T_q`, with one eigenform per tone at every prime | `jl167_every_prime`, `jl167_joint` |
| 3 | At every level `Lp`, the curves carry the eigenvalues of the forms, `U_ℓ` included | `jl_every_level` |
| 4 | The Eichler order of level 2 at 167 has 42 classes; `dim S₂(Γ₀(334)) = 41 = 2·14 + 13` | `card_places`, `split_334` |
| 5 | At `(167, 2)`: `42 = 1 + 28 + 13`, and `W₂` splits the 13 as `7 + 6` | `net167_split` |
| 6 | Every supersingular network is connected and not bipartite | `ss_connected`, `ss_nonBipartite` |
| 7 | At every pair of primes, `W_ℓ` on the new edge modes: `dim(+1) − dim(−1) = f − 1` | `fricke_split` |

**The idea in three lines.**
The old forms live on the **nodes** of the network (the supersingular curves).
The forms new at `ℓ` live on its **edges** (the points of `X₀(ℓ)`), and `W_ℓ` **reverses an edge**.
The two signs of `W_ℓ` differ only by the **self-dual edges**.

---

## 1. At 167, for T₂

*Join 705 · thesis ch. 5, item 67 · `JL167/Bridge.lean`, `JL167/JL.lean`*

**Statement.** `charpoly(T₂ | S₂(Γ₀(167))) · (X − 3) = charpoly(B₂(167))`.

**The bridge** from the thesis's explicit matrix to FLT's:

| Step | Lean |
|---|---|
| `𝔽₁₆₇[i]` embeds in any algebraically closed `K` of characteristic 167 | `emb` |
| The fifteen `j`'s are supersingular: from `1728` along a spanning tree, by FLT's "a `Φ₂`-neighbour of a supersingular `j` is supersingular" | `sj_mem` |
| They are all fifteen supersingular places | `placeEquiv` |
| FLT's Hecke matrix at `(167, 2)` is `B₂(167)` transposed | `hecke_entry` |

**Then.**
- Each eigenvalue `≠ 3` of `B₂(167)` is an eigenvalue of `T₂` (`jl167_eigenvalue`).
- The fourteen roots are simple, since `Q_b ≡ −64X + 16 (mod X² + X − 1)`, so no root of `Q_b` is golden (`qbZ_golden`).
- With `dim S₂(Γ₀(167)) = 14`, that fixes the polynomial (`jl167_charpoly`).

---

## 2. At 167, for every T_q

*Join 715 · item 67, second clause (the thesis checked `q ≤ 43`; proved for every `q ≠ 167`) · `JL167/Pair.lean`, `JL167/AllPrimes.lean`*

**Statement.** For every prime `q ≠ 167`: `charpoly(T_q) · (X − (q + 1)) = charpoly(B_q(167))`.

**Why one prime at a time is not enough.** It gives each Brandt eigenvalue as *some* eigenvalue of `T_q`, not which eigenform's.

**What pairs them.**

| Step | Lean |
|---|---|
| A relation of `T_q + k·T_ℓ` on the forms holds for `B(q) + k·B(ℓ)` (FLT's Hecke-algebra transfer) | `brandt_kill_pair` |
| So `c + k·a` is an eigenvalue of `T_q + k·T_ℓ` on a common eigenvector | `brandt_pair_eigen` |
| `B(2)` and `T₂` have simple spectrum, so `B(q)` and `T_q` are diagonal in their eigenbases | `cq_spec`, `dq_spec` |
| For all but finitely many `k`, only the right partner fits: `c_q(r) = d_q(r)` | `cq_eq_dq` |

**Result.** One eigenform per tone, with the same number at every prime (`jl167_joint`).

---

## 3. At every level Lp

*Join 724 · `JLEveryLevel/EveryLevel.lean`*

**Statement.** For a prime `p`, a level `L` prime to `p` and a prime `ℓ ≠ p`, every eigenvalue of the supersingular Hecke matrix of
`X₀(L)` mod `p` on a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(Lp))` (`U_ℓ` when `ℓ ∣ L`), or its conjugate is.

| | Lean |
|---|---|
| Relations pass from the forms to the curves | `brandt_kill_level` |
| The eigenvalues | `jl_every_level` |
| Exactly, for a real eigenvalue | `jl_every_level_real` |

**Why it works.** FLT's toric theorem is stated at every level, and the transfer sends `ℓ ∣ N` to `U_ℓ`.

---

## 4. The Eichler order of level 2 at 167

*Join 724 · item 236 · `JLEveryLevel/Level334.lean`*

| | | Lean |
|---|---|---|
| Classes of the order (supersingular points of `X₀(2)` mod 167) | 42 | `card_places` |
| `dim S₂(Γ₀(334))` | 41 | `dim_334` |
| `42 = 1 + 41`, `41 = 2·14 + 13` | | `split_334` |
| Its Brandt eigenvalues are `T_ℓ`-eigenvalues at level 334, `U₂` at 2 | | `jl_334` |

---

## 5. The modes of the edges at 167

*Join 731 · item 236 · `EdgeModes/Flip.lean`, `EdgeModes/Network167.lean`*

**The picture.**
- A point of `X₀(2)` is a curve with a subgroup of order 2: **an edge of the network**.
- The 42 points are the `Φ₂`-edges of `B₂(167)`, the double edge at `1728` and the triple edge at `0` counted once (`edges_are_B167`).
- **`W₂` reverses an edge** (`E → E/C` becomes `E/C → E`).
- It fixes two edges (`flp_fixed`): the loop at `1728` (`1 + i`) and the loop at `151 = 8000 mod 167` (`√−2`).

**Old and new modes.** A function on the edges is *old* if it comes from the nodes, `h₁(source) + h₂(target)`, and *new* if it sums to zero out of and into every node.

**The general count** (`EdgeData.flip_split`), for any connected, non-bipartite network:

| | Dimension |
|---|---|
| Old modes | `2V − 1` |
| New modes | `P − 2V + 1` |
| New, flip `= +1` | `E − V` |
| New, flip `= −1` | `(E − f) − (V − 1)` |

`V` nodes, `P` oriented edges, `E` unoriented edges, `f` self-dual edges.

**At 167** (`net167_split`):

| `V` | `P` | `E` | `f` | old | new | `W₂ = +1` | `W₂ = −1` |
|---|---|---|---|---|---|---|---|
| 15 | 42 | 22 | 2 | 29 = 1 + 28 | 13 | 7 | 6 |

---

## 6. Every network is connected and not bipartite

*Join 740 · `EdgeModes/EveryLevel.lean`*

**Statement.** At every prime `p` and prime `ℓ ≠ p`, the supersingular `ℓ`-isogeny network mod `p` is connected and not bipartite
(`ss_connected`, `ss_nonBipartite`). So every edge model splits as in §5 (`split_every_level`).

**Why.** A mode equal at both ends of every step is an eigenvector for `ℓ + 1`; one opposite at the two ends is an eigenvector for `−(ℓ + 1)`.
Ramanujan's bound keeps every other eigenvalue within `2√ℓ < ℓ + 1` (`connected_of_ramanujan`, `nonBipartite_of_ramanujan`).

---

## 7. W_ℓ at every pair of primes

*Join 754 · `EdgeModes/Fricke.lean`*

**Found in FLT, unused until now.** An automorphism of the function field `κ(j, j_ℓ)` of `X₀(ℓ)` exchanging its two maps from
`κ(j)` (`exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap`).

| Step | Lean |
|---|---|
| `W_ℓ² = 1` | `fricke_sq` |
| On the places of `X₀(ℓ)`, it exchanges the two ends of every point | `restrict_beta_frickePlace` |
| The supersingular points of `X₀(ℓ)` are an edge model of the network | `ssNet`, `ssNet_edge` |
| On the new modes, `dim(W_ℓ = +1) − dim(W_ℓ = −1) = f − 1` | `fricke_split` |

---

## What it teaches

- **Jacquet–Langlands at 167 is one bijection of eigenvectors**, the same at every prime: the golden pair is the form with field `ℚ(√5)`, `Q_b` the other orbit, the photon `3` the Eisenstein series.
- **Different primes are joined by a relation of the whole Hecke algebra**, carried from the forms to the curves by the toric part of `J₀(p)`.
- **Old forms on the nodes, new forms on the edges**, and `W_ℓ` is an edge's reversal.
- **The sign of `W_ℓ` is set by the self-dual edges**: the curves where `ℓ` ramifies in the endomorphism ring (`ℤ[i]` at `1728`, `ℤ[√−2]` at `8000` for `ℓ = 2`).
- **Connectivity is Ramanujan's bound.**

## Computed, not proved

**At 334 (Sage).**

| | Characteristic polynomial |
|---|---|
| `W₂` on the 13 newforms of level 334 | `(x + 1)⁶(x − 1)⁷`, the same as reversal on the new edge modes |
| `U₂ = −W₂` there | `(x − 1)⁶(x + 1)⁷`, the thesis's `(6, 7)` |
| Sage's `BrandtModule(167, 2).hecke_matrix(2)` | `(x − 5)(x − 1)⁶(x + 1)⁷(x² − 3x + 1)(x² + 5x + 5)·…`; the thesis's `5` and `a_f ± 2` are Sage's normalisation at `2 ∣ N`, not `U₂` |

**The count of `f`.**
- `f = ν(ℓ)` when `(−ℓ/p) = −1`, else 0. Here `ν(ℓ)` counts the fixed points of `W_ℓ` on `X₀(ℓ)`; at `ℓ = 2`, `f = [p ≡ 3 mod 4] + [p ≡ 5, 7 mod 8]`.
- `tr(W_ℓ | new) = f − 1` holds with no exception for `ℓ ≤ 13` and `5 ≤ p < 120`. This is the classical count of Atkin–Lehner fixed points.

**Item 236's whole table from the formula.**

| `p` | `V` | `P` | `f` | new | `U₂ = (+1, −1)` |
|---|---|---|---|---|---|
| 167 | 15 | 42 | 2 | 13 | (6, 7) |
| 197 | 17 | 49 | 1 | 16 | (8, 8) |
| 263 | 23 | 66 | 2 | 21 | (10, 11) |
| 349 | 29 | 87 | 1 | 30 | (15, 15) |

## Open

- **Counting `f` by class numbers** (Deuring).
- **The new edge modes as newforms.** This needs the forms-to-curves direction of Jacquet–Langlands, with multiplicities; with it `fricke_split` becomes a theorem about `S₂(Γ₀(ℓp))`.
- **Realness of the Brandt eigenvalues at level `L > 1`.** It would remove the "or its conjugate" in §3.
- **The integer entries of `B_q(167)` for `q ≥ 3`.** The theorems are about FLT's matrix; its entries are not computed.

Searched 1 January 2027 for the first three:
- **OpenAI's port (`Ports/OpenaiErh`):** its quaternion-heavy part (`BSD/RADCOM`) is not about definite quaternion algebras, and its Atkin–Lehner file is local (`RankCircuits/XL/Auto/Fricke.lean`).
- **constantterm/gln (`Dec29/GLnWaves`, `GLnGalois`):** it has newforms and the Fricke involution at the full level (`EigenformSource`: `f(−1/Nz) = η (…) f`, `‖η‖ = 1`), not the partial `W_ℓ` and not the Brandt side.
- **The tree's own Eichler–Jacquet–Langlands (`Dec25/EichlerNew`):** it takes the basis theorem as a hypothesis (`EichlerBasisAt2`).

## The Lean

| File | Main theorems | Join |
|---|---|---|
| `Vendor/Whole/Dec31/JL167/Bridge.lean` | `sj_mem`, `placeEquiv`, `hecke_entry` | 705 |
| `Vendor/Whole/Dec31/JL167/JL.lean` | `jl167_eigenvalue`, `jl167_charpoly`, `jl167_charpoly_explicit` | 705 |
| `Vendor/Whole/Dec31/JL167/Pair.lean` | `brandt_kill_pair`, `brandt_pair_eigen` | 715 |
| `Vendor/Whole/Dec31/JL167/AllPrimes.lean` | `cq_eq_dq`, `jl167_joint`, `jl167_every_prime`, `jl167_q_le_43` | 715 |
| `Vendor/Whole/Dec31/JLEveryLevel/EveryLevel.lean` | `brandt_kill_level`, `jl_every_level` | 724 |
| `Vendor/Whole/Dec31/JLEveryLevel/Level334.lean` | `card_places`, `dim_334`, `split_334`, `jl_334` | 724 |
| `Vendor/Whole/Dec31/EdgeModes/Flip.lean` | `EdgeData.flip_split` | 731 |
| `Vendor/Whole/Dec31/EdgeModes/Network167.lean` | `edges_are_B167`, `flp_fixed`, `net167_split` | 731 |
| `Vendor/Whole/Dec31/EdgeModes/EveryLevel.lean` | `ss_connected`, `ss_nonBipartite`, `split_every_level` | 740 |
| `Vendor/Whole/Dec31/EdgeModes/Fricke.lean` | `fricke_sq`, `ssNet_edge`, `fricke_split` | 754 |

Axioms: `JL167/Axioms.lean`, `JLEveryLevel/Axioms.lean`, `EdgeModes/Axioms.lean`.
