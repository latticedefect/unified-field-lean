# C2d `AssemblyTwo.lean`: found-table (2027-01-01)

Part C2d of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`. Target `RH.PrimeTuples.prime_tuples_char_two`
(`ringChar F = 2`, `n ≥ 3`, constant `(2m²n² + 1)((n!)ᵐ + nᵐ + 1) + 64(m+1)²n^{m+2}`).

Whole-disk search (`lean_local_search`, `lean_tree_search`): `prime_tuples_char_two`, `AssemblyTwo`, `dir_line_bound_two`
have no declaration anywhere (only the plan row); no other characteristic-2 assembly of Bary-Soroker's count on disk
(`docs/record/primes-and-zeta.md` l. 594 lists "characteristic 2 in degree `≥ 3`" as open).

| needed | found | file | hypothesis on the characteristic |
|---|---|---|---|
| split into lines along `v`, `N = Σ_a dirGoodCount` | `DirAssembly.primeTupleCount_eq_dir` (`lineCoeffs_bijective`) | `DirAssembly.lean` | none |
| Schwartz–Zippel count of bad lines | `DirAssembly.card_zeros_le` | `DirAssembly.lean` | none |
| branch points over `k`, `dirBadCount ≤ 2m²n` | `DirAssembly.dirBadCount_le` (uses `DirGenus.dirBadSet`, `mem_dirBadSet_of_not_separable`, `card_dirBadSet_le`) | `DirAssembly.lean`, `DirGenus.lean` l. 271–349 | none (checked: no `ringChar`/`CharP` in these) |
| `dirGoodCount ≤ q` | `DirAssembly.dirGoodCount_le` | `DirAssembly.lean` | none |
| `S_nᵐ` via the roots, class of `n`-cycles `((n−1)!)ᵐ` | `blockHom_injective`, `blockHom_surjective`, `card_dirCycleClass` | `DirAssembly.lean` (`DirGenus.eq_one_of_blockHom_eq_one`) | none |
| Galois, curve, f.g., roots, Frobenius lift | `dirCover_isGalois`, `dirCover_isCurveOver`, `dirCover_fg`, `dir_exists_roots`, `dir_frobenius_lift` | `DirLift.lean` | none |
| monodromy `S_nᵐ` | `dir_line_full` | `DirMonodromy.lean` | none |
| Frobenius class count | `dir_frobenius_class_count` | `DirClasses.lean` | none |
| twisted Weil `|N_τ − (q+1)| ≤ 2g√q` | `dir_twisted_weil` | `DirWeil.lean` | none |
| **genus** | `RH.PrimeTuples.dir_genus_le_two`: `2g ≤ 2m²n²·finrank` | `DirGenusTwo.lean` l. 494 (built 17:34) | `ringChar k = 2` (proof uses none) |
| **Morse, one collision, coprime off `Φ = 0`** | `RH.PrimeTuples.dir_good_lines_two`: `n ≥ 3`, `Φ.totalDegree ≤ 64(m+1)²n²` | `DirMorseTwo.lean` l. 1026 (built 17:34) | `ringChar F = 2` |
| the one place `ringChar ≠ 2` enters the assembly | `DirAssembly.dir_line_bound` (`h2`, passed only to `dir_genus_le`) | `DirAssembly.lean` | restated here as `AssemblyTwo.dir_line_bound_two` with `dir_genus_le_two`, constant `2m²n² + 1` |
| `primeTupleCount` | `Assembly.lean`'s | `Assembly.lean` | — |

Plan: `AssemblyTwo.dir_line_bound_two` = `dir_line_bound`'s proof with `dir_genus_le_two` and `Kc = 2m²n² + 1`
(`B + 1 ≤ 2m²n + 1 ≤ Kc`); `prime_tuples_char_two` = `prime_tuples_odd`'s proof with `dir_good_lines_two` (`64` for `16`).

## Result (2027-01-01)

`AssemblyTwo.lean` built in the queue first time (8.7 s, no warnings in the file):
`RH.PrimeTuples.prime_tuples_char_two` depends on `[propext, Classical.choice, Quot.sound]`. Statement as fixed. Helper
`RH.PrimeTuples.AssemblyTwo.dir_line_bound_two`. Not yet imported in `Vendor.lean` (left to the coordinator).
