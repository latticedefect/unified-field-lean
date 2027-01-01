import Mathlib
import Vendor.Whole.Jan01.LevelTheta.Orders167
import Vendor.Whole.Dec31.ThesisCh4.Cascade

/-!
# The weight-4 split at level 167: `41 = 26 + 15`, with Hecke traces `5, 11, 34, 83` on the 26

Level-`N` theta plan (`dag/plans/2027-01-01_level_N_theta_plan.md`), step 8: the traces of `T₃, T₅, T₇` on the 26-dimensional
piece of the weight-4 Brandt module at 167, the thesis's matter bridge, "by kernel counts of lattice vectors". The fresh_start
notes (06:110, 10:31, 36:16–53, 51:520) read the 26 as the dimension of `F₄`; the second reading of those notes
(`dag/plans/2027-01-01_fresh_start_second_reading.md`, item 1) found the reason: it is the class number.

**The objects.** The fifteen left orders `O_i` of `Orders167` (`Gz i`, the form `trd(x ȳ) = 2N(x)`; `trv i`, the reduced
trace), and in each the prime over 167: `P_i = {x ∈ O_i : Gz i x ≡ 0 mod 167}`, the radical of the norm form mod 167. Here
`PB i` is a basis of it (rows in the radical, `PB_radical`; index `167²`, `PB_det`, which is the index of the radical because
`Gz i` has rank 2 mod 167, `Gz_rank_two`), `Hz i = PB i · Gz i · PB iᵀ / 167` the form `trd(x ȳ)/167` on it (`PB_gram`), and
`tp i = PB i · trv i` the reduced trace on it (`PB_trace`). Every element of `O_i` of norm divisible by 167 lies in `P_i` (the
order is maximal at the ramified prime), so the elements of `O_i` of norm `167 m` are the vectors of `Hz i` of norm `m`.

**The counts** (all by the kernel, on boxes of at most 49 points; completeness as in `Orders167`, `completeH`):
* `dim_weight_four`: `Σ_i (1/|O_i^×|) Σ_{N(x) = 1} (trd(x)² − 1) = 41`. The thirteen orders with units `±1` give `3` each,
  the two corners (`j = 1728`, `j = 0`) give `1` each: `41 = 13·3 + 1 + 1`.
* `fricke_traces`: `Σ_i (1/|O_i^×|) Σ_{x ∈ P_i, N(x) = 167 m} (trd(x)² − 167 m) = 167·t_m` with `t_m = −11, −12, −24, −60, −168`
  at `m = 1, 2, 3, 5, 7`. This is the trace of `B(167 m) = B(m)·B(167)` on the weight-4 Brandt module, and `W = B(167)/167` is
  its Fricke (Atkin–Lehner) involution, so `t_m = tr(T_m W)` and `t_1 = tr W`.
* `norm167_iff_fixed`: `O_i` has an element of norm 167 exactly at the eleven cells fixed by the tree's Fricke permutation
  `frob167 = (4 6)(7 8)`; so `tr W = −11 = −#(fixed cells) = −h(−167)` (`fricke_trace_eq`, with `frob_fixed_eleven`,
  `RH.ThesisCh4.Cascade.fricke_fixed` and `class_numbers`). At a fixed cell `W` is conjugation by `π_i`, `π_i² = −167`, a
  half-turn of the trace-zero part: trace `−1`; the paired cells `4 ↔ 6`, `7 ↔ 8` carry no trace.
* **`fricke_split`**: with the traces `tr T_m = −2, −2, 8, −2` of `weight_four_traces`, the `W = −1` part has dimension
  `(41 + 11)/2 = 26` and traces `5, 11, 34, 83` for `T₂, T₃, T₅, T₇`; the `W = +1` part has dimension 15 and traces
  `−7, −13, −26, −85`. Sage (modular symbols, `S₄(Γ₀(167))`, sign `+1`) gives the same two pieces, the 26 being its Atkin–Lehner
  `+1` part (`intake/raw/plans_2027-01-01/fresh_start_second/checks/weight4_split.sage`).

**What it teaches.** The 26 is `(41 + h(−167))/2`: half the space plus half the number of orders that contain `√−167`, because
`√−167` turns the trace-zero part of its order by a half-turn. The same count gives `4 + 1` at 23, `8 + 3` at 47 and `39 + 26`
at 263 (`h = 3, 5, 13`), and `13 + 2` at weight 2 (`fricke_fixed`). Nothing of `F₄` enters.

**Not here.** The operator `W` and the Brandt matrices of weight 4 as matrices (the connecting ideals `I_i I_j⁻¹`); Eichler's
trace formula with the Atkin–Lehner twist, which says these sums are the traces (cited, as in `Orders167`); that the `O_i` are
orders (the Gram matrices are checked, the multiplication is not).
-/

set_option autoImplicit false

namespace RH.LevelTheta.Fricke

open Matrix Finset RH.LevelTheta

attribute [local instance 10000] Int.instDecidableEq instDecidableEqRat

/-! ## The prime over 167 in each order -/

def PB : Fin 15 → Matrix (Fin 4) (Fin 4) ℤ := ![!![1, 0, 2, 0; 0, 1, 0, 2; -84, 0, -1, 0; 0, -84, 0, -1], !![1, 0, 0, 2; 0, -3, 8, 0; 0, 22, -3, 0; -84, 0, 0, -1], !![1, 0, 0, 2; 0, 1, 6, 0; 0, -28, -1, 0; -84, 0, 0, -1], !![2, -1, 1, -2; -5, 3, -6, 1; 16, -31, 2, 1; 76, 15, 1, 1], !![-2, 1, 2, -6; -1, 8, -1, -1; 3, -1, 8, -2; -81, -1, 3, 2], !![0, 0, 1, 2; 1, 2, -9, 1; -9, -18, 2, 0; -88, -9, 1, 0], !![0, 8, -1, 1; -4, -1, -2, -6; 5, -1, 8, 2; -84, 1, -3, 2], !![-2, 1, -1, -4; 2, 3, -8, -1; 5, -12, 3, 1; 86, -4, -3, -2], !![-2, -1, 1, -4; 2, -3, 8, -1; -5, -12, 3, -1; 79, -5, -2, -2], !![1, 0, 0, 2; 0, 1, -12, 0; 0, 14, -1, 0; -84, 0, 0, -1], !![1, 0, 0, -2; 0, -5, 12, 0; 0, 16, -5, 0; 84, 0, 0, -1], !![0, 0, 1, -1; 2, -1, 2, 1; 55, -111, -1, 0; 112, -56, 0, 1], !![1, 0, -1, -2; 0, 1, 3, -1; 24, -48, -1, 0; 96, -24, -1, -1], !![1, -1, 1, -2; -8, 9, 7, 0; -3, -7, 14, -1; -80, -4, -4, 1], !![1, 0, 0, 2; 0, 1, -4, 0; 0, 42, -1, 0; -84, 0, 0, -1]]

def Hz : Fin 15 → Matrix (Fin 4) (Fin 4) ℤ := ![!![2, 0, -1, 0; 0, 2, 0, -1; -1, 0, 84, 0; 0, -1, 0, 84], !![2, 0, 0, -1; 0, 8, -3, 0; 0, -3, 22, 0; -1, 0, 0, 84], !![2, 0, 0, -1; 0, 6, -1, 0; 0, -1, 28, 0; -1, 0, 0, 84], !![2, -1, -1, -1; -1, 6, -2, -1; -1, -2, 32, -14; -1, -1, -14, 92], !![6, 1, 2, -2; 1, 8, -1, -1; 2, -1, 8, 3; -2, -1, 3, 86], !![2, 1, 0, 0; 1, 10, -2, -1; 0, -2, 18, 9; 0, -1, 9, 88], !![8, -1, -1, 1; -1, 6, -2, -2; -1, -2, 8, -3; 1, -2, -3, 86], !![4, 1, -1, 2; 1, 8, -3, 3; -1, -3, 12, 4; 2, 3, 4, 88], !![4, 1, 1, 2; 1, 8, 3, -2; 1, 3, 12, 5; 2, -2, 5, 88], !![2, 0, 0, -1; 0, 12, 1, 0; 0, 1, 14, 0; -1, 0, 0, 84], !![2, 0, 0, 1; 0, 12, -5, 0; 0, -5, 16, 0; 1, 0, 0, 84], !![2, 1, -1, -1; 1, 2, -1, 0; -1, -1, 112, 56; -1, 0, 56, 112], !![2, 1, 0, 1; 1, 4, -1, 0; 0, -1, 48, 24; 1, 0, 24, 96], !![2, 0, 1, -1; 0, 16, 7, -8; 1, 7, 14, -4; -1, -8, -4, 88], !![2, 0, 0, -1; 0, 4, 1, 0; 0, 1, 42, 0; -1, 0, 0, 84]]

def tp : Fin 15 → Fin 4 → ℤ := ![![0, 0, 167, 0], ![0, 0, 0, 167], ![0, 0, 0, 167], ![0, 0, 0, -167], ![0, 0, 0, 167], ![0, 0, 0, 167], ![0, 0, 0, 167], ![0, 0, 0, -167], ![0, 0, 0, -167], ![0, 0, 0, 167], ![0, 0, 0, -167], ![0, 0, 0, -167], ![0, 0, 0, -167], ![0, 0, 0, 167], ![0, 0, 0, 167]]

def Dh : Fin 15 → Fin 4 → ℚ := ![![(2 : ℚ), (2 : ℚ), (167/2 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (8 : ℚ), (167/8 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (6 : ℚ), (167/6 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (11/2 : ℚ), (334/11 : ℚ), (167/2 : ℚ)], ![(6 : ℚ), (47/6 : ℚ), (334/47 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (19/2 : ℚ), (334/19 : ℚ), (167/2 : ℚ)], ![(8 : ℚ), (47/8 : ℚ), (334/47 : ℚ), (167/2 : ℚ)], ![(4 : ℚ), (31/4 : ℚ), (334/31 : ℚ), (167/2 : ℚ)], ![(4 : ℚ), (31/4 : ℚ), (334/31 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (12 : ℚ), (167/12 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (12 : ℚ), (167/12 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (3/2 : ℚ), (334/3 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (7/2 : ℚ), (334/7 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (16 : ℚ), (167/16 : ℚ), (167/2 : ℚ)], ![(2 : ℚ), (4 : ℚ), (167/4 : ℚ), (167/2 : ℚ)]]

def Lh : Fin 15 → Matrix (Fin 4) (Fin 4) ℚ := ![!![(1 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ); (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-3/8 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-1/6 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-5/11 : ℚ), (-3/11 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (1/6 : ℚ), (1/3 : ℚ), (-1/3 : ℚ); (0 : ℚ), (1 : ℚ), (-8/47 : ℚ), (-4/47 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (1 : ℚ), (-4/19 : ℚ), (-2/19 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (-1/8 : ℚ), (-1/8 : ℚ), (1/8 : ℚ); (0 : ℚ), (1 : ℚ), (-17/47 : ℚ), (-15/47 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-11/31 : ℚ), (10/31 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (11/31 : ℚ), (-10/31 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (1/12 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-5/12 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-1/3 : ℚ), (1/3 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (1/2 : ℚ), (0 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-2/7 : ℚ), (-1/7 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (7/16 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (1/4 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]

def Yh : Fin 15 → Fin 4 → Fin 4 → ℚ := ![![![(84/167 : ℚ), (0 : ℚ), (1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (84/167 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (2/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (0 : ℚ), (2/167 : ℚ)]], ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (22/167 : ℚ), (3/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (3/167 : ℚ), (8/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]], ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (28/167 : ℚ), (1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (6/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]], ![![(96/167 : ℚ), (18/167 : ℚ), (5/167 : ℚ), (2/167 : ℚ)], ![(18/167 : ℚ), (32/167 : ℚ), (3/167 : ℚ), (1/167 : ℚ)], ![(5/167 : ℚ), (3/167 : ℚ), (6/167 : ℚ), (1/167 : ℚ)], ![(2/167 : ℚ), (1/167 : ℚ), (1/167 : ℚ), (2/167 : ℚ)]], ![![(32/167 : ℚ), (-5/167 : ℚ), (-9/167 : ℚ), (1/167 : ℚ)], ![(-5/167 : ℚ), (22/167 : ℚ), (4/167 : ℚ), (0 : ℚ)], ![(-9/167 : ℚ), (4/167 : ℚ), (24/167 : ℚ), (-1/167 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]], ![![(88/167 : ℚ), (-9/167 : ℚ), (-1/167 : ℚ), (0 : ℚ)], ![(-9/167 : ℚ), (18/167 : ℚ), (2/167 : ℚ), (0 : ℚ)], ![(-1/167 : ℚ), (2/167 : ℚ), (10/167 : ℚ), (-1/167 : ℚ)], ![(0 : ℚ), (0 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]], ![![(22/167 : ℚ), (5/167 : ℚ), (4/167 : ℚ), (0 : ℚ)], ![(5/167 : ℚ), (32/167 : ℚ), (9/167 : ℚ), (1/167 : ℚ)], ![(4/167 : ℚ), (9/167 : ℚ), (24/167 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (1/167 : ℚ), (2/167 : ℚ)]], ![![(44/167 : ℚ), (-4/167 : ℚ), (3/167 : ℚ), (-1/167 : ℚ)], ![(-4/167 : ℚ), (24/167 : ℚ), (6/167 : ℚ), (-1/167 : ℚ)], ![(3/167 : ℚ), (6/167 : ℚ), (16/167 : ℚ), (-1/167 : ℚ)], ![(-1/167 : ℚ), (-1/167 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]], ![![(44/167 : ℚ), (-5/167 : ℚ), (-2/167 : ℚ), (-1/167 : ℚ)], ![(-5/167 : ℚ), (24/167 : ℚ), (-6/167 : ℚ), (1/167 : ℚ)], ![(-2/167 : ℚ), (-6/167 : ℚ), (16/167 : ℚ), (-1/167 : ℚ)], ![(-1/167 : ℚ), (1/167 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]], ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (14/167 : ℚ), (-1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-1/167 : ℚ), (12/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]], ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (-1/167 : ℚ)], ![(0 : ℚ), (16/167 : ℚ), (5/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (5/167 : ℚ), (12/167 : ℚ), (0 : ℚ)], ![(-1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]], ![![(112/167 : ℚ), (-56/167 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(-56/167 : ℚ), (112/167 : ℚ), (1/167 : ℚ), (-1/167 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (2/167 : ℚ), (-1/167 : ℚ)], ![(1/167 : ℚ), (-1/167 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]], ![![(96/167 : ℚ), (-24/167 : ℚ), (0 : ℚ), (-1/167 : ℚ)], ![(-24/167 : ℚ), (48/167 : ℚ), (1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (4/167 : ℚ), (-1/167 : ℚ)], ![(-1/167 : ℚ), (0 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]], ![![(88/167 : ℚ), (4/167 : ℚ), (-8/167 : ℚ), (1/167 : ℚ)], ![(4/167 : ℚ), (14/167 : ℚ), (-7/167 : ℚ), (1/167 : ℚ)], ![(-8/167 : ℚ), (-7/167 : ℚ), (16/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (1/167 : ℚ), (0 : ℚ), (2/167 : ℚ)]], ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (42/167 : ℚ), (-1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-1/167 : ℚ), (4/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]]]

def radH : Fin 15 → Fin 4 → ℕ := ![![2, 2, 0, 0], ![2, 1, 0, 0], ![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 1, 1, 0], ![2, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![2, 1, 1, 0], ![2, 1, 1, 0], ![3, 3, 0, 0], ![2, 2, 0, 0], ![2, 1, 1, 0], ![2, 1, 0, 0]]

/-- The determinant of a `4 × 4` integer matrix, written out (cofactors along the first row). -/
def det4 (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
  - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
  + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
  - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))

theorem det_eq_det4 (A : Matrix (Fin 4) (Fin 4) ℤ) : A.det = det4 A := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply, det4]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- The rows of `PB i` lie in the radical of the norm form of `O_i` mod 167. -/
theorem PB_radical : ∀ i r k, (167 : ℤ) ∣ (Gz i *ᵥ PB i r) k := by decide +kernel

/-- `PB i` has index `167²` in `O_i`. -/
theorem PB_det : ∀ i, (PB i).det ^ 2 = 167 ^ 4 := by
  intro i; rw [det_eq_det4]; revert i; decide +kernel

/-- `Gz i` has rank at least 2 mod 167 (a `2 × 2` minor prime to 167), so its radical has index exactly `167²`, that of `PB i`. -/
theorem Gz_rank_two : ∀ i, ¬ (167 : ℤ) ∣ (Gz i 0 0 * Gz i 1 1 - Gz i 0 1 * Gz i 1 0) := by decide +kernel

/-- **The form on `P_i`**: `trd(x ȳ) = 167 · Hz`. -/
theorem PB_gram : ∀ i, PB i * Gz i * (PB i)ᵀ = (167 : ℤ) • Hz i := by decide +kernel

/-- **The trace on `P_i`.** -/
theorem PB_trace : ∀ i, PB i *ᵥ trv i = tp i := by decide +kernel

/-- In `O_i` coordinates the vector `PB iᵀ y` has norm form `167 · (yᵀ Hz y)` and trace `tp i · y`. -/
theorem norm_trace_of_P (i : Fin 15) (y : Fin 4 → ℤ) :
    qfZ i ((PB i)ᵀ *ᵥ y) = 167 * (y ⬝ᵥ (Hz i *ᵥ y)) ∧ trv i ⬝ᵥ ((PB i)ᵀ *ᵥ y) = tp i ⬝ᵥ y := by
  constructor
  · have key : y ⬝ᵥ ((PB i * Gz i * (PB i)ᵀ) *ᵥ y) = ((PB i)ᵀ *ᵥ y) ⬝ᵥ (Gz i *ᵥ ((PB i)ᵀ *ᵥ y)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [qfZ, ← key, PB_gram, smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, PB_trace]

/-! ## Completeness on `P_i`, as in `Orders167` -/

def Hq (i : Fin 15) : Matrix (Fin 4) (Fin 4) ℚ := (Hz i).map (Int.cast : ℤ → ℚ)

theorem sosH (i : Fin 15) (z : Fin 4 → ℚ) :
    z ⬝ᵥ (Hq i *ᵥ z) = ∑ k, Dh i k * (∑ l, Lh i k l * z l) ^ 2 := by
  fin_cases i <;>
    simp [Hq, Hz, Dh, Lh, dotProduct, mulVec, Fin.sum_univ_four] <;> ring

theorem Dh_pos : ∀ i k, 0 < Dh i k := by decide +kernel

theorem posH (i : Fin 15) (z : Fin 4 → ℚ) : 0 ≤ z ⬝ᵥ (Hq i *ᵥ z) := by
  rw [sosH]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Dh_pos i k).le (sq_nonneg _)

theorem symmH_Z : ∀ i, (Hz i)ᵀ = Hz i := by decide +kernel

theorem symmH (i : Fin 15) : (Hq i)ᵀ = Hq i := by
  rw [Hq, ← Matrix.transpose_map, symmH_Z]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inv_colsH : ∀ i j, Hq i *ᵥ Yh i j = fun k => if k = j then 1 else 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem radius_okH : ∀ i j, 14 * Yh i j j < ((radH i j : ℚ) + 1) ^ 2 := by decide +kernel

def qfH (i : Fin 15) (y : Fin 4 → ℤ) : ℤ := y ⬝ᵥ (Hz i *ᵥ y)

theorem qfH_cast (i : Fin 15) (x : Fin 4 → ℤ) :
    ((qfH i x : ℤ) : ℚ) = (fun k => (x k : ℚ)) ⬝ᵥ (Hq i *ᵥ fun k => (x k : ℚ)) := by
  simp [qfH, Hq, dotProduct, mulVec, Fin.sum_univ_four]

def boxH (i : Fin 15) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun j => (((List.range (2 * radH i j + 1) : List ℕ)).map fun k : ℕ => (k : ℤ) - (radH i j : ℤ)).toFinset

theorem mem_boxH {i : Fin 15} {x : Fin 4 → ℤ} (h : ∀ j, |x j| ≤ radH i j) : x ∈ boxH i := by
  refine Fintype.mem_piFinset.2 fun j => List.mem_toFinset.2 (List.mem_map.2 ⟨(x j + radH i j).toNat, ?_, ?_⟩)
  · have := abs_le.1 (h j)
    rw [List.mem_range]; omega
  · have := abs_le.1 (h j)
    omega

/-- **Every vector of `P_i` of norm `≤ 7 · 167` is in the box.** -/
theorem completeH (i : Fin 15) (x : Fin 4 → ℤ) (hx : qfH i x ≤ 14) : x ∈ boxH i := by
  refine mem_boxH fun j => ?_
  have h1 := coord_sq_le (Hq i) (symmH i) (posH i) (Yh i j) j (inv_colsH i j) (fun k => (x k : ℚ))
  have hq : (fun k => (x k : ℚ)) ⬝ᵥ (Hq i *ᵥ fun k => (x k : ℚ)) ≤ 14 := by
    rw [← qfH_cast]; exact_mod_cast hx
  have hy : 0 ≤ Yh i j j := by
    have := coord_sq_le (Hq i) (symmH i) (posH i) (Yh i j) j (inv_colsH i j) (Yh i j)
    nlinarith [posH i (Yh i j), sq_nonneg (Yh i j j)]
  have h2 : ((x j : ℚ)) ^ 2 < ((radH i j : ℚ) + 1) ^ 2 := by
    calc ((x j : ℚ)) ^ 2 ≤ _ := h1
      _ ≤ 14 * Yh i j j := by nlinarith
      _ < _ := radius_okH i j
  have h3 : |(x j : ℚ)| < (radH i j : ℚ) + 1 := by
    have := abs_lt_of_sq_lt_sq' h2 (by positivity)
    exact abs_lt.2 this
  have : |x j| < (radH i j : ℤ) + 1 := by exact_mod_cast h3
  omega

/-- The vectors of `P_i` of norm `167 m`. -/
def shellH (i : Fin 15) (m : ℤ) : Finset (Fin 4 → ℤ) := (boxH i).filter fun y => qfH i y = 2 * m

theorem mem_shellH_iff (i : Fin 15) (m : ℤ) (hm : m ≤ 7) (y : Fin 4 → ℤ) : y ∈ shellH i m ↔ qfH i y = 2 * m := by
  constructor
  · intro h; exact (Finset.mem_filter.1 h).2
  · intro h; exact Finset.mem_filter.2 ⟨completeH i y (by omega), h⟩

/-! ## The weight-4 traces with the Fricke twist -/

/-- `Σ_{x ∈ P_i, N(x) = 167 m} (trd(x)² − 167 m)`. -/
def w4P (i : Fin 15) (m : ℤ) : ℤ := ∑ y ∈ shellH i m, ((tp i ⬝ᵥ y) ^ 2 - 167 * m)

/-- `12 · tr T_m` on the weight-4 module (the sum of `weight_four_traces`). -/
def tr12 (m : ℤ) : ℤ := ∑ i, w4 i m * (12 / ((shell i 1).card : ℤ))

/-- `12 · 167 · tr (T_m W)`. -/
def trW12 (m : ℤ) : ℤ := ∑ i, w4P i m * (12 / ((shell i 1).card : ℤ))

set_option maxRecDepth 100000 in
/-- **The dimension**: `41 = 13·3 + 1 + 1`. -/
theorem dim_weight_four : tr12 1 = 12 * 41 ∧ (∀ i, i ≠ 0 → i ≠ 11 → w4 i 1 * (12 / ((shell i 1).card : ℤ)) = 12 * 3) ∧
    w4 0 1 * (12 / ((shell 0 1).card : ℤ)) = 12 ∧ w4 11 1 * (12 / ((shell 11 1).card : ℤ)) = 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The Fricke-twisted traces**: `tr W = −11` and `tr(T_m W) = −12, −24, −60, −168` at `m = 2, 3, 5, 7`. -/
theorem fricke_traces : trW12 1 = 167 * (12 * (-11)) ∧ trW12 2 = 167 * (12 * (-12)) ∧ trW12 3 = 167 * (12 * (-24)) ∧
    trW12 5 = 167 * (12 * (-60)) ∧ trW12 7 = 167 * (12 * (-168)) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **An element of norm 167 exactly at the Fricke-fixed cells** of the tree's `frob167 = (4 6)(7 8)`. -/
theorem norm167_iff_fixed : ∀ i, (shellH i 1).Nonempty ↔ RH.Connect.BrandtGolden.frob167 i = i := by decide +kernel

/-- **`tr W = −(the Fricke-fixed cells) = −h(−167)`.** -/
theorem fricke_trace_eq :
    trW12 1 = -(167 * 12 * (Finset.univ.filter fun i : Fin 15 => RH.Connect.BrandtGolden.frob167 i = i).card) ∧
      RH.Gross23.hurwitz12 167 = 12 * 11 ∧ RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167 = 11 := by
  refine ⟨?_, RH.ThesisCh4.Cascade.class_numbers.1, ?_⟩
  · rw [fricke_traces.1, RH.ThesisCh4.frob_fixed_eleven]; norm_num
  · have h := RH.ThesisCh4.Cascade.fricke_fixed
    simp only [Prod.mk.injEq] at h
    exact h.2.2.2.1

set_option maxRecDepth 100000 in
/-- **The split at weight 4**: the `W = −1` part has dimension 26 and traces `5, 11, 34, 83` of `T₂, T₃, T₅, T₇`; the
`W = +1` part has dimension 15 and traces `−7, −13, −26, −85`. Each part is `(167 · 12 tr T ∓ 12 · 167 tr(T W))/(24 · 167)`. -/
theorem fricke_split :
    (167 * tr12 1 - trW12 1 = 24 * 167 * 26 ∧ 167 * tr12 1 + trW12 1 = 24 * 167 * 15) ∧
    (167 * tr12 2 - trW12 2 = 24 * 167 * 5 ∧ 167 * tr12 2 + trW12 2 = 24 * 167 * (-7)) ∧
    (167 * tr12 3 - trW12 3 = 24 * 167 * 11 ∧ 167 * tr12 3 + trW12 3 = 24 * 167 * (-13)) ∧
    (167 * tr12 5 - trW12 5 = 24 * 167 * 34 ∧ 167 * tr12 5 + trW12 5 = 24 * 167 * (-26)) ∧
    (167 * tr12 7 - trW12 7 = 24 * 167 * 83 ∧ 167 * tr12 7 + trW12 7 = 24 * 167 * (-85)) := by
  decide +kernel

/-- **The 26 is `(41 + h(−167))/2`.** -/
theorem twenty_six : (41 + 11) / 2 = 26 ∧ (41 - 11) / 2 = 15 ∧ 41 = 13 * 3 + 1 + 1 := by norm_num

end RH.LevelTheta.Fricke
