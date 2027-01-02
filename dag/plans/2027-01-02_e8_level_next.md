# Where the E₈ level joins go next (2027-01-02)

Tom: "where shuld the be connected to next", after joins 990 (`RH.E8Level.e8_roots_fix_the_level`: `6 tr B(2)² − 4h = |Φ(E₈)| = 240`
at exactly one prime level, 167) and 992 (`roots_on_both_sides`: the algebra `(−1, −167)` turns the roots and its network counts them).

Checked first, in Sage (`BrandtModule`, primes below 800) and with the tree's own `eichlerSumP`, `hurwitzP` (primes below 2000):

| count at 167 | its value | prime levels with the same value | Eichler's bound leaves |
|---|---|---|---|
| `6 tr B(2)² − 4h` (Ch. 6's `D₄(167)`) | 240 = `|Φ(E₈)|` | **167 only** (join 990) | `p ≤ 206` |
| `tr B(3)²` (Ch. 8: the 72 neutral roots of `E₆`) | 72 | **167, 179** | `p ≤ 217` |
| `tr B(5)²` (Ch. 9: `+ 1 = 137`) | 136 | **167, 191** | `p ≤ 273` |
| `tr B(7)²` | 192 | 167, 179, 229 | |

## The list, in the order I would do it

1. **`tr B(5)² + 1 = 137` is not 167-exclusive: it holds at 167 and at 191, and nowhere else.** Chapter 9 §9.3.8 calls the identity
   167-exclusive; `RH.EichlerTrace.Lepton` (`trace_B5_sq_levels`) checked it against the lepton levels 197, 263, 349 only, and its docstring says
   "the chapter's claim is right". With Eichler (`brandt_trace_sq`) and the bound `tr B(5)² ≥ (p − 1)/2` the set of levels is exactly `{167, 191}`:
   a Lean theorem in the form of `twoStep_eq_240_iff`, and the same for `tr B(3)² = 72` at `{167, 179}`. Changing Lepton's wording is a change
   to another file's claim: ask first. What it teaches: of the chapters' trace readings, only the `E₈` count selects 167; the `E₆` and `137`
   readings are shared with one other level each.
2. **Make the level an output of α's derivation.** `RH.OneLagrangian.alpha_chain` (join 965) fixes the network at 167 (`spec167`) and runs matter on
   `e8RootsDbl`. With `e8_roots_fix_the_level` the level is the unique prime whose network's two-step count is the size of the root set that
   matter goes by. A restatement of the chain with the level derived, not given: read join 965's premise list first for where 167 enters.
3. **The map from walks to roots** (the open piece; `RH.CuspDressing.Price`: "No map from those walks to the roots is known"). `E₈` is a module
   over `ℤ⟨ι, π⟩` and `(1 + π)/2` (`CurveOnRoots`). If the reduced norm is multiplicative on the action, an isogeny of degree `n` at the curve's
   class carries a root (norm 2) to a vector of norm `2n`. Compute in Sage first whether the two-step walks at that class, as elements of norm 4,
   send the 240 roots onto a set whose count is read by `6 tr B(2)² − 4h`; no Lean until a statement survives the numbers.
4. **Pages.** Joins 990 and 992 on the chapter 6 page (`thesis6.html`, where α is read from the network) and a line on the shtuka page's new
   section; joins 970 and 977 are already on the Yang–Mills and shtuka pages.

**Done, 2 January:** item 1, `Vendor/Whole/Jan02/E8Level/Readings.lean`, join 1001 (`plus_one_137_iff`, `trace_B3_sq_iff`, `readings_at_167`). Lepton.lean's docstring now says the claim holds against the lepton levels and, over all prime levels, at 167 and 191. In the range the kernel checks, 143 = 11·13, which is not prime, also has `E_p(9) + 3E_p(1) = 72`.

**Done, 2 January:** item 2, `Vendor/Whole/Jan02/E8Level/Alpha.lean`, join 1007 (`alpha_at_root_level`, `tree_has_the_levels_counts`). That the tree's `B₂(167)` is FLT's class set at 167 up to the order of the classes is not proved; the two have the same `tr B(2)²` and `h`.

**Item 3, tested, 2 January (Python on the matrices of `RH.CuspDressing.NetworkOnE8`; no Lean, as planned).**
* *Holds at all 13 places.* Each 2-step carries the 240 roots onto the 240 norm-4 vectors lying over one 15-point totally singular
  4-space of `E₈/2E₈`; that much follows from `step_scale` and `step_back` alone. What is not automatic: the three such 4-spaces at a place
  meet only in 0, so the three steps carry the roots onto 720 distinct norm-4 vectors, a third of the 2160. The 135 singular classes are
  the 135 Kneser 2-neighbours of `E₈`.
* *Does not survive.* Counting, over the 47 closed two-step walks of `table`, the roots that the composite sends into `2E₈` gives 240 on 12
  walks, 48 on 11, 16 on 14, 0 on 10, total 3632. No weighting found gives `6 tr B(2)² − 4h = 240`, and the count depends on the action
  chosen behind each step (`NetworkOnE8`: "the rings agree, and the actions may differ"). The 39 steps give 37 distinct 4-spaces, covering
  134 of the 135 classes; also choice-dependent.
* *Open.* Whether the three 4-spaces at a place lie in a spread of nine (`9 · 15 = 135`, and `2160 = 9 · 240`, `9 = σ₃(2)`). Not tested.
