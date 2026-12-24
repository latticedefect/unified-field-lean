# BianchiTwo: verification

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`.

- Build: `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.BianchiTwo` succeeds (10938 jobs; the module was replayed from its build
  record); two style warnings, `BianchiTwo/Bounce.lean:77`, `:84`. `scripts/lean_queue.sh …/Axioms/BianchiTwo.lean` succeeds; all 25 theorems
  print `propext, Classical.choice, Quot.sound`.
- Forbidden constructs in the module's files: none.

## Targets

1. ok. `bianchiTwo_isVacuum_iff` (`BianchiTwo/Ricci.lean:268`), `bianchiTwo_gauge_isVacuum_iff` (`:286`), on `IsVacuum`
   of `Defs.lean`, from the metric; the hypotheses are an open set of times, class C², `N ≠ 0`. The wall and the `dewitt`
   constraint: `wallSystem_iff_dewitt` (`BianchiTwo/Bounce.lean:88`). `WallSystem` is the ODE system, not an open hypothesis.
2. ok. `isVacuum_iff_taub`, `tendsto_deriv_taub_atBot`, `tendsto_deriv_taub_atTop`. The iff is on any nonempty open interval.
3. ok. `bounce_law`, `bounce_of_tendsto`, `reflect3_eq_dewitt`. `reflect3`, `wall3` are the tree's
   (`Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:70`, `:46`). The vector in the formula is the normal `G⁻¹ w`; with the
   components of `w` read as a vector `G(w, w) = 0`. This is the only reading of the target that has a meaning.
4. ok. `bounce_of_two_le`, `bounce_of_lt_two`, `bounce_bkl`, `bkl_is_taub_transition`. `kasner`, `bkl` are the tree's. Not
   empty: `exists_bounce` gives a solution for every `u > 0`. `exponents` divides by `∑ b'`, nonzero by `sum_deriv_ne_zero`.

## Exact check

`compute/sage/gravity_law/BianchiTwo/verify/check.py`, `check.out` (sympy in Sage): the Ricci tensor from the formulas of `Defs.lean` equals the
combination of the ODE residuals for a general lapse; the Taub metric has Ricci zero at the points tried, and `2k` replaced by
`3k` does not; reflection and exponent map hold at u = 5/2, 7/5, 2, 3, 11/10. A first run printed `False` for the exponent map at
u = 2, 3: the script divided Python integers into floats there; corrected, it holds.

## Docstrings that say more than the Lean

- `BianchiTwo.lean:14`: "the record's walls, reflections … follow from the field equations"; the module treats `wall3 0` only.
- `BianchiTwo/Bounce.lean:197`: the exponents "do not depend on the choice of the time coordinate"; no theorem states it.
