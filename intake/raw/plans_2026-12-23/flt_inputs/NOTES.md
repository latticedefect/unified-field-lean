# FLT inputs as theorems of this tree (2026-12-23)

Task: turn the propositions `RHIntake.FLTInputs.<Stem>` into theorems from what is on disk.

**Where the Lean is.** `Vendor/Whole/Dec23/FltInputs/`, namespace `RH.FltInputs`:

- `ResidueFields.lean`: residue fields algebraically closed; residue fields algebraic over `ZMod p`.
- `FrobeniusPlace.lean`: a place over each prime with a Frobenius, through grh-compact.
- `CorrespondenceSingle.lean`: the correspondence of a point divisor.
- `DegeneracyIntegral.lean`: both degeneracy maps integral, through `Vendor/FLT`'s modular polynomial. Also the door
  `ringHom_isIntegral_of_adjoin`.
- `PrincipalRoof.lean`: principal divisors on the degeneracy curve, through `Vendor/FLT`'s separability of `j(q^m)` and
  `Vendor/P2M`'s `hasPrincipalDivisors_of_transcendental_of_isSeparable`.

`Axioms.lean` prints the axioms of each theorem and checks that each has exactly its input's type; the output is in
`axioms.out`. The modules are in `Vendor.lean`.

**Which doors these feed.** Each of the 7 inputs is a hypothesis of the same theorems as before (`dag/plans/2026-12-23_missing_joins.md` §1);
those theorems are not restated here.

**What is open.** `MISSING.md`, per input.

**The proofs of the 16 open inputs, fetched** (Tom: "Fetch them"): 7,419 files of their closure, from the pinned Fermat repository,
in `.lake/flt_fetch/src/`, with the 1,192 already in `Vendor/FLT` and `Vendor/P2M` not fetched again (`MISSING.md`, last section).

`scratch/t1.lean`–`t5.lean` are the probes the modules were written from. They compile, with no `sorry`.
