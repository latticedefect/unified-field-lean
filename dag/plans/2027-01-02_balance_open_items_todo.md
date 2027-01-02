# The balance: the open items, with fixed statements (2027-01-02)

Tom, 2027-01-02: "close the open items". The four items left after joins 925–980 (`Vendor/Whole/Jan01/ZerosBalance/`).
Each is done in the main session, one part at a time, built as a module before the next. Statements below are the targets;
they change only if a statement is found false, and then the change is written here.

## 4. The gaps at `11`

- **4a.** `RH.ZerosBalance.Deuring.leftOrder_eq_span : leftOrder = Submodule.span ℤ (Set.range vL)` for an explicit `vL : Fin 4 → B`
  (Sage), and `leftOrder_units : ∀ u, (u ∈ leftOrder ∧ nrd u = 1) ↔ u ∈ Set.range six`, `six : Fin 6 → B` injective: the left order of
  `I` has exactly six units, the automorphisms of `j = 0`.
- **4b.** `end_eq_O'`, `end_eq_leftOrder'`: the two endomorphism theorems with the instances `Algebra (ZMod 11) κ` and
  `Algebra.IsAlgebraic (ZMod 11) κ` derived for the residue field of a place of `ℚ̄` over `11`, not assumed.

## 3. The network beyond the one example

- **3a.** For every prime `p = 4m + 3`, `p ≥ 11`: every supersingular elliptic curve with `j = 1728` in characteristic `p`
  has endomorphism ring `Lam1 m` (`end_eq_Lam1`).
- **3b.** For every prime `p` and every prime `ℓ ≠ p`: the `ℓ`-Hecke network of the class set of a maximal order of the
  definite algebra ramified at `p`, built on the ideal lattices `I_x = B ∩ x Ô`, is a `HeckeNetwork` whose arrows lose
  `2 log ℓ` at the finite leg, and the finite changes have no potential on the classes (`ss_no_finite_potential`).

## 1. One statement for the four closing steps

- The zeros (`zeros_arakelov_field`), the rank (`quot_arakelov`), Beal (`flag_arakelov`, `beal_on_shtuka`), abc
  (`frey_arakelov`) as instances of one inequality on one kind of object. Statement to be fixed after reading the four proofs'
  last steps together; written here before any Lean.

## 2. OpenAI's and Alpöge's product formulas as one statement

- `ColdPrice.ProductFormulaAt` (OpenAI) and Alpöge's `w626813` (the sum over `ℓ` of `log ℓ` times the relative degrees, bounded by
  the archimedean term) as instances of one statement, through the tree's `RH.PictureJoins.toFlat`. Statement to be fixed after
  reading Alpöge's `P/Framework` definitions whole; written here before any Lean.

## Status

- [x] 4a (`LeftOrder.lean`, join 995)  - [x] 4b (`Instances.lean`, join 995)  - [ ] 3a  - [ ] 3b  - [ ] 1  - [ ] 2
