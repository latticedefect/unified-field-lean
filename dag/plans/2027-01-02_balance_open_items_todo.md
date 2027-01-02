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

### 3a, done (2027-01-02, join 1000)

The Brandt diagonal at `2` does not single out `1728` at a general `p` (`8000`, `−3375`, `255³` can also carry loops at
`2`). The curve's own symmetries do: `RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed` puts `ι`, `π` with
`ι² = −1`, `π² = −p`, `πι = −ιπ` in `End(y² = x³ − x)`; carried to any curve with `j = 1728` and through Deuring's order,
`i ↦ θ(ι)`, `j ↦ θ(π)` is an automorphism, and a maximal order containing `i`, `j` is `Lam1 m` or `σ(Lam1 m)`
(`RH.ZerosBalance.Inert.classify`). `end_eq_Lam1` holds for every `p = 4m + 3 ≥ 7`.

### 3b, the route (fixed 2027-01-02)

- Classes `V = ClassSet U`, `U` the stabilizer of `Λ`; lattice of `x` the real lattice of `I_x = ofFiniteIdele Λ x`.
- Arrows `x → y`: FLT's set `{J // (∃ h ∈ primeHeckeSet Λ ℓ, J = I_{xh}) ∧ ∃ d : Bˣ, J = d • I_y}`, of cardinality the
  Brandt entry (`QuaternionAlgebra.IsOrder.heckeKernel_primeHeckeSet_mk_mk_eq_natCard`).
- Each arrow a step with `∞` as a leg: `L = I_x`, `L' = d I_y`, scale `1/nrd d` (so `finish` holds:
  `covol(d L) = nrd(d)² covol L`).
- No finite potential: every class has an arrow (row sum `ℓ + 1`), so a cycle exists; along it `D = d₁ ⋯ d_k` has
  `D I_x ⊊ I_x`, so `nrd D > 1` and the flux `−log nrd D` is not zero (`no_finite_potential`).
- The Lean this needs and the tree does not have: (i) `I_{xh} ⊆ I_x` for `h ∈ primeHeckeSet`; (ii) `I_{xh} ≠ I_x`;
  (iii) a `ℤ`-basis of each `I_x` (`Fin 4 → B`, determinant `≠ 0`); (iv) `covol(d L) = nrd(d)² covol L` for such a basis
  (from `det_coordMatrix_mulLeft`); (v) for "`2 log ℓ` at the finite leg", the local index `[I_x : I_{xh}] = ℓ²`.

## 1. One statement for the four closing steps

- The zeros (`zeros_arakelov_field`), the rank (`quot_arakelov`), Beal (`flag_arakelov`, `beal_on_shtuka`), abc
  (`frey_arakelov`) as instances of one inequality on one kind of object. Statement to be fixed after reading the four proofs'
  last steps together; written here before any Lean.

### 1, the statement (fixed 2027-01-02, after reading `IntegerLegs`, `OneBalance`, `BealBridge` together)

One object: a modification `E` of `ℤⁿ` (`LegModification (Fin n → ℤ)`, `L` of finite index), read at `∞` by
`realLat`. Two numbers on it: the Arakelov change `Δ(E) = arDeg(L' ⊗ ℝ) − arDeg(L ⊗ ℝ)` and the leg height
`ρ(E) = Σ_{p ∈ legs} log p`. `RH.ZerosBalance.Closing.closing_steps`:

- (balance) `Δ(E) = Σ_{p ∈ legs} localChange_p(E)` for every such `E`;
- (zeros) for `Z ≠ 0`, the total price drop of the one-site tensor `Z` over any finite set of primes is at most `−Δ(quotMod |Z|)`;
- (rank) `Δ(quotMod N) = −Σ_{p ∈ legs} v_p(N) log p`;
- (Beal, the flag) `Δ(flagMod F p k) = −k · ρ`;
- (Beal, the exclusion) a perfect-power triple `A + B = C` (exponents `≥ 3`) has `6 ρ(frey) ≤ Δ(frey)`, and no coprime one exists;
- (abc) for `ε > 0` there is `K > 0` with `Δ(frey) ≤ (6 + ε) ρ(frey) + log K` for every coprime `A + B = C`.

The one inequality is the position of `Δ` against `ρ`: abc bounds it by the line `(6 + ε) ρ` from above, perfect powers would
put it on or above `6 ρ`, and the rank and the flag sit exactly on their exponents times `ρ`. Here `frey` is `freyZ`, the Frey
modification in `ℤ¹`.

## 2. OpenAI's and Alpöge's product formulas as one statement

- `ColdPrice.ProductFormulaAt` (OpenAI) and Alpöge's `w626813` (the sum over `ℓ` of `log ℓ` times the relative degrees, bounded by
  the archimedean term) as instances of one statement, through the tree's `RH.PictureJoins.toFlat`. Statement to be fixed after
  reading Alpöge's `P/Framework` definitions whole; written here before any Lean.

## Status

- [x] 4a (`LeftOrder.lean`, join 995)  - [x] 4b (`Instances.lean`, join 995)  - [x] 3a (`Inert.lean`, join 1000; every `p = 4m + 3 ≥ 7`)  - [x] 3b (`Network.lean`, join 1005; `down > 1`, the exact `ℓ²` open)  - [x] 1 (`Closing.lean`, join 1008)  - [ ] 2
