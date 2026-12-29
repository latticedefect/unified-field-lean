# Hurwitz relation at p²: found-table (2026-12-29)

Target: `hurwitz12 (p²N) + (−N/p)·hurwitz12 N + p·[p² ∣ N]·hurwitz12 (N/p²) = (p + 1)·hurwitz12 N`, every odd prime `p`,
every `N ≥ 1`, in `Vendor/Whole/Dec29/HurwitzP2/` (`RH.HurwitzP2`). Piece of `dag/plans/2026-12-29_towershape_route.md`.

## Hits (read), and how each is used

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/Whole/Nov07/Gross23.lean:320` | `RH.Gross23.hurwitz12` | `12H(D)`: reduced forms `(a,b,c)`, `b² − 4ac = −D`, `−a < b ≤ a ≤ c`, `b ≥ 0` if `a = c`, weights `12, 6, 4` | the target's function |
| `Vendor/Whole/Dec29/WeilES/DeuringSelberg.lean:87` | `RH.WeilES.hurwitzH` | `hurwitz12 D / 12` in `ℚ` | corollary in `H` |
| `Vendor/Whole/Dec29/DeuringCount/LiftLattice.lean:51` | `RH.DeuringCount.IsReducedForm` | the reduced-form predicate of `hurwitz12` | the reduced-form predicate, used as is |
| `Vendor/Whole/Dec29/DeuringCount/LiftLattice.lean:56` | `RH.DeuringCount.formAut` | `4` for `(a,0,a)`, `6` for `(a,a,a)`, else `2` | the weight `24/formAut`; proved here to be `#Stab(f) ⊂ SL₂(ℤ)` |
| `Vendor/Whole/Dec29/DeuringCount/Upper.lean:51` | `reducedForms D` | Finset of the reduced forms (image of the index set of `hurwitz12`) | the finite index set of the double count |
| `Vendor/Whole/Dec29/DeuringCount/Upper.lean:102` | `sum_reducedForms` | `Σ_{f ∈ reducedForms D} 24/formAut f = hurwitz12 D` | turns the double count into `hurwitz12` |
| `Vendor/Whole/Dec29/DeuringCount/Upper.lean:~113` | `mem_reducedForms` | `IsReducedForm D f → f ∈ reducedForms D` | membership of the reduced representatives |
| `Vendor/Whole/Dec29/DeuringCount/Upper.lean` | `formAut_dvd`, `formAut_pos`, `sum_inv_formAut` | `formAut ∣ 24`, `0 < formAut`, `Σ 1/formAut = H/2` | arithmetic of the weights |
| `Vendor/Whole/Dec29/DeuringCount/Forms.lean` | `exists_smul_halfFD`, `exists_halfFD`, `exists_reducedForm`, `eq_of_root` | every `τ` has an `SL₂(ℤ)`-translate in the half-open domain; the reduced form of a CM lattice; a root in `ℍ` is unique | read; not used: existence for an integer form is shorter by integer descent than through `ℍ` and a CM lattice, and uniqueness of the reduced form is not stated there (only uniqueness of a root) |
| `Vendor/Whole/Dec29/DeuringCount/PZReduction.lean:38,53,155` | `chiMinus12`, `hurMinus12`, `hurwitz12_eq_two_mul_hurMinus12` | `12H = 2 Σ_{F⁻}` angle weights | read; not used (the orbit count here runs on `formAut` weights directly) |
| `Vendor/Whole/Dec29/DeuringCount/PZCore.lean` | `khPrime` | Kronecker–Hurwitz `Σ_t H(4p − t²) = 2p` | read; the companion relation, not an input |
| `Vendor/Whole/Dec29/EichlerSelberg/SlashA.lean`, `HeckeA.lean` | `Gsum`, `sum_rawInf`, `os_Tinf_upper` | `T^∞ = Σ_{b<p} (1 b; 0 p) + (p 0; 0 1)`; it meets each `T`-orbit with `c = 0` once | read; same coset representatives, but no `SL₂` coset decomposition lemma to reuse (their `Mat` is a separate structure) |
| `Vendor/Nov17/LatticeClasses.lean` | `HalfStepFamily` (`ward`, `balance`) | the abstract table of `q + 1` half-step sublattices with mass symmetry | read; the double count proved here is `balance` for binary forms, not used as input |
| `Vendor/Whole/Dec24/PlaneJoins/QuadricLines.lean:239,310` | `card_sq_eq`, `binCount` | counts of `a y² = c`, `a y² + b z² = d` over finite fields | read; Mathlib's `quadraticChar_card_sqrts` is the exact form needed |
| Mathlib `NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:214` | `quadraticChar_card_sqrts` | `#{x : x² = a} = χ(a) + 1` | number of roots of `a₁X² − b₁X + c₁` mod `p` |
| Mathlib `NumberTheory/LegendreSymbol/Basic.lean:109,144` | `legendreSym`, `legendreSym.eq_zero_iff` | `(a/p) = quadraticChar (ZMod p) a` | the symbol `(−N/p)` of the statement |
| Mathlib `SetTheory/Cardinal/Finite.lean:236` | `Nat.card_sigma` | `Nat.card (Σ a, β a) = Σ Nat.card (β a)` | splitting the matrices of determinant `p` by coset |
| Mathlib `LinearAlgebra/Matrix/SpecialLinearGroup` | `Matrix.SpecialLinearGroup` | `SL₂(ℤ)` | the group acting on forms |

## Lemmas to write, with the searches that found nothing

| lemma | patterns searched (Vendor, Theorems, Definitions, Ports, .lake/alpo, Mathlib) |
|---|---|
| action of `M₂(ℤ)` on forms, `act (act f M) N = act f (MN)`, `disc (act f M) = det M² · disc f` | `def (form\|quad)(Act\|Smul\|Transform\|Action)`, `a \* α \^ 2 \+ b \* α \* γ`, `evalForm`, `BinaryQuadraticForm`, `binary quadratic` |
| existence of a reduced form in each `SL₂(ℤ)` class (integer descent) | `exists_reduced`, `reduction` near `IsReducedForm`; only `exists_reducedForm` (CM lattices, through `ℍ`) |
| uniqueness: `f`, `f∘γ` both reduced ⇒ `f∘γ = f` | `reduced.{0,20}unique`, `unique.{0,20}reduced`, `eq_of_reduced`, `reducedForm_unique` |
| stabilizer: `#{γ : f∘γ = f} = formAut f` | `stabilizer.*form`, `formStab`, `autForm`; `formAut` is only the weight |
| right/left coset decomposition of the matrices of determinant `p` (`(1 0; i p)`, `(p 0; 0 1)`) | `hermite`, `cosetRep`, `det.{0,10}= p.{0,40}SL`; EichlerSelberg's `sum_rawInf` uses the representatives without a decomposition |
| integral superlattices of index `p`: `1`, `1 + (−N/p)`, `p + 1` | `superlattice`, `overlattice` (only quaternion overlattices in `Dec15/CdData/ClassFinite.lean`) |
| `p`-divisible reduced forms of disc `−p²N` ↔ reduced forms of disc `−N` | `reducedForms.*(p \*\|smul\|scale)`; none |

## Route

Orbit counting with the weight `χ(f) = 24/formAut f` on reduced forms: (T) for every positive definite `h`,
`Σ_{g reduced} χ(g)·#{γ ∈ SL₂(ℤ) : h∘γ = g} = 24` (existence, uniqueness, stabilizer). Double count of
`P(f, g) = {B ∈ M₂(ℤ) : det B = p, f∘B = g}` over `f ∈ reducedForms N`, `g ∈ reducedForms (p²N)`:
right cosets `B = (1 0; i p)γ, (p 0; 0 1)γ` give `24(p + 1)·hurwitz12 N`; left cosets `B = γ(1 j; 0 p), γ(p 0; 0 1)` give
`24 Σ_g χ(g) s(g)`, `s(g)` the number of integral index-`p` superlattices of `g`, which is `1`, `1 + (−N/p)` or `p + 1` as
`p ∤ g`, `p ∥ g`, `p² ∣ g`. Dividing out the content gives the three terms.
