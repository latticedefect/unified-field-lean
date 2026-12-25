# 4. The table, the line, and rung four

Four classical theorems. Each is one of the picture's fixed places made solid.

## Where they sit

| theorem | place in the picture |
|---|---|
| Soundararajan: no mass escapes to the cusp | hub 3, the table: the waves stay on it |
| Hardy: infinitely many zeros on the line | hub 4, the inversion: its fixed line is occupied |
| Jacobi: the count of four squares | the ladder at rank 4, counted |
| Eichler's link at level 2 | the ladder at rank 4, as a Hecke algebra |

## What they do for the picture

- **Soundararajan.** The picture's waves are the Hecke waves on the table `PGL₂(ℤ)\ℍ`, the states of a universe near
  its singularity. Their classical limit needs two halves: that no mass leaks out of the cusp, and that every limit
  is the area. This is the first half, with nothing assumed. The second is Lindenstrauss's theorem, named and open in
  the tree (`VagueLimitsAreArea`). It was one of the open inputs of the chain from Einstein's equations to the
  waves, and it is now closed. The same cusp arithmetic holds for the forms of the Hurwitz walk at every spin, with
  one constant (`link_mass_ratio`): the table and rung four share it.
- **Hardy.** The inversion `s ↦ 1 − s` exchanges the two roots and has the line `Re s = ½` as its fixed set. Hardy's
  theorem is the statement that this fixed set carries infinitely many zeros, proved through Pólya's kernel, which in
  the tree is the kernel of de Bruijn's heat flow (`PhiC_eq_Phi`).
- **Jacobi and Eichler.** At rank 4 the ladder's number system is the Hurwitz quaternions. Jacobi's count is the
  rung's Hecke eigenvalue, `24(p + 1)` elements of an odd prime norm. Eichler's link is the same rung with the gauge
  group in it: sum the spin-`n/2` representation of SU(2) over the quaternions of norm `m`, and the result is a Hecke
  operator of weight `n + 2`, whose traces are sums of coefficients of actual eigenforms on `Γ₀(2)`. This is where
  the ladder and the gauge side of note 3 meet.

## The statements

```lean
-- Soundararajan (Annals 172, 2010): for every ε there is a height above which every wave has mass at most ε
theorem RH.GravityLaw.NoEscapeProof.noEscape : NoEscape

theorem cusp_integral_le (hb : IsWaveBasis b ψ s lam) (j : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ j z‖ ^ 2 ≤ 2 ^ 32 * Y ^ (-(1 / 4 : ℝ))

-- Hardy (1914)
theorem RH.Hardy.hardy_zeta (T : ℝ) : ∃ t : ℝ, T < t ∧ riemannZeta (1 / 2 + t * I) = 0

-- Jacobi
theorem RH.DLadder.Four.jacobi_four_squares (n : ℕ) (hn : 0 < n) :
    Nat.card {v : ℤ × ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = (n : ℤ)} =
      8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d

-- Eichler's link at level 2, every weight
theorem RH.EichlerLink.eichler_link (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ m, 1 ≤ m → (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m

-- and the dimension it needs: dim S_k(Γ₀(2)) = ⌊k/4⌋ − 1 for every even k
theorem RH.EichlerNew.dimGammaZeroTwo : ∀ k : ℕ, Even k → DimGammaZeroTwo k
```

Files: `Vendor/Whole/Dec25/NoEscape/`, `Vendor/Nov05/Hardy.lean`, `Vendor/Nov02/DLadderFour.lean`,
`Vendor/Whole/Dec25/EichlerLink/Link.lean`, `Vendor/Whole/Dec25/EichlerNew/DimTwo.lean`.

## What is ours and what is known

All four are classical. The Lean proofs are this project's. Soundararajan's is proved with the exponent `1/4` where
his paper has `1/2 − ε`; any rate that tends to zero is enough for the use made of it, and no bound on the size of the
eigenvalues is used. Jacobi's is proved through the Hurwitz order, which is why it sits on the ladder and not beside
it. Mathlib at this pin has no theorem on zeros on the critical line and, for four squares, existence only; the
other two were not searched for outside this tree.

## Where it is not closed

- The second half of the classical limit, Lindenstrauss's theorem.
- Hardy's theorem is infinitely many zeros on the line, not all of them. All of them is the Riemann hypothesis, which
  the tree has from the ported proofs, not from this route.
- Eichler's link is at level 2, the Hurwitz order, only. Two statements are named and open for the full
  correspondence there: `MultOne` and `EichlerBasisAt2`.
- At ranks 2 and 8 the tree has the counts (`RH.PictureJoins.ladder_hecke`) and no Hecke algebra of this kind.

## Axioms

`noEscape`, `hardy_zeta`, `jacobi_four_squares`, `eichler_link`, `dimGammaZeroTwo`: each
`[propext, Classical.choice, Quot.sound]`, printed 2026-12-25 at commit `ac703b521` by
`docs/notes/check/TableLineRungFour.lean` against the existing build.
