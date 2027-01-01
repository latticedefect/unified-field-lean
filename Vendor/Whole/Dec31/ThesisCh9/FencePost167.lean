import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.5.8: the fence post at the level, `a₁₆₇ = −1`, from the Frobenius

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, item 181 (the value at `q = 167`). The chapter lists `167` among the
golden eigenform's integer ("fence post") primes with `a₁₆₇ = −1`.

**The join.** At the level itself the Hecke step is not a walk of `167`-isogenies: on the supersingular classes it is the
Frobenius of `𝔽₁₆₇²/𝔽₁₆₇`. The tree has that permutation as `RH.ThesisCh4.Wmat` (`j ↦ j¹⁶⁷` on the fifteen supersingular `j`,
`RH.Connect.BrandtGolden.frob167`; that it is Frobenius is `SupersingularJ` of `Dec18/TurokCmHartnollMp` and ym_gap's
`flip167_is_frobenius`; that the Brandt operator at the ramified prime is Frobenius is `frob_eq_heckeAt_brandtGenus` in `Vendor/Dec12/ShtukaJoin.lean`,
Čerednik–Drinfeld). `RH.ThesisCh4.fricke_minus` says it is `−1` on the image of `(B₂ − 3)Q_b(B₂)`, the golden plane.

* **`frobenius_golden`**: on the golden plane the Frobenius is `−1 + 0·B₂`: both golden eigenvalues at `167` are the integer
  `−1`, so `167` is a fence post with `a₁₆₇ = −1` (the chapter's value). In Hecke's normalisation `a_p = −w_p` at a prime exactly
  dividing the level, so this is the Atkin–Lehner sign `w₁₆₇ = +1` of 167.2.a.a (LMFDB's Fricke sign `+1`).
* **`frobenius_sq_one`**: the Frobenius is an involution, `W² = 1`, as a field automorphism of order 2 must be.

**Why things are.** At a prime dividing the level the local Euler factor is linear and its coefficient is `±1`: there is no
irrationality left to carry, so every form is a fence post there. The golden form's `−1` is the sign by which Frobenius exchanges
the two pairs of conjugate supersingular `j`'s (`88 ± 22i`, `79 ± 27i`) that span its plane.

**Triviality check.** `frobenius_golden` is a kernel check on the tree's permutation matrix against the tree's golden vectors.
-/

set_option autoImplicit false

namespace RH.ThesisCh9Sept.FencePost

open RH.ThesisCh4.HeckeLadder in
/-- **The Frobenius at 167 is `−1` on the golden plane**: `a₁₆₇(f₆) = −1`. -/
theorem frobenius_golden : OnGolden RH.ThesisCh4.Wmat (-1) 0 := by decide +kernel

/-- **The Frobenius is an involution.** -/
theorem frobenius_sq_one : RH.ThesisCh4.Wmat * RH.ThesisCh4.Wmat = 1 := by decide +kernel

end RH.ThesisCh9Sept.FencePost
