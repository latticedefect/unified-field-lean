import Vendor.Whole.Dec31.SpinningTop.Penrose
import Vendor.Whole.Dec31.SpinningTop.Root
import Vendor.Whole.Dec30.FreyChain.TwinFrey
import Vendor.Whole.Dec25.PictureJoins.EpochCurve

/-!
# How a bounce changes the rank parity of the epoch's curve

Tom, 2026-12-31: "Ranks along the row: Work out how a bounce changes the rank parity of the epoch's curve".

The curve of a root `s` (`Root.lean`) is `rootCurve s : y² = x(x − s₂)(x + s₁)`. The epoch of the coprime whole numbers `P, Q` has `y² = x(x − Q)(x + P)`, the Frey curve of `Q + P`; the bounce reverses `Q` and gives
`y² = x(x + Q)(x + P)` (`flip_curve`). Measured in units of `Q` the first is the tree's epoch curve `y² = x(x − 1)(x + P/Q)` (`dimension_twist`), and each bounce is Penrose's half-turn and a twist (`Penrose.lean`).

**With no hypothesis** (`RH.DensityFunctional.exists_sign`, OpenAI's modularity and weakBSD): the parity of the rank of each of these curves is the sign `w` of the functional equation of its `L`-function.

**`FreyRootSign`**, a named statement: for coprime `A, B` with `AB(A + B) ≠ 0` that sign is `w = −w₂(A, B) · nodeSign A B`, with `w_∞ = −1`, at each odd node `w_p = −ε_p` (Frobenius's sign, `RH.FreyCollapse.frobSign`,
`node_frob`), and at `2` the number `w₂(A, B)` of the table `w₂Code`, which depends only on `A, B mod 32`. This is Deligne's factorisation of the root number into local constants, Rohrlich's `w_p = −a_p` at a
multiplicative prime, and PARI's local root number at `2`. **Checked numerically, not in Lean**: on all 4,910 coprime pairs with `|A|, |B| < 90` and on 893 random pairs with `|A|, |B| < 20000` PARI's `ellrootno`
equals `−w₂ · nodeSign`; no modulus smaller than `32` determines the factor at `2`, and none larger is needed on 4,415 pairs whose even member carries up to `2⁹`. Its case `B = 2` is `RH.FreyChain.TwinFreySign`: the table gives `w₂(n, 2) = (−2/n)` at every odd `n`, and the node signs are those of `nodeSigns` (checked, not proved in Lean).

* **`frey_rank_parity`**: with it, `(−1)^rank = −w₂(A, B) · nodeSign A B` for every Frey curve of a coprime sum.
* **`bounce_parity`**: one bounce changes the rank parity by
  `w₂(−Q, P) w₂(Q, P) · ∏_{p ∣ P} (−1/p) · ∏_{p ∣ P² − Q²} (−(−P/p))`, over odd primes: nothing from the primes of the reversed number `Q`; `(−1/p)` from each prime of the kept number `P`; the sign `−(−P/p)` of each node
  that closes (primes of `P + Q`) or opens (primes of `P − Q`); and a factor at `2` read off `P, Q mod 32`. The odd part is `bounce_nodes`, proved.
* `schwarzschild_check`: where the rank is known, at the Schwarzschild epoch `y² = x³ − x` of rank `0`, the formula gives `+1`.

**Not here.** The tree's epoch curve `y² = x(x − 1)(x + u)` itself: it is the twist by `Q` of the root's curve, with additive reduction at the primes of `Q`, outside `FreyRootSign`. A proof in Lean of the local
factorisation.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-- The curve of a root: `y² = x(x − s₂)(x + s₁)`. -/
def rootCurve {K : Type*} [Field K] (s : Fin 3 → K) : WeierstrassCurve K := freyAB (s 2) (s 1)

/-- **The epoch `(P, Q)` and the epoch after its bounce**: the root's curve is `y² = x(x − Q)(x + P)`, and after the flip at the growing wall it is `y² = x(x + Q)(x + P)`. -/
theorem flip_curve {K : Type*} [Field K] (P Q : K) : rootCurve ![-(P + Q), P, Q] = freyAB Q P ∧ rootCurve (flipAt 0 ![-(P + Q), P, Q]) = freyAB (-Q) P := by
  exact ⟨rfl, rfl⟩

theorem freyQ_Δ {A B : ℤ} (h : A * B * (A + B) ≠ 0) : (freyAB (A : ℚ) (B : ℚ)).Δ ≠ 0 := by
  rw [RH.FreyStitch.freyAB_Δ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast h))

theorem freyQ_elliptic {A B : ℤ} (h : A * B * (A + B) ≠ 0) : (freyAB (A : ℚ) (B : ℚ)).IsElliptic := ⟨isUnit_iff_ne_zero.2 (freyQ_Δ h)⟩

/-- PARI's local root numbers at `2` of `y² = x(x − A)(x + B)`, as the digits in base `3` of one number: the digit at the place `32 (A mod 32) + (B mod 32)` is `1` for `+1`, `2` for `−1`, and `0` where `A, B` are both even. -/
def w₂Code : ℕ :=
  353243069537266406487084386264509343020193229063407851539877362624757103215115188729262806827557034688389291744218118436202214047777442999756343375521225888909091536939925269740658581600867997579834737837772789928563947811427036769640949286216568397398668051739031785516249702763591871246663240328416107939888672819032077929163008984234367849998736910311433243906733158155876868916775869959098023148741770934888515550372739240393317615005880102826121090523458583488673669923155474961789140

/-- The factor at `2`. -/
def w₂ (A B : ℤ) : ℤ :=
  match w₂Code / 3 ^ ((A % 32).toNat * 32 + (B % 32).toNat) % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- **The local signs of the Frey curves of coprime sums**, a named statement (see the module docstring). -/
def FreyRootSign : Prop :=
  ∀ A B : ℤ, IsCoprime A B → ∀ h : A * B * (A + B) ≠ 0,
    haveI := freyQ_elliptic h
    ∀ Λ : ℂ → ℂ, IsCompletion (freyAB (A : ℚ) (B : ℚ)) (RH.DensityFunctional.curveL (freyAB (A : ℚ) (B : ℚ))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) → w = ((-(w₂ A B) * nodeSign A B : ℤ) : ℂ)

/-- **The rank parity of the Frey curve of a coprime sum.** -/
theorem frey_rank_parity (hF : FreyRootSign) {A B : ℤ} (hc : IsCoprime A B) (h : A * B * (A + B) ≠ 0) :
    (-1 : ℤ) ^ Module.finrank ℤ (freyAB (A : ℚ) (B : ℚ)).toAffine.Point = -(w₂ A B) * nodeSign A B := by
  haveI := freyQ_elliptic h
  obtain ⟨Λ, hΛ, w, -, hfe, hw⟩ := RH.DensityFunctional.exists_sign (freyAB (A : ℚ) (B : ℚ))
  have h1 := hF A B hc h Λ hΛ w hfe
  rw [hw] at h1
  exact_mod_cast h1

/-- **How one bounce changes the rank parity.** For coprime `P, Q` with `P, Q, P ± Q ≠ 0`, the ranks of `y² = x(x − Q)(x + P)` and of the curve after the bounce, `y² = x(x + Q)(x + P)`, have the parity
`w₂(−Q, P) w₂(Q, P) · ∏_{p∣P} (−1/p) · ∏_{p∣P²−Q²} (−(−P/p))` between them, over odd primes. -/
theorem bounce_parity (hF : FreyRootSign) {P Q : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) (h2 : P - Q ≠ 0) :
    (-1 : ℤ) ^ (Module.finrank ℤ (freyAB ((-Q : ℤ) : ℚ) (P : ℚ)).toAffine.Point + Module.finrank ℤ (freyAB (Q : ℚ) (P : ℚ)).toAffine.Point) =
      w₂ (-Q) P * w₂ Q P * ((∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * ∏ p ∈ oddPrimes (P ^ 2 - Q ^ 2).natAbs, -jacobiSym (-P) p) := by
  have a : -Q * P * (-Q + P) ≠ 0 := by
    rw [show -Q + P = P - Q by ring]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hQ) hP) h2
  have b : Q * P * (Q + P) ≠ 0 := by rw [add_comm]; exact mul_ne_zero (mul_ne_zero hQ hP) h1
  have ra := frey_rank_parity hF hc.symm.neg_left a
  have rb := frey_rank_parity hF hc.symm b
  rw [pow_add, ra, rb, ← bounce_nodes hc hP hQ h1 h2]
  ring

/-- **A check where the rank is known.** At the Schwarzschild epoch, `y² = x³ − x`, of rank `0`, the named formula gives `+1`. -/
theorem schwarzschild_check : -(w₂ 1 1) * nodeSign 1 1 = (-1) ^ Module.finrank ℤ (freyAB (1 : ℚ) 1).toAffine.Point := by
  rw [RH.PictureJoins.schwarzschild_frey_eq_cn_one, RH.CongruentNumber.finrank_cn_one]
  have e : oddPrimes ((1 : ℤ) * 1 * (1 + 1)).natAbs = ∅ := by
    rw [show ((1 : ℤ) * 1 * (1 + 1)).natAbs = 2 by rfl, oddPrimes, Nat.Prime.primeFactors Nat.prime_two]; rfl
  rw [nodeSign, e, Finset.prod_empty, show w₂ 1 1 = -1 by decide]
  norm_num

end RH.SpinningTop
