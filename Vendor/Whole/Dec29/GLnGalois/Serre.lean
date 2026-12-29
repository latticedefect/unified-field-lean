import Vendor.Whole.Dec25.InputJoins.SerreFreyImage

/-!
# Serre uniformity on the Frey curve, from constantterm/gln

Tom, 2026-12-29: "go for it".

The tree's `freyAB_full` (`Dec25/InputJoins/SerreFreyImage.lean`) takes Alpöge's `SerreUniformityRatAbove (2^2^161)` as its one hypothesis.
constantterm/gln at `2e2c0bfdd88e` proves Alpöge's whole statement: `AbcConjecture/SerreUniformity/Proof/SerreUniformityQuestion.lean`, theorem
`SerreUniformityQuestion.statement : SerreUniformityQuestion.Statement`, from its abc of slope two
(`GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo`). Its statement file is the tree's `Alpoge.SerreUniformityQuestion` word for word: all ten
definitions compared by script. That proof is **not** among the 29 theorems of their `Challenge.lean`, so the comparator run at
`math.mit.edu/~drew/gln` does not check it. Here `Alpoge.SerreUniformityQuestion.Statement` is the named hypothesis.
-/

set_option autoImplicit false

namespace RH.GLnGalois

open WeierstrassCurve RH.FreyStitch Alpoge.SerreUniformityQuestion Alpoge.SerreUniformityQuestion.GaloisImages

/-- **The Frey curve's mod-`p` image is all of `GL₂(𝔽_p)` above `2^2^161`**, for coprime nonzero `A + B = C` with an odd prime factor of `ABC`,
on the statement constantterm/gln proves. -/
theorem freyAB_full_of_gln (hS : Alpoge.SerreUniformityQuestion.Statement) {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0)
    (hcop : IsCoprime A B) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : (q : ℤ) ∣ A * B * (A + B)) {p : ℕ} (hp : p.Prime)
    (hlt : 2 ^ 2 ^ 161 < p) : Full (freyAB (A : ℚ) (B : ℚ)) p :=
  RH.InputJoins.SerreFrey.freyAB_full hS.2.2.2 hA hB hC hcop hq hq2 hqd hp hlt

end RH.GLnGalois
