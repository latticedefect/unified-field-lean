import Mathlib

/-!
# OpenAI: squarefree values of quartics and power-free values of polynomials, as a named statement

Tom, 2027-01-01: "keep mining". OpenAI's `lean/ComparatorChallenges/PowerFreeValues.lean` (`openai/math` at `a2bbc6fd79ca`; their
result 020, "Squarefree quartics and power-free polynomial values"), copied word for word. Their theorem `allDegrees` is
`RH.PowerFreeValues.AllDegrees`, its binders under a `∀`. It says: for every irreducible `f ∈ ℤ[X]` of degree `k ≥ 4` with no
local obstruction, the `n ≤ X` with `f(n)` `(k − 2)`-power-free number `c X + o(X)`, with `c = ∏_p (1 − ρ_f(p^{k−2})/p^{k−2}) > 0`.
At `k = 4` this is the squarefree-values conjecture for irreducible quartics.

Nothing of their solution is compiled here; the statement is a hypothesis wherever it is used.
-/

namespace OAI



open Filter Asymptotics
open scoped Topology

namespace QuarticPowerFree

def PowerFree (k : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ a

def rho (f : Polynomial ℤ) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun a : ℕ => (q : ℤ) ∣ f.eval (a : ℤ)).card

noncomputable def count (f : Polynomial ℤ) (k : ℕ) (X : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ => PowerFree k (f.eval (n : ℤ))).card

def LocallyAdmissible (f : Polynomial ℤ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → rho f (p ^ k) < p ^ k

noncomputable def localFactor (f : Polynomial ℤ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  1 - (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k

noncomputable def densityConstant (f : Polynomial ℤ) (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, localFactor f k p

def DensityStatement (f : Polynomial ℤ) (k : ℕ) : Prop :=
  Multipliable (localFactor f k) ∧
  0 < densityConstant f k ∧
  (fun X : ℝ => (count f k X : ℝ) - densityConstant f k * X) =o[atTop]
    (fun X : ℝ => X)



end QuarticPowerFree

end OAI

namespace RH.PowerFreeValues

open OAI.QuarticPowerFree

/-- **OpenAI's power-free values in every degree ≥ 4**, word for word (`OAI.QuarticPowerFree.allDegrees`). -/
def AllDegrees : Prop := ∀ (f : Polynomial ℤ)
    (_hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (_hdeglo : 4 ≤ f.natDegree)
    (_hlocal : LocallyAdmissible f (f.natDegree - 2)),
    DensityStatement f (f.natDegree - 2)

end RH.PowerFreeValues

