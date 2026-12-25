-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/BLeadingCoeffs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.List.GetD  -- PORT: was `public import Mathlib.Data.List.GetD`
import Mathlib.NumberTheory.ArithmeticFunction.Defs  -- PORT: was `public import Mathlib.NumberTheory.ArithmeticFunction.Defs`
import Mathlib.NumberTheory.ArithmeticFunction.Misc  -- PORT: was `public import Mathlib.NumberTheory.ArithmeticFunction.Misc`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
Computable coefficient identities for Appendix A, Lemma A.3 (`Bleadingterms` numerator).

This module provides explicit coefficient lists and supporting lemmas used in the truncation
arguments in `SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound`.
-/

open scoped BigOperators
open scoped ArithmeticFunction.sigma


namespace SpherePacking.Dim24.AppendixA.BleadingCoeffs

/-- Truncation length for the `r`-series coefficient lists used in Appendix A. -/
def N : ℕ := 100  -- PORT: dropped `@[expose]`, dropped `public`

/-- We need `q`-series coefficients up to `q^49` (since `q = r^2` and we truncate at `r^99`). -/
def QN : ℕ := 50  -- PORT: dropped `@[expose]`, dropped `public`

/-!
### Truncated list arithmetic (`ℚ`)
-/

/-- Lookup the `n`-th coefficient of a truncated `ℚ` list, defaulting to `0` past the end. -/
def coeffQ (l : List ℚ) (n : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  l.getD n 0

/-- Pointwise addition of truncated `ℚ` coefficient lists (truncated to `QN`). -/
def addQ (a b : List ℚ) : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin QN => coeffQ a i.1 + coeffQ b i.1

/-- Pointwise negation of a truncated `ℚ` coefficient list (truncated to `QN`). -/
def negQ (a : List ℚ) : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin QN => -coeffQ a i.1

/-- Pointwise subtraction of truncated `ℚ` coefficient lists (truncated to `QN`). -/
def subQ (a b : List ℚ) : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  addQ a (negQ b)

/-- Scalar multiplication of a truncated `ℚ` coefficient list (truncated to `QN`). -/
def smulQ (c : ℚ) (a : List ℚ) : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin QN => c * coeffQ a i.1

/-- Truncated Cauchy product of `ℚ` coefficient lists, producing coefficients up to `q^(QN-1)`. -/
def mulQ (a b : List ℚ) : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin QN =>
    let n := i.1
    Finset.sum (Finset.range (n + 1)) fun j => coeffQ a j * coeffQ b (n - j)

/-- Truncated power of a `ℚ` coefficient list, computed via repeated Cauchy products. -/
def powQ (a : List ℚ) : ℕ → List ℚ  -- PORT: dropped `@[expose]`, dropped `public`
  | 0 => List.ofFn fun i : Fin QN => if i.1 = 0 then (1 : ℚ) else 0
  | Nat.succ k => mulQ a (powQ a k)

/-!
### Eisenstein coefficient lists (up to `q^50`)
-/

/-- Rational `q^n` coefficient of the Eisenstein series `E₂`. -/
def coeffE2Q (n : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if n = 0 then 1 else (-24 : ℚ) * (σ 1 n)

/-- Rational `q^n` coefficient of the Eisenstein series `E₄`. -/
def coeffE4Q (n : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if n = 0 then 1 else (240 : ℚ) * (σ 3 n)

/-- Rational `q^n` coefficient of the Eisenstein series `E₆`. -/
def coeffE6Q (n : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if n = 0 then 1 else (-504 : ℚ) * (σ 5 n)

/-- Truncated `q`-series coefficients of `E₂` (up to `q^(QN-1)`). -/
def E2Q : List ℚ := List.ofFn fun i : Fin QN => coeffE2Q i.1  -- PORT: dropped `@[expose]`, dropped `public`
/-- Truncated `q`-series coefficients of `E₄` (up to `q^(QN-1)`). -/
def E4Q : List ℚ := List.ofFn fun i : Fin QN => coeffE4Q i.1  -- PORT: dropped `@[expose]`, dropped `public`
/-- Truncated `q`-series coefficients of `E₆` (up to `q^(QN-1)`). -/
def E6Q : List ℚ := List.ofFn fun i : Fin QN => coeffE6Q i.1  -- PORT: dropped `@[expose]`, dropped `public`

/-- Truncated `q`-series coefficients of `E₂^2`. -/
def E2SqQ : List ℚ := powQ E2Q 2  -- PORT: dropped `@[expose]`, dropped `public`
/-- Truncated `q`-series coefficients of `E₄^2`. -/
def E4SqQ : List ℚ := powQ E4Q 2  -- PORT: dropped `@[expose]`, dropped `public`
/-- Truncated `q`-series coefficients of `E₄^3`. -/
def E4CubeQ : List ℚ := powQ E4Q 3  -- PORT: dropped `@[expose]`, dropped `public`
/-- Truncated `q`-series coefficients of `E₄^4`. -/
def E4FourthQ : List ℚ := powQ E4Q 4  -- PORT: dropped `@[expose]`, dropped `public`
/-- Truncated `q`-series coefficients of `E₆^2`. -/
def E6SqQ : List ℚ := powQ E6Q 2  -- PORT: dropped `@[expose]`, dropped `public`

/-!
### Numerator coefficient lists (`q`-series)

These correspond to `appendix.txt`:
`phinum`, `phi1num` (without the outer `(1/π)*(-6)`), and `(-49*E4^3 + 25*E6^2)`.
-/

/-- Coefficients of the `phi2` core numerator `-49*E4^3 + 25*E6^2` (truncated). -/
def phi2CoreQ : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  addQ (smulQ (-49) E4CubeQ) (smulQ 25 E6SqQ)

/-- Coefficients of the `phi` numerator `phinum` from Appendix A (truncated). -/
def phinumQ : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  addQ
      (addQ
        (subQ (smulQ 25 E4FourthQ) (smulQ 49 (mulQ E6SqQ E4Q)))
        (smulQ 48 (mulQ (mulQ E6Q E4SqQ) E2Q)))
      (mulQ phi2CoreQ E2SqQ)

/-- Coefficients of the `phi1` core numerator (truncated). -/
def phi1CoreQ : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  addQ
    (smulQ 48 (mulQ E6Q E4SqQ))
    (smulQ 2 (mulQ E2Q phi2CoreQ))

/-!
### `Δ` coefficients (`q`-series) via `Δ = (E₄^3 - E₆^2)/1728`
-/

/-- Truncated `q`-series coefficients of `Δ`, defined via `Δ = (E₄^3 - E₆^2)/1728`. -/
def DeltaQ : List ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  smulQ (1 / 1728) (subQ E4CubeQ E6SqQ)

/-- Truncated `q`-series coefficients of `Δ^2`. -/
def DeltaSqQ : List ℚ := powQ DeltaQ 2  -- PORT: dropped `@[expose]`, dropped `public`

/-!
### Truncated theta coefficient lists (`ℤ`)

We only need coefficients up to `r^99`, so it suffices to truncate:
- squares `k^2` to `k <= 10` (`11^2 = 121 > 99`),
- triangular numbers `k(k+1)` to `k <= 9` (`10*11 = 110 > 99`).
-/

/-- Lookup the `n`-th coefficient of a truncated `ℤ` list, defaulting to `0` past the end. -/
def coeffZ (l : List ℤ) (n : ℕ) : ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  l.getD n 0

/-- Pointwise addition of truncated `ℤ` coefficient lists (truncated to `N`). -/
def addZ (a b : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N => coeffZ a i.1 + coeffZ b i.1

/-- Pointwise negation of a truncated `ℤ` coefficient list (truncated to `N`). -/
def negZ (a : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N => -coeffZ a i.1

/-- Scalar multiplication of a truncated `ℤ` coefficient list (truncated to `N`). -/
def smulZ (c : ℤ) (a : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N => c * coeffZ a i.1

/-- Truncated Cauchy product of `ℤ` coefficient lists, producing coefficients up to `r^(N-1)`. -/
def mulZ (a b : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N =>
    let n := i.1
    Finset.sum (Finset.range (n + 1)) fun j => coeffZ a j * coeffZ b (n - j)

/-- Truncated power of a `ℤ` coefficient list, computed via repeated Cauchy products. -/
def powZ (a : List ℤ) : ℕ → List ℤ  -- PORT: dropped `@[expose]`, dropped `public`
  | 0 => List.ofFn fun i : Fin N => if i.1 = 0 then (1 : ℤ) else 0
  | Nat.succ k => mulZ a (powZ a k)

/-- Shift a truncated `ℤ` coefficient list by one (corresponding to multiplication by `r`). -/
def shift1Z (a : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N =>
    match i.1 with
    | 0 => 0
    | n + 1 => coeffZ a n

/-- Truncated coefficient formula for the theta series `θ₀₁`, summing over `k ≤ M`. -/
def theta01Coeff (M : ℕ) (n : ℕ) : ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  Finset.sum (Finset.range (M + 1)) fun k =>
    if k ^ 2 = n then (if k = 0 then (1 : ℤ) else 2 * ((-1 : ℤ) ^ k)) else 0

/-- Truncated coefficient formula for the theta series `θ₁₀`, summing over `k ≤ M`. -/
def theta10Coeff (M : ℕ) (n : ℕ) : ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  Finset.sum (Finset.range (M + 1)) fun k => if k * (k + 1) = n then (2 : ℤ) else 0

/-- Truncated `r`-series coefficients of `θ₀₁`, with cutoff `M`. -/
def theta01Z (M : ℕ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N => theta01Coeff M i.1

/-- Truncated `r`-series coefficients of `θ₁₀`, with cutoff `M`. -/
def theta10Z (M : ℕ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  List.ofFn fun i : Fin N => theta10Coeff M i.1

/-- Truncated `r`-series coefficients of `H₄`, defined as `θ₀₁^4`. -/
def H₄Z (M : ℕ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  powZ (theta01Z M) 4

/-- Truncated `r`-series coefficients of `H₂`, defined as `r * θ₁₀^4`. -/
def H₂Z (M : ℕ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  shift1Z (powZ (theta10Z M) 4)

/-- Truncated `r`-series coefficients of the `psiI` numerator used in Appendix A. -/
def psiInumZ (M : ℕ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  addZ
      (addZ
        (smulZ 7 (mulZ (powZ (H₄Z M) 5) (powZ (H₂Z M) 2)))
        (smulZ 7 (mulZ (powZ (H₄Z M) 6) (H₂Z M))))
      (smulZ 2 (powZ (H₄Z M) 7))

/-- Default theta cutoff used to compute `psiInumCoeffs`. -/
def thetaCutoff : ℕ := 10  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients of the `psiI` numerator, computed using `thetaCutoff`. -/
def psiInumCoeffs : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  psiInumZ thetaCutoff

/-!
### Rational bounds used by PARI/GP (`10` decimal digits)
-/

/-- Lower rational bound for `π` with `10` decimal digits. -/
def piLower10Q : ℚ := 31415926535 / 10000000000  -- PORT: dropped `@[expose]`, dropped `public`
/-- Upper rational bound for `π` with `10` decimal digits. -/
def piUpper10Q : ℚ := 31415926536 / 10000000000  -- PORT: dropped `@[expose]`, dropped `public`

/-- Lower rational bound for `1/π`, derived from `piUpper10Q`. -/
def invPiLower10Q : ℚ := 1 / piUpper10Q  -- PORT: dropped `@[expose]`, dropped `public`
/-- Upper rational bound for `1/π`, derived from `piLower10Q`. -/
def invPiUpper10Q : ℚ := 1 / piLower10Q  -- PORT: dropped `@[expose]`, dropped `public`

/-- Constant `c = 1/23` used to shift negative coefficients in the truncation bound. -/
def cQ : ℚ := (1 : ℚ) / 23  -- PORT: dropped `@[expose]`, dropped `public`

/-!
### Lower-bound coefficient construction (monomial-wise)
-/

/-- Choose a lower/upper bound for `π` depending on the sign of a coefficient. -/
def choosePi (c : ℚ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 0 ≤ c then piLower10Q else piUpper10Q

/-- Choose a lower/upper bound for `1/π` depending on the sign of a coefficient. -/
def chooseInvPi (c : ℚ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 0 ≤ c then invPiLower10Q else invPiUpper10Q

/-- Build a coefficient list of length `N` from an index function. -/
def mkRcoeffs (f : ℕ → ℚ) : List ℚ :=  -- PORT: dropped `public`
  List.ofFn fun i : Fin N => f i.1

/-!
### Coefficients of the numerator as an `r`-series with symbolic `t, π`

For each `i < 100`, the `r^i` coefficient of the numerator can be written as:
`A i * π * t^2 + B i * t + C i / π`.
-/

/-- Normalization factor for the `π * t^2` coefficient list. -/
def piDiv : ℚ := (1 : ℚ) / 28304640  -- PORT: dropped `@[expose]`, dropped `public`
/-- Normalization factor for the `1/π` coefficient list. -/
def invPiDiv : ℚ := (1 : ℚ) / 65520  -- PORT: dropped `@[expose]`, dropped `public`
/-- Scaling factor for the `phi2` contribution to `Ccoeff`. -/
def phi2Scale : ℚ := (36 : ℚ) / 28304640  -- PORT: dropped `@[expose]`, dropped `public`
/-- Scaling factor for the `phi1` contribution to `Bcoeff`. -/
def phi1Scale : ℚ := (-6 : ℚ) / 28304640  -- PORT: dropped `@[expose]`, dropped `public`
/-- Scaling factor for the leading-term `t` contribution inside `Bcoeff`. -/
def leadTScale : ℚ := (-1 : ℚ) / 39  -- PORT: dropped `@[expose]`, dropped `public`
/-- Scaling factor for the leading-term `1/π` contribution inside `Ccoeff`. -/
def leadInvPiScale : ℚ := (10 : ℚ) / 117  -- PORT: dropped `@[expose]`, dropped `public`

/-- Boolean predicate for whether an index is even (used to map `r`-powers to `q`-powers). -/
def isEven (i : ℕ) : Bool := i % 2 = 0  -- PORT: dropped `@[expose]`, dropped `public`
/-- Map an `r`-series index to a `q`-series index (`q = r^2`). -/
def qIdx (i : ℕ) : ℕ := i / 2  -- PORT: dropped `@[expose]`, dropped `public`
/-- Index shift used when reading off `Δ^2` coefficients in the `r`-series. -/
def deltaIdx (i : ℕ) : ℕ := (i / 2) + 1  -- PORT: dropped `@[expose]`, dropped `public`

/-- The `A i` coefficient multiplying `π * t^2` in the `r^i` term of the numerator. -/
def Acoeff (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if isEven i then piDiv * coeffQ phinumQ (qIdx i) else 0

/-- The `B i` coefficient multiplying `t` in the `r^i` term of the numerator. -/
def Bcoeff (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if isEven i then
    (phi1Scale * coeffQ phi1CoreQ (qIdx i)) + (leadTScale * coeffQ DeltaSqQ (deltaIdx i))
  else 0

/-- The `C i` coefficient multiplying `1/π` in the `r^i` term of the numerator. -/
def Ccoeff (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (if isEven i then
      (phi2Scale * coeffQ phi2CoreQ (qIdx i)) + (leadInvPiScale * coeffQ DeltaSqQ (deltaIdx i))
    else 0) +
    (invPiDiv * (psiInumCoeffs.getD i 0 : ℚ))

/-- Convenience sum `Acoeff + Bcoeff + Ccoeff`, used in bound certificates. -/
def ycoeff (i : ℕ) : ℚ := Acoeff i + Bcoeff i + Ccoeff i  -- PORT: dropped `public`

/-!
### PARI/GP-style monomial-wise choices
-/

/-- Choice of `π` bound for the `Acoeff` monomial at index `i`. -/
def piForA (i : ℕ) : ℚ := choosePi (Acoeff i)  -- PORT: dropped `@[expose]`, dropped `public`
/-- Choice of `1/π` bound for the `Ccoeff` monomial at index `i`. -/
def invPiForC (i : ℕ) : ℚ := chooseInvPi (Ccoeff i)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Nonnegative contribution from the `Acoeff` monomial after choosing a `π` bound. -/
def Akeep (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 0 ≤ Acoeff i then (piForA i) * Acoeff i else 0

/-- Shift the negative part of `Acoeff` forward by two indices (scaled by `cQ^2`). -/
def Ashift (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if Acoeff i < 0 then (cQ ^ (2 : ℕ)) * ((piForA i) * Acoeff i) else 0

/-- Nonnegative contribution from the `Bcoeff` monomial. -/
def Bkeep (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 0 ≤ Bcoeff i then Bcoeff i else 0

/-- Shift the negative part of `Bcoeff` forward by one index (scaled by `cQ`). -/
def Bshift (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if Bcoeff i < 0 then cQ * Bcoeff i else 0

/-- Contribution from `Ccoeff` after choosing an `1/π` bound. -/
def Ckeep (i : ℕ) : ℚ := (invPiForC i) * Ccoeff i  -- PORT: dropped `@[expose]`, dropped `public`

/-!
Expected coefficient list for `Bleading_trunc`.
-/

/-- Coefficient list expected by the `Bleading_trunc` truncation lemma. -/
def Bleading_trunc_coeffs_expected : List ℚ :=  -- PORT: dropped `public`
  mkRcoeffs fun k =>
    Akeep k +
      (if k + 2 < N then Ashift (k + 2) else 0) +
      Bkeep k +
        (if k + 1 < N then Bshift (k + 1) else 0) +
      Ckeep k

/-!
### Computable variants (avoid `<`/`≤` on `ℚ`)

Lean's kernel reduction does not unfold `Rat.blt`, so order tests on `ℚ` do not reduce.
For small explicit computations (e.g. the `Bleading_trunc_c0Q` certificate), we provide
equivalent variants that branch on integer numerator comparisons, which *do* reduce.
-/

/-- Numerator-based variant of `choosePi` that reduces by kernel computation. -/
def choosePiNum (c : ℚ) : ℚ := if 0 ≤ c.num then piLower10Q else piUpper10Q  -- PORT: dropped `@[expose]`, dropped `public`

/-- Numerator-based variant of `chooseInvPi` that reduces by kernel computation. -/
def chooseInvPiNum (c : ℚ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 0 ≤ c.num then invPiLower10Q else invPiUpper10Q

/-- Numerator-based variant of `piForA`. -/
def piForANum (i : ℕ) : ℚ := choosePiNum (Acoeff i)  -- PORT: dropped `@[expose]`, dropped `public`
/-- Numerator-based variant of `invPiForC`. -/
def invPiForCNum (i : ℕ) : ℚ := chooseInvPiNum (Ccoeff i)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Numerator-based variant of `Akeep`. -/
def AkeepNum (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 0 ≤ (Acoeff i).num then (piForANum i) * Acoeff i else 0

/-- Numerator-based variant of `Ashift`. -/
def AshiftNum (i : ℕ) : ℚ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if (Acoeff i).num < 0 then (cQ ^ (2 : ℕ)) * ((piForANum i) * Acoeff i) else 0

/-- Numerator-based variant of `Bkeep`. -/
def BkeepNum (i : ℕ) : ℚ := if 0 ≤ (Bcoeff i).num then Bcoeff i else 0  -- PORT: dropped `@[expose]`, dropped `public`

/-- Numerator-based variant of `Bshift`. -/
def BshiftNum (i : ℕ) : ℚ := if (Bcoeff i).num < 0 then cQ * Bcoeff i else 0  -- PORT: dropped `@[expose]`, dropped `public`

/-- Numerator-based variant of `Ckeep`. -/
def CkeepNum (i : ℕ) : ℚ := (invPiForCNum i) * Ccoeff i  -- PORT: dropped `@[expose]`, dropped `public`

/-- Numerator-based variant of `Bleading_trunc_coeffs_expected`. -/
def Bleading_trunc_coeffs_expected_num : List ℚ :=  -- PORT: dropped `public`
  mkRcoeffs fun k =>
    AkeepNum k +
      (if k + 2 < N then AshiftNum (k + 2) else 0) +
      BkeepNum k +
        (if k + 1 < N then BshiftNum (k + 1) else 0) +
      CkeepNum k

@[simp] lemma choosePiNum_eq_choosePi (c : ℚ) : choosePiNum c = choosePi c := by  -- PORT: dropped `public`
  simp [choosePiNum, choosePi]

@[simp] lemma chooseInvPiNum_eq_chooseInvPi (c : ℚ) : chooseInvPiNum c = chooseInvPi c := by  -- PORT: dropped `public`
  simp [chooseInvPiNum, chooseInvPi]

@[simp] lemma piForANum_eq_piForA (i : ℕ) : piForANum i = piForA i := by  -- PORT: dropped `public`
  simp [piForANum, piForA, choosePiNum_eq_choosePi]

@[simp] lemma invPiForCNum_eq_invPiForC (i : ℕ) : invPiForCNum i = invPiForC i := by  -- PORT: dropped `public`
  simp [invPiForCNum, invPiForC, chooseInvPiNum_eq_chooseInvPi]

lemma AkeepNum_eq_Akeep (i : ℕ) : AkeepNum i = Akeep i := by  -- PORT: dropped `public`
  simp [AkeepNum, Akeep, piForANum_eq_piForA]

lemma AshiftNum_eq_Ashift (i : ℕ) : AshiftNum i = Ashift i := by  -- PORT: dropped `public`
  simp [AshiftNum, Ashift, piForANum_eq_piForA]

lemma BkeepNum_eq_Bkeep (i : ℕ) : BkeepNum i = Bkeep i := by  -- PORT: dropped `public`
  simp [BkeepNum, Bkeep]

lemma BshiftNum_eq_Bshift (i : ℕ) : BshiftNum i = Bshift i := by  -- PORT: dropped `public`
  simp [BshiftNum, Bshift]

lemma CkeepNum_eq_Ckeep (i : ℕ) : CkeepNum i = Ckeep i := by  -- PORT: dropped `public`
  simp [CkeepNum, Ckeep, invPiForCNum_eq_invPiForC]

lemma Bleading_trunc_coeffs_expected_num_eq :  -- PORT: dropped `public`
    Bleading_trunc_coeffs_expected_num = Bleading_trunc_coeffs_expected := by
  dsimp [Bleading_trunc_coeffs_expected_num, Bleading_trunc_coeffs_expected, mkRcoeffs]
  congr 1
  funext i
  simp [AkeepNum_eq_Akeep, AshiftNum_eq_Ashift, BkeepNum_eq_Bkeep, BshiftNum_eq_Bshift,
    CkeepNum_eq_Ckeep]

end SpherePacking.Dim24.AppendixA.BleadingCoeffs

end SPPort  -- PORT: see the namespace line
