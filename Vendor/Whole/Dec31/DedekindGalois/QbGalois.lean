import Vendor.Whole.Dec31.DedekindGalois.Cycles
import Vendor.Whole.Dec31.ThesisCh4.CharPoly

/-!
# `Gal(Q_b) = S₁₂` (thesis ch. 5 items 79, 96, 164: condition C4 of Theorem 1.6.L)

`Q_b = X¹² − 2X¹¹ − 17X¹⁰ + ⋯ + 120X + 9`, the tree's `RH.ThesisCh4.qbZ`: the twelve matter tones of `B₂(167)`,
`charpoly(B₂(167)) = (X − 3)(X² + X − 1)Q_b` (`RH.ThesisCh4.cpZ_factor`), and `charpoly(T₂ | S₂(Γ₀(167))) = (X² + X − 1)Q_b`
(`RH.JL167.jl167_charpoly_explicit`). **Its Galois group over `ℚ` is the full symmetric group on its twelve roots**
(`galois_bijective`, `galois_S12`), with no hypothesis.

**Proof (the chapter's argument, corrected).**
1. `Q_b` is irreducible (`qb_irreducible`): mod 5 every root has Frobenius orbit 12 (`y^{5^12} = y`, `y^{5^6} ≠ y`,
   `y^{5^4} ≠ y`: Rabin's test, `RH.DedekindGalois.irreducible_of_frob`). So the group is transitive on the roots.
2. Mod 11, `Q_b = (X + 8)·B₁₁` with `B₁₁` of degree 11: by Dedekind's theorem (`RH.DedekindGalois.dedekind_frobenius`)
   a Frobenius `σ₁₁` fixes the one root over `−8` and has `σ¹¹ = 1` and no other fixed root (`y^{11^11} = y`,
   `y^{11} ≠ y` on the roots of `B₁₁`): an 11-cycle fixing one point (`eleven_cycle`). With transitivity the group is
   primitive (a block through the fixed point is invariant under the cycle).
3. Mod 13, `Q_b = A₁₃·(X² + 6X + 3)`, `A₁₃ = (X + 2)(X + 11)(X³ + 11X² + 11)(X⁵ + 7X⁴ + 7X³ + 3X² + X + 2)`: the
   Frobenius `σ₁₃` has cycle type `[1, 1, 2, 3, 5]`, and `σ₁₃¹⁵` fixes the ten roots of `A₁₃` (`y^{13^15} = y`) and swaps
   the two of the quadratic: a transposition (`transposition`).
4. A primitive group with a transposition is the symmetric group (Jordan; Mathlib's
   `Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`), through `RH.DedekindGalois.eq_top_of_cycle_of_swap`.

The chapter's printed argument used cycle types mod 37 `[1, 4, 7]` and mod 43 `[5, 7]` and omitted `PGL(2, 11)` (a
2-transitive group of degree 12 containing an 11-cycle); the transposition from 13 closes it without the list of
2-transitive groups. Every factorisation fact is a list identity the kernel checks (`decide`), with the
arithmetic of `RH.DedekindGalois.ListPoly`; Sage only chose the primes and produced the lists, nothing of it is trusted.
-/

set_option autoImplicit false

namespace RH.DedekindGalois.Qb

open Polynomial RH.DedekindGalois

/-- The lower coefficients of `Q_b`, lowest first. -/
def qbLower : List ℤ := [9, 120, -205, -433, 363, 447, -277, -189, 103, 33, -17, -2]

theorem qbZ_toPoly : RH.ThesisCh4.qbZ = toPolyZ (qbLower ++ [1]) := by
  unfold RH.ThesisCh4.qbZ
  simp only [qbLower, List.cons_append, List.nil_append, toPolyZ]
  simp only [C_neg, C_ofNat, C_1, mul_zero, add_zero]
  ring

theorem qbZ_monic : RH.ThesisCh4.qbZ.Monic := by unfold RH.ThesisCh4.qbZ; monicity!

theorem qbZ_natDegree : RH.ThesisCh4.qbZ.natDegree = 12 := by unfold RH.ThesisCh4.qbZ; compute_degree!

-- q5: modulus X^12 - 2*X^11 - 17*X^10 + 33*X^9 + 103*X^8 - 189*X^7 - 277*X^6 + 447*X^5 + 363*X^4 - 433*X^3 - 205*X^2 + 120*X + 9 mod 5
def q5lower : List ℤ := [4, 0, 0, 2, 3, 2, 3, 1, 3, 3, 3, 3]
def q5t : List ℤ := [1, 0, 0, 3, 2, 3, 2, 4, 2, 2, 2, 2]
theorem q5t_ok : eqz (modL 5 (addL q5lower q5t)) [] = true := by decide +kernel
/-- `X^(5^1)` modulo `f` and `5`. -/
def q5h1 : List ℤ := [0, 0, 0, 0, 0, 1]

/-- `X^(5^2)` modulo `f` and `5`. -/
def q5h2 : List ℤ := [2, 4, 3, 0, 2, 1, 0, 0, 3, 3, 2]

/-- `X^(5^3)` modulo `f` and `5`. -/
def q5h3 : List ℤ := [2, 3, 4, 4, 1, 2, 4, 2, 3, 4, 0, 1]

/-- `X^(5^4)` modulo `f` and `5`. -/
def q5h4 : List ℤ := [1, 3, 2, 2, 1, 3, 2, 0, 3, 1, 4]

/-- `X^(5^5)` modulo `f` and `5`. -/
def q5h5 : List ℤ := [3, 4, 2, 2, 2, 4, 1, 3, 0, 3, 1, 4]

/-- `X^(5^6)` modulo `f` and `5`. -/
def q5h6 : List ℤ := [3, 0, 0, 2, 2, 1, 1, 0, 3, 0, 1]

/-- `X^(5^7)` modulo `f` and `5`. -/
def q5h7 : List ℤ := [0, 2, 3, 1, 0, 3, 2, 2, 3, 2, 1]

/-- `X^(5^8)` modulo `f` and `5`. -/
def q5h8 : List ℤ := [2, 2, 2, 3, 1, 2, 0, 2, 3, 4, 4]

/-- `X^(5^9)` modulo `f` and `5`. -/
def q5h9 : List ℤ := [1, 4, 0, 0, 3, 3, 2, 4, 2, 0, 2, 3]

/-- `X^(5^10)` modulo `f` and `5`. -/
def q5h10 : List ℤ := [0, 0, 4, 0, 0, 3, 0, 1, 3, 4, 4, 3]

/-- `X^(5^11)` modulo `f` and `5`. -/
def q5h11 : List ℤ := [3, 2, 0, 1, 3, 2, 3, 1, 2, 4, 1, 4]

/-- `X^(5^12)` modulo `f` and `5`. -/
def q5h12 : List ℤ := [0, 1]

theorem q5h1_link : eqz (powR 5 q5t [0, 1] 64 5) q5h1 = true := by decide +kernel

theorem q5h2_link : eqz (powR 5 q5t q5h1 64 5) q5h2 = true := by decide +kernel

theorem q5h3_link : eqz (powR 5 q5t q5h2 64 5) q5h3 = true := by decide +kernel

theorem q5h4_link : eqz (powR 5 q5t q5h3 64 5) q5h4 = true := by decide +kernel

theorem q5h5_link : eqz (powR 5 q5t q5h4 64 5) q5h5 = true := by decide +kernel

theorem q5h6_link : eqz (powR 5 q5t q5h5 64 5) q5h6 = true := by decide +kernel

theorem q5h7_link : eqz (powR 5 q5t q5h6 64 5) q5h7 = true := by decide +kernel

theorem q5h8_link : eqz (powR 5 q5t q5h7 64 5) q5h8 = true := by decide +kernel

theorem q5h9_link : eqz (powR 5 q5t q5h8 64 5) q5h9 = true := by decide +kernel

theorem q5h10_link : eqz (powR 5 q5t q5h9 64 5) q5h10 = true := by decide +kernel

theorem q5h11_link : eqz (powR 5 q5t q5h10 64 5) q5h11 = true := by decide +kernel

theorem q5h12_link : eqz (powR 5 q5t q5h11 64 5) q5h12 = true := by decide +kernel

/-- The chain `X^5, …, X^(5^12)`. -/
def q5hchain : List (List ℤ) := [q5h1, q5h2, q5h3, q5h4, q5h5, q5h6, q5h7, q5h8, q5h9, q5h10, q5h11, q5h12]

theorem q5hchain_ok : chainOK 5 q5t [0, 1] q5hchain = true := by
  simp only [q5hchain, chainOK, q5h1_link, q5h2_link, q5h3_link, q5h4_link, q5h5_link, q5h6_link, q5h7_link, q5h8_link, q5h9_link, q5h10_link, q5h11_link, q5h12_link, Bool.and_self]

def q5v6 : List ℤ := [1, 1, 1, 0, 0, 3, 2, 0, 1, 0, 3, 1]
theorem q5v6_ok : eqz (mulRed 5 q5t q5v6 (addL q5h6 [0, -1])) [1] = true := by decide +kernel
def q5v4 : List ℤ := [0, 1, 3, 1, 3, 2, 0, 2, 0, 2, 1, 3]
theorem q5v4_ok : eqz (mulRed 5 q5t q5v4 (addL q5h4 [0, -1])) [1] = true := by decide +kernel
-- a11: modulus X + 8 mod 11
def a11lower : List ℤ := [8]
def a11t : List ℤ := [3]
theorem a11t_ok : eqz (modL 11 (addL a11lower a11t)) [] = true := by decide +kernel
/-- `X^(11^1)` modulo `f` and `11`. -/
def a11h1 : List ℤ := [3]

theorem a11h1_link : eqz (powR 11 a11t [0, 1] 64 11) a11h1 = true := by decide +kernel

/-- The chain `X^11, …, X^(11^1)`. -/
def a11hchain : List (List ℤ) := [a11h1]

theorem a11hchain_ok : chainOK 11 a11t [0, 1] a11hchain = true := by
  simp only [a11hchain, chainOK, a11h1_link, Bool.and_self]

-- b11: modulus X^11 + X^10 + 8*X^9 + 2*X^8 + 10*X^7 + 6*X^6 + 5*X^5 + 7*X^2 + 3*X + 8 mod 11
def b11lower : List ℤ := [8, 3, 7, 0, 0, 5, 6, 10, 2, 8, 1]
def b11t : List ℤ := [3, 8, 4, 0, 0, 6, 5, 1, 9, 3, 10]
theorem b11t_ok : eqz (modL 11 (addL b11lower b11t)) [] = true := by decide +kernel
/-- `X^(11^1)` modulo `f` and `11`. -/
def b11h1 : List ℤ := [3, 8, 4, 0, 0, 6, 5, 1, 9, 3, 10]

/-- `X^(11^2)` modulo `f` and `11`. -/
def b11h2 : List ℤ := [9, 5, 7, 5, 3, 5, 4, 6, 10, 6, 8]

/-- `X^(11^3)` modulo `f` and `11`. -/
def b11h3 : List ℤ := [1, 4, 9, 1, 4, 1, 2, 7, 5, 10, 6]

/-- `X^(11^4)` modulo `f` and `11`. -/
def b11h4 : List ℤ := [0, 10, 2, 6, 10, 0, 1, 7, 4, 2, 1]

/-- `X^(11^5)` modulo `f` and `11`. -/
def b11h5 : List ℤ := [5, 3, 5, 10, 2, 0, 1, 3, 1, 2, 7]

/-- `X^(11^6)` modulo `f` and `11`. -/
def b11h6 : List ℤ := [9, 4, 1, 10, 4, 0, 9, 10, 2, 7, 2]

/-- `X^(11^7)` modulo `f` and `11`. -/
def b11h7 : List ℤ := [4, 6, 1, 4, 9, 0, 4, 10, 4, 1, 9]

/-- `X^(11^8)` modulo `f` and `11`. -/
def b11h8 : List ℤ := [8, 7, 3, 1, 6, 0, 5, 3, 8, 2, 6]

/-- `X^(11^9)` modulo `f` and `11`. -/
def b11h9 : List ℤ := [7, 10, 0, 6, 6, 3, 2, 8, 5, 2, 3]

/-- `X^(11^10)` modulo `f` and `11`. -/
def b11h10 : List ℤ := [8, 8, 1, 1, 0, 7, 0, 0, 7, 9, 3]

/-- `X^(11^11)` modulo `f` and `11`. -/
def b11h11 : List ℤ := [0, 1]

theorem b11h1_link : eqz (powR 11 b11t [0, 1] 64 11) b11h1 = true := by decide +kernel

theorem b11h2_link : eqz (powR 11 b11t b11h1 64 11) b11h2 = true := by decide +kernel

theorem b11h3_link : eqz (powR 11 b11t b11h2 64 11) b11h3 = true := by decide +kernel

theorem b11h4_link : eqz (powR 11 b11t b11h3 64 11) b11h4 = true := by decide +kernel

theorem b11h5_link : eqz (powR 11 b11t b11h4 64 11) b11h5 = true := by decide +kernel

theorem b11h6_link : eqz (powR 11 b11t b11h5 64 11) b11h6 = true := by decide +kernel

theorem b11h7_link : eqz (powR 11 b11t b11h6 64 11) b11h7 = true := by decide +kernel

theorem b11h8_link : eqz (powR 11 b11t b11h7 64 11) b11h8 = true := by decide +kernel

theorem b11h9_link : eqz (powR 11 b11t b11h8 64 11) b11h9 = true := by decide +kernel

theorem b11h10_link : eqz (powR 11 b11t b11h9 64 11) b11h10 = true := by decide +kernel

theorem b11h11_link : eqz (powR 11 b11t b11h10 64 11) b11h11 = true := by decide +kernel

/-- The chain `X^11, …, X^(11^11)`. -/
def b11hchain : List (List ℤ) := [b11h1, b11h2, b11h3, b11h4, b11h5, b11h6, b11h7, b11h8, b11h9, b11h10, b11h11]

theorem b11hchain_ok : chainOK 11 b11t [0, 1] b11hchain = true := by
  simp only [b11hchain, chainOK, b11h1_link, b11h2_link, b11h3_link, b11h4_link, b11h5_link, b11h6_link, b11h7_link, b11h8_link, b11h9_link, b11h10_link, b11h11_link, Bool.and_self]

def b11v1 : List ℤ := [0, 7, 9, 3, 1, 8, 7, 10, 10, 3, 1]
theorem b11v1_ok : eqz (mulRed 11 b11t b11v1 (addL b11h1 [0, -1])) [1] = true := by decide +kernel
def d11 : List ℤ := [8, 4, 9, 7, 1, 2, 0, 10, 7, 1, 6, 9]
-- a13: modulus X^10 + 5*X^9 + 2*X^8 + 6*X^7 + 9*X^6 + 12*X^5 + X^4 + 2*X^3 + 10*X^2 + 8*X + 3 mod 13
def a13lower : List ℤ := [3, 8, 10, 2, 1, 12, 9, 6, 2, 5]
def a13t : List ℤ := [10, 5, 3, 11, 12, 1, 4, 7, 11, 8]
theorem a13t_ok : eqz (modL 13 (addL a13lower a13t)) [] = true := by decide +kernel
/-- `X^(13^1)` modulo `f` and `13`. -/
def a13h1 : List ℤ := [8, 0, 5, 3, 3, 9, 11, 11, 0, 10]

/-- `X^(13^2)` modulo `f` and `13`. -/
def a13h2 : List ℤ := [1, 8, 2, 8, 3, 8, 3, 5, 7, 8]

/-- `X^(13^3)` modulo `f` and `13`. -/
def a13h3 : List ℤ := [4, 7, 0, 1, 2, 1, 6, 4, 1, 12]

/-- `X^(13^4)` modulo `f` and `13`. -/
def a13h4 : List ℤ := [7, 10, 7, 11, 0, 5, 3, 5, 8, 6]

/-- `X^(13^5)` modulo `f` and `13`. -/
def a13h5 : List ℤ := [0, 0, 8, 3, 4, 2, 5, 5, 0, 3]

/-- `X^(13^6)` modulo `f` and `13`. -/
def a13h6 : List ℤ := [7, 9, 8, 8, 11, 0, 10, 3, 9, 6]

/-- `X^(13^7)` modulo `f` and `13`. -/
def a13h7 : List ℤ := [2, 0, 4, 0, 4, 2, 12, 8, 11, 9]

/-- `X^(13^8)` modulo `f` and `13`. -/
def a13h8 : List ℤ := [4, 6, 8, 4, 6, 3, 11, 9, 1, 2]

/-- `X^(13^9)` modulo `f` and `13`. -/
def a13h9 : List ℤ := [6, 6, 10, 3, 8, 9, 2, 10, 4, 2]

/-- `X^(13^10)` modulo `f` and `13`. -/
def a13h10 : List ℤ := [1, 5, 10, 8, 5, 9, 1, 8, 4, 4]

/-- `X^(13^11)` modulo `f` and `13`. -/
def a13h11 : List ℤ := [7, 8, 3, 11, 2, 2, 2, 8, 9, 9]

/-- `X^(13^12)` modulo `f` and `13`. -/
def a13h12 : List ℤ := [1, 9, 7, 5, 12, 6, 11, 0, 7, 5]

/-- `X^(13^13)` modulo `f` and `13`. -/
def a13h13 : List ℤ := [5, 11, 10, 9, 7, 10, 7, 12, 5, 3]

/-- `X^(13^14)` modulo `f` and `13`. -/
def a13h14 : List ℤ := [6, 5, 5, 6, 12, 11, 7, 2, 4, 5]

/-- `X^(13^15)` modulo `f` and `13`. -/
def a13h15 : List ℤ := [0, 1]

theorem a13h1_link : eqz (powR 13 a13t [0, 1] 64 13) a13h1 = true := by decide +kernel

theorem a13h2_link : eqz (powR 13 a13t a13h1 64 13) a13h2 = true := by decide +kernel

theorem a13h3_link : eqz (powR 13 a13t a13h2 64 13) a13h3 = true := by decide +kernel

theorem a13h4_link : eqz (powR 13 a13t a13h3 64 13) a13h4 = true := by decide +kernel

theorem a13h5_link : eqz (powR 13 a13t a13h4 64 13) a13h5 = true := by decide +kernel

theorem a13h6_link : eqz (powR 13 a13t a13h5 64 13) a13h6 = true := by decide +kernel

theorem a13h7_link : eqz (powR 13 a13t a13h6 64 13) a13h7 = true := by decide +kernel

theorem a13h8_link : eqz (powR 13 a13t a13h7 64 13) a13h8 = true := by decide +kernel

theorem a13h9_link : eqz (powR 13 a13t a13h8 64 13) a13h9 = true := by decide +kernel

theorem a13h10_link : eqz (powR 13 a13t a13h9 64 13) a13h10 = true := by decide +kernel

theorem a13h11_link : eqz (powR 13 a13t a13h10 64 13) a13h11 = true := by decide +kernel

theorem a13h12_link : eqz (powR 13 a13t a13h11 64 13) a13h12 = true := by decide +kernel

theorem a13h13_link : eqz (powR 13 a13t a13h12 64 13) a13h13 = true := by decide +kernel

theorem a13h14_link : eqz (powR 13 a13t a13h13 64 13) a13h14 = true := by decide +kernel

theorem a13h15_link : eqz (powR 13 a13t a13h14 64 13) a13h15 = true := by decide +kernel

/-- The chain `X^13, …, X^(13^15)`. -/
def a13hchain : List (List ℤ) := [a13h1, a13h2, a13h3, a13h4, a13h5, a13h6, a13h7, a13h8, a13h9, a13h10, a13h11, a13h12, a13h13, a13h14, a13h15]

theorem a13hchain_ok : chainOK 13 a13t [0, 1] a13hchain = true := by
  simp only [a13hchain, chainOK, a13h1_link, a13h2_link, a13h3_link, a13h4_link, a13h5_link, a13h6_link, a13h7_link, a13h8_link, a13h9_link, a13h10_link, a13h11_link, a13h12_link, a13h13_link, a13h14_link, a13h15_link, Bool.and_self]

-- b13: modulus X^2 + 6*X + 3 mod 13
def b13lower : List ℤ := [3, 6]
def b13t : List ℤ := [10, 7]
theorem b13t_ok : eqz (modL 13 (addL b13lower b13t)) [] = true := by decide +kernel
/-- `X^(13^1)` modulo `f` and `13`. -/
def b13h1 : List ℤ := [7, 12]

/-- `X^(13^2)` modulo `f` and `13`. -/
def b13h2 : List ℤ := [0, 1]

theorem b13h1_link : eqz (powR 13 b13t [0, 1] 64 13) b13h1 = true := by decide +kernel

theorem b13h2_link : eqz (powR 13 b13t b13h1 64 13) b13h2 = true := by decide +kernel

/-- The chain `X^13, …, X^(13^2)`. -/
def b13hchain : List (List ℤ) := [b13h1, b13h2]

theorem b13hchain_ok : chainOK 13 b13t [0, 1] b13hchain = true := by
  simp only [b13hchain, chainOK, b13h1_link, b13h2_link, Bool.and_self]

def b13v1 : List ℤ := [3, 1]
theorem b13v1_ok : eqz (mulRed 13 b13t b13v1 (addL b13h1 [0, -1])) [1] = true := by decide +kernel
def d13 : List ℤ := [1, 6, 1, 6, 5, 11, 2, 11, 8, 6, 2, 2]

def q11t : List ℤ := [2, 1, 7, 4, 0, 4, 2, 2, 7, 0, 6, 2]
theorem q11t_ok : eqz (modL 11 (addL qbLower q11t)) [] = true := by decide +kernel
theorem d11_ok : eqz (mulRed 11 q11t d11 (modL 11 (derivL (qbLower ++ [1])))) [1] = true := by decide +kernel
def q13t : List ℤ := [4, 10, 10, 4, 1, 8, 4, 7, 1, 6, 4, 2]
theorem q13t_ok : eqz (modL 13 (addL qbLower q13t)) [] = true := by decide +kernel
theorem d13_ok : eqz (mulRed 13 q13t d13 (modL 13 (derivL (qbLower ++ [1])))) [1] = true := by decide +kernel

/-- `Q_b ≡ (X + 8)·B₁₁ (mod 11)`. -/
theorem fac11 : eqz (modL 11 (mulL (a11lower ++ [1]) (b11lower ++ [1]))) (modL 11 (qbLower ++ [1])) = true := by
  decide +kernel

/-- `Q_b ≡ A₁₃·(X² + 6X + 3) (mod 13)`. -/
theorem fac13 : eqz (modL 13 (mulL (a13lower ++ [1]) (b13lower ++ [1]))) (modL 13 (qbLower ++ [1])) = true := by
  decide +kernel
theorem q5t_ok' : eqz (modL 5 (addL qbLower q5t)) [] = true := by decide +kernel

theorem primeFactors_twelve (q : ℕ) (hq : q ∈ (12 : ℕ).primeFactors) : q = 2 ∨ q = 3 := by
  obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.1 hq
  have : q ≤ 12 := Nat.le_of_dvd (by norm_num) hqd
  interval_cases q <;> first | omega | (norm_num at hqp)

/-- **`Q_b` is irreducible** over `ℤ` and over `ℚ` (mod 5 it stays irreducible, ch. 5 item 84). -/
theorem qb_irreducible : Irreducible RH.ThesisCh4.qbZ ∧ Irreducible (RH.ThesisCh4.qbZ.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irreducible_of_frob 5 _ qbZ_monic 12 qbZ_natDegree (by norm_num) ?_
  intro K _ _ y hy
  rw [qbZ_toPoly, aeval_toPolyZ] at hy
  have hr : y ^ q5t.length = ev q5t y := root_red 5 qbLower q5t q5t_ok' y hy
  refine ⟨fixed_of_chain 5 q5t y hr (by norm_num) q5hchain q5hchain_ok 11 (by decide) (by decide +kernel),
    fun q hq => ?_⟩
  rcases primeFactors_twelve q hq with rfl | rfl
  · have h := link_ev 5 q5t y hr (by norm_num) q5hchain q5hchain_ok 5 (by decide)
    rw [show q5hchain[5]'(by decide) = q5h6 from rfl] at h
    exact frob_ne 5 q5t y hr q5h6 q5v6 6 h q5v6_ok
  · have h := link_ev 5 q5t y hr (by norm_num) q5hchain q5hchain_ok 3 (by decide)
    rw [show q5hchain[3]'(by decide) = q5h4 from rfl] at h
    exact frob_ne 5 q5t y hr q5h4 q5v4 4 h q5v4_ok

/-- The rational polynomial `Q_b`. -/
noncomputable abbrev qbQ : ℚ[X] := RH.ThesisCh4.qbZ.map (Int.castRingHom ℚ)

/-- Its roots in its splitting field. -/
abbrev Ω := qbQ.rootSet qbQ.SplittingField

theorem qbQ_separable : qbQ.Separable := qb_irreducible.2.separable

theorem card_Ω : Fintype.card Ω = 12 := by
  have h := card_rootSet_eq_natDegree (K := qbQ.SplittingField) qbQ_separable (SplittingField.splits qbQ)
  rw [qbZ_monic.natDegree_map, qbZ_natDegree] at h
  convert h <;> first | rfl | exact Subsingleton.elim _ _

theorem pow_pow_self {k : Type*} [Monoid k] (p : ℕ) (x : k) (h : x ^ p = x) (n : ℕ) : x ^ p ^ n = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, h]

/-- The permutation of the roots. -/
noncomputable abbrev perm : qbQ.Gal →* Equiv.Perm Ω := MulAction.toPermHom qbQ.Gal Ω

theorem hsep (p : ℕ) (t d : List ℤ) (hlen : qbLower.length = t.length) (ht : eqz (modL p (addL qbLower t)) [] = true)
    (hd : eqz (mulRed p t d (modL p (derivL (qbLower ++ [1])))) [1] = true) :
    ∀ (K : Type) [Field K] [CharP K p] (y : K), aeval y RH.ThesisCh4.qbZ = 0 →
      aeval y (derivative RH.ThesisCh4.qbZ) ≠ 0 := by
  intro K _ _ y hy
  rw [qbZ_toPoly] at hy ⊢
  exact sep_of_inv p qbLower t d hlen ht hd K y hy

/-- **An 11-cycle** in the Galois group, fixing exactly one root (the Frobenius at 11). -/
theorem eleven_cycle : ∃ σ : qbQ.Gal, (perm σ).IsCycle ∧ ∃ a : Ω, ∀ x, perm σ x = x ↔ x = a := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨σ, k, _, _, ρ, hinj, hroot, hρ⟩ :=
    dedekind_frobenius RH.ThesisCh4.qbZ qbZ_monic 11 qbQ_separable (hsep 11 q11t d11 rfl q11t_ok d11_ok)
  have hAB : ∀ r, ev (a11lower ++ [1]) (ρ r) = 0 ∨ ev (b11lower ++ [1]) (ρ r) = 0 := by
    intro r
    have h := hroot r
    rw [qbZ_toPoly, aeval_toPolyZ] at h
    have e := ev_eq_of_eqz _ _ fac11 (ρ r)
    rw [ev_modL, ev_modL, ev_mulL, h] at e
    exact mul_eq_zero.1 e
  have hA : ∀ r, ev (a11lower ++ [1]) (ρ r) = 0 → σ • r = r := by
    intro r h
    have hr : (ρ r) ^ a11t.length = ev a11t (ρ r) := root_red 11 a11lower a11t a11t_ok (ρ r) h
    have := fixed_of_chain 11 a11t (ρ r) hr (by norm_num) a11hchain a11hchain_ok 0 (by decide) (by decide +kernel)
    simpa using pow_smul_eq_of_rho 11 σ ρ hinj hρ 1 r this
  have hB : ∀ r, ev (b11lower ++ [1]) (ρ r) = 0 → (σ ^ 11) • r = r ∧ σ • r ≠ r := by
    intro r h
    have hr : (ρ r) ^ b11t.length = ev b11t (ρ r) := root_red 11 b11lower b11t b11t_ok (ρ r) h
    refine ⟨pow_smul_eq_of_rho 11 σ ρ hinj hρ 11 r
      (fixed_of_chain 11 b11t (ρ r) hr (by norm_num) b11hchain b11hchain_ok 10 (by decide) (by decide +kernel)), ?_⟩
    refine smul_ne_of_rho 11 σ ρ hρ r ?_
    have h1 := link_ev 11 b11t (ρ r) hr (by norm_num) b11hchain b11hchain_ok 0 (by decide)
    rw [show b11hchain[0]'(by decide) = b11h1 from rfl] at h1
    exact frob_ne 11 b11t (ρ r) hr b11h1 b11v1 1 h1 b11v1_ok
  have h11 : perm σ ^ 11 = 1 := by
    rw [← map_pow]
    refine Equiv.ext fun r => ?_
    show (σ ^ 11) • r = r
    rcases hAB r with h | h
    · exact pow_smul_eq_of_rho 11 σ ρ hinj hρ 11 r (pow_pow_self 11 (ρ r) (by rw [← hρ, hA r h]) 11)
    · exact (hB r h).1
  -- at most one root over `−8`
  have hcardA : (Finset.univ.filter fun r => ev (a11lower ++ [1]) (ρ r) = 0).card ≤ 1 :=
    card_le_of_roots ρ hinj a11lower _ fun r hr => (Finset.mem_filter.1 hr).2
  obtain ⟨r0, hr0⟩ : ∃ r, ¬ ev (a11lower ++ [1]) (ρ r) = 0 := by
    by_contra hno
    push Not at hno
    have : (Finset.univ.filter fun r => ev (a11lower ++ [1]) (ρ r) = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun r _ => hno r
    rw [this, Finset.card_univ, card_Ω] at hcardA
    omega
  have hne : perm σ ≠ 1 := by
    intro h1
    have := (hB r0 ((hAB r0).resolve_left hr0)).2
    apply this
    show perm σ r0 = r0
    rw [h1]; rfl
  have hord : orderOf (perm σ) = 11 := orderOf_eq_prime h11 hne
  have hcyc : (perm σ).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order' (by rw [hord]; norm_num) (by rw [hord, card_Ω]; norm_num)
  have hsupp : (perm σ).support.card = 11 := by rw [← hcyc.orderOf, hord]
  have hcompl : (Finset.univ \ (perm σ).support).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_Ω, hsupp]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcompl
  refine ⟨σ, hcyc, a, fun x => ?_⟩
  have hx : x ∈ Finset.univ \ (perm σ).support ↔ x = a := by rw [ha, Finset.mem_singleton]
  rw [← hx, Finset.mem_sdiff, Equiv.Perm.mem_support]
  simp

/-- **A transposition** in the Galois group: the fifteenth power of the Frobenius at 13. -/
theorem transposition : ∃ σ : qbQ.Gal, (perm σ).IsSwap := by
  classical
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨σ, k, _, _, ρ, hinj, hroot, hρ⟩ :=
    dedekind_frobenius RH.ThesisCh4.qbZ qbZ_monic 13 qbQ_separable (hsep 13 q13t d13 rfl q13t_ok d13_ok)
  have hAB : ∀ r, ev (a13lower ++ [1]) (ρ r) = 0 ∨ ev (b13lower ++ [1]) (ρ r) = 0 := by
    intro r
    have h := hroot r
    rw [qbZ_toPoly, aeval_toPolyZ] at h
    have e := ev_eq_of_eqz _ _ fac13 (ρ r)
    rw [ev_modL, ev_modL, ev_mulL, h] at e
    exact mul_eq_zero.1 e
  have hA : ∀ r, ev (a13lower ++ [1]) (ρ r) = 0 → (σ ^ 15) • r = r := by
    intro r h
    have hr : (ρ r) ^ a13t.length = ev a13t (ρ r) := root_red 13 a13lower a13t a13t_ok (ρ r) h
    exact pow_smul_eq_of_rho 13 σ ρ hinj hρ 15 r
      (fixed_of_chain 13 a13t (ρ r) hr (by norm_num) a13hchain a13hchain_ok 14 (by decide) (by decide +kernel))
  have hB : ∀ r, ev (b13lower ++ [1]) (ρ r) = 0 → (σ ^ 15) • r ≠ r := by
    intro r h
    have hr : (ρ r) ^ b13t.length = ev b13t (ρ r) := root_red 13 b13lower b13t b13t_ok (ρ r) h
    have h2 : (σ ^ 2) • r = r := pow_smul_eq_of_rho 13 σ ρ hinj hρ 2 r
      (fixed_of_chain 13 b13t (ρ r) hr (by norm_num) b13hchain b13hchain_ok 1 (by decide) (by decide +kernel))
    have h1 : σ • r ≠ r := by
      refine smul_ne_of_rho 13 σ ρ hρ r ?_
      have h1 := link_ev 13 b13t (ρ r) hr (by norm_num) b13hchain b13hchain_ok 0 (by decide)
      rw [show b13hchain[0]'(by decide) = b13h1 from rfl] at h1
      exact frob_ne 13 b13t (ρ r) hr b13h1 b13v1 1 h1 b13v1_ok
    have h14 : (σ ^ 14) • r = r := by
      have hmem : σ ^ 2 ∈ MulAction.stabilizer qbQ.Gal r := h2
      have := Subgroup.pow_mem _ hmem 7
      rw [← pow_mul] at this
      exact this
    rw [pow_succ', mul_smul, h14]
    exact h1
  set SA := Finset.univ.filter fun r => ev (a13lower ++ [1]) (ρ r) = 0
  set SB := Finset.univ.filter fun r => ev (b13lower ++ [1]) (ρ r) = 0
  have hSA : SA.card ≤ 10 := card_le_of_roots ρ hinj a13lower _ fun r hr => (Finset.mem_filter.1 hr).2
  have hSB : SB.card ≤ 2 := card_le_of_roots ρ hinj b13lower _ fun r hr => (Finset.mem_filter.1 hr).2
  have hunion : SA ∪ SB = Finset.univ := by
    ext r; simp only [SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hAB r
  have hSB2 : 2 ≤ SB.card := by
    have := Finset.card_union_le SA SB
    rw [hunion, Finset.card_univ, card_Ω] at this
    omega
  refine ⟨σ ^ 15, ?_⟩
  rw [← Equiv.Perm.card_support_eq_two]
  have hs : (perm (σ ^ 15)).support = SB := by
    ext r
    rw [Equiv.Perm.mem_support, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hb
      exact hne (hA r ((hAB r).resolve_right hb))
    · intro hb
      exact hB r hb
  rw [hs]
  omega

/-- The Galois group is transitive on the roots. -/
theorem transitive (x y : Ω) : ∃ σ : qbQ.Gal, perm σ x = y := by
  have hm : qbQ.Monic := qbZ_monic.map _
  have : IsSplittingField ℚ qbQ.SplittingField qbQ := Polynomial.IsSplittingField.splittingField qbQ
  have : Normal ℚ qbQ.SplittingField := Normal.of_isSplittingField (p := qbQ)
  have hx : aeval (x : qbQ.SplittingField) qbQ = 0 := (mem_rootSet.1 x.2).2
  have hy : aeval (y : qbQ.SplittingField) qbQ = 0 := (mem_rootSet.1 y.2).2
  have ex := minpoly.eq_of_irreducible_of_monic qb_irreducible.2 hx hm
  have ey := minpoly.eq_of_irreducible_of_monic qb_irreducible.2 hy hm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit qbQ.SplittingField).1 (ey.symm.trans ex)
  exact ⟨σ, Subtype.ext hσ⟩

/-- **`Gal(Q_b) = S₁₂`**: the Galois group acts on the twelve roots as the full symmetric group. -/
theorem galois_bijective : Function.Bijective perm := by
  classical
  refine ⟨fun σ τ h => Gal.ext qbQ fun x hx => ?_, ?_⟩
  · have := congrArg (fun π : Equiv.Perm Ω => (π ⟨x, hx⟩ : qbQ.SplittingField)) h
    exact this
  · obtain ⟨σ, hcyc, a, ha⟩ := eleven_cycle
    obtain ⟨τ, hτ⟩ := transposition
    have htop := eq_top_of_cycle_of_swap perm.range
      (fun x y => by obtain ⟨g, hg⟩ := transitive x y; exact ⟨perm g, ⟨g, rfl⟩, hg⟩)
      (perm σ) hcyc ⟨σ, rfl⟩ a ha (perm τ) hτ ⟨τ, rfl⟩
    exact MonoidHom.range_eq_top.1 htop

/-- **`Gal(Q_b) ≅ S₁₂`.** -/
theorem galois_S12 : Nonempty (qbQ.Gal ≃* Equiv.Perm (Fin 12)) :=
  ⟨(MulEquiv.ofBijective perm galois_bijective).trans (Fintype.equivFinOfCardEq card_Ω).permCongrHom⟩

/-- The order of the Galois group is `12!`. -/
theorem card_galois : Nat.card qbQ.Gal = Nat.factorial 12 := by
  obtain ⟨e⟩ := galois_S12
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

end RH.DedekindGalois.Qb
