import Vendor.Whole.Dec31.ThesisCh6.Algebraic
import Vendor.Whole.Dec31.DedekindGalois.Rabin

/-!
# `α⁻¹` is algebraic of degree exactly 16 (ch. 6 items 170–171; α from the 167 network)

The chapter's polynomial `F₀ = (X − 122)·charpoly(B₂(167)) − X·charpoly(B₂(167))′`, the tree's
`RH.ThesisCh6.Algebraic.F0Z` (monic of degree 16, `F0Z_eq`, `F0Z_monic`, `F0Z_natDegree`), whose root is the geometry-only
fixed point (`RH.ThesisCh6.Algebraic.geometry_isIntegral`), is **irreducible over `ℚ`** (`F0Z_irreducible`). So that fixed point
is an algebraic integer of degree exactly 16 (`geometry_degree`, with the minimal polynomial `F₀` itself).

**Proof.** Modulo `167`, the level of the network, `F₀` stays irreducible: by Rabin's test
(`RH.DedekindGalois.irreducible_of_frob`), every root `y` in every field of characteristic 167 has `y^{167^16} = y` and
`y^{167^8} ≠ y`. Both are read off the kernel's arithmetic in `𝔽₁₆₇[X]/(F₀)` (`RH.DedekindGalois.ListPoly`): the
chain `X^{167}, X^{167²}, …, X^{167^16} = X` (`hchain_ok`, each link `h1_link … h16_link` by `decide`, one declaration each) and an inverse of `X^{167^8} − X` (`inv167`).
Sage's factorisation of `F₀` mod 167 is `[16]`; it only chose the prime, and nothing of it is used.

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Degree16

open Polynomial RH.DedekindGalois

/-- The lower coefficients of `F₀`, lowest first. -/
def F0lower : List ℤ := [-3294, -39825, 138336, 87637, -422936, -66499, 484134, -5068, -268570, 29838, 76084, -13745,
  -10353, 2373, 527, -141]

/-- `X^16 ≡ ev t167 (mod F₀, 167)`. -/
def t167 : List ℤ := [121, 79, 107, 38, 92, 33, 166, 58, 34, 55, 68, 51, 166, 132, 141, 141]

/-- An inverse of `X^{167^8} − X` modulo `(F₀, 167)`. -/
def v167 : List ℤ := [133, 73, 80, 73, 159, 2, 148, 120, 140, 21, 109, 91, 64, 81, 117, 133]

theorem F0Z_toPoly : RH.ThesisCh6.Algebraic.F0Z = toPolyZ (F0lower ++ [1]) := by
  rw [RH.ThesisCh6.Algebraic.F0Z_eq]
  simp only [F0lower, List.cons_append, List.nil_append, toPolyZ]
  simp only [C_neg, C_ofNat, C_1, mul_zero, add_zero]
  ring

theorem t167_ok : eqz (modL 167 (addL F0lower t167)) [] = true := by decide +kernel

/-- `X^(167^1)` modulo `f` and `167`. -/
def h1 : List ℤ := [24, 74, 133, 94, 44, 67, 47, 107, 24, 140, 160, 162, 117, 58, 30, 153]

/-- `X^(167^2)` modulo `f` and `167`. -/
def h2 : List ℤ := [70, 149, 51, 32, 34, 136, 80, 99, 108, 14, 94, 93, 42, 109, 150, 140]

/-- `X^(167^3)` modulo `f` and `167`. -/
def h3 : List ℤ := [32, 54, 161, 114, 142, 164, 157, 102, 2, 151, 133, 129, 119, 108, 117, 6]

/-- `X^(167^4)` modulo `f` and `167`. -/
def h4 : List ℤ := [64, 69, 106, 34, 93, 135, 7, 54, 76, 39, 137, 87, 53, 45, 163, 123]

/-- `X^(167^5)` modulo `f` and `167`. -/
def h5 : List ℤ := [68, 145, 131, 75, 44, 114, 38, 154, 74, 48, 51, 48, 120, 98, 154, 116]

/-- `X^(167^6)` modulo `f` and `167`. -/
def h6 : List ℤ := [38, 46, 120, 154, 35, 154, 137, 58, 157, 66, 136, 25, 116, 159, 65, 132]

/-- `X^(167^7)` modulo `f` and `167`. -/
def h7 : List ℤ := [135, 157, 79, 109, 59, 65, 75, 67, 35, 23, 50, 2, 150, 34, 100, 70]

/-- `X^(167^8)` modulo `f` and `167`. -/
def h8 : List ℤ := [132, 98, 41, 43, 133, 162, 23, 22, 93, 16, 145, 85, 37, 30, 83, 40]

/-- `X^(167^9)` modulo `f` and `167`. -/
def h9 : List ℤ := [133, 72, 37, 6, 107, 16, 8, 147, 109, 107, 141, 21, 83, 148, 156, 3]

/-- `X^(167^10)` modulo `f` and `167`. -/
def h10 : List ℤ := [119, 153, 155, 56, 95, 16, 114, 151, 30, 53, 49, 151, 69, 164, 15, 57]

/-- `X^(167^11)` modulo `f` and `167`. -/
def h11 : List ℤ := [56, 66, 143, 51, 4, 75, 29, 145, 103, 14, 87, 0, 28, 67, 66, 143]

/-- `X^(167^12)` modulo `f` and `167`. -/
def h12 : List ℤ := [155, 131, 61, 30, 89, 146, 60, 108, 95, 146, 152, 101, 54, 139, 104, 88]

/-- `X^(167^13)` modulo `f` and `167`. -/
def h13 : List ℤ := [97, 65, 81, 143, 38, 55, 12, 137, 123, 159, 3, 24, 105, 7, 50, 29]

/-- `X^(167^14)` modulo `f` and `167`. -/
def h14 : List ℤ := [156, 52, 116, 150, 35, 110, 57, 117, 135, 136, 160, 119, 106, 116, 52, 141]

/-- `X^(167^15)` modulo `f` and `167`. -/
def h15 : List ℤ := [31, 4, 88, 78, 50, 88, 158, 35, 5, 57, 5, 122, 137, 54, 31, 95]

/-- `X^(167^16)` modulo `f` and `167`. -/
def h16 : List ℤ := [0, 1]

theorem h1_link : eqz (powR 167 t167 [0, 1] 64 167) h1 = true := by decide +kernel

theorem h2_link : eqz (powR 167 t167 h1 64 167) h2 = true := by decide +kernel

theorem h3_link : eqz (powR 167 t167 h2 64 167) h3 = true := by decide +kernel

theorem h4_link : eqz (powR 167 t167 h3 64 167) h4 = true := by decide +kernel

theorem h5_link : eqz (powR 167 t167 h4 64 167) h5 = true := by decide +kernel

theorem h6_link : eqz (powR 167 t167 h5 64 167) h6 = true := by decide +kernel

theorem h7_link : eqz (powR 167 t167 h6 64 167) h7 = true := by decide +kernel

theorem h8_link : eqz (powR 167 t167 h7 64 167) h8 = true := by decide +kernel

theorem h9_link : eqz (powR 167 t167 h8 64 167) h9 = true := by decide +kernel

theorem h10_link : eqz (powR 167 t167 h9 64 167) h10 = true := by decide +kernel

theorem h11_link : eqz (powR 167 t167 h10 64 167) h11 = true := by decide +kernel

theorem h12_link : eqz (powR 167 t167 h11 64 167) h12 = true := by decide +kernel

theorem h13_link : eqz (powR 167 t167 h12 64 167) h13 = true := by decide +kernel

theorem h14_link : eqz (powR 167 t167 h13 64 167) h14 = true := by decide +kernel

theorem h15_link : eqz (powR 167 t167 h14 64 167) h15 = true := by decide +kernel

theorem h16_link : eqz (powR 167 t167 h15 64 167) h16 = true := by decide +kernel

/-- The chain `X^167, …, X^(167^16)`. -/
def hchain : List (List ℤ) := [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem hchain_ok : chainOK 167 t167 [0, 1] hchain = true := by
  simp only [hchain, chainOK, h1_link, h2_link, h3_link, h4_link, h5_link, h6_link, h7_link, h8_link, h9_link, h10_link, h11_link, h12_link, h13_link, h14_link, h15_link, h16_link, Bool.and_self]


theorem inv167 : eqz (mulRed 167 t167 v167 (addL (h8) [0, -1])) [1] = true := by decide +kernel

/-- Every root of `F₀` in a field of characteristic 167 has Frobenius orbit of length 16. -/
theorem frob_orbit (K : Type) [Field K] [CharP K 167] (y : K) (hy : aeval y RH.ThesisCh6.Algebraic.F0Z = 0) :
    y ^ 167 ^ 16 = y ∧ y ^ 167 ^ 8 ≠ y := by
  rw [F0Z_toPoly, aeval_toPolyZ] at hy
  have hr : y ^ t167.length = ev t167 y := root_red 167 F0lower t167 t167_ok y hy
  have hc := chain_ev 167 t167 y hr (by norm_num) hchain [0, 1] 0 hchain_ok (by simp)
  refine ⟨?_, ?_⟩
  · have h15 := hc 15 (by decide)
    have e : hchain[15]'(by decide) = [0, 1] := rfl
    rw [e] at h15
    simpa using h15.symm
  · have h7 := hc 7 (by decide)
    rw [show hchain[7]'(by decide) = h8 from rfl] at h7
    exact frob_ne 167 t167 y hr _ v167 8 (by simpa using h7) inv167

/-- **`F₀` is irreducible**, over `ℤ` and over `ℚ` (ch. 6 items 170–171). -/
theorem F0Z_irreducible : Irreducible RH.ThesisCh6.Algebraic.F0Z ∧
    Irreducible (RH.ThesisCh6.Algebraic.F0Z.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  refine irreducible_of_frob 167 _ RH.ThesisCh6.Algebraic.F0Z_monic 16 RH.ThesisCh6.Algebraic.F0Z_natDegree
    (by norm_num) ?_
  intro K _ _ y hy
  obtain ⟨h16, h8⟩ := frob_orbit K y hy
  refine ⟨h16, fun q hq => ?_⟩
  have hq2 : q = 2 := by
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, -⟩ := hq
    exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 (hqp.dvd_of_dvd_pow (n := 4) (by simpa using hqd))
  subst hq2
  simpa using h8

/-- **The geometry-only fixed point has degree exactly 16**: its minimal polynomial over `ℚ` is `F₀`. -/
theorem geometry_degree :
    ∃ β ∈ Set.Icc (135 : ℝ) 138, RH.GapSurvival.alpha167 β = β ∧
      minpoly ℚ β = RH.ThesisCh6.Algebraic.F0Z.map (Int.castRingHom ℚ) ∧ (minpoly ℚ β).natDegree = 16 := by
  obtain ⟨β, hβ, hfix, hev, -⟩ := RH.ThesisCh6.Algebraic.geometry_isIntegral
  have hm : (RH.ThesisCh6.Algebraic.F0Z.map (Int.castRingHom ℚ)).Monic := RH.ThesisCh6.Algebraic.F0Z_monic.map _
  have hroot : aeval β (RH.ThesisCh6.Algebraic.F0Z.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    rw [show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from RingHom.ext_int _ _]
    exact hev
  have hmin := (minpoly.eq_of_irreducible_of_monic F0Z_irreducible.2 hroot hm).symm
  refine ⟨β, hβ, hfix, hmin, ?_⟩
  rw [hmin, RH.ThesisCh6.Algebraic.F0Z_monic.natDegree_map, RH.ThesisCh6.Algebraic.F0Z_natDegree]

end RH.ThesisCh6.Degree16
