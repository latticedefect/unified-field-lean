import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSetHasse_eq_image_legendreJ
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_eq_ssJSetHasse
import Vendor.FLT.Theorems.Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet
import Vendor.FLT.Theorems.Thm_ModularCurve_eq_zero_of_mem_ssJSet_two
import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd

/-!
# Ogg's theorem on the curves: at a Monster prime every supersingular `j` lies in `𝔽_p`

`ogg_monster_dir`: at each of the fifteen primes of `RH.Thesis.PackingMass.monsterPrimes`, every supersingular curve
over an algebraically closed field of characteristic `p` has `j^p = j`. This is the `←` direction of the node
`RH.OggShtuka.OggCurves` (Ogg's theorem on the curves), on which `OggRings` and its doors rest. `oggCurves_iff_mp`
reduces `OggCurves` to its `→` direction.

The route at an odd prime `p`, with `m = (p − 1)/2`:
* the Fermat tree's `ModularCurve.ssJSet_eq_ssJSetHasse` and `ModularCurve.ssJSetHasse_eq_image_legendreJ`: a
  supersingular `j` is `legendreJ t` for a root `t` of the Deuring polynomial `H_p = ∑ C(m, i)² Xⁱ`;
* an identity in `𝔽_p[X]` that the kernel checks (`decide +kernel` over `ZMod p`): `H_p · R = ∏_{j₀} G_{j₀}` with
  `G_{j₀} = 2⁸ (X² − X + 1)³ − j₀ X² (X − 1)²`, `j₀` running over an explicit list in `𝔽_p`. Polynomials are coefficient
  lists (`addL`, `mulL`, `prodL`), and Horner evaluation through a ring map (`hornerL`) carries the list identity into
  the field;
* at a root `t` of `H_p` some `G_{j₀}(t)` vanishes, so `legendreJ t = j₀` lies in `𝔽_p` and `j^p = j`
  (`ZMod.pow_card`).
At `p = 2` the Fermat tree's `ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet` and `ModularCurve.eq_zero_of_mem_ssJSet_two`
give `j = 0`.

The lists of `j₀`; with the certificate at `p`, `eq_of_mem_ssJSet_of_cert` puts every supersingular `j` in
characteristic `p` on the list:

| `p` | `j₀` | `p` | `j₀` |
|---|---|---|---|
| 3 | 0 | 23 | 0, 3, 19 |
| 5 | 0 | 29 | 0, 2, 25 |
| 7 | 6 | 31 | 2, 4, 23 |
| 11 | 0, 1 | 41 | 0, 3, 28, 32 |
| 13 | 5 | 47 | 0, 9, 10, 36, 44 |
| 17 | 0, 8 | 59 | 0, 15, 17, 28, 47, 48 |
| 19 | 7, 18 | 71 | 0, 17, 24, 40, 41, 48, 66 |
-/

set_option autoImplicit false

open Polynomial ModularCurve

namespace RH.OggTheorem

section Lists

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Horner evaluation at `x`, through the ring map `φ`, of a coefficient list written constant term first. On the proof
path: it carries the certificate identities, checked on lists over `ZMod p`, into the field of the curves. -/
def hornerL (φ : R →+* S) (x : S) : List R → S
  | [] => 0
  | a :: l => φ a + x * hornerL φ x l

/-- Sum of two coefficient lists. -/
def addL : List R → List R → List R
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

/-- Product of two coefficient lists. -/
def mulL : List R → List R → List R
  | [], _ => []
  | a :: l, m => addL (m.map (a * ·)) (0 :: mulL l m)

/-- Product of a list of coefficient lists. -/
def prodL (ls : List (List R)) : List R := ls.foldr mulL [1]

/-- Horner evaluation takes `addL` to the sum. -/
theorem hornerL_addL (φ : R →+* S) (x : S) :
    ∀ l m : List R, hornerL φ x (addL l m) = hornerL φ x l + hornerL φ x m
  | [], m => by simp [addL, hornerL]
  | a :: l, [] => by simp [addL, hornerL]
  | a :: l, b :: m => by simp only [addL, hornerL, map_add, hornerL_addL φ x l m]; ring

/-- Horner evaluation of a list scaled by `a` is `φ a` times its evaluation. -/
theorem hornerL_map_mul (φ : R →+* S) (x : S) (a : R) :
    ∀ m : List R, hornerL φ x (m.map (a * ·)) = φ a * hornerL φ x m
  | [] => by simp [hornerL]
  | b :: m => by simp only [List.map_cons, hornerL, map_mul, hornerL_map_mul φ x a m]; ring

/-- Horner evaluation takes `mulL` to the product. -/
theorem hornerL_mulL (φ : R →+* S) (x : S) :
    ∀ l m : List R, hornerL φ x (mulL l m) = hornerL φ x l * hornerL φ x m
  | [], m => by simp [mulL, hornerL]
  | a :: l, m => by
    simp only [mulL, hornerL_addL, hornerL_map_mul, hornerL, hornerL_mulL φ x l m, map_zero]; ring

/-- Horner evaluation takes `prodL` to the product of the evaluations. -/
theorem hornerL_prodL (φ : R →+* S) (x : S) :
    ∀ ls : List (List R), hornerL φ x (prodL ls) = (ls.map (hornerL φ x)).prod
  | [] => by simp [prodL, hornerL]
  | l :: ls => by
    show hornerL φ x (mulL l (prodL ls)) = _
    rw [hornerL_mulL, hornerL_prodL φ x ls, List.map_cons, List.prod_cons]

/-- Horner evaluation is the sum `∑ φ(aᵢ) xⁱ` over the list's coefficients. -/
theorem hornerL_eq_sum (φ : R →+* S) (x : S) :
    ∀ l : List R, hornerL φ x l = ∑ i ∈ Finset.range l.length, φ (l.getD i 0) * x ^ i
  | [] => by simp [hornerL]
  | a :: l => by
    rw [hornerL, hornerL_eq_sum φ x l, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end Lists

section Deuring

/-- The Deuring polynomial `∑_{i ≤ m} C(m, i)² Xⁱ`, `m = (p − 1)/2`, as a coefficient list over `ZMod p`. -/
def deuringL (p : ℕ) : List (ZMod p) :=
  (List.range ((p - 1) / 2 + 1)).map fun i => ((((p - 1) / 2).choose i ^ 2 : ℕ) : ZMod p)

/-- **`deuringL p` is the Fermat tree's Deuring polynomial.** Its Horner evaluation through any ring map from `ZMod p`
is the evaluation of `deuringPolynomial p`. On the proof path: the supersingular `j` are the `legendreJ t` at the roots
`t` of `deuringPolynomial p` (`ssJSetHasse_eq_image_legendreJ`), and this lemma puts those roots into the certificate. -/
theorem hornerL_deuringL {p : ℕ} {K : Type*} [Field K] (φ : ZMod p →+* K) (t : K) :
    hornerL φ t (deuringL p) = ((deuringPolynomial p).map (Int.castRingHom K)).eval t := by
  rw [hornerL_eq_sum, deuringPolynomial, Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp only [deuringL, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

/-- The sextic `2⁸ (X² − X + 1)³ − j₀ X² (X − 1)²` as a coefficient list over `ZMod p`: its roots are the Legendre
parameters `t` with `legendreJ t = j₀`. -/
def gJ {p : ℕ} (j₀ : ZMod p) : List (ZMod p) :=
  [256, -768, 1536 - j₀, -1792 + 2 * j₀, 1536 - j₀, -768, 256]

/-- Horner evaluation of `gJ j₀` is `2⁸ (t² − t + 1)³ − j₀ t² (t − 1)²`. -/
theorem hornerL_gJ {p : ℕ} {K : Type*} [Field K] (φ : ZMod p →+* K) (j₀ : ZMod p) (t : K) :
    hornerL φ t (gJ j₀) = 2 ^ 8 * (t ^ 2 - t + 1) ^ 3 - φ j₀ * (t ^ 2 * (t - 1) ^ 2) := by
  simp only [gJ, hornerL, map_neg, map_sub, map_add, map_mul, map_ofNat, mul_zero, add_zero]
  ring

/-- **A root of `gJ j₀` has Legendre `j`-invariant `j₀`.** In a field where `2 ≠ 0`, if `t` is a root of
`2⁸ (X² − X + 1)³ − j₀ X² (X − 1)²` then `legendreJ t = j₀`. On the proof path: it turns a vanishing factor of the
certificate into the value of the supersingular `j`. -/
theorem legendreJ_of_hornerL_gJ {p : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (φ : ZMod p →+* K) (j₀ : ZMod p)
    (t : K) (h : hornerL φ t (gJ j₀) = 0) : legendreJ t = φ j₀ := by
  rw [hornerL_gJ] at h
  have h8 : (2 : K) ^ 8 ≠ 0 := pow_ne_zero 8 h2
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply h8
    simpa using h
  have ht1 : t - 1 ≠ 0 := by
    intro h1
    rw [sub_eq_zero] at h1
    subst h1
    apply h8
    simpa using h
  have hc : 2 ^ 8 * (t ^ 2 - t + 1) ^ 3 = φ j₀ * (t ^ 2 * (t - 1) ^ 2) := sub_eq_zero.1 h
  rw [legendreJ, hc]
  field_simp

/-- **Every supersingular `j` is on the certificate's list.** At an odd prime `p`, if the Deuring polynomial times `R`
is the product of the sextics `gJ j₀` over the list `js` in `𝔽_p[X]`, then every supersingular `j` over an
algebraically closed field of characteristic `p` is the image of some `j₀ ∈ js`. On the proof path: with the kernel's
check of the certificate at each Monster prime, it places every supersingular `j` in `𝔽_p`, the `←` direction of
`OggCurves`. -/
theorem eq_of_mem_ssJSet_of_cert {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (js R : List (ZMod p))
    (hcert : mulL (deuringL p) R = prodL (js.map gJ)) {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    [DecidableEq K] {j : K} (hj : j ∈ ssJSet p K) : ∃ j₀ ∈ js, j = ZMod.castHom (dvd_refl p) K j₀ := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  rw [ssJSet_eq_ssJSetHasse p hp2, ssJSetHasse_eq_image_legendreJ p hp2] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  set φ := ZMod.castHom (dvd_refl p) K
  have hH : hornerL φ t (deuringL p) = 0 := by rw [hornerL_deuringL]; exact ht
  have hP : (js.map (hornerL φ t ∘ gJ)).prod = 0 := by
    have := congrArg (hornerL φ t) hcert
    rw [hornerL_mulL, hornerL_prodL, hH, zero_mul, List.map_map] at this
    exact this.symm
  rw [List.prod_eq_zero_iff, List.mem_map] at hP
  obtain ⟨j₀, hj₀, hc⟩ := hP
  exact ⟨j₀, hj₀, legendreJ_of_hornerL_gJ h2 φ j₀ t hc⟩

/-- **A certificate puts every supersingular `j` in `𝔽_p`.** Under the hypotheses of `eq_of_mem_ssJSet_of_cert`,
every supersingular `j` has `j^p = j`. On the proof path: it is the `←` direction of `OggCurves` at each odd Monster
prime, once the kernel has checked that prime's certificate. -/
theorem pow_eq_of_mem_ssJSet_of_cert {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (js R : List (ZMod p))
    (hcert : mulL (deuringL p) R = prodL (js.map gJ)) {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    [DecidableEq K] {j : K} (hj : j ∈ ssJSet p K) : j ^ p = j := by
  obtain ⟨j₀, -, rfl⟩ := eq_of_mem_ssJSet_of_cert hp2 js R hcert hj
  rw [← map_pow, ZMod.pow_card]

end Deuring

section Certificates

/-! Each certificate is an identity of coefficient lists over `ZMod p`, checked by the kernel: the Deuring polynomial
times `R` is the product of the sextics `gJ j₀` over the supersingular `j₀`. On the proof path: each one is the input of
`pow_eq_of_mem_ssJSet_of_cert` at its Monster prime. -/

/-- The certificate at `3`: the supersingular `j` is `0`. -/
theorem cert3 : mulL (deuringL 3) [1, 2, 1, 1, 2, 1] = prodL (([0] : List (ZMod 3)).map gJ) := by
  decide +kernel

/-- The certificate at `5`: the supersingular `j` is `0`. -/
theorem cert5 : mulL (deuringL 5) [1, 3, 3, 3, 1] = prodL (([0] : List (ZMod 5)).map gJ) := by
  decide +kernel

/-- The certificate at `7`: the supersingular `j` is `6 = 1728`. -/
theorem cert7 : mulL (deuringL 7) [4, 1, 1, 4] = prodL (([6] : List (ZMod 7)).map gJ) := by
  decide +kernel

/-- The certificate at `11`: the supersingular `j` are `0, 1`. -/
theorem cert11 :
    mulL (deuringL 11) [9, 7, 2, 5, 5, 2, 7, 9] = prodL (([0, 1] : List (ZMod 11)).map gJ) := by
  decide +kernel

/-- The certificate at `13`: the supersingular `j` is `5`. -/
theorem cert13 : mulL (deuringL 13) [9] = prodL (([5] : List (ZMod 13)).map gJ) := by
  decide +kernel

/-- The certificate at `17`: the supersingular `j` are `0, 8`. -/
theorem cert17 : mulL (deuringL 17) [1, 15, 3, 15, 1] = prodL (([0, 8] : List (ZMod 17)).map gJ) := by
  decide +kernel

/-- The certificate at `19`: the supersingular `j` are `7, 18`. -/
theorem cert19 : mulL (deuringL 19) [5, 2, 2, 5] = prodL (([7, 18] : List (ZMod 19)).map gJ) := by
  decide +kernel

/-- The certificate at `23`: the supersingular `j` are `0, 3, 19`. -/
theorem cert23 :
    mulL (deuringL 23) [4, 9, 18, 13, 13, 18, 9, 4] = prodL (([0, 3, 19] : List (ZMod 23)).map gJ) := by
  decide +kernel

/-- The certificate at `29`: the supersingular `j` are `0, 2, 25`. -/
theorem cert29 : mulL (deuringL 29) [20, 18, 2, 18, 20] = prodL (([0, 2, 25] : List (ZMod 29)).map gJ) := by
  decide +kernel

/-- The certificate at `31`: the supersingular `j` are `2, 4, 23`. -/
theorem cert31 : mulL (deuringL 31) [16, 7, 7, 16] = prodL (([2, 4, 23] : List (ZMod 31)).map gJ) := by
  decide +kernel

/-- The certificate at `41`: the supersingular `j` are `0, 3, 28, 32`. -/
theorem cert41 :
    mulL (deuringL 41) [37, 8, 29, 8, 37] = prodL (([0, 3, 28, 32] : List (ZMod 41)).map gJ) := by
  decide +kernel

/-- The certificate at `47`: the supersingular `j` are `0, 9, 10, 36, 44`. -/
theorem cert47 : mulL (deuringL 47) [36, 15, 21, 4, 4, 21, 15, 36] =
    prodL (([0, 9, 10, 36, 44] : List (ZMod 47)).map gJ) := by
  decide +kernel

/-- The certificate at `59`: the supersingular `j` are `0, 15, 17, 28, 47, 48`. -/
theorem cert59 : mulL (deuringL 59) [45, 49, 55, 35, 35, 55, 49, 45] =
    prodL (([0, 15, 17, 28, 47, 48] : List (ZMod 59)).map gJ) := by
  decide +kernel

/-- The certificate at `71`: the supersingular `j` are `0, 17, 24, 40, 41, 48, 66`. -/
theorem cert71 : mulL (deuringL 71) [25, 19, 6, 44, 44, 6, 19, 25] =
    prodL (([0, 17, 24, 40, 41, 48, 66] : List (ZMod 71)).map gJ) := by
  decide +kernel

end Certificates

/-- **In characteristic `2` the supersingular `j` is `0`, so `j² = j`.** From the Fermat tree's
`pow_q_sq_eq_self_of_mem_ssJSet` (`j⁴ = j`) and `eq_zero_of_mem_ssJSet_two`. On the proof path: it is the `←` direction
of `OggCurves` at the Monster prime `2`. -/
theorem pow_two_eq_of_mem_ssJSet {K : Type*} [Field K] [IsAlgClosed K] [CharP K 2] [DecidableEq K] {j : K}
    (hj : j ∈ ssJSet 2 K) : j ^ 2 = j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [eq_zero_of_mem_ssJSet_two j hj (pow_q_sq_eq_self_of_mem_ssJSet 2 hj)]
  simp

/-- **At a Monster prime every supersingular `j` lies in `𝔽_p`.** For `p ∈ monsterPrimes` and `K` algebraically
closed of characteristic `p`, every `j ∈ ssJSet p K` has `j^p = j`: the certificate at `p` for odd `p`, and `j = 0` at
`p = 2`. On the proof path: it is the `←` direction of `OggCurves` read on the `j`-invariants. -/
theorem pow_eq_of_mem_ssJSet_of_monster (p : ℕ) [Fact p.Prime] (hp : p ∈ RH.Thesis.PackingMass.monsterPrimes)
    {K : Type*} [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K] {j : K} (hj : j ∈ ssJSet p K) :
    j ^ p = j := by
  simp only [RH.Thesis.PackingMass.monsterPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pow_two_eq_of_mem_ssJSet hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert3 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert5 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert7 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert11 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert13 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert17 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert19 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert23 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert29 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert31 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert41 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert47 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert59 hj
  · exact pow_eq_of_mem_ssJSet_of_cert (by norm_num) _ _ cert71 hj

/-- **Ogg's theorem on the curves, the Monster-prime direction.** For `p ∈ monsterPrimes` and `κ` algebraically closed
of characteristic `p` (and algebraic over `𝔽_p`), every supersingular curve over `κ` has `j^p = j`. Its `j` is in
`ssJSet p κ` (`RH.OggShtuka.mem_ssJSet_of_supersingular`), and `pow_eq_of_mem_ssJSet_of_monster` applies. On the proof
path: it is the `←` direction of `RH.OggShtuka.OggCurves`, Ogg's theorem on the curves, on which `OggRings` and its
doors rest. -/
theorem ogg_monster_dir (p : ℕ) [Fact p.Prime] (hp : p ∈ RH.Thesis.PackingMass.monsterPrimes) (κ : Type) [Field κ]
    [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ]
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ^ p = X.j :=
  pow_eq_of_mem_ssJSet_of_monster p hp (RH.OggShtuka.mem_ssJSet_of_supersingular p X hss)

/-- **`OggCurves` is its `→` direction.** Ogg's theorem on the curves holds exactly when, at every prime, `j^p = j` for
every supersingular curve forces `p ∈ monsterPrimes`; the `←` direction is `ogg_monster_dir`. On the proof path: the node
`RH.OggShtuka.OggCurves`, on which `OggRings` and its doors rest, is reduced to the direction from the curves to the
Monster primes. -/
theorem oggCurves_iff_mp : RH.OggShtuka.OggCurves ↔
    ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p]
      [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ],
      (∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) → X.j ^ p = X.j) →
        p ∈ RH.Thesis.PackingMass.monsterPrimes :=
  ⟨fun h p _ κ _ _ _ _ _ _ => (h p κ).1,
    fun h p _ κ _ _ _ _ _ _ => ⟨h p κ, fun hp X _ hss => ogg_monster_dir p hp κ X hss⟩⟩

end RH.OggTheorem
