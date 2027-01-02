import Vendor.Whole.Dec31.ThesisCh6.Occupation
import Vendor.Whole.Dec31.DedekindGalois.Rabin

/-!
# `α⁻¹` is algebraic of degree exactly 16 (ch. 6 items 170, 75 at `α⁻¹` itself)

α from the 167 network: derived (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which
corner functional (§6.4.2), and the identification with the measured `α⁻¹`; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.

Tom, 2027-01-01: "we should have those already in the thesis". `Degree16` gave degree 16 at the geometry-only value (`δ = 0`);
here the same for the fixed point *with* the digits, `α⁻¹` itself (the tree's `RH.AlphaDigits.alpha_theorem`). Its polynomial is
`F_δ = (X − 122 − δ)P − XP′`, with `D·F_δ = FZ` over `ℤ` (`RH.ThesisCh6.Occupation.FZ`, leading coefficient `D = 240⁸/2`). It is
not monic, so the root is rescaled: `γ = D·α⁻¹` is a root of the monic `H` with `H(Dx) = D¹⁵·FZ(x)` (`HZ_comp`), and `H` stays
irreducible mod 23 by Rabin's test (`RH.DedekindGalois.irreducible_of_frob`; the chain `k1_link … k16_link` and the inverse
`Hv_ok`, all by the kernel). So `minpoly ℚ α⁻¹` has degree 16 (`root_degree`, `alpha_degree`). Sage only chose the prime.
-/

set_option autoImplicit false

namespace RH.ThesisCh6.DegreeAlpha

open Polynomial RH.DedekindGalois RH.ThesisCh6.Sectors RH.ThesisCh6.Occupation

def Hlower : List ℤ := [-2335056083931912030766413780393653505067084414526260126759528798846188699178352738376999057585730542804472873817040145578571282339543182227371227376156612632967326919344329691462893568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -5129434138765477746224907819432827786998318093315574718248164531444069922264254433819117093168041259088243895552316063701806541286584705182664539289171326096436093964852920320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3237343536448987309672999875741714373237958709042274991314657961330105594935743678938401679552310701130113064813964546330599769941619327631815452425816022383905996800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 372632936286687857868652760960591067685235883383773537800499463673588917628957170526904874926455009644565388215676967236737743951770383064577067838341120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -326744383896294686034631967105137794966018987277848077811106020405083289361660721456519559669927744063936923694393872762548707607070161439293440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -9334461708894304466190344106556070138574261510474809262114299971814009301878414481606674385584371465720630725749149821571002531840000000000000000000000000000000000000000000000000000000000000000000000000000000000, 12347498184797693825437278676815324519716559110769876548176878001489333338789008160704169308101135227390974139900968828928000000000000000000000000000000000000000000000000000000000000000000000000, -23484406560749470854358706595997854847027128130783434710691470461456368766686542501971220903680537353466675200000000000000000000000000000000000000000000000000000000000000000, -226126161819942932565733831745137048552632693879372856390278788273585511034401689130220206242031206400000000000000000000000000000000000000000000000000000000, 4564592675513067786026856957355545215514372522831107704763277315371724370256142947844096000000000000000000000000000000000000000000000000, 2114786849278635203093065699011473815447684329020341605386231280602431598100480000000000000000000000000000000000000000, -69415644886481603879610500648683163366789864337836619172567370956800000000000000000000000000000000, -9499909967143193300712057312270345028779089328699604992000000000000000000000000, 395631088790882476789465962317488305481973760000000000000000, 15964088077140392109717567465062400000000, -776053712551104954587]
def Ht : List ℤ := [7, 13, 16, 6, 20, 5, 13, 13, 20, 2, 10, 6, 19, 22, 0, 15]
/-- `X^(23^1)` modulo `f` and `23`. -/
def k1 : List ℤ := [4, 6, 14, 1, 16, 9, 17, 1, 5, 13, 14, 4, 4, 8, 6, 19]

/-- `X^(23^2)` modulo `f` and `23`. -/
def k2 : List ℤ := [20, 4, 17, 9, 6, 0, 10, 4, 7, 18, 9, 18, 13, 18, 15, 2]

/-- `X^(23^3)` modulo `f` and `23`. -/
def k3 : List ℤ := [21, 12, 8, 10, 1, 20, 15, 8, 2, 8, 14, 22, 16, 12, 11, 8]

/-- `X^(23^4)` modulo `f` and `23`. -/
def k4 : List ℤ := [17, 18, 11, 21, 0, 10, 17, 15, 3, 15, 1, 8, 17, 7, 20, 8]

/-- `X^(23^5)` modulo `f` and `23`. -/
def k5 : List ℤ := [5, 3, 12, 17, 16, 15, 20, 5, 15, 2, 10, 0, 1, 13, 22, 11]

/-- `X^(23^6)` modulo `f` and `23`. -/
def k6 : List ℤ := [2, 7, 19, 3, 21, 6, 6, 19, 8, 12, 20, 10, 8, 14, 5, 13]

/-- `X^(23^7)` modulo `f` and `23`. -/
def k7 : List ℤ := [12, 7, 8, 22, 21, 8, 15, 2, 13, 8, 14, 8, 0, 21, 20, 7]

/-- `X^(23^8)` modulo `f` and `23`. -/
def k8 : List ℤ := [19, 7, 20, 7, 16, 20, 19, 22, 16, 16, 8, 4, 8, 8, 11, 12]

/-- `X^(23^9)` modulo `f` and `23`. -/
def k9 : List ℤ := [14, 19, 10, 2, 7, 3, 20, 8, 5, 5, 18, 4, 4, 2, 1, 9]

/-- `X^(23^10)` modulo `f` and `23`. -/
def k10 : List ℤ := [3, 3, 20, 13, 21, 13, 15, 6, 9, 8, 7, 13, 3, 9, 3, 11]

/-- `X^(23^11)` modulo `f` and `23`. -/
def k11 : List ℤ := [16, 11, 17, 2, 22, 5, 2, 1, 6, 10, 1, 15, 2, 12, 0, 3]

/-- `X^(23^12)` modulo `f` and `23`. -/
def k12 : List ℤ := [19, 12, 14, 10, 14, 8, 9, 7, 11, 7, 19, 5, 10, 12, 17, 11]

/-- `X^(23^13)` modulo `f` and `23`. -/
def k13 : List ℤ := [1, 10, 4, 12, 3, 11, 18, 11, 6, 17, 21, 20, 13, 0, 21, 9]

/-- `X^(23^14)` modulo `f` and `23`. -/
def k14 : List ℤ := [8, 17, 14, 6, 14, 12, 16, 19, 15, 16, 5, 11, 10, 1, 21, 12]

/-- `X^(23^15)` modulo `f` and `23`. -/
def k15 : List ℤ := [15, 1, 19, 3, 6, 21, 8, 10, 17, 6, 0, 19, 6, 1, 11, 3]

/-- `X^(23^16)` modulo `f` and `23`. -/
def k16 : List ℤ := [0, 1]

theorem k1_link : eqz (powR 23 Ht [0, 1] 64 23) k1 = true := by decide +kernel

theorem k2_link : eqz (powR 23 Ht k1 64 23) k2 = true := by decide +kernel

theorem k3_link : eqz (powR 23 Ht k2 64 23) k3 = true := by decide +kernel

theorem k4_link : eqz (powR 23 Ht k3 64 23) k4 = true := by decide +kernel

theorem k5_link : eqz (powR 23 Ht k4 64 23) k5 = true := by decide +kernel

theorem k6_link : eqz (powR 23 Ht k5 64 23) k6 = true := by decide +kernel

theorem k7_link : eqz (powR 23 Ht k6 64 23) k7 = true := by decide +kernel

theorem k8_link : eqz (powR 23 Ht k7 64 23) k8 = true := by decide +kernel

theorem k9_link : eqz (powR 23 Ht k8 64 23) k9 = true := by decide +kernel

theorem k10_link : eqz (powR 23 Ht k9 64 23) k10 = true := by decide +kernel

theorem k11_link : eqz (powR 23 Ht k10 64 23) k11 = true := by decide +kernel

theorem k12_link : eqz (powR 23 Ht k11 64 23) k12 = true := by decide +kernel

theorem k13_link : eqz (powR 23 Ht k12 64 23) k13 = true := by decide +kernel

theorem k14_link : eqz (powR 23 Ht k13 64 23) k14 = true := by decide +kernel

theorem k15_link : eqz (powR 23 Ht k14 64 23) k15 = true := by decide +kernel

theorem k16_link : eqz (powR 23 Ht k15 64 23) k16 = true := by decide +kernel

/-- The chain `X^23, …, X^(23^16)`. -/
def kchain : List (List ℤ) := [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16]

theorem kchain_ok : chainOK 23 Ht [0, 1] kchain = true := by
  simp only [kchain, chainOK, k1_link, k2_link, k3_link, k4_link, k5_link, k6_link, k7_link, k8_link, k9_link, k10_link, k11_link, k12_link, k13_link, k14_link, k15_link, k16_link, Bool.and_self]

def Hv : List ℤ := [10, 20, 8, 3, 5, 21, 2, 22, 13, 14, 8, 6, 3, 0, 8, 2]

theorem Ht_ok : eqz (modL 23 (addL Hlower Ht)) [] = true := by decide +kernel

theorem Hv_ok : eqz (mulRed 23 Ht Hv (addL k8 [0, -1])) [1] = true := by decide +kernel

/-- The monic integer polynomial of `γ = D·α⁻¹`. -/
noncomputable def HZ : ℤ[X] := toPolyZ (Hlower ++ [1])

theorem coeff_toPolyZ_last (l : List ℤ) : (toPolyZ (l ++ [1])).coeff l.length = 1 := by
  induction l with
  | nil => simp [toPolyZ]
  | cons c l ih =>
    simp only [List.cons_append, toPolyZ, List.length_cons, coeff_add, coeff_C, coeff_X_mul, ih]
    simp

theorem HZ_natDegree : HZ.natDegree = 16 := by
  apply le_antisymm
  · exact (natDegree_toPolyZ_le _).trans (by simp [Hlower])
  · apply le_natDegree_of_ne_zero
    have := coeff_toPolyZ_last Hlower
    rw [show Hlower.length = 16 from rfl] at this
    rw [HZ, this]; norm_num

theorem HZ_monic : HZ.Monic := by
  rw [Monic, leadingCoeff, HZ_natDegree]
  have := coeff_toPolyZ_last Hlower
  rwa [show Hlower.length = 16 from rfl] at this

theorem HZ_comp : HZ.comp (C Dd * X) = C (Dd ^ 15) * FZ := by
  unfold HZ FZ
  rw [RH.ThesisCh6.Algebraic.F0Z_eq, RH.ThesisCh4.cpZ_factor]
  unfold RH.ThesisCh4.qbZ Dd
  simp only [Hlower, List.cons_append, List.nil_append, toPolyZ]
  simp only [add_comp, mul_comp, C_comp, X_comp, zero_comp]
  simp only [C_neg, C_ofNat, C_1, mul_zero, add_zero, C_pow]
  ring

/-- **`H` is irreducible** (mod 23). -/
theorem HZ_irreducible : Irreducible (HZ.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  refine (irreducible_of_frob 23 HZ HZ_monic 16 HZ_natDegree (by norm_num) ?_).2
  intro K _ _ y hy
  rw [HZ, aeval_toPolyZ] at hy
  have hr : y ^ Ht.length = ev Ht y := root_red 23 Hlower Ht Ht_ok y hy
  have hc := RH.DedekindGalois.chain_ev 23 Ht y hr (by norm_num) kchain [0, 1] 0 kchain_ok (by simp)
  refine ⟨?_, fun q hq => ?_⟩
  · have h15 := hc 15 (by decide)
    rw [show kchain[15]'(by decide) = [0, 1] from rfl] at h15
    simpa using h15.symm
  · have hq2 : q = 2 := by
      obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.1 hq
      exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 (hqp.dvd_of_dvd_pow (n := 4) (by simpa using hqd))
    subst hq2
    have h7 := hc 7 (by decide)
    rw [show kchain[7]'(by decide) = k8 from rfl] at h7
    simpa using frob_ne 23 Ht y hr _ Hv 8 (by simpa using h7) Hv_ok

/-- Any real root of `FZ` has degree exactly 16 over `ℚ`. -/
theorem root_degree {β : ℝ} (hβ : (FZ.map (Int.castRingHom ℝ)).eval β = 0) : (minpoly ℚ β).natDegree = 16 := by
  have hD : (Dd : ℚ) ≠ 0 := by norm_num [Dd]
  have hlc : (Int.castRingHom ℚ) FZ.leadingCoeff ≠ 0 := by rw [FZ_leading]; norm_num [Dd]
  have hcast : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := RingHom.ext_int _ _
  have hFQ : aeval β (FZ.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hcast, hβ]
  have hFQdeg : (FZ.map (Int.castRingHom ℚ)).natDegree ≤ 16 := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hlc]
    rw [show FZ = C Dd * RH.ThesisCh6.Algebraic.F0Z - C 22747610304954587 * RH.ThesisCh4.cpZ from rfl]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans RH.ThesisCh6.Algebraic.F0Z_natDegree.le
    · exact (natDegree_C_mul_le _ _).trans (RH.ThesisCh4.cpZ_natDegree.le.trans (by norm_num))
  have hFQ0 : FZ.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h
    have := congrArg leadingCoeff h
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc, leadingCoeff_zero] at this
    exact hlc this
  have hint : IsIntegral ℚ β := isAlgebraic_iff_isIntegral.1 ⟨_, hFQ0, hFQ⟩
  -- `γ = Dβ` is a root of `H`
  have hγ : aeval ((Dd : ℝ) * β) (HZ.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hcast]
    have := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval β) HZ_comp
    simp only [Polynomial.map_mul, Polynomial.map_comp, map_C, eval_mul, eval_C, eval_comp, Polynomial.map_X,
      eval_X] at this
    rw [hβ, mul_zero] at this
    simpa using this
  have hmin : HZ.map (Int.castRingHom ℚ) = minpoly ℚ ((Dd : ℝ) * β) :=
    minpoly.eq_of_irreducible_of_monic HZ_irreducible hγ (HZ_monic.map _)
  apply le_antisymm
  · -- `minpoly β` divides `FZ`
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ β hFQ) hFQ0).trans hFQdeg
  · -- `minpoly β (x/D)` vanishes at `γ`
    set m := minpoly ℚ β
    have hmpos : 0 < m.natDegree := minpoly.natDegree_pos hint
    have hlin : (C (1 / (Dd : ℚ)) * X).natDegree = 1 := natDegree_C_mul_X _ (one_div_ne_zero hD)
    let q : ℚ[X] := m.comp (C (1 / (Dd : ℚ)) * X)
    have hqdeg : q.natDegree = m.natDegree := by simp only [q]; rw [natDegree_comp, hlin, mul_one]
    have hq : aeval ((Dd : ℝ) * β) q = 0 := by
      simp only [q, aeval_comp, map_mul, aeval_C, aeval_X]
      rw [show (algebraMap ℚ ℝ) (1 / (Dd : ℚ)) * ((Dd : ℝ) * β) = β by
        have hDR : (Dd : ℝ) ≠ 0 := by norm_num [Dd]
        rw [map_div₀, map_one, map_intCast]; field_simp]
      exact minpoly.aeval ℚ β
    have hq0 : q ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hqdeg; omega
    have h1 := minpoly.dvd ℚ ((Dd : ℝ) * β) hq
    rw [← hmin] at h1
    have h2 := natDegree_le_of_dvd h1 hq0
    rw [HZ_monic.natDegree_map, HZ_natDegree, hqdeg] at h2
    exact h2

/-- **`α⁻¹` has degree exactly 16.** -/
theorem alpha_degree :
    ∃ β : ℝ, (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 ∧
      (minpoly ℚ β).natDegree = 16 := by
  obtain ⟨β, hroot, hlo, hhi⟩ := RH.ThesisCh6.Algebraic.alpha_is_root
  refine ⟨β, hlo, hhi, root_degree ?_⟩
  rw [FZ_eval, hroot, mul_zero]

end RH.ThesisCh6.DegreeAlpha
