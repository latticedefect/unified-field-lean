import Vendor.Whole.Dec31.SpinningTop.Parity

/-!
# The rank parity of the tree's own epoch curve, and what a bounce does to it

Tom, 2026-12-31: "Tree's own epoch curve: Extend the rule to y² = x(x−1)(x+u), additive at the primes of Q".

The epoch's curve of the Kasner parameter `u = P/Q` (`Q > 0`, coprime) is `L(u) : y² = x(x − 1)(x + u)` (`epochCurve`; `RH.PictureJoins.epoch_order_eq_rank`). The bounce is the tree's `bkl`: `P/Q ↦ (P − Q)/Q` inside an era, `P/Q ↦ Q/(P − Q)` at its
end (`bkl_epoch`).

**Proved.**
* **`epoch_model`**: in units of `Q` the epoch's curve is `y² = x(x − Q²)(x + PQ)`, the Frey curve of the sum `Q² + PQ = Q(P + Q)`, which is the twist by `Q` of the root's curve.
* **`epoch_node_P`**, **`epoch_node_sum`**: at an odd prime of `P` the node's sign is `(−1/p)`, at an odd prime of `P + Q` it is `+1`: Frobenius at the nodes of the epoch's curve does not see `Q` at all.
* **`epoch_cusp`**: at a prime of `Q` both roots `Q²` and `PQ` meet `0` and `p` divides `c₄` and `Δ`: the model is additive there. Where `p` divides `Q` an odd number of times the reduction is additive; where an even number of
  times the model is not minimal and the twist is unramified at `p`, so the node comes back, with the sign `((P Q/p^v)/p)`.
* **`inside_era_signs`**: inside an era (`Q` fixed) the local signs at the primes of `Q`, additive or not, cancel between the two epochs, and the product of the odd local signs before and after is
  `∏_{p∣P} (−1/p) · (−1)^{#{p ∣ P + Q}} · ∏_{p∣P−Q} (−(−1/p))`. Nothing in it depends on the residues of `P` or `Q`: only `(−1/p)` and the number of primes.
* **`era_change_signs`**: at the end of an era the same with the primes of `Q` and `P − Q` swapping roles: `∏_{p∣P} (−1/p) · (−1)^{#{p ∣ P + Q}} · ∏_{p∣Q} (−(−1/p)) q_p(P, Q) · ∏_{p∣P−Q} q_p(Q, P − Q)`.

**`EpochRootSign`**, a named statement: the sign of the functional equation of `L(L(P/Q), s)` is `−w₂E(P, Q) · epochSign P Q`, with `w_∞ = −1`; at an odd prime of `P` the local sign `−(−1/p)`; at an odd prime of `P + Q` the local sign `−1`
(a split node); at an odd prime of `Q`, `q_p = (−1/p)` if it divides `Q` an odd number of times (additive, potentially multiplicative) and `q_p = −((P Q/p^v)/p)` if an even number; and at `2` the number `w₂E(P, Q)` of the table
`w₂ECode`, which depends on `P, Q mod 32` and on the class of `Q` in `ℚ₂*/ℚ₂*²` (the parity of `v₂(Q)` and its odd part mod `8`), not on less. Deligne's factorisation, Rohrlich's local root numbers, PARI at `2`. **Checked
numerically, not in Lean**: each odd local sign and the global sign on all 4,405 coprime pairs with `|P| ≤ 60`, `Q ≤ 60`; the table on 5,160 pairs with `v₂` up to `10` and on 549 random pairs with `|P| < 50000`, `Q` up to `2¹¹ · 4000`.

* **`epoch_rank_parity`**: with it, `(−1)^rank L(P/Q) = −w₂E(P, Q) · epochSign P Q`.
* **`inside_era_parity`**, **`era_change_parity`**: what a bounce does to the rank parity of the epoch's curve.
* `schwarzschild_epoch_check`: at `u = 1`, `y² = x³ − x` of rank `0`, the formula gives `+1`.

**Not here.** The local factorisation in Lean.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW
open WeierstrassCurve

/-! ## 1. The model of the epoch's curve and its reduction -/

/-- **In units of `Q` the epoch's curve of `P/Q` is the Frey curve of `Q² + PQ`.** -/
theorem epoch_model {K : Type*} [Field K] (P : K) {Q : K} (hQ : Q ≠ 0) :
    (⟨Units.mk0 Q hQ, 0, 0, 0⟩ : VariableChange K) • freyAB (Q ^ 2) (P * Q) = epochCurve (P / Q) := by
  ext <;> simp [variableChange_def, epochCurve, RH.CMCorners.legendreCurve, freyAB] <;> field_simp <;> ring

section Reduction

variable {p : ℕ} {P Q : ℤ}

theorem not_dvd_sq (hp : p.Prime) {a : ℤ} (h : ¬ (p : ℤ) ∣ a) : ¬ (p : ℤ) ∣ a ^ 2 :=
  fun k => h ((Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_of_dvd_pow k)

/-- **At an odd prime of `P` the node's sign is `(−1/p)`.** -/
theorem epoch_node_P (hp : p.Prime) (hc : IsCoprime P Q) (hd : (p : ℤ) ∣ P) :
    nodeC p (Q ^ 2) (P * Q) = -Q ^ 2 ∧ jacobiSym (-Q ^ 2) p = jacobiSym (-1) p := by
  have hQ : ¬ (p : ℤ) ∣ Q := fun h => not_both hp hc hd h
  refine ⟨by simp [nodeC, not_dvd_sq hp hQ, dvd_mul_of_dvd_left hd], ?_⟩
  rw [show -Q ^ 2 = -1 * Q ^ 2 by ring, jacobiSym.mul_left, jacobiSym.sq_one' (coprime_pr hp hQ), mul_one]

/-- **At an odd prime of `P + Q` the node splits.** -/
theorem epoch_node_sum (hp : p.Prime) (hc : IsCoprime P Q) (hd : (p : ℤ) ∣ P + Q) :
    nodeC p (Q ^ 2) (P * Q) = Q ^ 2 ∧ jacobiSym (Q ^ 2) p = 1 := by
  have hQ : ¬ (p : ℤ) ∣ Q := fun h => not_both hp hc ((dvd_add_left h).1 hd) h
  have hP : ¬ (p : ℤ) ∣ P := fun h => not_both hp hc h ((dvd_add_right h).1 hd)
  have hPQ : ¬ (p : ℤ) ∣ P * Q := fun h => by
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
    · exact hP h
    · exact hQ h
  exact ⟨by simp [nodeC, not_dvd_sq hp hQ, hPQ], jacobiSym.sq_one' (coprime_pr hp hQ)⟩

/-- **At a prime of `Q` the model is additive**: both roots meet `0`, and `p` divides `c₄` and `Δ`. -/
theorem epoch_cusp (hd : (p : ℤ) ∣ Q) :
    (p : ℤ) ∣ Q ^ 2 ∧ (p : ℤ) ∣ P * Q ∧ (p : ℤ) ∣ (freyAB (Q ^ 2) (P * Q)).c₄ ∧ (p : ℤ) ∣ (freyAB (Q ^ 2) (P * Q)).Δ := by
  refine ⟨dvd_pow hd two_ne_zero, dvd_mul_of_dvd_right hd P, ?_, ?_⟩
  · rw [RH.FreyStitch.freyAB_c₄, show (Q ^ 2) ^ 2 + Q ^ 2 * (P * Q) + (P * Q) ^ 2 = Q * (Q ^ 3 + P * Q ^ 2 + P ^ 2 * Q) by ring]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  · rw [RH.FreyStitch.freyAB_Δ]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hd two_ne_zero) (P * Q)) (Q ^ 2 + P * Q)) two_ne_zero) 16

end Reduction

/-! ## 2. The local signs -/

/-- How many times `p` divides `Q`. -/
def qVal (p : ℕ) (Q : ℤ) : ℕ := Q.natAbs.factorization p

/-- The rest of `Q` after the factor `p^v`. -/
def qRest (p : ℕ) (Q : ℤ) : ℤ := Q / (p : ℤ) ^ qVal p Q

/-- The local sign at a prime of `Q`: `(−1/p)` if `p` divides `Q` an odd number of times (additive reduction), `−((P Q/p^v)/p)` if an even number (a node). -/
def qSign (p : ℕ) (P Q : ℤ) : ℤ := if Odd (qVal p Q) then jacobiSym (-1) p else -jacobiSym (P * qRest p Q) p

/-- The product of the odd local signs of the epoch's curve of `P/Q`. -/
def epochSign (P Q : ℤ) : ℤ :=
  (∏ p ∈ oddPrimes P.natAbs, -jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q

section Signs

variable {p : ℕ} {P Q : ℤ}

theorem pow_qVal_dvd (p : ℕ) (Q : ℤ) : (p : ℤ) ^ qVal p Q ∣ Q := by
  have := Nat.ordProj_dvd Q.natAbs p
  rw [← Int.natCast_dvd] at this
  exact_mod_cast this

theorem not_dvd_qRest (hp : p.Prime) (hQ : Q ≠ 0) : ¬ (p : ℤ) ∣ qRest p Q := by
  intro h
  have e : (p : ℤ) ^ qVal p Q * qRest p Q = Q := Int.mul_ediv_cancel' (pow_qVal_dvd p Q)
  have h2 : (p : ℤ) ^ (qVal p Q + 1) ∣ Q := by
    have h3 := mul_dvd_mul_left ((p : ℤ) ^ qVal p Q) h
    rwa [← pow_succ, e] at h3
  exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hQ) hp (by rw [← Int.natCast_dvd] ; exact_mod_cast h2)

/-- The local sign at a prime of `Q` is a sign. -/
theorem qSign_sq (hp : p.Prime) (hc : IsCoprime P Q) (hQ : Q ≠ 0) (hd : (p : ℤ) ∣ Q) : qSign p P Q * qSign p P Q = 1 := by
  have hP : ¬ (p : ℤ) ∣ P := fun h => not_both hp hc h hd
  unfold qSign
  split_ifs
  · rw [← sq, jacobiSym.sq_one (by simp)]
  · have h : ¬ (p : ℤ) ∣ P * qRest p Q := fun h => by
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
      · exact hP h
      · exact not_dvd_qRest hp hQ h
    rw [neg_mul_neg, ← sq, jacobiSym.sq_one (coprime_pr hp h)]

/-- Inside an era the local sign at a prime of `Q` does not change. -/
theorem qSign_inside (hd : (p : ℤ) ∣ Q) : qSign p (P - Q) Q = qSign p P Q := by
  unfold qSign
  split_ifs
  · rfl
  · congr 1
    refine jacobiSym.mod_left' (Int.ModEq.eq (Int.modEq_iff_dvd.2 ?_))
    rw [show P * qRest p Q - (P - Q) * qRest p Q = Q * qRest p Q by ring]
    exact dvd_mul_of_dvd_left hd _

theorem kept_sign (P : ℤ) : (∏ p ∈ oddPrimes P.natAbs, -jacobiSym (-1) p) * (∏ p ∈ oddPrimes P.natAbs, (-1 : ℤ)) = ∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p := by
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun p _ => by ring

end Signs

/-- **Inside an era the signs at the primes of `Q` cancel.** For coprime `P, Q` with `P, Q, P ± Q ≠ 0`, the odd local signs of the epochs `P/Q` and `(P − Q)/Q` multiply to
`∏_{p∣P} (−1/p) · (−1)^{#{p ∣ P + Q}} · ∏_{p∣P−Q} (−(−1/p))`, over odd primes. -/
theorem inside_era_signs {P Q : ℤ} (hc : IsCoprime P Q) (hQ : Q ≠ 0) :
    epochSign (P - Q) Q * epochSign P Q =
      (∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) * ∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (-1) p := by
  unfold epochSign
  rw [show P - Q + Q = P by ring]
  have hC : ∏ p ∈ oddPrimes Q.natAbs, qSign p (P - Q) Q = ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q :=
    Finset.prod_congr rfl fun p hp => qSign_inside (Int.natCast_dvd.2 (mem_oddPrimes.1 hp).2.1)
  have hC2 : (∏ p ∈ oddPrimes Q.natAbs, qSign p P Q) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => qSign_sq (mem_oddPrimes.1 hp).1 hc hQ (Int.natCast_dvd.2 (mem_oddPrimes.1 hp).2.1)
  have hAB := kept_sign P
  rw [hC]
  linear_combination ((∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) *
      (∏ p ∈ oddPrimes Q.natAbs, qSign p P Q) * (∏ p ∈ oddPrimes Q.natAbs, qSign p P Q)) * hAB +
    ((∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) * ∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * hC2

/-- **At the end of an era** the odd local signs of `P/Q` and `Q/(P − Q)` multiply to
`∏_{p∣P} (−1/p) · (−1)^{#{p ∣ P + Q}} · ∏_{p∣Q} (−(−1/p)) q_p(P, Q) · ∏_{p∣P−Q} q_p(Q, P − Q)`. -/
theorem era_change_signs (P Q : ℤ) :
    epochSign Q (P - Q) * epochSign P Q =
      (∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) *
        (∏ p ∈ oddPrimes Q.natAbs, -jacobiSym (-1) p * qSign p P Q) * ∏ p ∈ oddPrimes (P - Q).natAbs, qSign p Q (P - Q) := by
  unfold epochSign
  rw [show Q + (P - Q) = P by ring, Finset.prod_mul_distrib (s := oddPrimes Q.natAbs)]
  have hAB := kept_sign P
  linear_combination ((∏ p ∈ oddPrimes Q.natAbs, -jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P - Q).natAbs, qSign p Q (P - Q)) *
      (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q) * hAB

/-! ## 3. The rank parity -/

theorem epoch_elliptic {P Q : ℤ} (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) : (epochCurve ((P : ℚ) / Q)).IsElliptic := by
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ
  refine RH.PictureJoins.epoch_isElliptic (div_ne_zero (by exact_mod_cast hP) hQ') fun h => h1 ?_
  rw [div_eq_iff hQ'] at h
  exact_mod_cast (by linarith : (P : ℚ) + Q = 0)

/-- PARI's local root numbers at `2` of the epoch's curve of `P/Q`, as the digits in base `3` of one number: the digit at the place
`8 (32 (P mod 32) + (Q mod 32)) + twoClass Q` is `1` for `+1`, `2` for `−1`, and `0` for classes that do not occur. -/
def w₂ECode : ℕ :=
  3129067826093549707597216412330225489591937712124817533510937695302030894828322794485379524373010523885529319502114338046127969560896339638153075042945364621564734956654640000687101869510143040511221400491954467227372932226118864657665356737468798235246156405320844731312531439635254534889662507904667009360446957456849581502853444441380064350080518718244115084800098359581352132837003318982761443530836810979373833704536406078495432367135296008001718127340138775607489658707282967162523331015980862794525350406161280905490233303866558563658418751386455892385214809317705895590102002921834088137455978297875988623785483339599726388596240802872623891510473951924477544182587906164103375939049345530906922279370956810464167522625536877356776257929827532091655993560307752140487381833942557987735613919117017578595440157414149964394932439814960319218291407654169392451053938762274837190395135566831515589421920605678313862463392499197973576532798397829015003699985376501097861885850662854878123002397313378482905019418509867390691712508544983774764848268882219043938279379840256490812334080517020546365533338771376271144426480649425478714480768090787095031165864585723027910364879348696501874577240873263489267059346557880741194553207070041012631112818214637318786679748929084953257135116264361261256785198933200636044125372642124777207498872184626550513765306262488340799002505206620851811804317509622309539582597691665906594547019708374209875009480948976596465803003734198295413264311382496063125788640470404680351304547593870913568690413619315289452377787921513001461651056833014999003836730702738627642464972472869520155321327707651586944313894987023656412903469441813234831519732258307937047194874320645442336289875395268709597589731151475495703202962872189890269939623439459385597348169864292181196705914162794659336835776225879335942657824718528487372631391483137554997722120314400167129186064642196579688364928741704005345501082390172426071069544724621289853322793306937180658041246080991033854340128337826458270040336329544775599863221160727703952244953618151330076004376943951520740434720466732843071133357210150721937370906901138085324169318569714143251916234545002635513072018421402004684519202320918068706694404046332851597074144429102440438096221899751402692132623693776182535359559942918268605704018967231058059621487454535926128801377663349836722233260101248616391655086383314896675506951717808671629950953641383896813834187375316654200532744114663677610817567892647566493542492845586506427463880176171148636942186758551374123068566923730643338452122951101623356548056865324899536505544488496592957731804353284476148491299598843226286987627978239561559895652870652918808015380452211203452514025214787720502192901554516454103501771157789592645950976036686888929516655971999370386535333919605733271237434804264392500804435757989851821364458189965138547028752170083276405680329369435060784230582174055589042459731339680879090947008597095398126646474310039289522134000561363994829600237459024857722807364044005942893491926554578471694816549666904449362897061969496807784376393619930292598122479121443546916562836779947033850941199020684871364296777759059711813490499707713864431554231743434407951539340658308761728942551351049403056294545351144619921145749575865678737416687082730272348833036686999386648123170210747674512311575419539294528467233168658231360049207424662220573990703055682024117966263290653107678866894350467738305667375006341855153332393785668825391998890546618230591514434328680395561631920494067829987154497761200524571620254455193412416587473348735832641637115295182054778954829611031581639095631058343377410807497831790124168282381778164586420196223899932739085332340228231324861203864080553119161106967761002426443263968599488023329665489439090870958013845138009522958176704892232074562945396424266721799333189319590052720292168621592035130312642538501123469158645591666198560

/-- The class of `Q` in `ℚ₂*/ℚ₂*²` that matters: the parity of `v₂(Q)` and the odd part of `Q` mod `8`. -/
def twoClass (Q : ℤ) : ℕ := (Q.natAbs.factorization 2 % 2) * 4 + (Q.natAbs / 2 ^ Q.natAbs.factorization 2 % 8 - 1) / 2

/-- The factor at `2` of the epoch's curve. -/
def w₂E (P Q : ℤ) : ℤ :=
  match w₂ECode / 3 ^ (((P % 32).toNat * 32 + (Q % 32).toNat) * 8 + twoClass Q) % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- **The local signs of the tree's epoch curve**, a named statement (see the module docstring). -/
def EpochRootSign : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → ∀ (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0),
    haveI := epoch_elliptic hP hQ.ne' h1
    ∀ Λ : ℂ → ℂ, IsCompletion (epochCurve ((P : ℚ) / Q)) (RH.DensityFunctional.curveL (epochCurve ((P : ℚ) / Q))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) → w = ((-(w₂E P Q) * epochSign P Q : ℤ) : ℂ)

/-- **The rank parity of the tree's epoch curve.** -/
theorem epoch_rank_parity (hE : EpochRootSign) {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) :
    (-1 : ℤ) ^ Module.finrank ℤ (epochCurve ((P : ℚ) / Q)).toAffine.Point = -(w₂E P Q) * epochSign P Q := by
  haveI := epoch_elliptic hP hQ.ne' h1
  obtain ⟨Λ, hΛ, w, -, hfe, hw⟩ := RH.DensityFunctional.exists_sign (epochCurve ((P : ℚ) / Q))
  have h := hE P Q hc hQ hP h1 Λ hΛ w hfe
  rw [hw] at h
  exact_mod_cast h

/-- **The bounce is the tree's `bkl`**: for `0 < Q < P`, `bkl (P/Q)` is `(P − Q)/Q` inside an era and `Q/(P − Q)` at its end. -/
theorem bkl_epoch {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) :
    RH.BilliardBound.bkl ((P : ℝ) / Q) = if 2 * Q ≤ P then ((P - Q : ℤ) : ℝ) / Q else (Q : ℝ) / ((P - Q : ℤ) : ℝ) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPQ' : (0 : ℝ) < ((P - Q : ℤ) : ℝ) := by push_cast; exact sub_pos.2 (by exact_mod_cast hPQ)
  by_cases h : 2 * Q ≤ P
  · rw [if_pos h, RH.BilliardBound.bkl_of_two_le ((le_div_iff₀ hQ').2 (by exact_mod_cast h))]
    push_cast; field_simp
  · rw [if_neg h, RH.BilliardBound.bkl_of_lt_two ((div_lt_iff₀ hQ').2 (by exact_mod_cast not_le.1 h))]
    push_cast at hPQ' ⊢
    rw [show (P : ℝ) / Q - 1 = (P - Q) / Q by field_simp, inv_div]

/-- **A bounce inside an era changes the rank parity of the epoch's curve** by `w₂E(P − Q, Q) w₂E(P, Q) · ∏_{p∣P} (−1/p) · (−1)^{#{p ∣ P + Q}} · ∏_{p∣P−Q} (−(−1/p))`. -/
theorem inside_era_parity (hE : EpochRootSign) {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (h2 : P - Q ≠ 0) :
    (-1 : ℤ) ^ (Module.finrank ℤ (epochCurve (((P - Q : ℤ) : ℚ) / Q)).toAffine.Point + Module.finrank ℤ (epochCurve ((P : ℚ) / Q)).toAffine.Point) =
      w₂E (P - Q) Q * w₂E P Q * ((∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) *
        ∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (-1) p) := by
  have hc' : IsCoprime (P - Q) Q := by have := hc.add_mul_left_left (-1); rwa [mul_neg_one, ← sub_eq_add_neg] at this
  rw [pow_add, epoch_rank_parity hE hc' hQ h2 (by rw [sub_add_cancel]; exact hP), epoch_rank_parity hE hc hQ hP h1, ← inside_era_signs hc hQ.ne']
  ring

/-- **A bounce at the end of an era** changes the rank parity of the epoch's curve by `w₂E(Q, P − Q) w₂E(P, Q)` times the signs of `era_change_signs`. -/
theorem era_change_parity (hE : EpochRootSign) {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hPQ : Q < P) :
    (-1 : ℤ) ^ (Module.finrank ℤ (epochCurve ((Q : ℚ) / ((P - Q : ℤ) : ℚ))).toAffine.Point + Module.finrank ℤ (epochCurve ((P : ℚ) / Q)).toAffine.Point) =
      w₂E Q (P - Q) * w₂E P Q * ((∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) *
        (∏ p ∈ oddPrimes Q.natAbs, -jacobiSym (-1) p * qSign p P Q) * ∏ p ∈ oddPrimes (P - Q).natAbs, qSign p Q (P - Q)) := by
  have hc' : IsCoprime Q (P - Q) := by have := hc.symm.add_mul_left_right (-1); rwa [mul_neg_one, ← sub_eq_add_neg] at this
  have hP : P ≠ 0 := by omega
  rw [pow_add, epoch_rank_parity hE hc' (by omega) hQ.ne' (by omega), epoch_rank_parity hE hc hQ hP (by omega), ← era_change_signs]
  ring

set_option exponentiation.threshold 4096 in
/-- **A check where the rank is known.** At the Schwarzschild epoch `u = 1`, `y² = x³ − x` of rank `0`, the named formula gives `+1`. -/
theorem schwarzschild_epoch_check : -(w₂E 1 1) * epochSign 1 1 = (-1) ^ Module.finrank ℤ (epochCurve (((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ))).toAffine.Point := by
  have e : epochCurve (((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) = RH.CongruentNumber.cn 1 := by
    rw [show (((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) = 1 by norm_num]; exact RH.PictureJoins.schwarzschild_epoch_eq_cn_one.1
  rw [e, RH.CongruentNumber.finrank_cn_one]
  have o1 : oddPrimes (1 : ℤ).natAbs = ∅ := by simp [oddPrimes]
  have o2 : oddPrimes ((1 : ℤ) + 1).natAbs = ∅ := by
    rw [show ((1 : ℤ) + 1).natAbs = 2 by rfl, oddPrimes, Nat.Prime.primeFactors Nat.prime_two]; rfl
  have t : twoClass 1 = 0 := by simp [twoClass]
  have w : w₂E 1 1 = -1 := by unfold w₂E; rw [t]; decide
  rw [epochSign, o1, o2, Finset.prod_empty, Finset.prod_empty, w]
  norm_num

end RH.SpinningTop
