import Vendor.Dec13.PhaseIndependence
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch
import Vendor.Whole.Dec24.InversionPath.ArithJoin
import Vendor.Whole.Dec14.AbcRow.AbcWire
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec20.BsdRank.RankEquality
import Vendor.Whole.Dec19.MordellWeil.AbcStatementQualitativeNaturalAbc
import Vendor.Whole.Dec19.MordellWeil.HaffineLogLogHdisc
import Vendor.Whole.Dec25.AlpogeP05Bridge.LogMax

/-!
# FourRows: Schanuel, Beal, abc and BSD joined

Four joins between rows of the tree that did not import each other (Tom: "can we look at the beal, schenul, abc and the
BSD work and serach over all the existing lean for connections", "Write joins 1–4").

* **Schanuel at the root.** OpenAI's four transcendence statements were four separate hypotheses
  (`RH.PhaseIndependence.OAISchanuel`, `OAILogIndependence`, `OAIEPi`, `OAIPiPrimeLogs`). Schanuel gives the other
  three: the logarithm statement by Schanuel's bound on each finite piece of the family
  (`algebraicIndependent_of_le_trdeg_vendored`) and Mathlib's `AlgebraicIndependent.extendScalars` from `ℚ` to `ℚ̄`
  (`logIndependence_of_schanuel`); `e, π` as a subfamily of `log φ, e, φ^e, π` (`ePi_of_schanuel`); `π` and the prime
  logarithms through `piPrimeLogs_of_logIndependence`. Through `RH.InversionPath.frey_angles_of_logIndependence` the
  Frobenius angles of one Frey curve are algebraically independent with `π` under Schanuel (`frey_angles_of_schanuel`).
* **Beal on Fermat–Catalan.** By OpenAI's Beal (`OAI.NumberTheory.Beal.conjecture`) a coprime solution of
  `x^p + y^q = z^r` with `1/p + 1/q + 1/r < 1` has exactly one exponent equal to `2`; by OpenAI's abc
  (`RH.AbcRow.fermat_catalan`) there are finitely many (`fermat_catalan_beal`).
* **Fermat on a BSD curve.** On `y² = x³ − 432`, `(36 + y)³ + (36 − y)³ = (6x)³`, so Fermat for cubes (from Beal,
  `RH.BealBridge.fermatLastTheorem`) leaves the points `(12, ±36)` (`fermatCubic_point`); the group is finite
  (`fermatCubic_finite`), `RH.MordellWeil.rank 0 (-432) = 0` (`rank_fermatCubic`), the canonical height vanishes on
  every point with no hypothesis (`canon_fermatCubic`), and under `WeakBSD` the `L`-function has order `0` at `1`
  (`order_fermatCubic`).
* **abc → Szpiro → Lang → BSD's heights.** The tree's `RH.MordellWeil.canon` is Alpöge's `filterLimUnder` on the same
  `ShortWeierstrassPoint A B`. His abc input is proved here from OpenAI's (`qualitativeNaturalAbc`). His implications
  abc ⇒ Szpiro, abc ⇒ Hall, Szpiro ⇒ Lang and Szpiro with a Hall–Lang bound ⇒ the count of integral points are his
  project-10 proofs, ported (`oneBound_152`, `oneBoundAddPos`, `hpropHdetHsubDepth`, `rangeFilter_36`; Tom: "Port all 48").
  With no hypothesis: Szpiro and Hall (`szpiro_of_abc`, `hall_of_abc`, `szpiro_minimal_of_abc`), Lang's bound
  `c log H(E) ≤ canon P` and its form with `log |Δ|` (`lang_of_abc`, `lang_discr_of_abc`), one bound for the order and
  for the number of torsion points of every curve (`torsion_order_bounded`, `torsion_card_bounded`), and under `WeakBSD`
  `L(E, 1) = 0` exactly when some point has `canon P ≥ c log H(E)` (`order_pos_iff_canon_ge`). With his Hall–Lang bound
  `LogMaxCondition_2`, proved in his project 05 from abc over number fields (`RH.AlpogeP05Bridge.logMaxCondition_2`,
  `Ports/AlpogeP05`): at most `C^(1 + rank)` integral points (`integralPoints_le_of_abc`), and under `WeakBSD` at most
  `C^(1 + r)` with `r` the order of `L(E, s)` at `1` (`integralPoints_le_order`).
-/

set_option autoImplicit false

namespace RH.FourRows

/-! ## 1. Schanuel at the root of OpenAI's transcendence statements -/

section Schanuel

open RH.PhaseIndependence RH.FreyStitch

/-- **Schanuel gives OpenAI's logarithm statement.** Rationally independent logarithms of algebraic numbers are
algebraically independent over `ℚ̄`. On each finite piece `z` of the family, Schanuel bounds the transcendence degree of
`ℚ(z, e^z)` below by its size, and `e^z` is algebraic, so `z` is algebraically independent over `ℚ`; an algebraic
extension of the base keeps it so. -/
theorem logIndependence_of_schanuel (hS : OAISchanuel) : OAILogIndependence.{0} := by
  intro ι ℓ hexp hlin
  have hQ : AlgebraicIndependent ℚ ℓ := by
    refine algebraicIndependent_of_finite_type fun s hs => ?_
    have := hs.fintype
    let e := (Fintype.equivFin s).symm
    let z : Fin (Fintype.card s) → ℂ := fun j => ℓ (e j)
    have hz : LinearIndependent ℚ z :=
      (hlin.comp ((↑) : s → ι) Subtype.val_injective).comp e e.injective
    have hai : AlgebraicIndependent ℚ z := by
      refine algebraicIndependent_of_le_trdeg_vendored (Set.range z ∪ Set.range (Complex.exp ∘ z)) z
        (fun j => IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)) ?_ (hS _ z hz)
      rintro t (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl (Algebra.subset_adjoin ⟨j, rfl⟩)
      · exact Or.inr ((mem_algebraicClosure_iff ..).mp (hexp (e j)))
    exact (algebraicIndependent_equiv e (f := fun i : s => ℓ i)).mp hai
  have : Algebra.IsAlgebraic ℚ ↥(algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  exact hQ.extendScalars _

/-- **Schanuel gives OpenAI's `e, π` statement**: `e` and `π` are the second and fourth of the four numbers
`log φ, e, φ^e, π` that Schanuel makes algebraically independent (`phi_rpow_e_of_schanuel_vendored`). -/
theorem ePi_of_schanuel (hS : OAISchanuel) : OAIEPi := by
  have h := (phi_rpow_e_of_schanuel_vendored hS).comp ![(1 : Fin 4), 3] (by decide)
  unfold OAIEPi
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- **Schanuel gives OpenAI's statement on `π` and the prime logarithms**, through the logarithm statement. -/
theorem piPrimeLogs_of_schanuel (hS : OAISchanuel) : OAIPiPrimeLogs :=
  piPrimeLogs_of_logIndependence (logIndependence_of_schanuel hS)

/-- **One transcendence input.** Schanuel gives the other three of OpenAI's statements. -/
theorem schanuel_root (hS : OAISchanuel) : OAILogIndependence.{0} ∧ OAIEPi ∧ OAIPiPrimeLogs :=
  ⟨logIndependence_of_schanuel hS, ePi_of_schanuel hS, piPrimeLogs_of_schanuel hS⟩

/-- Under Schanuel, `e`, `π` and `e + π` are transcendental. -/
theorem transcendental_e_add_pi_of_schanuel (hS : OAISchanuel) :
    Transcendental ℚ (Real.exp 1) ∧ Transcendental ℚ Real.pi ∧ Transcendental ℚ (Real.exp 1 + Real.pi) :=
  transcendental_e_add_pi_of_ePi_vendored (ePi_of_schanuel hS)

/-- **Schanuel on one Frey curve.** For distinct primes `pⱼ` at which the Frey curve of `A`, `B` is elliptic and
`pⱼ ∤ a_{pⱼ}`, the Hecke angles of the traces and `π` are algebraically independent over `ℚ`. -/
theorem frey_angles_of_schanuel (hS : OAISchanuel) {ι : Type} [Fintype ι] (A B : ℤ) (p : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (hE : ∀ j, (freyAB (A : ZMod (p j)) (B : ZMod (p j))).IsElliptic)
    (hord : ∀ j, ¬ ((p j : ℤ) ∣ (freyAB A B).apOfModel (p j))) :
    AlgebraicIndependent ℚ (fun o : Option ι =>
      Option.elim o Real.pi (fun j => heckeAngle ((freyAB A B).apOfModel (p j)) (p j))) :=
  RH.InversionPath.frey_angles_of_logIndependence (logIndependence_of_schanuel hS) A B p hp hinj hE hord

end Schanuel

/-! ## 2. Beal on Fermat–Catalan -/

section FermatCatalan

/-- **Beal on Fermat–Catalan.** A coprime solution of `x^p + y^q = z^r` with `1/p + 1/q + 1/r < 1` has an exponent
equal to `2`: every exponent is at least `2` (an exponent `1` makes the sum at least `1`), and if all were at least `3`
Beal would give a prime dividing `x` and `y`. -/
theorem fermat_catalan_exponent_two {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hxy : Nat.Coprime x y) (hμ : (1 / p + 1 / q + 1 / r : ℝ) < 1) (h : x ^ p + y ^ q = z ^ r) :
    p = 2 ∨ q = 2 ∨ r = 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨hp2, hq2, hr2⟩ := hne
  have h0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / n := fun n => by positivity
  have three_le : ∀ n : ℕ, 0 < n → n ≠ 2 → (1 / n : ℝ) < 1 → 3 ≤ n := by
    intro n hn h2 h1
    by_contra hlt
    have : n = 1 := by omega
    subst this
    norm_num at h1
  have hp3 := three_le p hp hp2 (by linarith [h0 q, h0 r])
  have hq3 := three_le q hq hq2 (by linarith [h0 p, h0 r])
  have hr3 := three_le r hr hr2 (by linarith [h0 p, h0 q])
  have hz : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · rw [zero_pow hr.ne'] at h
      have : 0 < x ^ p := pow_pos hx p
      omega
    · exact hz
  obtain ⟨P, hP, hPx, hPy, -⟩ := OAI.NumberTheory.Beal.conjecture x y z p q r hx hy hz hp3 hq3 hr3 h
  have h1 : P ∣ 1 := hxy ▸ Nat.dvd_gcd hPx hPy
  exact hP.one_lt.ne' (Nat.dvd_one.mp h1)

/-- With `1/p + 1/q + 1/r < 1`, at most one exponent is `2`: two make the sum at least `1`. -/
theorem fermat_catalan_at_most_one_two {p q r : ℕ} (hμ : (1 / p + 1 / q + 1 / r : ℝ) < 1) :
    ¬ (p = 2 ∧ q = 2) ∧ ¬ (p = 2 ∧ r = 2) ∧ ¬ (q = 2 ∧ r = 2) := by
  have h0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / n := fun n => by positivity
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩ <;> push_cast at hμ
  · linarith [h0 r]
  · linarith [h0 q]
  · linarith [h0 p]

/-- **Fermat–Catalan with Beal and abc.** The triples `(x^p, y^q, z^r)` of coprime solutions with
`1/p + 1/q + 1/r < 1` are finitely many (abc, `RH.AbcRow.fermat_catalan`), and every solution has exactly one exponent
equal to `2` (Beal). -/
theorem fermat_catalan_beal :
    {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ Nat.Coprime x y ∧
      (1 / p + 1 / q + 1 / r : ℝ) < 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite ∧
    ∀ x y z p q r : ℕ, 0 < x → 0 < y → 0 < p → 0 < q → 0 < r → Nat.Coprime x y →
      (1 / p + 1 / q + 1 / r : ℝ) < 1 → x ^ p + y ^ q = z ^ r →
      (p = 2 ∨ q = 2 ∨ r = 2) ∧ ¬ (p = 2 ∧ q = 2) ∧ ¬ (p = 2 ∧ r = 2) ∧ ¬ (q = 2 ∧ r = 2) :=
  ⟨RH.AbcRow.fermat_catalan, fun _ _ _ _ _ _ hx hy hp hq hr hxy hμ h =>
    ⟨fermat_catalan_exponent_two hx hy hp hq hr hxy hμ h, fermat_catalan_at_most_one_two hμ⟩⟩

end FermatCatalan

/-! ## 3. Fermat for cubes on the BSD curve `y² = x³ − 432` -/

section FermatCubic

open Alpoge.Corollaries RH.MordellWeil RH.BsdRank WeierstrassCurve

/-- **Fermat's cubic is a BSD curve.** A rational solution of `y² = x³ − 432` is `(12, ±36)`: the triple
`(36 + y, 36 − y, 6x)` solves `X³ + Y³ = Z³`, and Fermat for cubes, from OpenAI's Beal, makes one of its entries zero. -/
theorem fermatCubic_point {x y : ℚ} (h : y ^ 2 = x ^ 3 - 432) : x = 12 ∧ (y = 36 ∨ y = -36) := by
  have hF := fermatLastTheoremFor_iff_rat.mp (RH.BealBridge.fermatLastTheorem 3 le_rfl)
  have key : (36 + y) ^ 3 + (36 - y) ^ 3 = (6 * x) ^ 3 := by linear_combination 216 * h
  by_cases h1 : 36 + y = 0
  · have hy : y = -36 := by linarith
    subst hy
    have hx : (x - 12) * (x ^ 2 + 12 * x + 144) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · exact ⟨by linarith, Or.inr rfl⟩
    · nlinarith [sq_nonneg (x + 6)]
  by_cases h2 : 36 - y = 0
  · have hy : y = 36 := by linarith
    subst hy
    have hx : (x - 12) * (x ^ 2 + 12 * x + 144) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · exact ⟨by linarith, Or.inl rfl⟩
    · nlinarith [sq_nonneg (x + 6)]
  by_cases h3 : 6 * x = 0
  · have hx : x = 0 := by linarith
    subst hx
    nlinarith [sq_nonneg y]
  exact absurd key (hF _ _ _ h1 h2 h3)

/-- The affine equation of `E_{0,−432}`. -/
theorem fermatCubic_equation {x y : ℚ} (h : (shortWeierstrass 0 (-432)).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 432 := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp [shortWeierstrass] at h1
  linear_combination h1

/-- `E_{0,−432}` is nonsingular. -/
theorem negCubicDiscr_fermatCubic : negCubicDiscr 0 (-432) ≠ 0 := by
  norm_num [negCubicDiscr]

/-- **`E_{0,−432}(ℚ)` is finite**: its points are `O` and `(12, ±36)`. -/
theorem fermatCubic_finite : Finite (ShortWeierstrassPoint 0 (-432)) := by
  classical
  let f : ShortWeierstrassPoint 0 (-432) → Option Bool := fun P =>
    match P with
    | .zero => none
    | .some _ y _ => some (decide (y = 36))
  refine Finite.of_injective f ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hf
  · rfl
  · simp [f] at hf
  · simp [f] at hf
  · obtain ⟨hx, hy⟩ := fermatCubic_point (fermatCubic_equation h)
    obtain ⟨hx', hy'⟩ := fermatCubic_point (fermatCubic_equation h')
    have hyy : y = y' := by
      simp only [f, Option.some.injEq, decide_eq_decide] at hf
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> first | rfl | norm_num at hf
    subst hx hx' hyy
    rfl

/-- **The Fermat cubic has rank `0`**, from Fermat for cubes. -/
theorem rank_fermatCubic : rank 0 (-432) = 0 := by
  have := fermatCubic_finite
  rw [rank_eq_zero_iff_forall_canon_eq_zero negCubicDiscr_fermatCubic]
  intro P
  rw [canon_eq_zero_iff negCubicDiscr_fermatCubic]
  exact isOfFinAddOrder_of_finite P

/-- With no hypothesis, the canonical height vanishes on every rational point of `y² = x³ − 432`. -/
theorem canon_fermatCubic (P : ShortWeierstrassPoint 0 (-432)) : canon P = 0 :=
  (rank_eq_zero_iff_forall_canon_eq_zero negCubicDiscr_fermatCubic).mp rank_fermatCubic P

/-- **BSD at the Fermat cubic.** Under `WeakBSD` every meromorphic continuation of the `L`-series of `y² = x³ − 432` has
order `0` at `1`: Fermat for cubes is the rank side of `L(E, 1) ≠ 0`. -/
theorem order_fermatCubic (h : WeakBSD (shortWeierstrass 0 (-432)).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass 0 (-432)) L) : meromorphicOrderAt L 1 = 0 := by
  rw [order_eq_rank h hL, rank_fermatCubic]
  rfl

end FermatCubic

/-! ## 4. abc → Szpiro → Lang → BSD's heights, Alpöge's implications proved

His project-10 proofs, ported (`Vendor/Whole/Dec19/MordellWeil/`, Fifth pass of
`intake/raw/plans_2026-12-19/mordell_weil/NOTES.md`): `oneBound_152` (abc ⇒ Szpiro), `oneBoundAddPos` (abc ⇒ Hall),
`oneBound_96`, `hpropHdetHsubDepth` (Szpiro ⇒ Lang), `rangeFilter_36` (integral points). Tom: "Port all 48", "Port both
pairs, one build at a time, then drop FourRows' Alpöge hypotheses". -/

section Szpiro

open Alpoge.Corollaries Alpoge.AbcStatement RH.MordellWeil RH.BsdRank WeierstrassCurve

/-- **Alpöge's qualitative abc holds**, from OpenAI's abc (`RH.AbcRow.naturalInequalityAt_exists`). This is the input
of his corollaries in project 10. -/
theorem qualitativeNaturalAbc : QualitativeNaturalAbc :=
  fun _ hε => RH.AbcRow.naturalInequalityAt_exists hε

/-- **Szpiro**, from OpenAI's abc and Alpöge's proof (`oneBound_152`): for every `δ > 0`,
`max(|x|³, y², |x³ − y²|) ≤ C N^{6+δ}` on scaling-minimal pairs, `N` the conductor-type radical
`natAbsPrimeFactors x (x³ − y²)`. -/
theorem szpiro_of_abc : PrimeConditionMaxCondition_2 :=
  oneBound_152 qualitativeNaturalAbc

/-- **Hall's conjecture**, from OpenAI's abc and Alpöge's proof (`oneBoundAddPos`): `|x| ≤ C |x³ − y²|^{2+δ}` when
`x³ ≠ y²`. -/
theorem hall_of_abc : CorollariesCondition_502 :=
  oneBoundAddPos qualitativeNaturalAbc

/-- **Szpiro for every globally minimal curve over `ℤ`**, from OpenAI's abc and Alpöge's proof (`oneBound_96`). -/
theorem szpiro_minimal_of_abc : WeierstrassCurveIsGloballyMinimal_3 :=
  oneBound_96 qualitativeNaturalAbc

/-- **Lang's lower bound on the tree's canonical height**, from OpenAI's abc and Alpöge's proofs (`hpropHdetHsubDepth`):
a point of infinite order on a scaling-minimal `y² = x³ + Ax + B` has `canon P ≥ c log H(E)`, `H(E) = max(|A|³, B², 2)`,
one `c` for every curve. -/
theorem lang_of_abc :
    ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ canon P :=
  hpropHdetHsubDepth szpiro_of_abc

/-- **Lang with the discriminant**: `canon P ≥ c log |Δ|` off torsion, one `c` for every scaling-minimal curve. -/
theorem lang_discr_of_abc : PrimeConditionIsOfFinAddOrder_9 :=
  corollariesInProof_527 szpiro_of_abc

/-- **One bound for the order of every torsion point of every curve** `y² = x³ + Ax + B` over `ℚ`, from OpenAI's abc
and Alpöge's proof (`hpropHdetHsubDepth_2`). -/
theorem torsion_order_bounded : IsOfFinAddOrderAddOrderOfCondition_2 :=
  hpropHdetHsubDepth_2 szpiro_of_abc

/-- **One bound for the number of torsion points of every curve**, from OpenAI's abc and Alpöge's proof
(`rangeFilter_35`). -/
theorem torsion_card_bounded : IsOfFinAddOrderCardCondition_2 :=
  rangeFilter_35 szpiro_of_abc

/-- The logarithmic height of the curve is positive. -/
theorem logCurveHeight_pos (A B : ℤ) : 0 < logCurveHeight A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

/-- **BSD with Lang.** Under `WeakBSD`, the `L`-series of a scaling-minimal `y² = x³ + Ax + B` vanishes at `1` exactly
when some rational point has canonical height at least `c log H(E)`, with one `c` for every curve. -/
theorem order_pos_iff_canon_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      WeakBSD (shortWeierstrass A B).toAffine → ∀ {L : ℂ → ℂ}, HasMeromorphicContinuation (shortWeierstrass A B) L →
      (0 < meromorphicOrderAt L 1 ↔ ∃ P : ShortWeierstrassPoint A B, c * logCurveHeight A B ≤ canon P) := by
  obtain ⟨c, hc, hLang⟩ := lang_of_abc
  refine ⟨c, hc, fun A B hd hm hB L hL => ?_⟩
  rw [order_pos_iff_exists_canon_pos hd hB hL]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, hLang A B hd hm P fun ht => hP.ne' ((canon_eq_zero_iff hd P).2 ht)⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, lt_of_lt_of_le (mul_pos hc (logCurveHeight_pos A B)) hP⟩

/-- **Integral points and the rank**, from OpenAI's abc and Alpöge's proof (`rangeFilter_36`), with his Hall–Lang bound
`LogMaxCondition_2` (his project 05 from `UniformImpl`, `RH.AlpogeP05Bridge.logMaxCondition_2`): a scaling-minimal
`y² = x³ + Ax + B` has at most `C^(1 + rank)` integral points, one `C` for every curve. The subgroup is the whole group,
finitely generated by the tree's Mordell–Weil theorem. -/
theorem integralPoints_le_of_abc :
    ∃ C : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsIntegralPoint P) → s.card ≤ C ^ (1 + rank A B) := by
  obtain ⟨C, hC⟩ := rangeFilter_36 szpiro_of_abc RH.AlpogeP05Bridge.logMaxCondition_2
  refine ⟨C, fun A B hd hm s hs => ?_⟩
  have h := hC A B hd hm ⊤ (fg_shortWeierstrass hd).out s fun P hP => ⟨AddSubgroup.mem_top P, hs P hP⟩
  have hr : Module.finrank ℤ (⊤ : AddSubgroup (ShortWeierstrassPoint A B)) = rank A B :=
    LinearEquiv.finrank_eq AddSubgroup.topEquiv.toIntLinearEquiv
  rwa [hr] at h

/-- **Integral points and the order of `L(E, s)` at `1`.** Under `WeakBSD`, with Alpöge's proofs and his Hall–Lang
bound: the number of integral points of a scaling-minimal `y² = x³ + Ax + B` is at most `C^(1 + r)`, `r` the order at
`1`. -/
theorem integralPoints_le_order :
    ∃ C : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      WeakBSD (shortWeierstrass A B).toAffine → ∀ {L : ℂ → ℂ}, HasMeromorphicContinuation (shortWeierstrass A B) L →
      ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsIntegralPoint P) →
        ∃ r : ℕ, meromorphicOrderAt L 1 = (r : ℤ) ∧ s.card ≤ C ^ (1 + r) := by
  obtain ⟨C, hC⟩ := integralPoints_le_of_abc
  exact ⟨C, fun A B hd hm hB L hL s hs => ⟨rank A B, order_eq_rank hB hL, hC A B hd hm s hs⟩⟩

end Szpiro

/-! ## The four rows -/

open RH.PhaseIndependence Alpoge.AbcStatement in
/-- **The four rows, joined.** Schanuel gives OpenAI's other three transcendence statements; Beal and abc together
leave finitely many Fermat–Catalan triples, each with exactly one square; Fermat for cubes gives the rank of the BSD curve
`y² = x³ − 432`; and abc gives Alpöge's qualitative abc, the input of his chain to Szpiro and Lang. -/
theorem four_rows :
    (OAISchanuel → OAILogIndependence.{0} ∧ OAIEPi ∧ OAIPiPrimeLogs) ∧
    (∀ x y z p q r : ℕ, 0 < x → 0 < y → 0 < p → 0 < q → 0 < r → Nat.Coprime x y →
      (1 / p + 1 / q + 1 / r : ℝ) < 1 → x ^ p + y ^ q = z ^ r → p = 2 ∨ q = 2 ∨ r = 2) ∧
    RH.MordellWeil.rank 0 (-432) = 0 ∧
    QualitativeNaturalAbc :=
  ⟨schanuel_root, fun _ _ _ _ _ _ hx hy hp hq hr hxy hμ h => fermat_catalan_exponent_two hx hy hp hq hr hxy hμ h,
    rank_fermatCubic, qualitativeNaturalAbc⟩

end RH.FourRows
