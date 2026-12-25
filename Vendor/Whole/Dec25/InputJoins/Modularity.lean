import Vendor.Whole.Dec14.FreyStitch.LevelTwo
import Vendor.Whole.Dec25.CongruentNumbers.Local
import OAI.NumberTheory.RankCircuits.LT.Coda

/-!
# D4. Modularity: OpenAI's theorem gives the Fermat side's `SemistableModularity`

The Frey route of the tree (`Vendor/Whole/Dec14/FreyStitch/`) took two stated inputs: `RH.FreyStitch.SemistableModularity`
(Wiles, Taylor–Wiles; `FreyModularity.lean:173`) and `RH.FreyStitch.MazurRibet` (`FreyModularity.lean:180`), with
`no_freyPackage_of_modularity (hMod : SemistableModularity) (hRib : MazurRibet) (P : FreyPackage) : False`
(`LevelTwo.lean:134`). This file proves `SemistableModularity` from OpenAI's modularity theorem.

## The two statements, side by side

* **OpenAI** (`OAI.NumberTheory.RankCircuits.LT.modularity : XL.Modularity`, `Ports/OpenaiErh/OAI/NumberTheory/RankCircuits/
  LT/Coda.lean`; the Prop in `.../XL/Modularity.lean`, the atlas in `.../XL/Classic/Atlas.lean`, `StrongAt` in
  `.../XL/Classic/Stages.lean`): every elliptic `E : WeierstrassCurve ℚ` has an `Atlas A` (a trace and a good/bad flag at
  every prime) with `A.poly q = ` Mathlib's `localPolynomial` of `E` over `ℤ_q` (a *minimal* model) at **every** prime, and
  some `N > 0` with `A.StrongAt N`: `q ∤ N ⇔ A.good q`, at a bad `q`, `v_q(N) = 1 ⇔ A.trace q ≠ 0`, and a cusp form
  `f ∈ S₂(Γ₀(N))` whose width-one `q`-series has **all** coefficients `A.coeff n` (the Euler product of the polynomials),
  with a Fricke sign. This is the form used by `RH.DensityFunctional.weakBSD_rat` (`Vendor/Whole/Dec24/DensityFunctional/
  WeakBSDProof.lean`): through `EntireL.lean`'s `exists_completion`, `XL.Modularity.completion LT.modularity`, and in OpenAI's
  own `WeierstrassCurve.Affine.Rat.weakBSD` through `lSeries_eq` (`obtain ⟨A, _, hp⟩ := RankCircuits.LT.modularity E _`).
* **The Fermat side** (`Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean`): an *integral* model `W : WeierstrassCurve ℤ`
  (not assumed minimal) is `IsModularModelOfLevel W N` if some `f ∈ S₂(Γ₀(N))` is a normalized eigenform in the FLT tree's
  sense (`qCoeff 1 = 1`, multiplicative, the Hecke recursions at `p ∤ N` and `p ∣ N`) with `qCoeff f p = apOfModel W p` at
  the good `p ∤ N`; `SemistableModularity` asks this at `N = rad(Δ_W)` for every `W` with `Δ ≠ 0` and `p ∣ Δ ⇒ p ∤ c₄`.

They differ in three places, and each difference is a proved map here, none is assumed:
1. **The model.** OpenAI reads the local polynomial of a minimal model over `ℤ_q`; the FLT tree reads `W mod q`. At every
   `q` with `q ∤ Δ_W` or `q ∤ c₄(W)` the integral model is economical over `ℤ_q` (OpenAI's `economical_of_semistable`), so it
   is a model in OpenAI's sense (`isModel_padic`) and its reduction gives the local polynomial (`localPolynomial_int`, by
   OpenAI's `IsModel.localPair_eq`, `localPolynomial_eq`, `redPair_equiv` with `PadicInt.residueField`).
2. **The notion of eigenform.** OpenAI's cusp form is given by its `q`-series; Mathlib's `qExpansion_coeff_unique` turns it
   into the FLT tree's `qCoeff` (`qCoeff_of_score`), and the atlas recursion (`Atlas.coeff_mul`, `coeff_pp`, `pp`, `det`) is
   the FLT tree's Hecke recursion, with `det q = q` at `q ∤ N` and `0` at `q ∣ N` (`isNormalizedEigenform_of_atlas`).
3. **The level.** OpenAI gives some `N` with `v_q(N) ∈ {0, 1}` read from the reduction type; for a semistable model it is `1`
   exactly at `q ∣ Δ`, so `N` is squarefree with the prime factors of `Δ`, i.e. `N = rad Δ` (`level_eq_radical`).

The field of coefficients is the same (`ℂ`, integer values), the group is the same (`Γ₀(N)` mapped to `GL₂(ℝ)`), the weight
is `2` on both sides.

## What is used by name
* `OAI.NumberTheory.RankCircuits.LT.modularity`, `HW.exists_short` (`.../Analytic/HW/Model.lean`), `XL.Classic.Atlas`,
  `Atlas.StrongAt`, `Atlas.coeff_one`, `coeff_mul`, `coeff_pp`, `coeff_prime` (`.../XL/Classic/Notes.lean`), `Score`;
* `OAI.NumberTheory.Transcendence.Modularity.EC.IsModel`, `economical_of_semistable`, `IsModel.localPair_eq`,
  `localPolynomial_eq` (`.../Transcendence/Modularity/GalEC/Model.lean`), `redPair`, `redPair_equiv` (`.../GalEC/RedPair.lean`);
* `RH.CongruentNumber.isUnit_intCast_iff` (`Vendor/Whole/Dec25/CongruentNumbers/Local.lean`);
* `RH.FreyStitch.SemistableModularity`, `MazurRibet`, `no_freyPackage_of_modularity` (`Vendor/Whole/Dec14/FreyStitch/`);
* Mathlib's `ModularFormClass.qExpansion_coeff_unique`, `Nat.prod_primeFactors_of_squarefree`.

## What is new
* **`isModularModel`**: every integral model with `Δ ≠ 0` is modular (`IsModularModel`), semistable or not; **`isModular`**:
  every elliptic curve over `ℚ` is modular in the FLT tree's sense (`WeierstrassCurve.IsModular`).
* **`semistableModularity : RH.FreyStitch.SemistableModularity`**, with no hypothesis.
* **`no_freyPackage_of_mazurRibet`**: the Frey chain with `MazurRibet` as its only hypothesis.
* `mazurRibet_iff`: `MazurRibet` is equivalent to the same statement without its premise `W.IsModularModel`, which is now a
  theorem.
* A test that the statement is not vacuous (`x011`, `x011_modular`): the curve `y² + y = x³ − x² − 10x − 20` (`X₀(11)`,
  `Δ = −11⁵`, `c₄ = 496`) is semistable, and `semistableModularity` gives a normalized eigenform on `Γ₀(11)` with its traces.

The conclusion of `no_freyPackage_of_mazurRibet` is already known with no hypothesis (`RH.BealBridge.no_freyPackage`, from
OpenAI's Beal): this is the second road of `RH.BealBridge.two_roads` with one of its two hypotheses removed.
-/

set_option autoImplicit false

open WeierstrassCurve Polynomial IsLocalRing CuspForm
open OAI.NumberTheory.Transcendence.Modularity.EC
open OAI.NumberTheory.RankCircuits.XL.Classic (Atlas Score)

namespace RH.InputJoins.Modularity

/-- Every `q : Nat.Primes` is a prime, as an instance (for `ZMod q` a field). -/
local instance factPrimes (q : Nat.Primes) : Fact q.val.Prime := ⟨q.2⟩

/-! ## 1. The local polynomial of an integral model, read mod `p` -/

section Local

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]

theorem map_padic :
    (W.map (Int.castRingHom ℚ)).baseChange ℚ_[p] =
      (W.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) := by
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

/-- An integral model with `p ∤ Δ` or `p ∤ c₄` is a model at `p` in OpenAI's sense. -/
theorem isModel_padic (h : ¬ (p : ℤ) ∣ W.Δ ∨ ¬ (p : ℤ) ∣ W.c₄) :
    IsModel ((W.map (Int.castRingHom ℚ)).baseChange ℚ_[p]) (W.map (Int.castRingHom ℤ_[p])) where
  iso := ⟨1, by rw [one_smul, map_padic]⟩
  eco := by
    refine economical_of_semistable ℚ_[p] ?_
    rw [map_Δ, map_c₄, eq_intCast, eq_intCast, RH.CongruentNumber.isUnit_intCast_iff,
      RH.CongruentNumber.isUnit_intCast_iff]
    exact h

/-- The reduction over the residue field of `ℤ_p` and the FLT tree's `reductionMod p` have one Euler pair. -/
theorem redPair_residue :
    redPair ((W.map (Int.castRingHom ℤ_[p])).map (residue ℤ_[p])) = redPair (W.reductionMod p) := by
  let φ : ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  rw [← redPair_equiv _ φ, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg (fun f => redPair (W.map f)) (Subsingleton.elim _ _)

/-- **Mathlib's local polynomial at `p`** of an integral model with `p ∤ Δ` or `p ∤ c₄`. -/
theorem localPolynomial_int (hΔ : W.Δ ≠ 0) (h : ¬ (p : ℤ) ∣ W.Δ ∨ ¬ (p : ℤ) ∣ W.c₄) :
    ((W.map (Int.castRingHom ℚ)).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      1 - C (redPair (W.reductionMod p)).1 * X + C (redPair (W.reductionMod p)).2 * X ^ 2 := by
  have hE : (W.map (Int.castRingHom ℚ)).IsElliptic := by
    constructor
    rw [map_Δ, isUnit_iff_ne_zero, eq_intCast]
    exact_mod_cast hΔ
  have hE' : ((W.map (Int.castRingHom ℚ)).baseChange ℚ_[p]).IsElliptic := by
    unfold WeierstrassCurve.baseChange; infer_instance
  rw [localPolynomial_eq, (isModel_padic W p h).localPair_eq, redPair_residue]

theorem reductionMod_Δ_eq_zero_iff : (W.reductionMod p).Δ = 0 ↔ (p : ℤ) ∣ W.Δ := by
  rw [WeierstrassCurve.reductionMod, map_Δ, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem reductionMod_c₄_eq_zero_iff : (W.reductionMod p).c₄ = 0 ↔ (p : ℤ) ∣ W.c₄ := by
  rw [WeierstrassCurve.reductionMod, map_c₄, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- At a good prime the Euler pair is `(a_p, p)`, `a_p` the FLT tree's `apOfModel`. -/
theorem redPair_good (h : ¬ (p : ℤ) ∣ W.Δ) : redPair (W.reductionMod p) = (W.apOfModel p, (p : ℤ)) := by
  rw [redPair, if_pos ((reductionMod_Δ_eq_zero_iff W p).not.2 h), WeierstrassCurve.apOfModel,
    WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, Nat.card_zmod]

/-- At a prime of multiplicative reduction the Euler pair is `(±1, 0)`. -/
theorem redPair_mult (h : (p : ℤ) ∣ W.Δ) (hc : ¬ (p : ℤ) ∣ W.c₄) :
    (redPair (W.reductionMod p)).1 ≠ 0 ∧ (redPair (W.reductionMod p)).2 = 0 := by
  rw [redPair, if_neg (not_not.2 ((reductionMod_Δ_eq_zero_iff W p).2 h)),
    if_pos ((reductionMod_c₄_eq_zero_iff W p).not.2 hc)]
  refine ⟨?_, rfl⟩
  dsimp only
  split <;> decide

end Local

/-! ## 2. OpenAI's cusp form is a normalized eigenform in the FLT tree's sense -/

/-- The trace and the determinant of an atlas are read off its polynomial. -/
theorem atlas_poly {A : Atlas} {q : Nat.Primes} {t d : ℤ} (h : 1 - C t * X + C d * X ^ 2 = A.poly q) :
    A.trace q = t ∧ A.det q = d := by
  rw [Atlas.poly] at h
  have ht := congrArg (fun f : ℤ[X] => f.coeff 1) h
  have hd := congrArg (fun f : ℤ[X] => f.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow] at ht hd
  norm_num at ht hd
  exact ⟨ht.symm, hd.symm⟩

/-- A width-one `q`-series of a cusp form on `Γ₀(N)` gives its `qCoeff`. -/
theorem qCoeff_of_score {N : ℕ} {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} {a : ℕ → ℂ} (h : Score f a)
    (n : ℕ) : ModularFormClass.qCoeff f n = a n := by
  refine (ModularFormClass.qExpansion_coeff_unique (c := a) one_pos ?_ (f := f) (fun τ => ?_) n).symm
  · simp
  · simpa only [smul_eq_mul] using h τ

theorem good_iff_not_dvd {A : Atlas} {N : ℕ} (hA : A.StrongAt N) (q : Nat.Primes) :
    A.good q ↔ ¬ q.val ∣ N := by
  rw [hA.good q, Nat.factorization_eq_zero_iff]
  have := hA.pos
  constructor
  · rintro (h | h | h)
    · exact absurd q.2 h
    · exact h
    · omega
  · exact fun h => Or.inr (Or.inl h)

/-- **The cusp form of an atlas is a normalized eigenform** in the sense of `Def_FLTPrelim_Modularity`. -/
theorem isNormalizedEigenform_of_atlas {A : Atlas} {N : ℕ} (hA : A.StrongAt N)
    {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} (hf : Score f fun n => (A.coeff n : ℂ)) :
    f.IsNormalizedEigenform where
  qCoeff_one := by rw [qCoeff_of_score hf, A.coeff_one, Int.cast_one]
  qCoeff_mul_of_coprime m n h := by
    simp only [qCoeff_of_score hf]
    rw [A.coeff_mul h, Int.cast_mul]
  qCoeff_prime_pow_of_not_dvd p r hp h := by
    simp only [qCoeff_of_score hf]
    have hg : A.good ⟨p, hp⟩ := (good_iff_not_dvd hA ⟨p, hp⟩).2 h
    have e1 := A.coeff_prime ⟨p, hp⟩
    have e2 := A.coeff_pp ⟨p, hp⟩ (r + 2)
    have e3 := A.coeff_pp ⟨p, hp⟩ (r + 1)
    have e4 := A.coeff_pp ⟨p, hp⟩ r
    simp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    simp only [Atlas.pp, Atlas.det, if_pos hg]
    push_cast
    ring
  qCoeff_prime_pow_of_dvd p r hp h := by
    simp only [qCoeff_of_score hf]
    have hg : ¬ A.good ⟨p, hp⟩ := fun hg => (good_iff_not_dvd hA ⟨p, hp⟩).1 hg h
    have e1 := A.coeff_prime ⟨p, hp⟩
    have e2 := A.coeff_pp ⟨p, hp⟩ (r + 2)
    have e3 := A.coeff_pp ⟨p, hp⟩ (r + 1)
    simp only at e1 e2 e3
    rw [e1, e2, e3]
    simp only [Atlas.pp, Atlas.det, if_neg hg]
    push_cast
    ring

/-! ## 3. Modularity in the FLT tree's terms -/

/-- OpenAI's modularity on an integral model: an atlas of some level `N` with the model's Euler pair at every prime
where the model is good or multiplicative. -/
theorem exists_atlas_int (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    ∃ (A : Atlas) (N : ℕ), A.StrongAt N ∧ ∀ q : Nat.Primes,
      (¬ (q.val : ℤ) ∣ W.Δ ∨ ¬ (q.val : ℤ) ∣ W.c₄) →
        (A.trace q, A.det q) = redPair (W.reductionMod q.val) := by
  have hE : (W.map (Int.castRingHom ℚ)).IsElliptic := by
    constructor
    rw [map_Δ, isUnit_iff_ne_zero, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨A, ⟨N, hN⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity _ hE
  refine ⟨A, N, hN, fun q hq => ?_⟩
  have := atlas_poly ((localPolynomial_int W q.val hΔ hq).symm.trans (hp q))
  exact Prod.ext this.1 this.2

/-- An atlas of level `N` for `W` makes `W` modular of level `N`. -/
theorem isModularModelOfLevel_of_atlas {W : WeierstrassCurve ℤ} {A : Atlas} {N : ℕ} (hA : A.StrongAt N)
    (h : ∀ q : Nat.Primes, (¬ (q.val : ℤ) ∣ W.Δ ∨ ¬ (q.val : ℤ) ∣ W.c₄) →
      (A.trace q, A.det q) = redPair (W.reductionMod q.val)) :
    W.IsModularModelOfLevel N := by
  obtain ⟨f, hf, -⟩ := hA.cusp
  refine ⟨f, isNormalizedEigenform_of_atlas hA hf, fun p hp hg _ => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  let q : Nat.Primes := ⟨p, hp⟩
  have e := h q (Or.inl hg)
  have hc : A.coeff p = A.trace q := A.coeff_prime q
  have e' : (redPair (W.reductionMod p)) = (W.apOfModel p, (p : ℤ)) := redPair_good W p hg
  have e1 : A.trace q = W.apOfModel p := by
    have := congrArg Prod.fst (e.trans e'); exact this
  rw [qCoeff_of_score hf, hc, e1]

/-- **Every integral Weierstrass model with `Δ ≠ 0` is modular**, in the FLT tree's sense, semistable or not. -/
theorem isModularModel (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) : W.IsModularModel := by
  obtain ⟨A, N, hA, h⟩ := exists_atlas_int W hΔ
  exact ⟨N, hA.pos, isModularModelOfLevel_of_atlas hA h⟩

/-- **Every elliptic curve over `ℚ` is modular**, in the FLT tree's sense (`WeierstrassCurve.IsModular`). -/
theorem isModular (E : WeierstrassCurve ℚ) [E.IsElliptic] : E.IsModular := by
  obtain ⟨W, -, c, hc⟩ := OAI.NumberTheory.RankCircuits.HW.exists_short E
  refine ⟨W, ⟨c, hc⟩, isModularModel W fun h0 => ?_⟩
  have h1 : (c • E).Δ ≠ 0 := (c • E).isUnit_Δ.ne_zero
  rw [hc, map_Δ, h0, map_zero] at h1
  exact h1 rfl

/-- The level of the atlas of a semistable model is `rad(Δ)`. -/
theorem level_eq_radical {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hss : W.IsSemistableModel) {A : Atlas} {N : ℕ}
    (hA : A.StrongAt N)
    (h : ∀ q : Nat.Primes, (¬ (q.val : ℤ) ∣ W.Δ ∨ ¬ (q.val : ℤ) ∣ W.c₄) →
      (A.trace q, A.det q) = redPair (W.reductionMod q.val)) :
    N = OAI.NumberTheory.ABC.radical W.Δ.natAbs := by
  have hN : N ≠ 0 := hA.pos.ne'
  have key : ∀ q : Nat.Primes, ((q.val : ℤ) ∣ W.Δ → N.factorization q.val = 1) ∧
      (¬ (q.val : ℤ) ∣ W.Δ → N.factorization q.val = 0) := by
    intro q
    constructor
    · intro hq
      have hc := hss q.val q.2 hq
      have e := Prod.ext_iff.1 (h q (Or.inr hc))
      obtain ⟨h1, h2⟩ := redPair_mult W q.val hq hc
      have hb : ¬ A.good q := fun hg => by
        have h3 : A.det q = 0 := e.2.trans h2
        rw [Atlas.det, if_pos hg] at h3
        exact q.2.ne_zero (by exact_mod_cast h3)
      exact (hA.bad q hb).1 (by rw [show A.trace q = _ from e.1]; exact h1)
    · intro hq
      have e := Prod.ext_iff.1 (h q (Or.inl hq))
      rw [redPair_good W q.val hq] at e
      refine (hA.good q).1 (by_contra fun hb => ?_)
      have h3 : A.det q = q.val := e.2
      rw [Atlas.det, if_neg hb] at h3
      exact q.2.ne_zero (by exact_mod_cast h3.symm)
  have hsq : Squarefree N := by
    rw [Nat.squarefree_iff_factorization_le_one hN]
    intro q
    by_cases hq : q.Prime
    · by_cases hd : (q : ℤ) ∣ W.Δ
      · exact ((key ⟨q, hq⟩).1 hd).le
      · exact ((key ⟨q, hq⟩).2 hd).le.trans zero_le_one
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact zero_le_one
  have hpf : N.primeFactors = W.Δ.natAbs.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors]
    refine and_congr_right fun hq => ?_
    have hiff : q ∣ N ↔ N.factorization q ≠ 0 := by
      rw [Ne, Nat.factorization_eq_zero_iff]; tauto
    rw [hiff, ← Int.natCast_dvd]
    refine ⟨fun h' => ⟨by_contra fun hd => h'.1 ((key ⟨q, hq⟩).2 hd), Int.natAbs_ne_zero.2 hΔ⟩, fun h' => ⟨?_, hN⟩⟩
    rw [(key ⟨q, hq⟩).1 h'.1]; exact one_ne_zero
  rw [OAI.NumberTheory.ABC.radical, ← hpf]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm

/-- **`SemistableModularity`, proved.** -/
theorem semistableModularity : RH.FreyStitch.SemistableModularity := by
  intro W hΔ hss
  obtain ⟨A, N, hA, h⟩ := exists_atlas_int W hΔ
  rw [← level_eq_radical hΔ hss hA h]
  exact isModularModelOfLevel_of_atlas hA h

/-! ## 4. The Frey chain -/

/-- **The Frey chain from `MazurRibet` alone**: `RH.FreyStitch.no_freyPackage_of_modularity` with its
`SemistableModularity` supplied by OpenAI's modularity. -/
theorem no_freyPackage_of_mazurRibet (hRib : RH.FreyStitch.MazurRibet) (P : FreyPackage) : False :=
  RH.FreyStitch.no_freyPackage_of_modularity semistableModularity hRib P

/-- `MazurRibet` without its premise `W.IsModularModel`. -/
def MazurRibetNoMod : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime → 5 ≤ p → W.Δ ≠ 0 → W.IsSemistableModel →
    Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal W → RH.FreyStitch.FullRationalTwoTorsion W →
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (RH.FreyStitch.serreLevel W p)) 2, f.IsNormalizedEigenform

/-- **The modularity premise of `MazurRibet` is now a theorem**: the two statements are equivalent. -/
theorem mazurRibet_iff : RH.FreyStitch.MazurRibet ↔ MazurRibetNoMod :=
  ⟨fun h W p hp h5 hΔ hss hmin h2 => h W p hp h5 hΔ hss hmin h2 (isModularModel W hΔ),
    fun h W p hp h5 hΔ hss hmin h2 _ => h W p hp h5 hΔ hss hmin h2⟩

/-! ## 5. Not vacuous: `X₀(11)` -/

/-- `y² + y = x³ − x² − 10x − 20`, the curve `X₀(11)`. -/
def x011 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem x011_Δ : x011.Δ = -(11 ^ 5) := by
  simp only [x011, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem x011_c₄ : x011.c₄ = 496 := by
  simp only [x011, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem x011_semistable : x011.IsSemistableModel := by
  intro p hp hd
  rw [x011_Δ, dvd_neg] at hd
  have h11 : (p : ℤ) ∣ 11 := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow hd
  have : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (by exact_mod_cast h11)
  subst this
  rw [x011_c₄]
  decide

theorem x011_radical : OAI.NumberTheory.ABC.radical x011.Δ.natAbs = 11 := by
  rw [x011_Δ, Int.natAbs_neg, Int.natAbs_pow, OAI.NumberTheory.ABC.radical,
    Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
  simp

/-- **`X₀(11)` is modular of level `11`**: a normalized weight-2 eigenform on `Γ₀(11)` with `a_p = p + 1 − #X₀(11)(𝔽_p)`
at every `p ≠ 11`. The hypotheses of `SemistableModularity` are met by a real curve, and its conclusion is a nonzero form. -/
theorem x011_modular : x011.IsModularModelOfLevel 11 := by
  have h := semistableModularity x011 (by rw [x011_Δ]; norm_num) x011_semistable
  rwa [x011_radical] at h

end RH.InputJoins.Modularity

#print axioms OAI.NumberTheory.RankCircuits.LT.modularity
#print axioms OAI.NumberTheory.RankCircuits.HW.exists_short
#print axioms OAI.NumberTheory.Transcendence.Modularity.EC.IsModel.localPair_eq
#print axioms OAI.NumberTheory.Transcendence.Modularity.EC.localPolynomial_eq
#print axioms OAI.NumberTheory.Transcendence.Modularity.EC.redPair_equiv
#print axioms OAI.NumberTheory.Transcendence.Modularity.EC.economical_of_semistable
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.coeff_mul
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.coeff_pp
#print axioms RH.CongruentNumber.isUnit_intCast_iff
#print axioms RH.FreyStitch.no_freyPackage_of_modularity
#print axioms RH.InputJoins.Modularity.localPolynomial_int
#print axioms RH.InputJoins.Modularity.isNormalizedEigenform_of_atlas
#print axioms RH.InputJoins.Modularity.isModularModel
#print axioms RH.InputJoins.Modularity.isModular
#print axioms RH.InputJoins.Modularity.level_eq_radical
#print axioms RH.InputJoins.Modularity.semistableModularity
#print axioms RH.InputJoins.Modularity.no_freyPackage_of_mazurRibet
#print axioms RH.InputJoins.Modularity.mazurRibet_iff
#print axioms RH.InputJoins.Modularity.x011_modular
