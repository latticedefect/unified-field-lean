import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec25.InputJoins.Modularity
import Vendor.FLT.Definitions.Def_FreyPackage_GaloisRep
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four

/-!
# MazurRibet: the last input of the Frey route, and what the tree already has at its end

The Frey route of the tree is `RH.FreyStitch.no_freyPackage_of_modularity (hMod : SemistableModularity)
(hRib : MazurRibet) (P : FreyPackage) : False` (`Vendor/Whole/Dec14/FreyStitch/LevelTwo.lean:134`). `SemistableModularity`
is a theorem since 2026-12-25 (`RH.InputJoins.Modularity.semistableModularity`, `Vendor/Whole/Dec25/InputJoins/
Modularity.lean`, from OpenAI's `LT.modularity`). `MazurRibet` (`Vendor/Whole/Dec14/FreyStitch/FreyModularity.lean:180`) is
the input left.

## What the search found (target 1)
* **The route's conclusion is already a theorem at this pin, with no hypothesis**: `RH.BealBridge.isEmpty_freyPackage :
  IsEmpty FreyPackage` and `RH.BealBridge.fermatLastTheorem : FermatLastTheorem` (Mathlib's form), in
  `Vendor/Whole/Dec14/BealBridge/BealBridge.lean`, from OpenAI's Beal (`OAI.NumberTheory.Beal.fermatLastTheorem`,
  `Ports/OpenaiErh/OAI/NumberTheory/Beal/FermatLastTheorem.lean`). The translation between OpenAI's object and the Fermat
  tree's `FreyPackage` is Mathlib's `fermatLastTheoremWith_nat_int_rat_tfae` and the package's fields `ha0 hb0 hc0 hFLT hp5`
  (`RH.BealBridge.no_freyPackage`). Both are used by name here and not proved again.
* **No level lowering of elliptic curves is a theorem anywhere in the tree.** `OAI...XL.Fiber.Glacier.Spring`
  ("Level lowering", `lowerPoint`, "Existence of Mazur lowering") and `XL.Fiber.Switch` are steps inside OpenAI's own
  modularity proof (Mazur's principle on Iwahori-level sections at one prime `q`, Taylor–Wiles style), not Ribet's theorem for
  `ρ̄_{E,p}`; their conclusions are about `Shelf`/`Sect W` objects, with no statement about cusp forms of a lowered level of a
  curve. `RibetEndgame` in `Vendor/FLT/P2M/Sol/*` and `.lake/flt_fetch/src/P2M/Sol/*` is a namespace with empty sections.
  `MazurStepThree` (`Vendor/FLT/Definitions/Def_ModularCurve_MazurStepThree.lean`) is a step on rational `p`-torsion and
  component groups, not the irreducibility of `E[p]`. grh-compact's `New/Selmer/Ribet*` is Ribet's *method* for Selmer
  groups (congruent blocks), not level lowering. `AlpogeVerified.lean:38` records that none of Alpöge's 41 statements builds
  Mazur–Ribet.

## What is new
* `isEmpty_freyPackage`, `fermatLastTheorem`, `no_freyPackage_two_ways`: the route's end, wired (Beal's road), and the
  modularity road with its one remaining hypothesis.
* `MazurRibetFrey` (Mazur–Ribet asked only of Frey curves) and **`mazurRibetFrey_iff_isEmpty`**: with modularity and
  `S₂(Γ₀(2)) = 0` proved, Mazur–Ribet on Frey curves is *equivalent* to `IsEmpty FreyPackage`. Hence `mazurRibetFrey` is a
  theorem, but **vacuously** (there is no Frey package): it is recorded as such, not as level lowering.
* `serreLevel_ne_two_of_mazurRibet`: what the general `MazurRibet` says beyond Fermat: no semistable, globally minimal model
  with full rational `2`-torsion has Serre level `2` at any prime `p ≥ 5` (Frey curves are one family of such curves).
* The decomposition of `MazurRibet` into two published theorems, each ONE named `Prop` on the tree's objects:
  `MazurIrreducible` (Mazur 1978 with Serre 1972 §5.4: for such `W` and `p ≥ 5`, `W[p]` over `ℚ̄` is an irreducible
  `𝔽_p[Gal(ℚ̄/ℚ)]`-module; the Galois action is the FLT tree's `WeierstrassCurve.Affine.Point.galoisRep`) and
  `RibetLowering` (Ribet 1990, Thm 1.1, with Serre's Prop. 6: a modular such `W` with irreducible `W[p]` has a normalized
  weight-2 eigenform of level `serreLevel W p`). `mazurRibet_of_published` proves `MazurRibet` from them, and
  `isEmpty_freyPackage_of_published` reads the Frey route's end from these two named published theorems only.
* **`fermatLastTheorem_of_isEmpty : IsEmpty FreyPackage → FermatLastTheorem`** (Mathlib's statement), the step the tree did
  not have (searched: `FermatLastTheorem` with `FreyPackage`, `of_not_FermatLastTheorem`): divide out `gcd a b`, put the
  even one of `a, b, c` second, negate to get `a ≡ 3 mod 4`; exponents `3`, `4` from Mathlib. With it
  `isEmpty_freyPackage_iff` (no Frey package ⇔ Fermat at every prime `p ≥ 5`) and **`fermatLastTheorem_of_published`**:
  Fermat in Mathlib's form by the modularity road, from Mazur and Ribet only, independent of Beal.

## Conditional / not at this pin (target 3)
`MazurRibet` itself is **not proved**: it is conditional on `MazurIrreducible` and `RibetLowering`. No cone at this pin
contains either (Mazur's isogeny theorem `X₀(N)(ℚ)`, Ribet's level lowering on `J₀(N)`, Serre's Prop. 6); the searches
above are by `Ribet`, `[Ll]evel.?[Ll]ower`, `Mazur`, `isogen`, `serreLevel`, `IsNormalizedEigenform`,
`IsModularModelOfLevel`, over every folder.

## Triviality notes
* `mazurRibetFrey` is vacuous (no Frey package exists); its content is the equivalence with Fermat, nothing more.
* `MazurRibet`'s conclusion forgets `W` except through the level: it says only that `S₂(Γ₀(serreLevel W p))` holds a
  normalized eigenform. `RibetLowering` as stated is therefore weaker than Ribet's theorem (which also matches the traces
  mod `p`); it is implied by the published theorem, and it is all the Frey route uses.
* `mazurRibet_of_published` is a two-line composition; the mathematics is in the two named Props.
-/

set_option autoImplicit false

open WeierstrassCurve

namespace RH.InputJoins.MazurRibet

/-! ## 1. The route's end is a theorem (Beal's road) -/

/-- **There is no Frey package**, with no hypothesis: `RH.BealBridge.isEmpty_freyPackage` (from OpenAI's Beal). -/
theorem isEmpty_freyPackage : IsEmpty FreyPackage :=
  RH.BealBridge.isEmpty_freyPackage

/-- **Fermat's Last Theorem**, Mathlib's statement: `RH.BealBridge.fermatLastTheorem`. -/
theorem fermatLastTheorem : FermatLastTheorem :=
  RH.BealBridge.fermatLastTheorem

/-- **Two roads, one of them with one hypothesis left.** The modularity road now needs only `MazurRibet`
(`RH.InputJoins.Modularity.no_freyPackage_of_mazurRibet`); Beal's road needs nothing. -/
theorem no_freyPackage_two_ways :
    (RH.FreyStitch.MazurRibet → IsEmpty FreyPackage) ∧ IsEmpty FreyPackage :=
  ⟨fun h => ⟨RH.InputJoins.Modularity.no_freyPackage_of_mazurRibet h⟩, isEmpty_freyPackage⟩

/-! ## 2. Mazur–Ribet on Frey curves is Fermat -/

/-- **Mazur–Ribet asked only of Frey curves**: every Frey package's curve has a normalized weight-2 eigenform of its Serre
level. -/
def MazurRibetFrey : Prop :=
  ∀ P : FreyPackage,
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (RH.FreyStitch.serreLevel P.freyCurveInt P.p)) 2,
      f.IsNormalizedEigenform

/-- The general statement gives the Frey one (with modularity proved). -/
theorem mazurRibetFrey_of_mazurRibet (h : RH.FreyStitch.MazurRibet) : MazurRibetFrey := fun P =>
  h _ P.p P.pp P.hp5 (RH.FreyStitch.freyCurveInt_Δ_ne_zero P) (RH.FreyStitch.isSemistableModel_frey P)
    (RH.FreyStitch.isGloballyMinimal_frey P) (RH.FreyStitch.fullRationalTwoTorsion_frey P)
    (RH.InputJoins.Modularity.isModularModel _ (RH.FreyStitch.freyCurveInt_Δ_ne_zero P))

/-- **Mazur–Ribet on Frey curves is equivalent to there being no Frey package.** Forward: the level is `2`
(`serreLevel_frey`) and `S₂(Γ₀(2))` has no eigenform (`noLevelTwo`). Backward: vacuous. -/
theorem mazurRibetFrey_iff_isEmpty : MazurRibetFrey ↔ IsEmpty FreyPackage := by
  constructor
  · intro h
    refine ⟨fun P => ?_⟩
    have h' := h P
    rw [RH.FreyStitch.serreLevel_frey] at h'
    obtain ⟨f, hf⟩ := h'
    exact RH.FreyStitch.noLevelTwo f hf
  · intro h P
    exact (h.false P).elim

/-- **`MazurRibetFrey` holds**, vacuously: there is no Frey package (`isEmpty_freyPackage`). -/
theorem mazurRibetFrey : MazurRibetFrey :=
  mazurRibetFrey_iff_isEmpty.2 isEmpty_freyPackage

/-! ## 3. What the general `MazurRibet` says beyond Fermat -/

/-- **From `MazurRibet`: no admissible curve has Serre level `2`.** For every semistable, globally minimal integral model with
`Δ ≠ 0` and full rational `2`-torsion, and every prime `p ≥ 5`, `serreLevel W p ≠ 2`. -/
theorem serreLevel_ne_two_of_mazurRibet (h : RH.FreyStitch.MazurRibet) (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p.Prime)
    (h5 : 5 ≤ p) (hΔ : W.Δ ≠ 0) (hss : W.IsSemistableModel)
    (hmin : Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal W) (h2 : RH.FreyStitch.FullRationalTwoTorsion W) :
    RH.FreyStitch.serreLevel W p ≠ 2 := by
  intro hl
  have h' := h W p hp h5 hΔ hss hmin h2 (RH.InputJoins.Modularity.isModularModel W hΔ)
  rw [hl] at h'
  obtain ⟨f, hf⟩ := h'
  exact RH.FreyStitch.noLevelTwo f hf

/-! ## 4. `MazurRibet` from two published theorems, each one named `Prop` -/

noncomputable local instance : DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _

open scoped WeierstrassCurve.Affine

/-- **The mod-`p` representation of `W` is irreducible**: no `Gal(ℚ̄/ℚ)`-stable `𝔽_p`-subspace of `W[p](ℚ̄)` other than `0`
and all of it. The Galois action is the FLT tree's `WeierstrassCurve.Affine.Point.galoisRep`
(`Vendor/FLT/Definitions/Def_FreyPackage_GaloisRep.lean`). -/
def ModRepIrreducible (W : WeierstrassCurve ℤ) (p : ℕ) : Prop :=
  ∀ N : Submodule (ZMod p)
      (Submodule.torsionBy ℤ ((W.baseChange ℚ)⁄(AlgebraicClosure ℚ)).Point (p : ℤ)),
    (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x ∈ N,
        WeierstrassCurve.Affine.Point.galoisRep (S := ℚ) (W.baseChange ℚ) p σ x ∈ N) →
      N = ⊥ ∨ N = ⊤

/-- **Mazur's theorem, as Serre uses it** (Mazur, *Rational isogenies of prime degree*, 1978; Serre, *Propriétés
galoisiennes*, 1972, §5.4 Prop. 21): a semistable curve over `ℚ` with full rational `2`-torsion has irreducible mod-`p`
representation for every prime `p ≥ 5`. Published; not a theorem of the tree at this pin. -/
def MazurIrreducible : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime → 5 ≤ p → W.Δ ≠ 0 → W.IsSemistableModel →
    Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal W → RH.FreyStitch.FullRationalTwoTorsion W →
    ModRepIrreducible W p

/-- **Ribet's level lowering** (Ribet, *On modular representations of Gal(ℚ̄/ℚ) arising from modular forms*, Invent. Math.
100 (1990), Thm 1.1, with Serre's Prop. 6 for the level): a modular, semistable, globally minimal `W` whose mod-`p`
representation is irreducible has a normalized weight-2 eigenform of level `serreLevel W p`. Published (this form drops the
congruence of traces, which the route does not use); not a theorem of the tree at this pin. -/
def RibetLowering : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime → 5 ≤ p → W.Δ ≠ 0 → W.IsSemistableModel →
    Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal W → W.IsModularModel → ModRepIrreducible W p →
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (RH.FreyStitch.serreLevel W p)) 2, f.IsNormalizedEigenform

/-- **`MazurRibet` from Mazur and Ribet.** CONDITIONAL on the two named published theorems. -/
theorem mazurRibet_of_published (hM : MazurIrreducible) (hR : RibetLowering) : RH.FreyStitch.MazurRibet :=
  fun W p hp h5 hΔ hss hmin h2 hmod =>
    hR W p hp h5 hΔ hss hmin hmod (hM W p hp h5 hΔ hss hmin h2)

/-- **The Frey route read from named published theorems only**: modularity is proved
(`RH.InputJoins.Modularity.semistableModularity`), `S₂(Γ₀(2)) = 0` is proved (`RH.FreyStitch.noLevelTwo`), and Mazur and
Ribet are the two named Props. -/
theorem isEmpty_freyPackage_of_published (hM : MazurIrreducible) (hR : RibetLowering) : IsEmpty FreyPackage :=
  ⟨RH.InputJoins.Modularity.no_freyPackage_of_mazurRibet (mazurRibet_of_published hM hR)⟩

/-! ## 5. From `IsEmpty FreyPackage` to Mathlib's `FermatLastTheorem` (new: the tree had no such step) -/

section Fermat

variable (hE : IsEmpty FreyPackage)
include hE

/-- A coprime solution with `b` even is a Frey package, after negating all three if `a ≡ 1 mod 4`. -/
theorem false_of_even_b {a b c : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hg : gcd a b = 1) (h2 : (2 : ℤ) ∣ b) (h : a ^ p + b ^ p = c ^ p) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have ha2 : a % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one a with h0 | h1
    · exfalso
      have h3 : (2 : ℤ) ∣ gcd a b := dvd_gcd (Int.dvd_of_emod_eq_zero h0) h2
      rw [hg] at h3
      norm_num at h3
    · exact h1
  obtain ⟨k, hk⟩ := h2
  have hb2 : (b : ZMod 2) = 0 := by
    rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hb2' : ((-b : ℤ) : ZMod 2) = 0 := by
    rw [show -b = 2 * (-k) by rw [hk]; ring]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with h4 | h4
  · obtain ⟨m, hm⟩ : ∃ m, -a = 4 * m + 3 := ⟨(-a) / 4, by omega⟩
    refine hE.false ⟨-a, -b, -c, neg_ne_zero.2 ha, neg_ne_zero.2 hb, neg_ne_zero.2 hc, p, hp, h5, ?_, ?_, ?_, hb2'⟩
    · rw [hodd.neg_pow, hodd.neg_pow, hodd.neg_pow, ← h]; ring
    · rw [neg_gcd, gcd_neg, hg]
    · rw [hm]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add]
  · obtain ⟨m, hm⟩ : ∃ m, a = 4 * m + 3 := ⟨a / 4, by omega⟩
    refine hE.false ⟨a, b, c, ha, hb, hc, p, hp, h5, h, hg, ?_, hb2⟩
    rw [hm]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add]

/-- **No coprime solution at a prime `p ≥ 5`** when there is no Frey package: put the even one of `a, b, c` second
(swapping `a, b`, or replacing `(a, b, c)` by `(a, −c, −b)`, which uses that `p` is odd). -/
theorem false_of_coprime {a b c : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hg : gcd a b = 1) (h : a ^ p + b ^ p = c ^ p) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
  · exact false_of_even_b hE hp h5 ha hb hc hg (Int.dvd_of_emod_eq_zero hb0) h
  rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
  · exact false_of_even_b hE hp h5 hb ha hc (by rw [gcd_comm, hg]) (Int.dvd_of_emod_eq_zero ha0)
      (by rw [add_comm, h])
  · have hcp : Even (c ^ p) := by
      rw [← h]
      exact Odd.add_odd ((Int.odd_iff.2 ha1).pow) ((Int.odd_iff.2 hb1).pow)
    have hce : Even c := (Int.even_pow.1 hcp).1
    have hgac : gcd a c = 1 := by rw [← FreyPackage.gcdab_eq_gcdac hp.pos h, hg]
    refine false_of_even_b hE hp h5 ha (neg_ne_zero.2 hc) (neg_ne_zero.2 hb) (by rw [gcd_neg, hgac])
      (dvd_neg.2 (even_iff_two_dvd.1 hce)) ?_
    rw [hodd.neg_pow, hodd.neg_pow, ← h]; ring

/-- **Fermat at every prime `p ≥ 5` from `IsEmpty FreyPackage`**: divide out `gcd a b` (which then divides `c`). -/
theorem fermatLastTheoremFor_of_isEmpty {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : FermatLastTheoremFor p := by
  rw [fermatLastTheoremFor_iff_int]
  intro a b c ha hb hc h
  obtain ⟨A, B, ha', hb', hu⟩ := extract_gcd a b
  generalize gcd a b = g at ha' hb'
  subst ha' hb'
  have hg0 : g ≠ 0 := left_ne_zero_of_mul ha
  have hA : A ≠ 0 := right_ne_zero_of_mul ha
  have hB : B ≠ 0 := right_ne_zero_of_mul hb
  have hgAB : gcd A B = 1 := by
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · exact h1
    · have : (0 : ℤ) ≤ gcd A B := by rw [← Int.coe_gcd]; exact Int.natCast_nonneg _
      omega
  have hdvd : g ^ p ∣ c ^ p := ⟨A ^ p + B ^ p, by rw [← h]; ring⟩
  obtain ⟨C, rfl⟩ := (Int.pow_dvd_pow_iff hp.ne_zero).1 hdvd
  have hC : C ≠ 0 := right_ne_zero_of_mul hc
  have h' : A ^ p + B ^ p = C ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero p hg0)
    rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, h]
  exact false_of_coprime hE hp h5 hA hB hC hgAB h'

/-- **Fermat's Last Theorem, Mathlib's statement, from `IsEmpty FreyPackage`**: exponents `4` (`fermatLastTheoremFour`) and
`3` (`fermatLastTheoremThree`) are Mathlib's; every prime `p ≥ 5` is `fermatLastTheoremFor_of_isEmpty`. -/
theorem fermatLastTheorem_of_isEmpty : FermatLastTheorem := by
  refine FermatLastTheorem.of_odd_primes fun p hp hodd => ?_
  by_cases h3 : p = 3
  · subst h3; exact fermatLastTheoremThree
  · have h2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have := hp.two_le
    exact fermatLastTheoremFor_of_isEmpty hE hp (by omega)

end Fermat

/-- **No Frey package is exactly Fermat at the primes `p ≥ 5`.** -/
theorem isEmpty_freyPackage_iff :
    IsEmpty FreyPackage ↔ ∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p := by
  refine ⟨fun hE p hp h5 => fermatLastTheoremFor_of_isEmpty hE hp h5, fun h => ⟨fun P => ?_⟩⟩
  exact (fermatLastTheoremFor_iff_int.1 (h P.p P.pp P.hp5)) P.a P.b P.c P.ha0 P.hb0 P.hc0 P.hFLT

/-- **Fermat's Last Theorem by the modularity road**, from the two named published theorems (Mazur, Ribet) only; modularity
(OpenAI's) and `S₂(Γ₀(2)) = 0` are proved. CONDITIONAL on `MazurIrreducible` and `RibetLowering`. -/
theorem fermatLastTheorem_of_published (hM : MazurIrreducible) (hR : RibetLowering) : FermatLastTheorem :=
  fermatLastTheorem_of_isEmpty (isEmpty_freyPackage_of_published hM hR)

end RH.InputJoins.MazurRibet

#print axioms RH.InputJoins.MazurRibet.isEmpty_freyPackage
#print axioms RH.InputJoins.MazurRibet.fermatLastTheorem
#print axioms RH.InputJoins.MazurRibet.no_freyPackage_two_ways
#print axioms RH.InputJoins.MazurRibet.mazurRibetFrey_of_mazurRibet
#print axioms RH.InputJoins.MazurRibet.mazurRibetFrey_iff_isEmpty
#print axioms RH.InputJoins.MazurRibet.mazurRibetFrey
#print axioms RH.InputJoins.MazurRibet.serreLevel_ne_two_of_mazurRibet
#print axioms RH.InputJoins.MazurRibet.mazurRibet_of_published
#print axioms RH.InputJoins.MazurRibet.isEmpty_freyPackage_of_published
#print axioms RH.InputJoins.MazurRibet.false_of_coprime
#print axioms RH.InputJoins.MazurRibet.fermatLastTheoremFor_of_isEmpty
#print axioms RH.InputJoins.MazurRibet.fermatLastTheorem_of_isEmpty
#print axioms RH.InputJoins.MazurRibet.isEmpty_freyPackage_iff
#print axioms RH.InputJoins.MazurRibet.fermatLastTheorem_of_published
