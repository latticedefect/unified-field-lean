import Vendor.Whole.Dec30.BrandtCommute.LocalRH
import Vendor.Whole.Dec29.RHPhysics.HeckeLattice
import Vendor.Whole.Dec27.SyntheticRR.GenericHP
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite

/-!
# The global Hilbert–Pólya operator from the lattice spaces

Tom, 2026-12-30: "build the global hilbert polya from the lattice spaces", "we have this already", "but lets get it deep".

**What the tree had, used by name.**
* At every prime level `p`, the lattice space (the Brandt module on the class set of a maximal quaternion order, the supersingular
  `j`) with the `B(ℓ)` commuting, one cusp eigenvector for all of them, its eigenvalues algebraic integers in one number field,
  Weil, Ramanujan and local RH at every good prime: `RH.BrandtCommute.local_rh_every_level` (today).
* Every cusp eigenvalue of `B(ℓ)` on that space is carried by a newform of level dividing `p` whose completed `L`-function has its
  Euler product, Gamma factors, conductor, functional equation and every zero on `Re s = ½`: `RH.Physics.brandt_adelic_exact`, on
  gln's named statement `RH.GLnWaves.EigenformSource` (MaassFormsAdelic's `Result.oldforms`, an outside proof stated by name).
* The Hilbert–Pólya generator over any family of real ordinates: multiplication by the ordinate on `ℓ²`, self-adjoint, with
  eigenvalues exactly the ordinates and a unitary flow `e^{iuA}`: `RH.SyntheticRR.Generic.gGen`, `gGen_isSelfAdjoint`,
  `gIsEigenvalue_iff`, `hasDerivAt_gFlow` (`GenericHP.lean`; for `ζ` itself the same operator is `SyntheticRR.HilbertPolya`, the
  Frobenius flow on OpenAI's `H¹`).

**The build.**
* `hp_of_line`: for any `Λ` with every zero on the line, the generator on `ℓ²` over its zeros is self-adjoint, its eigenvalues
  are the ordinates, and the zeros are exactly `½ + i t` for its eigenvalues `t`.
* **`lattice_hp_level`**: at every prime level of genus at least one, the lattice space's common eigenform, its newform's
  completed `L`-function `Λ` (matched at the first good prime, `firstGood`), and the self-adjoint operator whose eigenvalues are
  the zeros of `Λ`.
* `LevelData`: every prime level `p` of genus at least one, with a valuation ring of `ℚ̄` over `p`; `LatticeL x Λ`: `Λ` is the
  completed `L`-function attached in this way to the lattice space at `x`.
* **`lattice_hilbert_polya`**: one operator, on `ℓ²` of all the zeros of all these `L`-functions at every level together:
  self-adjoint, its eigenvalues exactly their ordinates, every zero `½ + i t` for an eigenvalue `t`, and every eigenvalue such a
  zero.

**What it teaches.** The lattice spaces at all levels, through their commuting Hecke operators, give one self-adjoint operator
whose spectrum is the zeros of every `L`-function they carry, all on the line: the lattices supply the forms, gln supplies the
`L`-functions and their zeros, and the generator turns the zeros into a spectrum.

**What it is not.** The operator is built on the zeros once they are known to be on the line, as in `HilbertPolya.lean`; a
generator defined from the lattices alone, whose spectrum is then proved to be the zeros, is not here. The `L`-function at each
level is matched at one good prime (the tree's dictionary is prime by prime; multiplicity one is not proved), and gln's
`EigenformSource` is a named hypothesis.
-/

set_option autoImplicit false

open Matrix Polynomial ModularCurve RH.BrandtCommute RH.SyntheticRR.Generic
open scoped ComplexConjugate

namespace RH.LatticeHP

/-- **A good prime at every level**: `2`, or `3` when `p = 2`. -/
def firstGood (p : ℕ) : Good p :=
  if h : p = 2 then ⟨3, Nat.prime_three, by rw [h]; decide⟩ else ⟨2, Nat.prime_two, fun e => h e.symm⟩

/-- The ordinate of a zero of `Λ`. -/
def ordZ (Λ : ℂ → ℂ) (z : {s : ℂ // Λ s = 0}) : ℝ := z.1.im

/-- **Hilbert–Pólya for any function with its zeros on the line.** -/
theorem hp_of_line (Λ : ℂ → ℂ) (hline : ∀ s, Λ s = 0 → s.re = 1 / 2) :
    IsSelfAdjoint (gGen (ordZ Λ)) ∧ (∀ t, GIsEigenvalue (ordZ Λ) t ↔ ∃ s, Λ s = 0 ∧ s.im = t) ∧
      ∀ s, Λ s = 0 ↔ ∃ t, GIsEigenvalue (ordZ Λ) t ∧ s = 1 / 2 + t * Complex.I := by
  have hev : ∀ t, GIsEigenvalue (ordZ Λ) t ↔ ∃ s, Λ s = 0 ∧ s.im = t := fun t =>
    (gIsEigenvalue_iff (ord := ordZ Λ) t).trans ⟨fun ⟨z, hz⟩ => ⟨z.1, z.2, hz⟩, fun ⟨s, hs, ht⟩ => ⟨⟨s, hs⟩, ht⟩⟩
  refine ⟨gGen_isSelfAdjoint (ordZ Λ), hev, fun s => ⟨fun hs => ?_, fun ⟨t, ht, hst⟩ => ?_⟩⟩
  · refine ⟨s.im, (hev _).2 ⟨s, hs, rfl⟩, ?_⟩
    apply Complex.ext <;> simp [hline s hs]
  · obtain ⟨w, hw, hwt⟩ := (hev t).1 ht
    have : w = s := by
      apply Complex.ext
      · rw [hline w hw, hst]; simp
      · rw [hwt, hst]; simp
    exact this ▸ hw

/-- **The global Hilbert–Pólya operator at one level.** At every prime level of genus at least one: the lattice space's common
eigenform (eigenvalues algebraic integers in one number field, local RH at every good prime), the newform matching it at the first
good prime with its completed `L`-function `Λ`, and the self-adjoint operator whose eigenvalues are the zeros of `Λ`, all on the
line. -/
theorem lattice_hp_level (hE : RH.GLnWaves.EigenformSource) (p : ℕ) (hp : p.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (h2 : 1 < Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    letI := ZMod.algebra (IsLocalRing.ResidueField A) p
    haveI := ValuationSubring.isAlgClosed_residueField A
    haveI := residue_isAlgebraic p A hA
    ∃ v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∃ c : Good p → ℂ,
        (∀ ℓ, ((B (IsLocalRing.ResidueField A) p ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v = c ℓ • v) ∧
        (∀ ℓ, IsIntegral ℤ (c ℓ)) ∧
        (∃ K : Subalgebra ℚ ℂ, FiniteDimensional ℚ K ∧ IsField K ∧ ∀ ℓ, c ℓ ∈ K) ∧
        (∀ (ℓ : Good p) (s : ℂ), 1 - c ℓ * ((ℓ.1 : ℝ) : ℂ) ^ (-s) + (ℓ.1 : ℝ) * (((ℓ.1 : ℝ) : ℂ) ^ (-s)) ^ 2 = 0 →
          s.re = 1 / 2) ∧
        ∃ (M : ℕ) (g : UpperHalfPlane → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) (Λ : ℂ → ℂ),
          M ∣ p ∧ RH.GLnWaves.Normal (.hol 1) (1 : DirichletCharacter ℂ M) g b e η ∧
          b (firstGood p).1 = c (firstGood p) / (√(((firstGood p).1 : ℕ) : ℝ) : ℂ) ∧
          RH.GLnWaves.Complete (RH.GLnWaves.roots (1 : DirichletCharacter ℂ M) b) (RH.GLnWaves.Kind.shifts e 1 (.hol 1)) M
            (RH.GLnWaves.sign (.hol 1) e η) Λ ∧
          (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
          IsSelfAdjoint (gGen (ordZ Λ)) ∧ (∀ t, GIsEigenvalue (ordZ Λ) t ↔ ∃ s, Λ s = 0 ∧ s.im = t) ∧
          ∀ s, Λ s = 0 ↔ ∃ t, GIsEigenvalue (ordZ Λ) t ∧ s = 1 / 2 + t * Complex.I := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI := ZMod.algebra (IsLocalRing.ResidueField A) p
  haveI := ValuationSubring.isAlgClosed_residueField A
  haveI := residue_isAlgebraic p A hA
  obtain ⟨v, hv0, hsum, c, hc, hint, hK, hloc⟩ := local_rh_every_level p hp A hA h2
  set ℓ₀ := firstGood p
  haveI : NeZero ((⟨ℓ₀.1, ℓ₀.2.1⟩ : Nat.Primes) : ℕ) := ⟨ℓ₀.2.1.ne_zero⟩
  have hdvd : ¬ ((⟨ℓ₀.1, ℓ₀.2.1⟩ : Nat.Primes) : ℕ) ∣ p := fun h =>
    ℓ₀.2.2 ((Nat.prime_dvd_prime_iff_eq ℓ₀.2.1 hp).1 h)
  obtain ⟨M, g, b, e, η, Λ, hM, hN, hb, hΛ, hz⟩ :=
    RH.Physics.brandt_adelic_exact hE p hp A hA ⟨ℓ₀.1, ℓ₀.2.1⟩ hdvd
      (heckeAlphaCIntegral_unconditional _ 1 ℓ₀.1) (heckeBetaCIntegral_unconditional _ 1 ℓ₀.1) v (c ℓ₀) hv0 hsum (hc ℓ₀)
  exact ⟨v, hv0, hsum, c, hc, hint, hK, hloc, M, g, b, e, η, Λ, hM, hN, hb, hΛ, hz, hp_of_line Λ hz⟩

/-! ## All the levels in one operator -/

/-- **The prime levels of genus at least one**, each with a valuation ring of `ℚ̄` over it. -/
def LevelData : Type :=
  {x : (_ : ℕ) × ValuationSubring (AlgebraicClosure ℚ) //
    x.1.Prime ∧ x.2.LiesOverPrime x.1 ∧ 1 < Nat.card ↥(ssPlaces x.1 1 (IsLocalRing.ResidueField x.2))}

/-- The supersingular places at a level are finite. -/
theorem ss_finite (x : LevelData) :
    haveI : Fact x.1.1.Prime := ⟨x.2.1⟩
    haveI := ValuationSubring.charP_residueField_of_liesOverPrime x.1.1 x.1.2 x.2.2.1
    haveI := ValuationSubring.isAlgClosed_residueField x.1.2
    letI : DecidableEq (IsLocalRing.ResidueField x.1.2) := Classical.decEq _
    Finite ↥(ssPlaces x.1.1 1 (IsLocalRing.ResidueField x.1.2)) := by
  haveI : Fact x.1.1.Prime := ⟨x.2.1⟩
  haveI := ValuationSubring.charP_residueField_of_liesOverPrime x.1.1 x.1.2 x.2.2.1
  haveI := ValuationSubring.isAlgClosed_residueField x.1.2
  letI : DecidableEq (IsLocalRing.ResidueField x.1.2) := Classical.decEq _
  exact (ModularCurve.ssPlaces_finite x.1.1 1 (IsLocalRing.ResidueField x.1.2)).to_subtype

/-- **`Λ` is the completed `L`-function the lattice space at `x` carries**: there is a cusp eigenvector of every `B(ℓ)` there, and a
newform of level dividing `p`, matching its eigenvalue at the first good prime, whose completed `L`-function is `Λ`. -/
def LatticeL (x : LevelData) (Λ : ℂ → ℂ) : Prop :=
  haveI : Fact x.1.1.Prime := ⟨x.2.1⟩
  haveI := ValuationSubring.charP_residueField_of_liesOverPrime x.1.1 x.1.2 x.2.2.1
  letI := ZMod.algebra (IsLocalRing.ResidueField x.1.2) x.1.1
  haveI := ValuationSubring.isAlgClosed_residueField x.1.2
  haveI := residue_isAlgebraic x.1.1 x.1.2 x.2.2.1
  letI : DecidableEq (IsLocalRing.ResidueField x.1.2) := Classical.decEq _
  haveI := ss_finite x
  letI : Fintype ↥(ssPlaces x.1.1 1 (IsLocalRing.ResidueField x.1.2)) := Fintype.ofFinite _
  ∃ v : ↥(ssPlaces x.1.1 1 (IsLocalRing.ResidueField x.1.2)) → ℂ, v ≠ 0 ∧ ∑ y, v y = 0 ∧
    ∃ c : Good x.1.1 → ℂ, (∀ ℓ, ((B (IsLocalRing.ResidueField x.1.2) x.1.1 ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v = c ℓ • v) ∧
      ∃ (M : ℕ) (g : UpperHalfPlane → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ),
        M ∣ x.1.1 ∧ RH.GLnWaves.Normal (.hol 1) (1 : DirichletCharacter ℂ M) g b e η ∧
        b (firstGood x.1.1).1 = c (firstGood x.1.1) / (√(((firstGood x.1.1).1 : ℕ) : ℝ) : ℂ) ∧
        RH.GLnWaves.Complete (RH.GLnWaves.roots (1 : DirichletCharacter ℂ M) b) (RH.GLnWaves.Kind.shifts e 1 (.hol 1)) M
          (RH.GLnWaves.sign (.hol 1) e η) Λ

/-- At every level there is such a `Λ`, with every zero on the line. -/
theorem exists_latticeL (hE : RH.GLnWaves.EigenformSource) (x : LevelData) :
    ∃ Λ : ℂ → ℂ, LatticeL x Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2 := by
  haveI : Fact x.1.1.Prime := ⟨x.2.1⟩
  haveI := ValuationSubring.charP_residueField_of_liesOverPrime x.1.1 x.1.2 x.2.2.1
  letI := ZMod.algebra (IsLocalRing.ResidueField x.1.2) x.1.1
  haveI := ValuationSubring.isAlgClosed_residueField x.1.2
  haveI := residue_isAlgebraic x.1.1 x.1.2 x.2.2.1
  letI : DecidableEq (IsLocalRing.ResidueField x.1.2) := Classical.decEq _
  haveI := ss_finite x
  letI : Fintype ↥(ssPlaces x.1.1 1 (IsLocalRing.ResidueField x.1.2)) := Fintype.ofFinite _
  letI : DecidableEq ↥(ssPlaces x.1.1 1 (IsLocalRing.ResidueField x.1.2)) := Classical.decEq _
  have h2 : 1 < Fintype.card ↥(ssPlaces x.1.1 1 (IsLocalRing.ResidueField x.1.2)) := by
    rw [← Nat.card_eq_fintype_card]; exact x.2.2.2
  obtain ⟨v, hv0, hsum, c, hc, -, -, -, M, g, b, e, η, Λ, hM, hN, hb, hΛ, hz, -⟩ :=
    lattice_hp_level hE x.1.1 x.2.1 x.1.2 x.2.2.1 h2
  exact ⟨Λ, ⟨v, hv0, hsum, c, hc, M, g, b, e, η, hM, hN, hb, hΛ⟩, hz⟩

/-- **The global Hilbert–Pólya operator from the lattice spaces.** There is, for every prime level of genus at least one, the
completed `L`-function `Λ x` that its lattice space carries, and one self-adjoint operator on `ℓ²` of all their zeros together whose
eigenvalues are exactly the ordinates of those zeros: every zero of every `Λ x` is `½ + i t` for an eigenvalue `t`, and every
eigenvalue is the ordinate of such a zero. -/
theorem lattice_hilbert_polya (hE : RH.GLnWaves.EigenformSource) :
    ∃ Λ : LevelData → ℂ → ℂ, (∀ x, LatticeL x (Λ x)) ∧
      IsSelfAdjoint (gGen (fun z : (x : LevelData) × {s : ℂ // Λ x s = 0} => z.2.1.im)) ∧
      (∀ t, GIsEigenvalue (fun z : (x : LevelData) × {s : ℂ // Λ x s = 0} => z.2.1.im) t ↔
        ∃ x s, Λ x s = 0 ∧ s.im = t) ∧
      (∀ x s, Λ x s = 0 → ∃ t, GIsEigenvalue (fun z : (x : LevelData) × {s : ℂ // Λ x s = 0} => z.2.1.im) t ∧
        s = 1 / 2 + t * Complex.I) ∧
      ∀ t, GIsEigenvalue (fun z : (x : LevelData) × {s : ℂ // Λ x s = 0} => z.2.1.im) t →
        ∃ x s, Λ x s = 0 ∧ s = 1 / 2 + t * Complex.I := by
  choose Λ hL hline using exists_latticeL hE
  set ord : (x : LevelData) × {s : ℂ // Λ x s = 0} → ℝ := fun z => z.2.1.im
  have hev : ∀ t, GIsEigenvalue ord t ↔ ∃ x s, Λ x s = 0 ∧ s.im = t := fun t =>
    (gIsEigenvalue_iff (ord := ord) t).trans
      ⟨fun ⟨z, hz⟩ => ⟨z.1, z.2.1, z.2.2, hz⟩, fun ⟨x, s, hs, ht⟩ => ⟨⟨x, ⟨s, hs⟩⟩, ht⟩⟩
  refine ⟨Λ, hL, gGen_isSelfAdjoint ord, hev, fun x s hs => ⟨s.im, (hev _).2 ⟨x, s, hs, rfl⟩, ?_⟩, fun t ht => ?_⟩
  · apply Complex.ext <;> simp [hline x s hs]
  · obtain ⟨x, s, hs, hst⟩ := (hev t).1 ht
    refine ⟨x, s, hs, ?_⟩
    apply Complex.ext
    · simp [hline x s hs]
    · simp [hst]

end RH.LatticeHP
