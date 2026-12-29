import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
import Vendor.Whole.Dec28.TauSheaf.TauSheaf

/-!
# Ramanujan for `τ` from Weil II: the purity of `H¹_c` with `Sym¹⁰` coefficients

Tom, 2026-12-29: "go do all of it". `RH.TauSheaf` reduces Deligne's bound `|τ(p)| ≤ 2p^{11/2}` to two inputs at each prime
`p`: `Sym10SheafW p` (a multiset `H` of Weil numbers of weight `≤ 11` carrying the tower trace formula
`towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ`) and the tower identity `TowerLefschetz p`. Its docstring says what `H` is: the
Frobenius eigenvalues on `H¹_c(j-line ⊗ 𝔽̄_p, Sym¹⁰ R¹π_*ℚ_ℓ)`, and that the weight bound is Weil II for the weight-0 twist
`ℱ(5)`. Here that sentence is a theorem: the weights come from `Stacks.EtaleCohomology.LAdicSheaf.weightBound`
(Tag 03VH, Deligne's Weil II with Laumon's Fourier transform, compiled unconditionally in `Ports/AxiomWeil`) applied to the
`ℓ`-adic sheaf `ℱ_ρ` of a continuous representation `ρ : π₁(X, x̄) → GL_r(ℚ_ℓ)` satisfying the conclusions of Deligne's
conjecture (`HasDeligneConclusions`: Frobenius characteristic polynomials over a number field, eigenvalues of absolute value
`1`, companions at every `v ∤ p`).

* `isWeilNumber_of_mem_roots`, `norm_of_mem_roots`: `IsCharpolyMixedOfWeightLE Q ι i f` says every element of the multiset
  `(f.charpoly.map ι).roots` is a `Q`-Weil number of an integer weight `w ≤ i`, so of size `Q^{w/2}`;
* `h1cRoots`: the multiset of Frobenius eigenvalues on `H¹_c(X_k̄, ℱ_ρ ⊗ ℚ_ℓ)`, read in `ℂ` along `ι`, for `k` with `p`
  elements;
* `h1cRoots_weight`: **Weil II in degree 1**: each has size `p^{w/2}` with `w ≤ 1`;
* `Sym10SheafTwist`, `sym10SheafW_iff_twist`: the `Sym¹⁰` input written for the twisted eigenvalues, `z ↦ p⁵ z` back to
  the untwisted ones; equivalent to `Sym10SheafW` (weight `w ≤ 1` for `z` is weight `w + 10 ≤ 11` for `p⁵ z`);
* `sym10SheafW_of_weightBound`: Weil II's data for the twist and the trace identity on `H¹_c` give `Sym10SheafW p`;
* `ramanujan_of_weightBound`, `deligneBound_of_weightBound`: through `ramanujan_of_sheaf` and `deligneBound_of_sheaf`.

**What remains a hypothesis.** The purity of `H¹_c` is no longer one. What remains is
1. `hD`, the hypothesis of Weil II itself, for the weight-0 twist `ρ` of `Sym¹⁰` of the Tate module of the universal curve
   on the `j`-line: pointwise purity (Hasse at every closed point, `RH.FreyStitch.hasse_bound` in the tree for the
   untwisted traces), rationality of the Frobenius characteristic polynomials, and the `ℓ'`-adic companions;
2. `htr`, the trace identity `towerSum p n = −(pⁿ − 1) Σ_{z ∈ H¹_c-roots} (p⁵ z)ⁿ`: the Grothendieck–Lefschetz trace
   formula (`Stacks.EtaleCohomology.LAdicSheaf.traceFormula`, Tag 03V2, and its powers
   `LAdicSheaf.finsum_trace_pow_eq_of_traceFormula`, both compiled in the port) for `Sym¹⁰` on the surface
   `{4A³ + 27B² ≠ 0}`, the reduction of that surface to the `j`-line as a `𝔾_m`-family (`(A, B) ↦ (u⁴A, u⁶B)`, the factor
   `pⁿ − 1` is the trace on `H^*_c(𝔾_m)`), and the vanishing of `H⁰_c` and `H²_c` for the irreducible `Sym¹⁰`;
3. for `DeligneBound`, the tower identity `TowerLefschetz p` (where `τ` enters), as in `RH.TauSheaf`.

Follows `Vendor/Whole/Dec28/WeilDischarge/TauWeil.lean`, the parallel join through the Weil conjectures for a variety. Not
in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open Stacks.EtaleCohomology
open RH.Rank16Holonomy RH.TowerCancellation RH.TauSheaf

universe u

namespace RH.TauWeilII

/-! ### Weil numbers to sizes -/

/-- **`weightBound`'s conclusion on the multiset of roots**: if `f` is mixed of weight at most `i` along `ι`
(`IsCharpolyMixedOfWeightLE`), every element of `(f.charpoly.map ι).roots` is a `Q`-Weil number of an integer weight
`w ≤ i`. -/
theorem isWeilNumber_of_mem_roots {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : ℕ} {ι : K →+* ℂ} {i : ℤ} {f : Module.End K V} (h : IsCharpolyMixedOfWeightLE Q ι i f) :
    ∀ z ∈ (f.charpoly.map ι).roots, ∃ w : ℤ, w ≤ i ∧ IsWeilNumber Q w z := fun z hz => by
  obtain ⟨w, hw, hW⟩ := h z (isRoot_of_mem_roots hz)
  exact ⟨w, hw, hW⟩

/-- The same, as sizes: every element of `(f.charpoly.map ι).roots` has `‖z‖ = Q^{w/2}` with an integer `w ≤ i`. -/
theorem norm_of_mem_roots {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : ℕ} {ι : K →+* ℂ} {i : ℤ} {f : Module.End K V} (h : IsCharpolyMixedOfWeightLE Q ι i f) :
    ∀ z ∈ (f.charpoly.map ι).roots, ∃ w : ℤ, w ≤ i ∧ ‖z‖ = (Q : ℝ) ^ ((w : ℝ) / 2) := fun z hz => by
  obtain ⟨w, hw, hW⟩ := isWeilNumber_of_mem_roots h z hz
  exact ⟨w, hw, hW.norm_eq⟩

/-! ### The twist by `p⁵` -/

/-- Multiplying by `p⁵` raises the weight by `10`: `‖z‖ = p^{w/2}` gives `‖p⁵ z‖ = p^{(w + 10)/2}`. -/
theorem norm_pow_five_mul (p : ℕ) [hp : Fact p.Prime] (z : ℂ) (w : ℤ) (hz : ‖z‖ = (p : ℝ) ^ ((w : ℝ) / 2)) :
    ‖(p : ℂ) ^ 5 * z‖ = (p : ℝ) ^ (((w + 10 : ℤ) : ℝ) / 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [norm_mul, norm_pow, Complex.norm_natCast, hz, ← Real.rpow_natCast, ← Real.rpow_add hp0]
  congr 1
  push_cast
  ring

/-- **The `Sym¹⁰` input for the weight-0 twist** `ℱ(5)`: a multiset `H` (the Frobenius eigenvalues on `H¹_c` of the
twisted sheaf) of Weil numbers of weight `w ≤ 1` with `towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} (p⁵ z)ⁿ` for every `n ≥ 1`
(the untwisted eigenvalues are `p⁵ z`). -/
def Sym10SheafTwist (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ H : Multiset ℂ, (∀ z ∈ H, ∃ w : ℤ, w ≤ 1 ∧ ‖z‖ = (p : ℝ) ^ ((w : ℝ) / 2)) ∧
    ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (H.map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum

/-- The twisted input gives `Sym10SheafW`: the untwisted eigenvalues `p⁵ z` have weight `w + 10 ≤ 11`. -/
theorem sym10SheafW_of_twist (p : ℕ) [Fact p.Prime] (h : Sym10SheafTwist p) : Sym10SheafW p := by
  obtain ⟨H, hw, htr⟩ := h
  refine ⟨H.map fun z => (p : ℂ) ^ 5 * z, fun y hy => ?_, fun n hn => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨w, hw1, hzw⟩ := hw z hz
    exact ⟨w + 10, by omega, norm_pow_five_mul p z w hzw⟩
  · rw [htr n hn, Multiset.map_map]
    rfl

/-- Conversely, `Sym10SheafW` gives the twisted input with `H.map (· / p⁵)`: the twisted form asks nothing beyond
`Sym10SheafW`. -/
theorem sym10SheafTwist_of_W (p : ℕ) [hp : Fact p.Prime] (h : Sym10SheafW p) : Sym10SheafTwist p := by
  obtain ⟨H, hw, htr⟩ := h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp5 : (p : ℂ) ^ 5 ≠ 0 := pow_ne_zero 5 hp0
  refine ⟨H.map fun z => z / (p : ℂ) ^ 5, fun y hy => ?_, fun n hn => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨w, hw11, hzw⟩ := hw z hz
    refine ⟨w - 10, by omega, ?_⟩
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    rw [norm_div, norm_pow, Complex.norm_natCast, hzw, ← Real.rpow_natCast, ← Real.rpow_sub hp0']
    congr 1
    push_cast
    ring
  · rw [htr n hn, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [mul_div_cancel₀ z hp5]

/-- **The twisted input is `Sym10SheafW`.** -/
theorem sym10SheafW_iff_twist (p : ℕ) [Fact p.Prime] : Sym10SheafW p ↔ Sym10SheafTwist p :=
  ⟨sym10SheafTwist_of_W p, sym10SheafW_of_twist p⟩

/-! ### Weil II on `H¹_c` -/

section WeilII

attribute [local instance] HasDerivedCategory.standard

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

/-- **The Frobenius eigenvalues on `H¹_c(X_k̄, ℱ_ρ ⊗ ℚ_ℓ)`**, for `k` with `p` elements, read in `ℂ` along `ι`: the roots
of the characteristic polynomial of `π_X^*` mapped by `ι`, with multiplicity. -/
def h1cRoots {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (ι : ℚ_[ℓ] →+* ℂ) : Multiset ℂ :=
  haveI : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X
      ℓ f j kbar (LAdicSheaf.representationSheaf B X x ρ hρ) 1) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology B ℓ kbar p 1
      (hcard.trans (pow_one p).symm) hℓ X f j _ 1
  (((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p 1
    (hcard.trans (pow_one p).symm) (LAdicSheaf.representationSheaf B X x ρ hρ) 1).hom.charpoly).map ι).roots

/-- **Weil II in degree 1** (`LAdicSheaf.weightBound`, Tag 03VH, at `q = 1`, `i = 1`): for `ρ` satisfying the conclusions
of Deligne's conjecture, every Frobenius eigenvalue on `H¹_c(X_k̄, ℱ_ρ ⊗ ℚ_ℓ)` has size `p^{w/2}` with an integer
`w ≤ 1`. -/
theorem h1cRoots_weight {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (hD : ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ)
    (ι : ℚ_[ℓ] →+* ℂ) :
    ∀ z ∈ h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι, ∃ w : ℤ, w ≤ 1 ∧ ‖z‖ = (p : ℝ) ^ ((w : ℝ) / 2) := by
  intro z hz
  have : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X
      ℓ f j kbar (LAdicSheaf.representationSheaf B X x ρ hρ) 1) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology B ℓ kbar p 1
      (hcard.trans (pow_one p).symm) hℓ X f j _ 1
  have hW := (LAdicSheaf.weightBound B ℓ kbar p 1 (hcard.trans (pow_one p).symm) hℓ X f j x ρ hρ hD).1 1 ι
  obtain ⟨w, hw, hzw⟩ := norm_of_mem_roots hW z hz
  refine ⟨w, hw, ?_⟩
  rw [hzw, pow_one]

/-- **The `Sym¹⁰` input from Weil II.** Let `k` have `p` elements, `ℓ ≠ p`, and `ρ : π₁(X, x̄) → GL_r(ℚ_ℓ)` continuous with
the conclusions of Deligne's conjecture along every `ι` (`hD`; for the weight-0 twist `ℱ(5)` of `Sym¹⁰ R¹π_*ℚ_ℓ` on the
`j`-line). If along one `ι` the Frobenius eigenvalues `z` on `H¹_c(X_k̄, ℱ_ρ ⊗ ℚ_ℓ)` carry the tower trace formula
`towerSum p n = −(pⁿ − 1) Σ_z (p⁵ z)ⁿ` (`htr`: Grothendieck–Lefschetz, Tag 03V2 in the port, for `Sym¹⁰` on the surface
`{4A³ + 27B² ≠ 0}`, its `𝔾_m`-reduction to the `j`-line, and `H⁰_c = H²_c = 0`), then `Sym10SheafW p`: Weil II puts each
`z` at weight `≤ 1`, so `p⁵ z` at weight `≤ 11`. The purity is not a hypothesis. -/
theorem sym10SheafW_of_weightBound {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (hD : ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (htr : ∀ n, 1 ≤ n → (towerSum p n : ℂ) =
      -((p : ℂ) ^ n - 1) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum) :
    Sym10SheafW p :=
  sym10SheafW_of_twist p ⟨_, h1cRoots_weight B ℓ kbar p hcard hℓ X f j x ρ hρ hD ι, htr⟩

/-- **Ramanujan for `τ` at `p` from Weil II and the tower identity**: `|τ(p)| ≤ 2p^{11/2}`, with the purity of `H¹_c`
discharged by `LAdicSheaf.weightBound`. -/
theorem ramanujan_of_weightBound {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (hD : ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (htr : ∀ n, 1 ≤ n → (towerSum p n : ℂ) =
      -((p : ℂ) ^ n - 1) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum)
    (hT : TowerLefschetz p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  ramanujan_of_sheaf p
    (sym10Sheaf_of_weights p (sym10SheafW_of_weightBound B ℓ kbar p hcard hℓ X f j x ρ hρ hD ι htr)) hT

/-- **Weil II's data for the twisted `Sym¹⁰` at `p`**, for the fixed `B` and `ℓ`: a finite field `k` with `p` elements,
an algebraic closure, `ℓ ≠ p`, a connected Noetherian `X` separated of finite type over `k` with a compactification, and a
continuous `ρ : π₁(X, x̄) → GL_r(ℚ_ℓ)` with the conclusions of Deligne's conjecture along every `ι`, whose Frobenius
eigenvalues on `H¹_c` carry the tower trace formula along some `ι`. -/
def WeilIIData (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : Fintype k) (kbar : Type u) (_ : Field kbar) (_ : Algebra k kbar)
    (_ : IsAlgClosure k kbar) (_ : CharP k p) (hcard : Fintype.card k = p) (hℓ : ℓ ≠ p)
    (X : B.Scheme) (_ : IsNoetherian X.1) (_ : ConnectedSpace X.1) (f : X.1 ⟶ Spec (.of k))
    (_ : LocallyOfFiniteType f) (_ : QuasiCompact f) (_ : IsSeparated f)
    (j : CompactificationOf (Over.mk f)) (x : GeometricPoint X.1) (r : ℕ)
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ),
    (∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ) ∧
    ∃ ι : ℚ_[ℓ] →+* ℂ, ∀ n, 1 ≤ n → (towerSum p n : ℂ) =
      -((p : ℂ) ^ n - 1) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum

/-- Weil II's data give `Sym10SheafW p`. -/
theorem sym10SheafW_of_weilIIData (p : ℕ) [Fact p.Prime] (h : WeilIIData B ℓ p) : Sym10SheafW p := by
  obtain ⟨k, _, _, kbar, _, _, _, _, hcard, hℓ, X, _, _, f, _, _, _, j, x, r, ρ, hρ, hD, ι, htr⟩ := h
  exact sym10SheafW_of_weightBound B ℓ kbar p hcard hℓ X f j x ρ hρ hD ι htr

/-- **Deligne's bound for `τ` from Weil II and the tower identity at every prime `p ≥ 5`**: `DeligneBound`, with the
purity of `H¹_c` discharged by `LAdicSheaf.weightBound` (`p = 2, 3` are checked in the tree). One `ℓ` serves every
`p ≥ 5` when `ℓ ∈ {2, 3}`. -/
theorem deligneBound_of_weightBound
    (h : ∀ p, ∀ hp : p.Prime, 5 ≤ p → @WeilIIData B ℓ _ _ _ _ p ⟨hp⟩ ∧ @TowerLefschetz p ⟨hp⟩) : DeligneBound :=
  deligneBound_of_sheaf fun p hp h5 =>
    ⟨@sym10Sheaf_of_weights p ⟨hp⟩ (@sym10SheafW_of_weilIIData B ℓ _ _ _ _ p ⟨hp⟩ (h p hp h5).1), (h p hp h5).2⟩

end WeilII

end RH.TauWeilII
