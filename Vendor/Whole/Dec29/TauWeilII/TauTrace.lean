import Vendor.Whole.Dec29.TauWeilII.TauWeilII
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCompactSupportZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants

/-!
# The Lefschetz half of the `τ` trace identity, from the port's trace formula

Tom, 2026-12-29: "go do all of it". `RH.TauWeilII.sym10SheafW_of_weightBound` takes the trace identity
`towerSum p n = −(pⁿ − 1) Σ_{z ∈ H¹_c-roots} (p⁵ z)ⁿ` (`htr`) as a hypothesis. Its Lefschetz half is proved in the
AxiomWeil port; here it is wired, and `htr` is reduced to one point-count identity on the stalks of `ρ`.

**What the port proves, used by name.**
* `Stacks.EtaleCohomology.LAdicSheaf.traceFormula` (Tag 03V2), over every finite extension `k'` of `k` inside `k̄`, fed to
  `LAdicSheaf.finsum_trace_pow_eq_of_traceFormula`: for every `N ≥ 1`,
  `Σ_{deg y ∣ N} deg y · Tr((π_y^*)^{N/deg y} | (ℱ_ρ)_ȳ) = Σᵢ (−1)ⁱ Tr((π_X^*)^N | Hⁱ_c(X_k̄, ℱ_ρ ⊗ ℚ_ℓ))`;
* `trace_rationalStalkFrobenius_representationSheaf_pow`: the stalk traces are `Tr(ρ(F_y)^m)`, `F_y` the geometric
  Frobenius at `y`;
* on a smooth curve, `LAdicSheaf.finsum_trace_pow_eq_sum_range_three` (`Hⁱ_c = 0` for `i < 0`, `i > 2`) and
  `LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_of_not_isProper` (Tag 03VL: `H⁰_c = 0` when
  `X` is not proper);
* `curveCoinvariantsInput` (Tag 03VN): `H²_c(X_k̄, ℱ_ρ) ≅ (V_ρ)_{π₁(X_k̄)}(−1)`, so `H²_c = 0` once the geometric
  monodromy has no coinvariants;
* `map_trace_pow_eq_sum_roots_map_pow`: `ι(Tr(f^N)) = Σ_{z ∈ (charpoly f).map ι roots} z^N`.

Here:
* `pointSum f x ρ N = Σ_{deg y ∣ N} deg y · Tr(ρ(F_y)^{N/deg y})`, the point side over `𝔽_{p^N}`;
* `pointSum_eq_alternating`: the trace formula for `ℱ_ρ` at `N`, any `X`;
* `pointSum_eq_neg_trace_h1c`: on a smooth non-proper curve with `H²_c = 0`, `pointSum = −Tr((π_X^*)^N | H¹_c)`;
* `subsingleton_h2c_of_coinvariants`: `H²_c = 0` from the vanishing of the geometric coinvariants;
* `TowerPointSide`: the remaining input, `towerSum p N = (p^N − 1) p^{5N} · pointSum f x ρ N` in `ℚ_ℓ`;
* `htr_of_towerPointSide`, `towerPointSide_iff_htr`: under the curve hypotheses `TowerPointSide` is equivalent to
  `TauWeilII`'s `htr` (so it asks nothing beyond it);
* `sym10SheafW_of_towerPointSide`, `ramanujan_of_towerPointSide`;
* `TraceData`, `sym10SheafW_of_traceData`, `deligneBound_of_traceData`: the data at each `p` with `H²_c = 0` from the
  coinvariants, and `DeligneBound` from them and the tower identity at every `p ≥ 5`.

**What remains.** `TowerPointSide` is the stalk identification (a) and the `𝔾_m` factor (c) together: the twisted stalk
traces of `ρ` over the points of the `j`-line of degree dividing `N`, times `p^{5N}`, are the `Sym¹⁰` traces
`h₁₀(a_E, p^N)` of the curves they carry (counted with `1/#Aut E`), and the `(A, B)` surface `{4A³ + 27B² ≠ 0}` over each
is a `𝔾_m`-torsor (`(A, B) ↦ (u⁴A, u⁶B)`) contributing `p^N − 1`. They are stated together because neither the port nor the
tree has a map from the closed points of an `X : B.Scheme` to the tree's `(A, B) ∈ GaloisField p N`. The vanishing (b) is
split: `H⁰_c` is the port's theorem (Tag 03VL), `H²_c` is reduced to the geometric coinvariants of `ρ` (Tag 03VN), which
vanish for the irreducible nontrivial `Sym¹⁰` of the `SL₂` monodromy, a hypothesis. The geometric data (a smooth
non-proper geometrically connected curve, a lift `φ` of `Frob⁻¹`) and `hD` stay, as in `TauWeilII`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Polynomial
open Stacks.EtaleCohomology Stacks.Frobenius
open RH.Rank16Holonomy RH.TowerCancellation RH.TauSheaf RH.TauWeilII

universe u

namespace RH.TauWeilII

section Trace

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

/-- **The point side of the trace formula for `ℱ_ρ` over the degree-`N` extension**:
`Σ_{deg y ∣ N} deg y · Tr(ρ(F_y)^{N/deg y})`, the sum over the closed points `y` of `X` whose degree divides `N` (the
`𝔽_{p^N}`-points of `X`, grouped into Frobenius orbits). -/
def pointSum {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : GeometricPoint X) {r : ℕ} (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[ℓ])
    (N : ℕ) : ℚ_[ℓ] :=
  ∑ᶠ (y : closedPoints X) (_ : residueDegree f y.1 ∣ N), (residueDegree f y.1 : ℚ_[ℓ]) *
    ((ρ (geometricFrobeniusFamily f x y)).val ^ (N / residueDegree f y.1)).trace

/-- **The trace formula for `ℱ_ρ` at `N`** (Tag 03V2 over every finite extension, by
`LAdicSheaf.finsum_trace_pow_eq_of_traceFormula` and `LAdicSheaf.traceFormula`; the stalk traces by
`trace_rationalStalkFrobenius_representationSheaf_pow`): `pointSum f x ρ N = Σᵢ (−1)ⁱ Tr((π_X^*)^N | Hⁱ_c)`. -/
theorem pointSum_eq_alternating {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (N : ℕ) (hN : N ≠ 0) :
    pointSum ℓ f x ρ N =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
          (LAdicSheaf.representationSheaf B X x ρ hρ) i).hom ^ N) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  rw [← LAdicSheaf.finsum_trace_pow_eq_of_traceFormula B X ℓ f j kbar p q hcard _
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) N hN]
  · refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow B X x f ρ hρ y]
  · have : IsAlgClosure k' kbar := ⟨this, Algebra.IsAlgebraic.tower_top (K := k) k'⟩
    exact (LAdicSheaf.traceFormula B (fieldExtensionScheme B X f k') ℓ
      (pullback.snd f (specAlgebraMap k k')) (compactificationFieldBaseChange f j k') kbar p q'
      hcard' hℓ _).2.2

/-- **On a smooth non-proper curve with `H²_c = 0` the point side is `−Tr((π_X^*)^N | H¹_c)`**: `Hⁱ_c = 0` outside
`0 ≤ i ≤ 2` (`LAdicSheaf.finsum_trace_pow_eq_sum_range_three`) and `H⁰_c = 0` (Tag 03VL,
`LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_of_not_isProper`). -/
theorem pointSum_eq_neg_trace_h1c {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hf : ¬ IsProper f) (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (h2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) 2))
    (N : ℕ) (hN : N ≠ 0) :
    pointSum ℓ f x ρ N = -LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
          (LAdicSheaf.representationSheaf B X x ρ hρ) 1).hom ^ N) := by
  have h0 := LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_of_not_isProper
    B X ℓ f j kbar hf x ρ hρ
  rw [pointSum_eq_alternating B ℓ kbar p q hcard hℓ X f j x ρ hρ N hN,
    LAdicSheaf.finsum_trace_pow_eq_sum_range_three B X ℓ f j kbar p q hcard _ N]
  have hz0 : LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
        (LAdicSheaf.representationSheaf B X x ρ hρ) ((0 : ℕ) : ℤ)).hom ^ N) = 0 := by
    rw [Subsingleton.elim ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
      p q hcard (LAdicSheaf.representationSheaf B X x ρ hρ) ((0 : ℕ) : ℤ)).hom ^ N) 0, map_zero]
  have hz2 : LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
        (LAdicSheaf.representationSheaf B X x ρ hρ) ((2 : ℕ) : ℤ)).hom ^ N) = 0 := by
    rw [Subsingleton.elim ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
      p q hcard (LAdicSheaf.representationSheaf B X x ρ hρ) ((2 : ℕ) : ℤ)).hom ^ N) 0, map_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hz0, hz2]
  norm_num
  rfl

/-- **`H²_c = 0` from the geometric coinvariants** (Tag 03VN, `curveCoinvariantsInput`): on a smooth geometrically
connected curve, `H²_c(X_k̄, ℱ_ρ ⊗ ℚ_ℓ)` is isomorphic to the coinvariants of `ρ` under `π₁(X_k̄) = ker(π₁(X) → Gal)`;
if those vanish, so does `H²_c`. `φ` is a lift of the inverse Frobenius of `k`. -/
theorem subsingleton_h2c_of_coinvariants {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (φ : EtaleFundamentalGroup X.1 x)
    (hφ : etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p q hcard (x.map f))⁻¹)
    (hcoinv : Subsingleton (Representation.Coinvariants ((matrixRepresentation ρ).comp
      (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype))) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) 2) := by
  obtain ⟨e, -⟩ := curveCoinvariantsInput B X ℓ k f j kbar p q hcard hℓ x ρ hρ φ hφ
  exact e.toEquiv.subsingleton

/-- **The remaining point-count input** (the stalk identification and the `𝔾_m` factor): for every `N ≥ 1`,
`towerSum p N = (p^N − 1) · p^{5N} · pointSum f x ρ N` in `ℚ_ℓ`. For `ρ` the weight-0 twist of `Sym¹⁰` on the `j`-line,
`p^{5N}` untwists the stalk traces into `h₁₀(a_E, p^N)` and `p^N − 1` is the `𝔾_m`-fibre of the `(A, B)` surface. -/
def TowerPointSide {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : GeometricPoint X) {r : ℕ} (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[ℓ])
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ N, 1 ≤ N → ((towerSum p N : ℤ) : ℚ_[ℓ]) = ((p : ℚ_[ℓ]) ^ N - 1) * (p : ℚ_[ℓ]) ^ (5 * N) * pointSum ℓ f x ρ N

/-- `ι` of the trace of `(π_X^*)^N` on `H¹_c` is the `N`-th power sum of `h1cRoots`. -/
theorem map_trace_pow_h1c {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (ι : ℚ_[ℓ] →+* ℂ) (N : ℕ) :
    haveI : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X
        ℓ f j kbar (LAdicSheaf.representationSheaf B X x ρ hρ) 1) :=
      LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology B ℓ kbar p 1
        (hcard.trans (pow_one p).symm) hℓ X f j _ 1
    ι (LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p 1
          (hcard.trans (pow_one p).symm) (LAdicSheaf.representationSheaf B X x ρ hρ) 1).hom ^ N)) =
      ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map (· ^ N)).sum := by
  have : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X
      ℓ f j kbar (LAdicSheaf.representationSheaf B X x ρ hρ) 1) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology B ℓ kbar p 1
      (hcard.trans (pow_one p).symm) hℓ X f j _ 1
  unfold h1cRoots
  exact map_trace_pow_eq_sum_roots_map_pow ι _ N

/-- **`htr` from the point side.** On a smooth non-proper curve with `H²_c = 0`, `TowerPointSide` gives `TauWeilII`'s
trace identity `towerSum p N = −(p^N − 1) Σ_{z ∈ h1cRoots} (p⁵ z)^N` along every `ι`. -/
theorem htr_of_towerPointSide {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hf : ¬ IsProper f) (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (h2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) 2))
    (hpt : TowerPointSide ℓ f x ρ p) (ι : ℚ_[ℓ] →+* ℂ) :
    ∀ n, 1 ≤ n → (towerSum p n : ℂ) =
      -((p : ℂ) ^ n - 1) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum := by
  intro n hn
  have hP := pointSum_eq_neg_trace_h1c B ℓ kbar p 1 (hcard.trans (pow_one p).symm) hℓ X f hf j x ρ hρ h2 n
    (by omega)
  have hT := congrArg ι (hpt n hn)
  rw [hP, map_intCast] at hT
  rw [hT]
  simp only [map_mul, map_sub, map_pow, map_natCast, map_one, map_neg]
  rw [map_trace_pow_h1c B ℓ kbar p hcard hℓ X f j x ρ hρ ι n]
  have hmul : ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum =
      (p : ℂ) ^ (5 * n) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map (· ^ n)).sum := by
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [mul_pow, ← pow_mul]
  rw [hmul]
  ring

/-- **The point side is exactly `htr`**: under the curve hypotheses, `TowerPointSide` holds iff `TauWeilII`'s trace
identity holds along `ι` (`ι` is injective), so the reduction asks nothing beyond `htr`. -/
theorem towerPointSide_iff_htr {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hf : ¬ IsProper f) (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (h2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) 2))
    (ι : ℚ_[ℓ] →+* ℂ) :
    TowerPointSide ℓ f x ρ p ↔ ∀ n, 1 ≤ n → (towerSum p n : ℂ) =
      -((p : ℂ) ^ n - 1) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ n).sum := by
  refine ⟨fun hpt => htr_of_towerPointSide B ℓ kbar p hcard hℓ X f hf j x ρ hρ h2 hpt ι, fun htr N hN => ?_⟩
  apply ι.injective
  have hP := pointSum_eq_neg_trace_h1c B ℓ kbar p 1 (hcard.trans (pow_one p).symm) hℓ X f hf j x ρ hρ h2 N
    (by omega)
  rw [hP, map_intCast, htr N hN]
  simp only [map_mul, map_sub, map_pow, map_natCast, map_one, map_neg]
  rw [map_trace_pow_h1c B ℓ kbar p hcard hℓ X f j x ρ hρ ι N]
  have hmul : ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map fun z => ((p : ℂ) ^ 5 * z) ^ N).sum =
      (p : ℂ) ^ (5 * N) * ((h1cRoots B ℓ kbar p hcard hℓ X f j x ρ hρ ι).map (· ^ N)).sum := by
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [mul_pow, ← pow_mul]
  rw [hmul]
  ring

/-- **The `Sym¹⁰` input from Weil II and the trace formula.** On a smooth non-proper curve over `k` with `p` elements,
for `ρ` with the conclusions of Deligne's conjecture (`hD`) and `H²_c = 0`, the point-count input `TowerPointSide` gives
`Sym10SheafW p`: the Lefschetz half by the port's trace formula, the purity by `weightBound`. -/
theorem sym10SheafW_of_towerPointSide {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hf : ¬ IsProper f) (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (hD : ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ)
    (h2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) 2))
    (hpt : TowerPointSide ℓ f x ρ p) (ι : ℚ_[ℓ] →+* ℂ) :
    Sym10SheafW p :=
  sym10SheafW_of_weightBound B ℓ kbar p hcard hℓ X f j x ρ hρ hD ι
    (htr_of_towerPointSide B ℓ kbar p hcard hℓ X f hf j x ρ hρ h2 hpt ι)

/-- **Ramanujan for `τ` at `p` from Weil II, the trace formula and the tower identity**: `|τ(p)| ≤ 2p^{11/2}`. -/
theorem ramanujan_of_towerPointSide {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar]
    [Algebra k kbar] [IsAlgClosure k kbar] (p : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hf : ¬ IsProper f) (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (hD : ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ)
    (h2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) 2))
    (hpt : TowerPointSide ℓ f x ρ p) (ι : ℚ_[ℓ] →+* ℂ) (hT : TowerLefschetz p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  ramanujan_of_sheaf p
    (sym10Sheaf_of_weights p (sym10SheafW_of_towerPointSide B ℓ kbar p hcard hℓ X f hf j x ρ hρ hD h2 hpt ι)) hT

/-- **The data at `p`, with the trace formula discharged**: a smooth non-proper geometrically connected curve `X` over a
field `k` with `p` elements (`ℓ ≠ p`), a lift `φ` of the inverse Frobenius, and a continuous `ρ` with the conclusions of
Deligne's conjecture, no geometric coinvariants, and the point-count input `TowerPointSide`. -/
def TraceData (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : Fintype k) (kbar : Type u) (_ : Field kbar) (_ : Algebra k kbar)
    (_ : IsAlgClosure k kbar) (_ : CharP k p) (hcard : Fintype.card k = p) (_ : ℓ ≠ p)
    (X : B.Scheme) (_ : IsNoetherian X.1) (_ : ConnectedSpace X.1) (f : X.1 ⟶ Spec (.of k))
    (_ : LocallyOfFiniteType f) (_ : QuasiCompact f) (_ : IsSeparated f) (_ : SmoothOfRelativeDimension 1 f)
    (_ : ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar)))))
    (_ : ¬ IsProper f) (_ : CompactificationOf (Over.mk f)) (x : GeometricPoint X.1) (r : ℕ)
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]) (_ : Continuous ρ) (φ : EtaleFundamentalGroup X.1 x),
    etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p 1 (hcard.trans (pow_one p).symm) (x.map f))⁻¹ ∧
    (∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ) ∧
    Subsingleton (Representation.Coinvariants ((matrixRepresentation ρ).comp
      (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype)) ∧
    TowerPointSide ℓ f x ρ p

/-- The data give `Sym10SheafW p` (any embedding `ℚ_ℓ → ℂ` serves; one exists since `#ℚ_ℓ = #ℂ`). -/
theorem sym10SheafW_of_traceData (p : ℕ) [Fact p.Prime] (ι : ℚ_[ℓ] →+* ℂ) (h : TraceData B ℓ p) :
    Sym10SheafW p := by
  obtain ⟨k, _, _, kbar, _, _, _, _, hcard, hℓ, X, _, _, f, _, _, _, _, _, hf, j, x, r, ρ, hρ, φ, hφ, hD,
    hcoinv, hpt⟩ := h
  exact sym10SheafW_of_towerPointSide B ℓ kbar p hcard hℓ X f hf j x ρ hρ hD
    (subsingleton_h2c_of_coinvariants B ℓ kbar p 1 (hcard.trans (pow_one p).symm) hℓ X f j x ρ hρ φ hφ hcoinv)
    hpt ι

/-- **Deligne's bound for `τ` from Weil II and the trace formula**: `TraceData` and the tower identity at every prime
`p ≥ 5` give `DeligneBound` (`p = 2, 3` are checked in the tree). One `ℓ ∈ {2, 3}` serves every `p ≥ 5`. -/
theorem deligneBound_of_traceData (ι : ℚ_[ℓ] →+* ℂ)
    (h : ∀ p : ℕ, ∀ hp : p.Prime, 5 ≤ p → haveI : Fact p.Prime := ⟨hp⟩; TraceData B ℓ p ∧ TowerLefschetz p) :
    DeligneBound :=
  deligneBound_of_sheaf fun p hp h5 =>
    haveI : Fact p.Prime := ⟨hp⟩
    ⟨sym10Sheaf_of_weights p (sym10SheafW_of_traceData B ℓ p ι (h p hp h5).1), (h p hp h5).2⟩

end Trace

end RH.TauWeilII
