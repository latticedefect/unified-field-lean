import Vendor.Whole.Dec29.WeilFamily.Sym10PointSide
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointSum
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DescentSheafTraceIdentity

/-!
# `TowerPointOrbits`: the tower sum regrouped by the closed points of `U`

Tom, 2026-12-29: "build the universal curve for tau too".

`Sym10PointSide.lean` named `TowerPointOrbits p ℓ N`: `towerSum p N`, the sum over `(A, B) ∈ 𝔽_{p^N}²` with
`4A³ + 27B² ≠ 0` of `h₁₀(a_{A,B}, p^N)`, is `Σ_{deg y ∣ N} deg y · h₁₀(s_{N/deg y}(a_y, q_y), q_y^{N/deg y})` over the
closed points `y` of `U_{𝔽_p}`. Here it is proved for `p ≥ 5`, `N ≥ 1`:

* `pointEquivOfAlgEquivOver`: the points of `W` over two `F`-isomorphic fields correspond (Mathlib's `Point.map`);
* **`traceOfFrobenius_map_of_card`**: for an elliptic `W` over a finite field `F` and a field map `σ : F → K` with
  `#K = #F^m`, `m ≥ 1`, the trace of `W.map σ` over `K` is `s_m(a_W, #F)` (the tree's `powSum`). The count of
  `RH.FreyStitch.spin_circle` over Mathlib's `FiniteField.Extension F p m`, carried to `K` by an `F`-isomorphism
  (`FiniteField.nonempty_algHom_of_finrank_dvd`), and `RH.TowerCancellation.powSum_eq`;
* `fromSpecResidueField_UBase`: the point `Spec κ(y) → U` is `Spec` of the evaluation `evalAt y`;
* **`fibreAt_eq_map`**: at the `K`-point of `U` given by a closed point `y` and an embedding `σ : κ(y) → K` (the port's
  `fieldValuedPointsEquiv`), the fibre of the universal curve is `(curveAtPoint y).map σ`, the base change of `E_y`;
* **`towerPointOrbits`**: `TowerPointOrbits p ℓ N` for `p ≥ 5`, `N ≥ 1`: the port's regrouping
  `finsum_fieldValuedPoints_eq_sum` of `U(𝔽_{p^N})` by closed points, with the summand at a point over `y` equal to
  `h₁₀(s_{N/deg y}(a_y, q_y), q_y^{N/deg y})` (`fibreAt_eq_map`, `traceOfFrobenius_map_of_card`);
* **`towerSum_eq_pointSum_sym10_orbits`**: `towerSum_eq_pointSum_sym10` with `TowerPointOrbits` discharged: given the
  Frobenius traces and determinants of `σ`, `towerSum p N` is the point side `pointSum ℓ (UToSpec 𝔽_p) x ρ N` of the
  trace formula on `U` for `Sym¹⁰ σ`;
* `orbits_check`: in the kernel, on the tree's list models over `𝔽₅` (`frobTrace`) and `𝔽₂₅ = 𝔽₅(√2)` (`frobTrace2`):
  the base change `a_{a,b}(𝔽₂₅) = s₂(a_{a,b}(𝔽₅), 5)` at every nonsingular `(a, b) ∈ 𝔽₅²`, and the `N = 2` regrouping
  of `lefschetzSum2 5 2` into the degree-one points (weight 1, `s₂`) and the degree-two Frobenius orbits (weight 2).

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius ComplexConjugate
open RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilFamily

/-! ## The trace of Frobenius after a base change of degree `m` -/

section BaseChange

/-- **The points over two `F`-isomorphic fields correspond**, through Mathlib's `Point.map`. -/
def pointEquivOfAlgEquivOver {F K L : Type*} [Field F] [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [Algebra F K] [Algebra F L] (W : WeierstrassCurve F) (e : K ≃ₐ[F] L) :
    (W.baseChange K).toAffine.Point ≃ (W.baseChange L).toAffine.Point where
  toFun := WeierstrassCurve.Affine.Point.map (W' := W) e.toAlgHom
  invFun := WeierstrassCurve.Affine.Point.map (W' := W) e.symm.toAlgHom
  left_inv P := by
    rw [WeierstrassCurve.Affine.Point.map_map]
    have : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id F K := by ext x; simp
    rw [this]
    cases P <;> rfl
  right_inv P := by
    rw [WeierstrassCurve.Affine.Point.map_map]
    have : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id F L := by ext x; simp
    rw [this]
    cases P <;> rfl

/-- **The trace of Frobenius after base change**: for an elliptic curve `W` over a finite field `F` with `q` elements and
a field map `σ : F → K` with `#K = q^m`, `m ≥ 1`, the trace of `W.map σ` over `K` is `s_m(a_W, q) = αᵐ + ᾱᵐ`. -/
theorem traceOfFrobenius_map_of_card {F K : Type} [Field F] [Finite F] [Field K] [Finite K] (σ : F →+* K)
    (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ) (hm : m ≠ 0) (hK : Nat.card K = Nat.card F ^ m) :
    (W.map σ).traceOfFrobenius = powSum W.traceOfFrobenius (Nat.card F) m := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero m := ⟨hm⟩
  let : Algebra F K := σ.toAlgebra
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have : Module.Finite F K := Module.Finite.of_finite
  have hfK : Module.finrank F K = m := by
    have h := Module.natCard_eq_pow_finrank (K := F) (V := K)
    rw [hK] at h
    exact (Nat.pow_right_injective hq h).symm
  have hfL : Module.finrank F (FiniteField.Extension F p m) = m := FiniteField.finrank_extension F p m
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := FiniteField.Extension F p m) (L := K)
    (by rw [hfK, hfL])
  have hcardL : Nat.card (FiniteField.Extension F p m) = Nat.card F ^ m := FiniteField.natCard_extension F p m
  have hbij : Function.Bijective f :=
    f.injective.bijective_of_nat_card_le (by rw [hK, hcardL])
  let e : FiniteField.Extension F p m ≃ₐ[F] K := AlgEquiv.ofBijective f hbij
  obtain ⟨α, -, hs, hp, hcount⟩ := RH.FreyStitch.spin_circle (p := p) W
  have hc := hcount m
  rw [Nat.card_congr (pointEquivOfAlgEquivOver W e)] at hc
  have hmap : W.map σ = W.baseChange K := rfl
  apply Int.cast_injective (α := ℂ)
  rw [powSum_eq W.traceOfFrobenius (Nat.card F) α (conj α) hs (by rw [hp, Int.cast_natCast]) m, hmap,
    WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card]
  push_cast
  rw [hc, hK]
  push_cast
  ring

end BaseChange

/-! ## The fibre at a `K`-point of `U` is the base change of the fibre at its closed point -/

section Fibre

variable (k : Type) [Field k]

/-- **The point `Spec κ(y) → U` is `Spec` of the evaluation at `y`.** -/
theorem fromSpecResidueField_UBase (y : UBase k) :
    (UBase k).fromSpecResidueField y = Spec.map (CommRingCat.ofHom (evalAt k y)) := by
  show (Spec (.of (Coord k))).fromSpecResidueField y = _
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp,
    Scheme.Spec.algebraMap_residueFieldIso_inv]
  rfl

variable (K : Type) [Field K] [Algebra k K]

/-- A `K`-valued point of `U` is `Spec` of its embedding of the residue field after the point `Spec κ(y) → U`. -/
theorem fieldValuedPoints_val_eq (g : fieldValuedPoints (UToSpec k) K) :
    g.1 = Spec.map (CommRingCat.ofHom (evalAt k (fieldValuedPointsEquiv (UToSpec k) K g).1) ≫
      (fieldValuedPointsEquiv (UToSpec k) K g).2.1) := by
  rw [Spec.map_comp, ← fromSpecResidueField_UBase]
  exact ((Scheme.SpecToEquivOfField K (UBase k)).symm_apply_apply g.1).symm

/-- **The fibre at a `K`-point of `U` is the base change of the fibre at its closed point**: at the point given by `y`
and `σ : κ(y) → K`, the fibre of the universal curve is `(curveAtPoint y).map σ`. -/
theorem fibreAt_eq_map (g : fieldValuedPoints (UToSpec k) K) :
    fibreAt k K ((LeanEval.AlgebraicGeometry.WeilConjectures.overHomEquivFieldValuedPoints (U k) K).symm g) =
      (curveAtPoint k (fieldValuedPointsEquiv (UToSpec k) K g).1).map
        (fieldValuedPointsEquiv (UToSpec k) K g).2.1.hom := by
  have hφ : (overHomEquiv k K
      ((LeanEval.AlgebraicGeometry.WeilConjectures.overHomEquivFieldValuedPoints (U k) K).symm g)).toRingHom =
      (fieldValuedPointsEquiv (UToSpec k) K g).2.1.hom.comp (evalAt k (fieldValuedPointsEquiv (UToSpec k) K g).1) := by
    change (Spec.preimage g.1).hom = _
    rw [fieldValuedPoints_val_eq k K g, Spec.preimage_map]
    rfl
  rw [fibreAt, fibre, hφ, curveAtPoint, WeierstrassCurve.map_map]

end Fibre

/-! ## `TowerPointOrbits` -/

section Orbits

variable (p : ℕ) [Fact p.Prime]

/-- The summand at a point `y` of `U`: `h₁₀(s_{N/deg y}(a_y, q_y), q_y^{N/deg y})`. -/
def orbitTerm (N : ℕ) (y : UBase (ZMod p)) : ℤ :=
  symTrace 10 (powSum (curveAtPoint (ZMod p) y).traceOfFrobenius (Nat.card ((UBase (ZMod p)).residueField y))
    (N / residueDegree (UToSpec (ZMod p)) y))
    ((Nat.card ((UBase (ZMod p)).residueField y) : ℤ) ^ (N / residueDegree (UToSpec (ZMod p)) y))

/-- **The summand of `towerSum` at a `𝔽_{p^N}`-point of `U` depends only on its closed point**: it is
`h₁₀(s_{N/deg y}(a_y, q_y), q_y^{N/deg y})`. -/
theorem tower_summand_eq (hp : 5 ≤ p) (N : ℕ) (hN : 1 ≤ N)
    (g : fieldValuedPoints (UToSpec (ZMod p)) (GaloisField p N)) :
    symTrace 10 (fibreAt (ZMod p) (GaloisField p N)
        ((LeanEval.AlgebraicGeometry.WeilConjectures.overHomEquivFieldValuedPoints (U (ZMod p))
          (GaloisField p N)).symm g)).traceOfFrobenius ((p : ℤ) ^ N) =
      orbitTerm p N (fieldValuedPointsEquiv (UToSpec (ZMod p)) (GaloisField p N) g).1 := by
  set c := fieldValuedPointsEquiv (UToSpec (ZMod p)) (GaloisField p N) g with hc
  set y := c.1
  set d := residueDegree (UToSpec (ZMod p)) y
  obtain ⟨hy, hdvd⟩ := isClosed_and_dvd_of_residueEmbeddings (UToSpec (ZMod p)) (GaloisField p N) y c.2
  have hfin : Module.finrank (ZMod p) (GaloisField p N) = N := GaloisField.finrank p (by omega)
  rw [hfin] at hdvd
  have hd : 0 < d := residueDegree_pos (UToSpec (ZMod p)) y hy
  have : Finite ((UBase (ZMod p)).residueField y) := finite_residueField (UToSpec (ZMod p)) y hy
  have hq : Nat.card ((UBase (ZMod p)).residueField y) = p ^ d := by
    rw [natCard_residueField_eq_natCard_pow_residueDegree (UToSpec (ZMod p)) y, Nat.card_zmod]
  have hNd : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hm : N / d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hNd
    omega
  have h2 : (2 : (UBase (ZMod p)).residueField y) ≠ 0 := by
    have : (2 : (UBase (ZMod p)).residueField y) = (evalAt (ZMod p) y) (algebraMap (ZMod p) _ 2) := by
      rw [map_ofNat, map_ofNat]
    rw [this]
    exact (map_ne_zero_iff _ ((evalAt (ZMod p) y).comp (algebraMap (ZMod p) _)).injective).2
      (two_ne_zero_zmod hp)
  have := univCurve_isElliptic (ZMod p) (two_ne_zero_zmod hp)
  have : (curveAtPoint (ZMod p) y).IsElliptic :=
    show ((univCurve (ZMod p)).map (evalAt (ZMod p) y)).IsElliptic from inferInstance
  have hK : Nat.card (GaloisField p N) = Nat.card ((UBase (ZMod p)).residueField y) ^ (N / d) := by
    rw [GaloisField.card p N (by omega), hq, ← pow_mul, hNd]
  rw [fibreAt_eq_map, traceOfFrobenius_map_of_card c.2.1.hom (curveAtPoint (ZMod p) y) (N / d) hm hK, orbitTerm]
  congr 1
  rw [hq]
  push_cast
  rw [← pow_mul, hNd]

/-- `deg y ∣ N` puts the closed point `y` in the port's finset of closed points of degree `≤ N`. -/
theorem mem_orbitFinset_iff (N : ℕ) (hN : 1 ≤ N) (y : closedPoints (UBase (ZMod p))) :
    degU p y ∣ N ↔ y ∈ (closedPointsDegreeLE (UToSpec (ZMod p)) N).filter
      (fun x => residueDegree (UToSpec (ZMod p)) x.1 ∣ N) := by
  simp only [Finset.mem_filter, closedPointsDegreeLE, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨Nat.le_of_dvd (by omega) h, h⟩, fun h => h.2⟩

/-- **`TowerPointOrbits p ℓ N` for `p ≥ 5`, `N ≥ 1`**: `towerSum p N` is
`Σ_{deg y ∣ N} deg y · h₁₀(s_{N/deg y}(a_y, q_y), q_y^{N/deg y})` over the closed points `y` of `U_{𝔽_p}`. -/
theorem towerPointOrbits (ℓ : ℕ) [Fact ℓ.Prime] (hp : 5 ≤ p) (N : ℕ) (hN : 1 ≤ N) : TowerPointOrbits p ℓ N := by
  set S := (closedPointsDegreeLE (UToSpec (ZMod p)) N).filter
    (fun x => residueDegree (UToSpec (ZMod p)) x.1 ∣ N)
  have hfin : Module.finrank (ZMod p) (GaloisField p N) = N := GaloisField.finrank p (by omega)
  have hZ : towerSum p N = ∑ x ∈ S, residueDegree (UToSpec (ZMod p)) x.1 • orbitTerm p N x.1 := by
    rw [towerSum_eq_sum_schemePoints,
      ← finsum_comp_equiv (LeanEval.AlgebraicGeometry.WeilConjectures.overHomEquivFieldValuedPoints (U (ZMod p))
        (GaloisField p N)).symm]
    have h := finsum_fieldValuedPoints_eq_sum (UToSpec (ZMod p)) (GaloisField p N) (orbitTerm p N)
    rw [hfin] at h
    rw [← h]
    exact finsum_congr fun g => tower_summand_eq p hp N hN g
  rw [TowerPointOrbits, hZ, finsum_cond_eq_sum_of_cond_iff _ (fun {y} _ => mem_orbitFinset_iff p N hN y)]
  push_cast [nsmul_eq_mul]
  rfl

end Orbits

/-! ## The point side of the trace formula for `Sym¹⁰ σ`, with the orbits discharged -/

section PointSide

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (x : GeometricPoint (UBase (ZMod p)))
  (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])

/-- **`towerSum p N` is the point side of the trace formula on `U` for `Sym¹⁰ σ`**, for `p ≥ 5` and `N ≥ 1`, given only
the Frobenius traces `a_y` and determinants `#κ(y)` of `σ`: `towerSum_eq_pointSum_sym10` with `towerPointOrbits`. -/
theorem towerSum_eq_pointSum_sym10_orbits (hp : 5 ≤ p) (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]))
    {r : ℕ} (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin r) ℚ_[ℓ])
    (hρ : ∀ g, (ρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace = sym10Char p ℓ x σ g)
    (N : ℕ) (hN : 1 ≤ N) :
    ((towerSum p N : ℤ) : ℚ_[ℓ]) = RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ρ N :=
  towerSum_eq_pointSum_sym10 p ℓ x σ htr hdet ρ hρ N (towerPointOrbits p ℓ hp N hN)

end PointSide

/-! ## A kernel check on the list models over `𝔽₅` and `𝔽₂₅` -/

section Check

/-- The Frobenius conjugate `a + b√d ↦ a − b√d` on `𝔽_p(√d)`. -/
def conj2 (p : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (z.1, (p - z.2) % p)

/-- `4A³ + 27B²` over `𝔽_p(√d)`. -/
def disc2 (p d : ℕ) (A B : ℕ × ℕ) : ℕ × ℕ :=
  add2 p (mul2 p d (4 % p, 0) (mul2 p d A (mul2 p d A A))) (mul2 p d (27 % p, 0) (mul2 p d B B))

/-- The degree-one part of the `N = 2` regrouping: `Σ_{(a, b) ∈ 𝔽_p², Δ ≠ 0} 1 · h₁₀(s₂(a_{a,b}, p), p²)`. -/
def degOnePart (p : ℕ) : ℤ :=
  ((List.range p).map fun a => ((List.range p).map fun b =>
    if (4 * a ^ 3 + 27 * b ^ 2) % p = 0 then 0
    else symTrace 10 (powSum (frobTrace p a b) p 2) ((p : ℤ) ^ 2)).sum).sum

/-- A pair `(A, B)` of elements of `𝔽_p(√d)` as a number in base `p`, to pick one point of each Frobenius orbit. -/
def key2 (p : ℕ) (A B : ℕ × ℕ) : ℕ := ((A.1 * p + A.2) * p + B.1) * p + B.2

/-- The degree-two part of the `N = 2` regrouping: one representative `(A, B)` of each Frobenius orbit
`{(A, B), (Ā, B̄)}` of size two (the one with the smaller `key2`), with weight `deg = 2`. -/
def degTwoPart (p d : ℕ) : ℤ :=
  ((elems2 p).map fun A => ((elems2 p).map fun B =>
    if disc2 p d A B = (0, 0) then 0
    else if (A, B) = (conj2 p A, conj2 p B) then 0
    else if key2 p A B < key2 p (conj2 p A) (conj2 p B) then 2 * symTrace 10 (frobTrace2 p d A B) ((p : ℤ) ^ 2)
    else 0).sum).sum

/-- **The regrouping at `p = 5`, in the kernel**: (i) at `N = 1` the tower sum is the sum over the degree-one points with
`s₁ = a`; (ii) the base change `a_{a,b}(𝔽₂₅) = s₂(a_{a,b}(𝔽₅), 5)` at every nonsingular `(a, b) ∈ 𝔽₅²`, read in the
tree's model `𝔽₂₅ = 𝔽₅(√2)`; (iii) the Frobenius trace over `𝔽₂₅` is constant on Frobenius orbits; (iv) at `N = 2`,
`lefschetzSum2 5 2 = Σ_{deg 1} 1 · h₁₀(s₂(a, 5), 25) + Σ_{deg 2} 2 · h₁₀(a_y, 25)`. -/
theorem orbits_check :
    lefschetzSum 10 5 = ((List.range 5).map fun a => ((List.range 5).map fun b =>
      if (4 * a ^ 3 + 27 * b ^ 2) % 5 = 0 then 0
      else symTrace 10 (powSum (frobTrace 5 a b) 5 1) ((5 : ℤ) ^ 1)).sum).sum ∧
    (∀ a < 5, ∀ b < 5, (4 * a ^ 3 + 27 * b ^ 2) % 5 ≠ 0 →
      frobTrace2 5 2 (a, 0) (b, 0) = powSum (frobTrace 5 a b) 5 2) ∧
    (∀ A ∈ elems2 5, ∀ B ∈ elems2 5, frobTrace2 5 2 (conj2 5 A) (conj2 5 B) = frobTrace2 5 2 A B) ∧
    lefschetzSum2 5 2 = degOnePart 5 + degTwoPart 5 2 := by
  decide +kernel

end Check

end RH.WeilFamily
