import Vendor.Whole.Dec28.WeilDischarge.WeilDischarge
import Vendor.Whole.Dec28.TauSheaf.TauSheaf

/-!
# Ramanujan for `τ` from the Weil conjectures and Deligne's occurrence

Tom, 2026-12-29: "wire TauSheaf". `RH.TauSheaf` reduces Deligne's bound `|τ(p)| ≤ 2p^{11/2}` to two inputs at each prime:
`Sym10Sheaf p` (a multiset `H` of size at most `p^{11/2}` carrying the tower trace formula
`towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ`) and the tower identity `TowerLefschetz p`. The size bound is the Weil conjectures
once `H` lives in the cohomology of a variety: Deligne (1969) puts the Frobenius eigenvalues of `Sym¹⁰` of the universal
elliptic curve inside `H¹¹` of the Kuga–Sato variety, a smooth proper variety of dimension 11 over `𝔽_p`.

* `Sym10Occurs p`: `H` with the tower trace formula sits inside the weight-11 multiset `A 11` of every system of Weil
  multisets of some smooth proper geometrically irreducible `X` of dimension `d ≥ 6` over a field with `p` elements;
* `sym10SheafW_of_occurs`: then every `z ∈ H` has `‖z‖ = p^{11/2}` exactly, by AxiomMath's `weil_conjectures`
  (`RH.WeilDischarge.weilConjectures`), so `Sym10SheafW p` holds with `w = 11`;
* `ramanujan_of_occurs`, `deligneBound_of_occurs`: with the tower identity, `|τ(p)| ≤ 2p^{11/2}` at `p`, and
  `DeligneBound` from both inputs at every `p ≥ 5`.

The Weil conjectures are no longer an input; what remains is the occurrence (`Sym10Occurs`) and the tower identity. Not in
`Vendor.lean`: it imports the AxiomWeil port (see `WeilDischarge.lean`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open RH.Rank16Holonomy RH.TowerCancellation RH.TauSheaf

namespace RH.WeilDischarge

/-- The conclusion of the Weil conjectures for one variety `X` of dimension `d` over `F` and one choice of multisets `A`
(the body of `WeilConjecturesStatement`). -/
def WeilMultisets (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F))) (d : ℕ) (A : ℕ → Multiset ℂ) : Prop :=
  A 0 = {1} ∧
    (∀ i ≤ 2 * d, A (2 * d - i) = (A i).map (Nat.card F ^ d / · : ℂ → ℂ) ∧
      (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
      ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
    ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
      Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) =
      ∑ i ∈ Finset.Iic (2 * d), (-1) ^ i * ((A i).map (· ^ Module.finrank F E)).sum

/-- **Deligne's occurrence for `τ` at `p`**: a multiset `H` carrying the tower trace formula
`towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ`, inside the weight-11 multiset of every system of Weil multisets of some smooth
proper geometrically irreducible variety of dimension `d ≥ 6` over a field with `p` elements (the Kuga–Sato variety). -/
def Sym10Occurs (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ H : Multiset ℂ, (∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (H.map (· ^ n)).sum) ∧
    ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = p) (X : Over (Spec (.of F)))
      (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom) (d : ℕ) (_ : SmoothOfRelativeDimension d X.hom),
      11 ≤ 2 * d ∧ ∀ A : ℕ → Multiset ℂ, WeilMultisets F X d A → H ≤ A 11

/-- `√(p¹¹) = p^{11/2}`. -/
theorem sqrt_pow_eleven (p : ℕ) : √((p : ℝ) ^ 11) = (p : ℝ) ^ ((11 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  norm_num

/-- **The occurrence gives the `Sym¹⁰` input in `weightBound`'s form, by the Weil conjectures**: every `z ∈ H` has
`‖z‖ = p^{11/2}`, weight exactly `11`. -/
theorem sym10SheafW_of_occurs (p : ℕ) [Fact p.Prime] (h : Sym10Occurs p) : Sym10SheafW p := by
  obtain ⟨H, htr, F, _, _, hF, X, _, _, d, _, hd, hH⟩ := h
  obtain ⟨A, hA⟩ := weilConjectures F X d
  refine ⟨H, fun z hz => ⟨11, le_rfl, ?_⟩, htr⟩
  have hzA : z ∈ A 11 := Multiset.mem_of_le (hH A hA) hz
  have hz' := ((hA.2.1 11 hd).2.2 z hzA).2
  rw [hz', hF]
  push_cast
  exact sqrt_pow_eleven p

/-- **Ramanujan for `τ` at `p` from Deligne's occurrence and the tower identity**: `|τ(p)| ≤ 2p^{11/2}`, the Weil
conjectures discharged. -/
theorem ramanujan_of_occurs (p : ℕ) [Fact p.Prime] (hO : Sym10Occurs p) (hT : TowerLefschetz p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  ramanujan_of_sheaf p (sym10Sheaf_of_weights p (sym10SheafW_of_occurs p hO)) hT

/-- **Deligne's bound for `τ` from the occurrence and the tower identity at every prime `p ≥ 5`**, the Weil conjectures
discharged (`p = 2, 3` are checked in the tree). -/
theorem deligneBound_of_occurs
    (h : ∀ p, ∀ hp : p.Prime, 5 ≤ p → @Sym10Occurs p ⟨hp⟩ ∧ @TowerLefschetz p ⟨hp⟩) : DeligneBound :=
  deligneBound_of_sheaf fun p hp h5 =>
    ⟨@sym10Sheaf_of_weights p ⟨hp⟩ (@sym10SheafW_of_occurs p ⟨hp⟩ (h p hp h5).1), (h p hp h5).2⟩

end RH.WeilDischarge
