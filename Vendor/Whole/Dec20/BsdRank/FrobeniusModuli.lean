import Mathlib
import Vendor.Whole.Dec20.BsdRank.QuotientShtuka
import Vendor.Whole.Dec14.CdBalance.CdSSGenus

/-!
# The moduli of the rank proof: points of the reduced curve, glued by the graph of Frobenius

In OpenAI's rank proof, at a coincidence over a good prime `p` the two reduced coordinates lie on the graph
`(π_p^j Q, Q)` of Frobenius. This file makes that the moduli of the shtuka of `QuotientShtuka`:

* `frobPt W L`: for a Weierstrass curve `W` over `𝔽_p` (the reduction of `E` at `p`) and a finite field `L ⊇ 𝔽_p`, the
  `p`-power Frobenius on `W(L)`, Mathlib's `Point.map` of `frobeniusAlgHom`; it is injective, so a permutation of the
  finite set `W(L)` (`finite_point`, `frobPt_bijective`).
* `frobModuli W L`: the `LegModuli` with classes `W(L)`, rank `2`, and one-leg step at `p` the graph of Frobenius,
  `hecke p Q Q' = [π Q = Q']`.
* `frobModuli_pointFrobeniusAt`: its Frobenius equation at `p` in the point form of the record
  (`LegModuli.PointFrobeniusAt`, as for the Čerednik–Drinfeld shtuka), with `Φ = π`.
* `trace_heckeOp_pow`: the trace of the `j`-th power of the one-leg operator is the number of fixed points of `πʲ`,
  the intersection `Γ₀ · Γ_j` of the paper's Example of two graphs; `frobPt_iterate_some`: `πʲ` raises both
  coordinates to the `pʲ`-th power, so its fixed points are the points with coordinates fixed by `x ↦ x^{pʲ}`.
* `frobShtuka`: the common quotient mod `pᵏ` of `QuotientShtuka`, balanced with `∞` as a leg at `p^{−k}`, with this
  moduli, is a `RH.CdBalance.AbsShtukaInfPt (Fin 2)` with leg `p` and `Φ = π`.

On the proof path: this is the moduli that `quotShtuka` asked for, in the point form the record already uses for the
supersingular genus; the paper's intersections `Γ₀ · Γ_j` are the traces of its Hecke powers.
-/

set_option autoImplicit false

namespace RH.BsdRank

open RH.AbsoluteShtuka RH.CdBalance WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) (L : Type) [Field L] [Fintype L] [DecidableEq L]
  [Algebra (ZMod p) L]

/-- **Frobenius on the points of the reduced curve:** `(x, y) ↦ (x^p, y^p)` on `W(L)`. -/
noncomputable def frobPt : (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom (ZMod p) L)

theorem frobPt_injective : Function.Injective (frobPt W L) :=
  Affine.Point.map_injective (W' := W) _

/-- The coordinates of a point, `none` at the origin. -/
def ptCoord : (W.baseChange L).toAffine.Point → Option (L × L)
  | 0 => none
  | Affine.Point.some x y _ => some (x, y)

theorem ptCoord_injective : Function.Injective (ptCoord W L) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy
  · rfl
  · simp [ptCoord] at hxy
  · simp [ptCoord] at hxy
  · simp only [ptCoord, Option.some.injEq, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    rfl

/-- `W(L)` is finite. -/
theorem finite_point : Finite (W.baseChange L).toAffine.Point :=
  Finite.of_injective _ (ptCoord_injective W L)

theorem frobPt_bijective : Function.Bijective (frobPt W L) := by
  have := finite_point W L
  exact (Finite.injective_iff_bijective).1 (frobPt_injective W L)

/-- `πʲ` raises both coordinates to the `pʲ`-th power. -/
theorem frobPt_iterate_some (j : ℕ) {x y : L} (h : (W.baseChange L).toAffine.Nonsingular x y) :
    ∃ h' : (W.baseChange L).toAffine.Nonsingular (x ^ (p ^ j)) (y ^ (p ^ j)),
      (frobPt W L)^[j] (Affine.Point.some x y h) = Affine.Point.some _ _ h' := by
  induction j with
  | zero => exact ⟨by simpa using h, by simp⟩
  | succ j ih =>
    obtain ⟨h', e⟩ := ih
    rw [Function.iterate_succ_apply', e]
    have hm := Affine.Point.map_some (W' := W) (FiniteField.frobeniusAlgHom (ZMod p) L) h'
    have hc : Fintype.card (ZMod p) = p := ZMod.card p
    simp only [FiniteField.frobeniusAlgHom_apply, hc, ← pow_mul, ← pow_succ] at hm
    exact ⟨_, hm⟩

open Classical in
/-- **The moduli:** classes the points of `W(L)`, rank `2`, one-leg step at `p` the graph of Frobenius. -/
noncomputable def frobModuli : LegModuli where
  X := (W.baseChange L).toAffine.Point
  instFintype := @Fintype.ofFinite _ (finite_point W L)
  instDecEq := Classical.decEq _
  rank := 2
  hecke ℓ Q Q' := if ℓ = p ∧ frobPt W L Q = Q' then 1 else 0

open Classical in
theorem frobModuli_hecke (Q Q' : (frobModuli W L).X) :
    (frobModuli W L).hecke p Q Q' = if frobPt W L Q = Q' then 1 else 0 := by
  unfold frobModuli
  dsimp only
  by_cases h : frobPt W L Q = Q' <;> simp [h]

/-- **The Frobenius equation at the leg `p`, point form:** through the identity, the one-leg step at `p` is the map
`π` of the points. -/
theorem frobModuli_pointFrobeniusAt :
    (frobModuli W L).PointFrobeniusAt p (frobPt W L) (fun Q : (frobModuli W L).X => Q) := by
  refine ⟨fun _ _ h => h, frobPt W L, fun i j => ?_, fun _ => rfl⟩
  rw [frobModuli_hecke]
  congr

/-- Powers of a permutation matrix: `(P_τ)ʲ = P_{τʲ}`. -/
theorem permMatrix_pow {X : Type} [Fintype X] [DecidableEq X] (τ : X → X) (j : ℕ) :
    (Matrix.of fun i k : X => if τ i = k then (1 : ℚ) else 0) ^ j =
      Matrix.of fun i k : X => if τ^[j] i = k then (1 : ℚ) else 0 := by
  induction j with
  | zero =>
    ext i k
    by_cases h : i = k <;> simp [h]
  | succ j ih =>
    rw [pow_succ, ih]
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Function.iterate_succ_apply']
    rw [Finset.sum_eq_single (τ^[j] i)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

open Classical in
/-- **The intersections `Γ₀ · Γ_j` are traces:** the trace of the `j`-th power of the one-leg operator at `p` is the
number of points fixed by `πʲ`. -/
theorem trace_heckeOp_pow (j : ℕ) :
    ((frobModuli W L).heckeOp p ^ j).trace =
      ((Finset.univ.filter fun Q : (frobModuli W L).X => (frobPt W L)^[j] Q = Q).card : ℚ) := by
  set τ : (frobModuli W L).X → (frobModuli W L).X := fun Q => frobPt W L Q with hτ
  have hop : (frobModuli W L).heckeOp p =
      Matrix.of fun i k : (frobModuli W L).X => if τ i = k then (1 : ℚ) else 0 := by
    ext i k
    simp only [LegModuli.heckeOp, Matrix.of_apply, frobModuli_hecke]
    have h' : (frobPt W L i = k) = (τ i = k) := rfl
    by_cases h : τ i = k
    · rw [if_pos h, if_pos (h' ▸ h)]; simp
    · rw [if_neg h, if_neg (h' ▸ h)]; simp
  rw [hop, permMatrix_pow τ j, Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_boole]
  rfl

/-- **The shtuka of the rank proof at `p`, point form.** The common quotient mod `pᵏ` in `ℝ²`, balanced with `∞` as a
leg at scale `p^{−k}`, with the points of `W(L)` glued by the graph of Frobenius as moduli and `Φ = π`. Both lattices
go to the origin, which `π` fixes. -/
noncomputable def frobShtuka {k : ℕ} (hk : 0 < k) :
    AbsShtukaInfPt (Fin 2) (W.baseChange L).toAffine.Point (frobPt W L) where
  toInfModification := quotInf (pow_pos (Fact.out : p.Prime).pos k) ((p ^ k : ℕ) : ℝ)⁻¹
    (inv_pos.2 (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k))
  leg := p
  legs_eq := by
    rw [quotInf_legs, Nat.primeFactors_pow _ hk.ne', (Fact.out : p.Prime).primeFactors]
  balancedInf := quotInf_balanced _
  moduli := frobModuli W L
  cls _ := (0 : (W.baseChange L).toAffine.Point)
  counted := by
    unfold frobModuli
    dsimp only
    simp [map_zero]
  pt := fun Q => Q
  frobenius := frobModuli_pointFrobeniusAt W L

/-- `frobShtuka` has leg `p`, its finite indices are `pᵏ` and `1`, and `degChangeInf = 0`. -/
theorem frobShtuka_spec {k : ℕ} (hk : 0 < k) :
    (frobShtuka W L hk).leg = p ∧ (frobShtuka W L hk).down = p ^ k ∧ (frobShtuka W L hk).up = 1 ∧
      degChangeInf (frobShtuka W L hk).toLegModification (Fintype.card (Fin 2)) (frobShtuka W L hk).scale = 0 := by
  refine ⟨rfl, ?_, ?_, (frobShtuka W L hk).degChangeInf_eq_zero⟩
  · change (mapLeg (quotMod _) castZ castZ_injective).down = _
    rw [mapLeg_down, quotMod_down]
  · change (mapLeg (quotMod _) castZ castZ_injective).up = _
    rw [mapLeg_up, quotMod_up]

end RH.BsdRank
