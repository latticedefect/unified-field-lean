import Vendor.Whole.Jan01.PlaneSeven.Electron197
import Vendor.Whole.Dec23.DeuringBridge.CMSplit

/-!
# The curve at 197: the Frobenius of `y² = x³ + 4x² + 2x` anticommutes with `√−2` and squares to `−197`

Tom, 2027-01-01: "Build it at 197".

`cm8`, `y² = x³ + 4x² + 2x`, `j = 8000`, has multiplication by `√−2`: the tree's `α` of `RH.OggShtuka.cm8_alpha`, Vélu's 2-isogeny with kernel `(0, 0)` followed by the twist
`u² = −2`, with `α² = −2` (`cm8_alpha_sq`). At 197, `−2` is not a square, so `u¹⁹⁷ = −u`, and the Frobenius turns `α` round.

**Used by name.** `RH.OggShtuka.cm8_alpha`, `cm8_alpha_sq`, `cm8_isElliptic`, `frobPt`, `frobPt_some`; `RH.KleinCount.trace_eq_zero_of_anticomm` and the proof of
`RH.KleinCount.natCard_cm7`, word for word, with the 3-adic Tate module in place of the 2-adic one (the kernel of `α` is 2-torsion); the FLT tree's
`trace_frobenius_tateModule_eq_card_add_one_sub`, `card_torsion_of_isAlgClosed`; `RH.FrobeniusCount.frobenius_charPoly_ap`.

**Proved here**, no hypothesis.
* `cm8_map_frobenius`: the Frobenius fixes the curve. **`cm8_anticomm197`**: in characteristic 197, `π(αP) = −α(πP)`, `α² = −2`, and `α` kills only 2-torsion.
* **`natCard_cm8_197`**: `#E(𝔽₁₉₇) = 198 = 197 + 1`: the trace of Frobenius on the 3-adic Tate module is 0, as it anticommutes there with the injective `α`.
* **`frobenius197_relations`**: on the points of `E` over an algebraic closure of `𝔽₁₉₇`, the Frobenius `π` and the transported `α` satisfy `π² = −197`, `α² = −2`, `πα = −απ`:
  the relations of `j` and `i` in the `√−2` cell `O197` of the network at 197 (`Electron197.relations197`).
* **`electron_level_frobenius`**: the curve's relations and the cell's half-turn together: the Frobenius at 197 satisfies the relations of `π`, and `π/√197` is `crossM`, which makes
  the electron's pass.

**What is not here.** That the endomorphism ring of this curve is `O197` (Deuring's correspondence for this cell): the relations show that `α` and `π` generate a copy of the order
`ℤ⟨i, j⟩`, of index 8 in `O197`, but the map is not built.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open WeierstrassCurve WeierstrassCurve.Affine RH.OggShtuka QuaternionAlgebra

/-- The Frobenius fixes `cm8`. -/
theorem cm8_map_frobenius {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] :
    (cm8 κ).map (frobenius κ p) = cm8 κ := by
  ext <;> simp only [cm8, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_ofNat]

theorem neg_two_pow_98 {κ : Type} [Field κ] [CharP κ 197] : (-2 : κ) ^ 98 = -1 := by
  have h98 : ((-2 : ZMod 197)) ^ 98 = -1 := by decide +kernel
  have := congrArg (ZMod.castHom (dvd_refl 197) κ) h98
  simpa [map_pow, map_neg, map_ofNat] using this

section curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 197]

theorem cm8_pt_eq {X Y X' Y' : κ} (h₁ : (cm8 κ).toAffine.Nonsingular X Y) (h₂ : (cm8 κ).toAffine.Nonsingular X' Y') (e1 : X = X')
    (e2 : Y = Y') : (Point.some X Y h₁ : (cm8 κ).toAffine.Point) = .some X' Y' h₂ := by
  subst e1 e2
  rfl

/-- **At 197 the Frobenius turns `√−2` round**: `π(αP) = −α(πP)`, `α² = −2`, and `α` kills only 2-torsion. -/
theorem cm8_anticomm197 :
    ∃ α : (cm8 κ).toAffine.Point →+ (cm8 κ).toAffine.Point, α ∈ rationalHomSet κ (cm8 κ) (cm8 κ) ∧
      (∀ P, α (α P) = (-2 : ℤ) • P) ∧
      (∀ P, frobPt 197 (cm8 κ) cm8_map_frobenius (α P) = -(α (frobPt 197 (cm8 κ) cm8_map_frobenius P))) ∧
      (∀ P, α P = 0 → 2 • P = 0) := by
  haveI : (cm8 κ).IsElliptic := cm8_isElliptic (p := 197) (by norm_num)
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP (p := 197) (by norm_num)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : κ) two_pos
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h2
    linear_combination hu
  have hup : u ^ 197 = -u := by
    rw [show u ^ 197 = u * (u ^ 2) ^ 98 by ring, hu, neg_two_pow_98]
    ring
  have hv : (u⁻¹ ^ 3) ^ 197 = -(u⁻¹ ^ 3) := by
    rw [← pow_mul, show 3 * 197 = 197 * 3 by rfl, pow_mul, inv_pow, hup, inv_neg]
    ring
  obtain ⟨α, hαr, hα0, hαP⟩ := cm8_alpha h2 hu
  have hsq := cm8_alpha_sq h2 hu α hα0 hαP
  refine ⟨α, hαr, hsq, ?_, ?_⟩
  · intro P
    rcases P with _ | ⟨x, y, h⟩
    · show frobPt 197 (cm8 κ) cm8_map_frobenius (α 0) = -(α (frobPt 197 (cm8 κ) cm8_map_frobenius 0))
      rw [map_zero, map_zero, map_zero, neg_zero]
    · obtain ⟨hF, eF⟩ := frobPt_some 197 (cm8 κ) cm8_map_frobenius x y h
      by_cases hx : x = 0
      · subst hx
        have e0 : (0 : κ) ^ 197 = 0 := by norm_num
        have hF0 : (cm8 κ).toAffine.Nonsingular 0 (y ^ 197) := e0 ▸ hF
        rw [hα0 y h, map_zero, eF, cm8_pt_eq hF hF0 e0 rfl, hα0, neg_zero]
      · obtain ⟨X, Y, h1, e1, hX, hY⟩ := hαP x y h hx
        obtain ⟨hG, eG⟩ := frobPt_some 197 (cm8 κ) cm8_map_frobenius X Y h1
        have hxp : x ^ 197 ≠ 0 := pow_ne_zero _ hx
        obtain ⟨X', Y', h3, e3, hX', hY'⟩ := hαP (x ^ 197) (y ^ 197) hF hxp
        rw [e1, eG, eF, e3, Point.neg_some]
        have fX := congrArg (frobenius κ 197) hX
        have fY := congrArg (frobenius κ 197) hY
        simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_ofNat, map_inv₀, frobenius_def] at fX fY
        apply cm8_pt_eq
        · have : 2 * x ^ 197 * (X ^ 197 - X') = 0 := by linear_combination fX - hX'
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 hxp))
        · simp only [Affine.negY, cm8, zero_mul, sub_zero]
          have : (x ^ 197) ^ 2 * (Y ^ 197 + Y') = 0 := by
            linear_combination fY + hY' + y ^ 197 * ((x ^ 197) ^ 2 - 2) * hv
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hxp))
  · intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact nsmul_zero 2
    · by_cases hx : x = 0
      · subst hx
        have hy : y = 0 := by
          have e := (Affine.equation_iff _ _).1 h.1
          simp only [cm8] at e
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination e)
        subst hy
        have hneg : -(Point.some 0 0 h : (cm8 κ).toAffine.Point) = .some 0 0 h := by
          rw [Point.neg_some]
          exact cm8_pt_eq _ _ rfl (by simp [Affine.negY, cm8])
        rw [two_nsmul]
        nth_rewrite 2 [← hneg]
        exact add_neg_cancel _
      · exfalso
        obtain ⟨X, Y, h1, e1, -, -⟩ := hαP x y h hx
        rw [e1] at hP
        exact Point.some_ne_zero _ hP

end curve

/-! ## The point count -/

/-- **`#E(𝔽₁₉₇) = 198`**, from the anticommutation on the 3-adic Tate module. -/
theorem natCard_cm8_197 : Nat.card (cm8 (ZMod 197)).toAffine.Point = 197 + 1 := by
  classical
  have : (cm8 (ZMod 197)).IsElliptic := cm8_isElliptic (p := 197) (by norm_num)
  let k := AlgebraicClosure (ZMod 197)
  have : CharP k 197 := charP_of_injective_algebraMap (algebraMap (ZMod 197) k).injective 197
  let σ : k ≃ₐ[ZMod 197] k := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 197) k
  have hσ : ∀ x : k, σ x = x ^ Fintype.card (ZMod 197) := fun x => rfl
  have hσp : ∀ x : k, σ x = x ^ 197 := fun x => by rw [hσ, ZMod.card]
  set W := cm8 (ZMod 197) with hWdef
  have hW : (W⁄k) = cm8 k := by
    ext <;> simp [hWdef, cm8, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_ofNat (algebraMap (ZMod 197) k)]
  obtain ⟨α, -, -, hanti, hker⟩ := cm8_anticomm197 (κ := k)
  let e : (W⁄k).Point ≃+ (cm8 k).toAffine.Point := pointAddEquivOfEq hW
  have he : ∀ P : (W⁄k).Point, e (σ • P) = frobPt 197 (cm8 k) (cm8_map_frobenius (κ := k) (p := 197)) (e P) := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · have h0 : (Point.zero : (W⁄k).Point) = 0 := rfl
      rw [h0, Point.algEquiv_smul_def, Point.map_zero, map_zero, map_zero]
    · obtain ⟨h', eF⟩ := frobPt_some 197 (cm8 k) (cm8_map_frobenius (κ := k) (p := 197)) x y (hW ▸ h)
      rw [Point.algEquiv_smul_def, Point.map_some]
      simp only [e, pointAddEquivOfEq_some, eF]
      simp only [Point.some.injEq]
      exact ⟨hσp x, hσp y⟩
  let α' : (W⁄k).Point →+ (W⁄k).Point := e.symm.toAddMonoidHom.comp (α.comp e.toAddMonoidHom)
  have hα' : ∀ P, σ • α' P = -(α' (σ • P)) := by
    intro P
    apply e.injective
    rw [he, map_neg]
    simp only [α', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, he, hanti]
  have hα'ker : ∀ P, α' P = 0 → (2 : ℕ) • P = 0 := by
    intro P hP
    have h0 : α (e P) = 0 := by
      have := congrArg e hP
      simpa [α'] using this
    apply e.injective
    rw [map_nsmul, hker _ h0, map_zero]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3k : ∀ n : ℕ, ((3 ^ n : ℕ) : k) ≠ 0 := fun n => by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (three_ne_zero_of_charP (p := 197) (by norm_num))
  have hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ (W⁄k).Point ((3 ^ n : ℕ) : ℤ)) = (3 ^ n) ^ 2 := fun n =>
    WeierstrassCurve.card_torsion_of_isAlgClosed W (h3k n)
  have := TateModule.free hcard
  have := TateModule.finite hcard
  set S := TateModule.rep 3 (W⁄k).Point (k ≃ₐ[ZMod 197] k) σ with hS
  set A := TateModule.rep 3 (W⁄k).Point (AddMonoid.End (W⁄k).Point) α' with hA
  have hSA : S * A = -(A * S) := LinearMap.ext fun x => Subtype.ext (funext fun n => by
    show σ • α' ((x : ℕ → (W⁄k).Point) n) = -(α' (σ • (x : ℕ → (W⁄k).Point) n))
    exact hα' _)
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    funext n
    have h1 : α' ((x : ℕ → (W⁄k).Point) n) = 0 := congrArg (fun y : TateModule 3 (W⁄k).Point => (y : ℕ → (W⁄k).Point) n) hx
    have h2 := hα'ker _ h1
    have h3 := TateModule.torsion x n
    rw [natCast_zsmul] at h3
    have hg := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2) (addOrderOf_dvd_of_nsmul_eq_zero h3)
    rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right n (by norm_num : Nat.Coprime 2 3))] at hg
    have hd : addOrderOf ((x : ℕ → (W⁄k).Point) n) = 1 := Nat.dvd_one.1 hg
    exact AddMonoid.addOrderOf_eq_one_iff.1 hd
  have htr := RH.KleinCount.trace_eq_zero_of_anticomm S A hAinj hSA
  have h3p : ((3 : ℕ) : ZMod 197) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    norm_num at h
  rw [hS, WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub W σ hσ 3 h3p] at htr
  have hz := Int.cast_eq_zero.1 htr
  rw [ZMod.card] at hz
  omega

/-- `a₁₉₇ = 0`. -/
theorem cm8_trace197 : (cm8 (ZMod 197)).traceOfFrobenius = 0 := by
  rw [WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, natCard_cm8_197, Nat.card_zmod]
  norm_num

/-! ## The relations on the curve -/

section relations

variable {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod 197) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 197) k]

/-- **The Frobenius squares to `−197`.** -/
theorem frobenius197_sq :
    WeilPos.frobeniusPoint k (cm8 (ZMod 197)) * WeilPos.frobeniusPoint k (cm8 (ZMod 197)) + 197 = 0 := by
  haveI : (cm8 (ZMod 197)).IsElliptic := cm8_isElliptic (p := 197) (by norm_num)
  have h := RH.FrobeniusCount.frobenius_charPoly_ap (k := k) (cm8 (ZMod 197))
  rw [cm8_trace197] at h
  rw [← h]
  push_cast
  abel

/-- **The curve's relations at 197**: the Frobenius `π` and `α = √−2` satisfy `π² = −197`, `α² = −2`, `πα = −απ` on the points over `k`. -/
theorem frobenius197_relations :
    ∃ α : ((cm8 (ZMod 197))⁄k).Point →+ ((cm8 (ZMod 197))⁄k).Point,
      (∀ P, α (α P) = (-2 : ℤ) • P) ∧
      (∀ P, WeilPos.frobeniusPoint k (cm8 (ZMod 197)) (α P) = -(α (WeilPos.frobeniusPoint k (cm8 (ZMod 197)) P))) ∧
      (∀ P, WeilPos.frobeniusPoint k (cm8 (ZMod 197)) (WeilPos.frobeniusPoint k (cm8 (ZMod 197)) P) = (-197 : ℤ) • P) := by
  classical
  have : CharP k 197 := charP_of_injective_algebraMap (algebraMap (ZMod 197) k).injective 197
  set W := cm8 (ZMod 197) with hWdef
  have hW : (W⁄k) = cm8 k := by
    ext <;> simp [hWdef, cm8, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_ofNat (algebraMap (ZMod 197) k)]
  obtain ⟨α, -, hsq, hanti, -⟩ := cm8_anticomm197 (κ := k)
  let e : (W⁄k).Point ≃+ (cm8 k).toAffine.Point := pointAddEquivOfEq hW
  have hσp : ∀ x : k, FiniteField.frobeniusAlgHom (ZMod 197) k x = x ^ 197 := fun x => by
    rw [FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have he : ∀ P : (W⁄k).Point, e (WeilPos.frobeniusPoint k W P) = frobPt 197 (cm8 k) (cm8_map_frobenius (κ := k) (p := 197)) (e P) := by
    intro P
    rw [RH.FrobeniusCount.frobeniusPoint_apply]
    rcases P with _ | ⟨x, y, h⟩
    · have h0 : (Point.zero : (W⁄k).Point) = 0 := rfl
      rw [h0, Point.map_zero, map_zero, map_zero]
    · obtain ⟨h', eF⟩ := frobPt_some 197 (cm8 k) (cm8_map_frobenius (κ := k) (p := 197)) x y (hW ▸ h)
      rw [Point.map_some]
      simp only [e, pointAddEquivOfEq_some, eF]
      simp only [Point.some.injEq]
      exact ⟨hσp x, hσp y⟩
  let α' : (W⁄k).Point →+ (W⁄k).Point := e.symm.toAddMonoidHom.comp (α.comp e.toAddMonoidHom)
  refine ⟨α', fun P => ?_, fun P => ?_, fun P => ?_⟩
  · apply e.injective
    simp only [α', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, hsq, map_zsmul]
  · apply e.injective
    rw [he, map_neg]
    simp only [α', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, he, hanti]
  · have h := congrArg (fun f : AddMonoid.End (W⁄k).Point => f P) (frobenius197_sq (k := k))
    have h' : WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W P) + (197 : ℕ) • P = 0 := h
    rw [neg_zsmul, ← sub_eq_zero, sub_neg_eq_add, natCast_zsmul]
    exact h'

end relations

/-- **The Frobenius at the electron's level.** On `y² = x³ + 4x² + 2x` in characteristic 197 the Frobenius and `√−2` satisfy `π² = −197`, `α² = −2`, `πα = −απ`, with
`#E(𝔽₁₉₇) = 198`; these are the relations of `j` and `i` in the maximal order `O197` of `(−2, −197)`, where `π/√197` is the tree's half-turn `crossM` and makes the
electron's pass, and conjugation by `π` is `z ↦ z¹⁹⁷` on the residue field `𝔽_{197²}`. -/
theorem electron_level_frobenius :
    Nat.card (cm8 (ZMod 197)).toAffine.Point = 198 ∧
    (∀ (k : Type) [Field k] [DecidableEq k] [Algebra (ZMod 197) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 197) k],
      ∃ α : AddMonoid.End ((cm8 (ZMod 197))⁄k).Point,
        (∀ P, α (α P) = (-2 : ℤ) • P) ∧
        (∀ P, WeilPos.frobeniusPoint k (cm8 (ZMod 197)) (α P) = -(α (WeilPos.frobeniusPoint k (cm8 (ZMod 197)) P))) ∧
        (∀ P, WeilPos.frobeniusPoint k (cm8 (ZMod 197)) (WeilPos.frobeniusPoint k (cm8 (ZMod 197)) P) = (-197 : ℤ) • P)) ∧
    (emb9 frob9 * emb9 frob9 = -197 ∧ emb9 sqrt9 * emb9 sqrt9 = -2 ∧ emb9 frob9 * emb9 sqrt9 = -(emb9 sqrt9 * emb9 frob9)) ∧
    IsMaximalOrder O197 ∧ frobMat9 = RH.HalfTurns.crossM ∧ RH.LightVortex.MakesPass frobMat9 (RH.LightVortex.roundTurn 428) ∧
    (∀ x, rho9 (conj9 x) = rho9 x ^ 197) :=
  ⟨natCard_cm8_197, fun _ _ _ _ _ _ => frobenius197_relations,
    ⟨relations197.1, relations197.2.2.1, relations197.2.2.2.1⟩, maximal197, frobenius197_is_crossM,
    the_pass_at_197.2.2.2.2.2.2.2.2.2.2.2.2, residue_frobenius197⟩

end RH.PlaneSeven
