import Vendor.Whole.Dec31.GLnLanglands.Reciprocity
import Vendor.Whole.Dec31.GLnHasseWeil.SymPowers

/-!
# Every symmetric power of an elliptic curve is automorphic, over every number field

Tom, 2026-12-31: "Cite and connect them".

* `curveRoots m a v`: the roots of `∏_{i ≤ m} (X − αⁱ β^{m−i})` divided by `N𝔭^{m/2}`, where `α, β` are the Frobenius roots at `𝔭`.
* `curve_isWeil`, `curve_isAdic` (no hypothesis beyond Hasse's bound, a field of `CurveLike`): they are Weil numbers of weight `m`, and they are the Frobenius roots of an `ℓ`-adic representation of rank `m + 1`.
* **`curve_symPow_automorphic`**: on constantterm/gln's reciprocity, from this one prime `ℓ`: there are cusp forms on `GL_{n_i}` over `F`, `Σ n_i = m + 1`, whose Hecke roots at almost every place are `curveRoots m a`. **`curve_automorphic`** is `m = 1`: the curve is modular.

`CurveLike` (`GLnHasseWeil/SymPowers.lean`) is the Frobenius data of the dual Tate module of an elliptic curve over `F`; it is a hypothesis on `ρ`. `RH.GLnHasseWeil.curve_symPow_zeros` has the zeros of these `L`-functions; here are the forms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open NumberField IsDedekindDomain Filter Topology Matrix Polynomial
open RamanujanSelberg GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Recip (IsWeil IsAdic polynomial)
open RH.GLnHasseWeil RH.SymPower

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Hecke polynomial of the `m`-th symmetric power at `v`, over `ℤ`. -/
def curvePoly (m : ℕ) (a : Pl F → ℤ) (v : Pl F) : ℤ[X] := symP m (a v) (Ideal.absNorm v.asIdeal : ℤ)

/-- Its roots, divided by `N𝔭^{m/2}`. -/
def curveRoots (m : ℕ) (a : Pl F → ℤ) (v : Pl F) : Multiset ℂ := ((curvePoly m a v).map (Int.castRingHom ℂ)).roots.map (· / (√(q v) : ℂ) ^ m)

theorem q_pos (v : Pl F) : 0 < q v := by
  show (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
  exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)

theorem curvePoly_monic (m : ℕ) (a : Pl F → ℤ) (v : Pl F) : (curvePoly m a v).Monic := Matrix.charpoly_monic _

theorem polynomial_curveRoots (m : ℕ) (a : Pl F → ℤ) (v : Pl F) : polynomial (curveRoots m a) m v = (curvePoly m a v).map (Int.castRingHom ℂ) := by
  have h0 : (√(q v) : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne')
  rw [polynomial, curveRoots, Multiset.map_map]
  conv_rhs => rw [(IsAlgClosed.splits ((curvePoly m a v).map (Int.castRingHom ℂ))).eq_prod_roots_of_monic ((curvePoly_monic m a v).map _)]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [mul_div_cancel₀ _ h0]

theorem root_norm {m : ℕ} {a : Pl F → ℤ} {v : Pl F} (h : a v ^ 2 ≤ 4 * (Ideal.absNorm v.asIdeal : ℤ)) {z : ℂ} (hz : ((curvePoly m a v).map (Int.castRingHom ℂ)).IsRoot z) : ‖z‖ = √(q v) ^ m := by
  have h1 := symP_roots (Int.natCast_nonneg _) h ((mem_roots ((curvePoly_monic m a v).map _).ne_zero).2 hz)
  rw [h1, Int.cast_natCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos v).le]
  show _ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ _
  congr 1; ring

/-- `ℚ` inside `ℂ`. -/
def ratField : Subfield ℂ := (algebraMap ℚ ℂ).fieldRange

instance : NumberField ratField :=
  NumberField.of_ringEquiv _ _ (RingEquiv.ofBijective (algebraMap ℚ ℂ).rangeRestrictField ⟨(algebraMap ℚ ℂ).rangeRestrictField.injective, fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, Subtype.ext hx⟩⟩)

variable {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)} {S : Finset (HeightOneSpectrum (𝓞 F))} {a : HeightOneSpectrum (𝓞 F) → ℤ}

omit [NumberField F] in
theorem outside (S : Finset (Pl F)) : ∀ᶠ v : Pl F in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem

/-- **They are Weil numbers of weight `m`.** -/
theorem curve_isWeil (hρ : CurveLike ρ S a) (m : ℕ) : IsWeil (curveRoots m a) m := by
  refine ⟨ratField, inferInstance, ?_⟩
  filter_upwards [outside S] with v hv
  rw [polynomial_curveRoots]
  refine ⟨fun i => ?_, fun z hz => ?_⟩
  · rw [coeff_map]; exact ⟨((curvePoly m a v).coeff i : ℚ), by simp⟩
  · have hz' := (mem_roots'.1 hz).2
    have hint : IsIntegral ℤ z := ⟨curvePoly m a v, curvePoly_monic m a v, by rw [IsRoot, eval_map] at hz'; exact hz'⟩
    refine ⟨hint, fun z' hz2 => root_norm (hρ.hasse v hv) ?_⟩
    have hd : minpoly ℚ z ∣ (curvePoly m a v).map (Int.castRingHom ℚ) := minpoly.dvd _ _ (by
      rw [aeval_def, eval₂_map, RingHom.eq_intCast' ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)), ← eval_map]; exact hz')
    have h1 := (mem_aroots'.1 hz2).2
    obtain ⟨g, hg⟩ := hd
    have h2 : aeval z' ((curvePoly m a v).map (Int.castRingHom ℚ)) = 0 := by rw [hg, map_mul, h1, zero_mul]
    rw [aeval_def, eval₂_map, RingHom.eq_intCast' ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)), ← eval_map] at h2
    exact h2

/-- The dual of a representation: `σ ↦ (r(σ)⁻¹)ᵀ`. -/
def dualRep {d : ℕ} (r : Gal(AlgebraicClosure F/F) →* GL (Fin d) (PadicAlgCl ℓ)) (hr : Continuous r) : GaloisRep F (PadicAlgCl ℓ) d where
  toFun σ := ⟨(r σ⁻¹).valᵀ, (r σ).valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; simp, by rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' σ τ := Units.ext (by
    show (r (σ * τ)⁻¹).valᵀ = (r σ⁻¹).valᵀ * (r τ⁻¹).valᵀ
    rw [_root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.transpose_mul])
  continuous_toFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (Units.continuous_val.comp (hr.comp continuous_inv)).matrix_transpose
    · exact (Units.continuous_val.comp hr).matrix_transpose

omit [NumberField F] in
theorem dualRep_val {d : ℕ} (r : Gal(AlgebraicClosure F/F) →* GL (Fin d) (PadicAlgCl ℓ)) (hr : Continuous r) (σ : GaloisGroup F) : (dualRep r hr σ).val = (r σ⁻¹).valᵀ := rfl

/-- **They are the Frobenius roots of an `ℓ`-adic representation of rank `m + 1`.** -/
theorem curve_isAdic (hρ : CurveLike ρ S a) (m : ℕ) : IsAdic ℓ (curveRoots m a) (m + 1) m := by
  refine ⟨ratField, fun v => (curvePoly m a v).map (Int.castRingHom ratField), inferInstance, Eventually.of_forall fun v => ?_, fun μ => ⟨dualRep ((symPowGL m).comp ρ) ((continuous_symPowGL m).comp hρ.continuous), ?_⟩⟩
  · rw [polynomial_curveRoots, Polynomial.map_map]
    congr 1
  · filter_upwards [outside S] with v hv 𝔓 hP hlo σ
    have hmax : 𝔓.IsMaximal := by
      have := v.isMaximal
      exact Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · have h1 : σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F) := hσ
      have h2 := hρ.unramified v hv 𝔓 hmax hlo σ⁻¹ (inv_mem h1)
      refine Units.ext ?_
      rw [dualRep_val, MonoidHom.comp_apply, h2, map_one]; simp
    · obtain ⟨h3, h4⟩ := hρ.frobenius v hv 𝔓 hmax hlo σ hσ
      rw [dualRep_val, Matrix.charpoly_transpose, Polynomial.map_map, show μ.comp (Int.castRingHom ratField) = Int.castRingHom (PadicAlgCl ℓ) from RingHom.ext_int _ _]
      exact charpoly_sym m _ _ _ h3 h4

/-- **Every symmetric power of an elliptic curve is automorphic**, over every number field, on constantterm/gln's reciprocity. -/
theorem curve_symPow_automorphic (hG : Reciprocity) (hρ : CurveLike ρ S a) (m : ℕ) : Fields2.Automorphic (curveRoots m a) := by
  obtain ⟨L, hL⟩ := hG
  let ε : F →+* Qbar := (IsAlgClosed.lift (R := ℚ) (S := F) (M := Qbar)).toRingHom
  obtain ⟨r, -, h⟩ := (hL F ε).onePrime _ (m + 1) m ℓ (curve_isWeil hρ m) (curve_isAdic hρ m)
  exact ((hL F ε).automorphic _).1 ⟨m + 1, r, h⟩

/-- **An elliptic curve over any number field is modular**, on constantterm/gln's reciprocity. -/
theorem curve_automorphic (hG : Reciprocity) (hρ : CurveLike ρ S a) : Fields2.Automorphic (curveRoots 1 a) := curve_symPow_automorphic hG hρ 1

end RH.GLnGalois

end

#print axioms RH.GLnGalois.curve_isWeil
#print axioms RH.GLnGalois.curve_isAdic
#print axioms RH.GLnGalois.curve_symPow_automorphic
#print axioms RH.GLnGalois.curve_automorphic
