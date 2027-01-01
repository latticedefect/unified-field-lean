import Vendor.Whole.Jan01.CurveFluid.Fluid
import Vendor.Whole.Jan01.CurveFluid.Levels

/-!
# A curve of conductor 11, with its conductor proved: `y² + y = x³ − x²`, and its fluid at every prime

**In plain words.** `speeds_eleven` and `curve_fluid` are about every curve of conductor `11`. Here is one, with its conductor proved in
Lean: `E₁₁ : y² + y = x³ − x²` (the curve `11a3`), with `Δ = −11` and `c₄ = 16`. Then the statements have no hypothesis left:
**one set of speeds on the two supersingular points of characteristic `11`, and at every prime `ℓ ≠ 11` the gas with those speeds has
viscosity `(c²/r)⟨u²⟩(ℓ + 1)/#E₁₁(𝔽_ℓ)`** (`fluid_eleven`). The same for `19` with `y² + y = x³ + x² + x` (`19a3`, `Δ = −19`, `c₄ = −32`)
(`fluid_nineteen`), and for `17` with `y² + xy + y = x³ − x² − x` (`17a4`, `Δ = 17`, `c₄ = 33`) (`fluid_seventeen`).

**The lemma on minimal models** (`val_Δ_minimal`, `goodReduction_of_unit`, `multReduction_of_c₄`). Mathlib's `minimal` is a chosen
model `C • W` whose discriminant has the largest valuation among integral models. For an integral `W`: the valuation of `Δ` of the minimal
model is at least that of `W` (maximality, applied to `C⁻¹`). If `Δ(W)` is a unit, it is `1`: good reduction. If `c₄(W)` is a unit,
the change `C` has `|u⁻¹|⁴ ≤ 1` (the minimal `c₄ = u⁻⁴ c₄(W)` is integral) and `|u⁻¹|¹² ≥ 1` (maximality), so `|u| = 1`: the minimal
model has the same `|Δ|` and `|c₄| = 1`. With `|Δ| < 1` that is multiplicative reduction. So: a model with integral coefficients whose
discriminant is `±p` and whose `c₄` is prime to `p` has conductor `p`.

**What it teaches.** The conductor is read off three numbers of the equation (`Δ`, `c₄`, integrality), no Tate algorithm: at a prime
dividing `Δ` exactly once nothing can be changed.

**What it is not.** Not the classical `11a1` (`Δ = −11⁵`) or `17a1`: for those the same lemma gives multiplicative reduction at `p` too
(`11 ∤ c₄`), but a proof is not written here; the three curves chosen are isogenous to them and have the same `L`-function and the same
speeds.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveFluid

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-! ## 1. Minimal models -/

section General

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem minimal_eq (W : WeierstrassCurve K) : ∃ C : VariableChange K, W.minimal R = C • W := ⟨_, rfl⟩

/-- **The minimal model has at least the valuation of the discriminant of any integral model.** -/
theorem val_Δ_le_minimal (W : WeierstrassCurve K) [hW : IsIntegral R W] :
    valuation K (maximalIdeal R) W.Δ ≤ valuation K (maximalIdeal R) (W.minimal R).Δ := by
  obtain ⟨C, hC⟩ := minimal_eq R W
  have hmin : IsMinimal R (W.minimal R) := inferInstance
  have hback : C⁻¹ • W.minimal R = W := by rw [hC, smul_smul, inv_mul_cancel, one_smul]
  have hP : IsIntegral R (C⁻¹ • W.minimal R) := by rw [hback]; exact hW
  have key := hmin.val_Δ_maximal.2 (j := C⁻¹) hP
  have e1 : ((valuation_Δ_aux R (C⁻¹ • W.minimal R) : _) : _) = valuation K (maximalIdeal R) W.Δ := by
    rw [hback, valuation_Δ_aux_eq_of_isIntegral]
  have e2 : ((valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) : _) : _) =
      valuation K (maximalIdeal R) (W.minimal R).Δ := by
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral]
  by_contra hlt
  push Not at hlt
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) ≤ valuation_Δ_aux R (C⁻¹ • W.minimal R) := by
    rw [← Subtype.coe_le_coe, e1, e2]; exact hlt.le
  have h2 := key h1
  rw [← Subtype.coe_le_coe, e1, e2] at h2
  exact absurd h2 (not_le.2 hlt)

/-- **An integral model with unit discriminant: the minimal model has good reduction.** -/
theorem goodReduction_of_unit (W : WeierstrassCurve K) [IsIntegral R W] (h : valuation K (maximalIdeal R) W.Δ = 1) :
    (W.minimal R).HasGoodReduction R := by
  refine ⟨le_antisymm ?_ (h ▸ val_Δ_le_minimal R W)⟩
  obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (W.minimal R)
  rw [← hr]
  exact valuation_le_one _ r

/-- **With `c₄` a unit, the minimal model has the same discriminant valuation and `c₄` a unit.** -/
theorem val_Δ_minimal (W : WeierstrassCurve K) [IsIntegral R W] (hΔ : W.Δ ≠ 0) (hc : valuation K (maximalIdeal R) W.c₄ = 1) :
    valuation K (maximalIdeal R) (W.minimal R).Δ = valuation K (maximalIdeal R) W.Δ ∧
      valuation K (maximalIdeal R) (W.minimal R).c₄ = 1 := by
  obtain ⟨C, hC⟩ := minimal_eq R W
  have hle := val_Δ_le_minimal R W
  obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (W.minimal R)
  have hc4 : valuation K (maximalIdeal R) (W.minimal R).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R (W.minimal R)]; exact valuation_le_one _ _
  rw [hC, variableChange_Δ] at hle
  rw [hC, variableChange_c₄, map_mul, map_pow, hc, mul_one] at hc4
  rw [hC, variableChange_Δ, variableChange_c₄, map_mul, map_mul, map_pow, map_pow, hc, mul_one]
  rw [map_mul, map_pow] at hle
  set t := valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)
  set a := valuation K (maximalIdeal R) W.Δ
  have ha : a ≠ 0 := by simpa [a] using hΔ
  have h12 : t ^ 12 ≤ 1 := by
    have : t ^ 12 = (t ^ 4) ^ 3 := by rw [← pow_mul]
    rw [this]; exact pow_le_one' hc4 3
  have h12' : 1 ≤ t ^ 12 := by
    by_contra hlt
    push Not at hlt
    have : t ^ 12 * a < 1 * a := mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 ha)
    rw [one_mul] at this
    exact absurd hle (not_le.2 this)
  have h1 : t ^ 12 = 1 := le_antisymm h12 h12'
  refine ⟨by rw [h1, one_mul], le_antisymm hc4 ?_⟩
  have : (t ^ 4) ^ 3 ≤ (t ^ 4) ^ 1 := pow_le_pow_right_of_le_one' hc4 (by norm_num)
  rw [← pow_mul, pow_one] at this
  calc (1 : _) = t ^ 12 := h1.symm
    _ ≤ t ^ 4 := this

/-- **An integral model with `c₄` a unit and `Δ` not: the minimal model has multiplicative reduction.** -/
theorem multReduction_of_c₄ (W : WeierstrassCurve K) [IsIntegral R W] (hΔ : W.Δ ≠ 0)
    (hlt : valuation K (maximalIdeal R) W.Δ < 1) (hc : valuation K (maximalIdeal R) W.c₄ = 1) :
    (W.minimal R).HasMultiplicativeReduction R := by
  obtain ⟨h1, h2⟩ := val_Δ_minimal R W hΔ hc
  exact ⟨h1 ▸ hlt, h2⟩

end General

/-! ## 2. Integers at a prime -/

attribute [local instance] OAI.NumberTheory.RankCircuits.HW.pFact

theorem val_int_eq_one (q : Nat.Primes) (k : ℤ) (h : ¬ (q : ℤ) ∣ k) :
    valuation ℚ_[q.val] (maximalIdeal ℤ_[q.val]) ((k : ℤ_[q.val]) : ℚ_[q.val]) = 1 := by
  have e := valuation_eq_one_iff_notMem (K := ℚ_[q.val]) (v := maximalIdeal ℤ_[q.val]) (r := (k : ℤ_[q.val]))
  rw [show algebraMap ℤ_[q.val] ℚ_[q.val] (k : ℤ_[q.val]) = ((k : ℤ_[q.val]) : ℚ_[q.val]) from rfl] at e
  rw [e]
  intro hm
  apply h
  have : ‖(k : ℤ_[q.val])‖ < 1 := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hm)
  exact (PadicInt.norm_int_lt_one_iff_dvd k).1 this

theorem val_int_lt_one (q : Nat.Primes) (k : ℤ) (h : (q : ℤ) ∣ k) :
    valuation ℚ_[q.val] (maximalIdeal ℤ_[q.val]) ((k : ℤ_[q.val]) : ℚ_[q.val]) < 1 := by
  have e := valuation_lt_one_iff_mem (K := ℚ_[q.val]) (maximalIdeal ℤ_[q.val]) (k : ℤ_[q.val])
  exact e.2 <| (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 ((PadicInt.norm_int_lt_one_iff_dvd k).2 h))

/-- **An integer Weierstrass equation with discriminant `±p` and `c₄` prime to `p` has prime conductor `p`.** -/
theorem primeConductor_of (E : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) (hΔ : E.Δ = p ∨ E.Δ = -p)
    (hc : ¬ (p : ℤ) ∣ E.c₄) : PrimeConductor (E.baseChange ℚ) p := by
  have hint : ∀ q : Nat.Primes, IsIntegral ℤ_[q.val] ((E.baseChange ℚ).baseChange ℚ_[q.val]) := fun q =>
    ⟨⟨E.baseChange ℤ_[q.val], by
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩
  have hΔq : ∀ q : Nat.Primes, ((E.baseChange ℚ).baseChange ℚ_[q.val]).Δ = ((E.Δ : ℤ_[q.val]) : ℚ_[q.val]) := fun q => by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hcq : ∀ q : Nat.Primes, ((E.baseChange ℚ).baseChange ℚ_[q.val]).c₄ = ((E.c₄ : ℤ_[q.val]) : ℚ_[q.val]) := fun q => by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hne : ∀ q : Nat.Primes, ((E.baseChange ℚ).baseChange ℚ_[q.val]).Δ ≠ 0 := fun q => by
    rw [hΔq]
    rcases hΔ with h | h <;> rw [h] <;> simp [hp.ne_zero]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · haveI := hint q
    refine goodReduction_of_unit _ _ ?_
    rw [hΔq]
    refine val_int_eq_one q _ fun hd => hq ?_
    have hd' : (q : ℤ) ∣ (p : ℤ) := by rcases hΔ with h | h <;> rw [h] at hd <;> simpa using hd
    exact ((Nat.prime_dvd_prime_iff_eq q.2 hp).1 (by exact_mod_cast hd'))
  · haveI := hint q
    subst hq
    refine multReduction_of_c₄ _ _ (hne q) ?_ ?_
    · rw [hΔq]; exact val_int_lt_one q _ (by rcases hΔ with h | h <;> rw [h] <;> simp)
    · rw [hcq]; exact val_int_eq_one q _ hc

/-! ## 3. The curves -/

/-- `11a3`: `y² + y = x³ − x²`. -/
def e11 : WeierstrassCurve ℤ := ⟨0, -1, 1, 0, 0⟩
/-- `17a4`: `y² + xy + y = x³ − x² − x`. -/
def e17 : WeierstrassCurve ℤ := ⟨1, -1, 1, -1, 0⟩
/-- `19a3`: `y² + y = x³ + x² + x`. -/
def e19 : WeierstrassCurve ℤ := ⟨0, 1, 1, 1, 0⟩

theorem e11_Δ : e11.Δ = -11 ∧ e11.c₄ = 16 := by
  constructor <;> simp [e11, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
theorem e17_Δ : e17.Δ = 17 ∧ e17.c₄ = 33 := by
  constructor <;> simp [e17, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
theorem e19_Δ : e19.Δ = -19 ∧ e19.c₄ = -32 := by
  constructor <;> simp [e19, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem isElliptic_of {E : WeierstrassCurve ℤ} {d : ℤ} (h : E.Δ = d) (hd : d ≠ 0) : (E.baseChange ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have : (E.baseChange ℚ).Δ = (d : ℚ) := by simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h]
  rw [this, isUnit_iff_ne_zero]
  exact_mod_cast hd

instance : (e11.baseChange ℚ).IsElliptic := isElliptic_of e11_Δ.1 (by norm_num)
instance : (e17.baseChange ℚ).IsElliptic := isElliptic_of e17_Δ.1 (by norm_num)
instance : (e19.baseChange ℚ).IsElliptic := isElliptic_of e19_Δ.1 (by norm_num)

/-- **`y² + y = x³ − x²` has conductor `11`.** -/
theorem conductor_eleven : PrimeConductor (e11.baseChange ℚ) 11 :=
  primeConductor_of e11 (by norm_num) (Or.inr (by rw [e11_Δ.1]; norm_num)) (by rw [e11_Δ.2]; norm_num)

/-- **`y² + xy + y = x³ − x² − x` has conductor `17`.** -/
theorem conductor_seventeen : PrimeConductor (e17.baseChange ℚ) 17 :=
  primeConductor_of e17 (by norm_num) (Or.inl (by rw [e17_Δ.1]; norm_num)) (by rw [e17_Δ.2]; norm_num)

/-- **`y² + y = x³ + x² + x` has conductor `19`.** -/
theorem conductor_nineteen : PrimeConductor (e19.baseChange ℚ) 19 :=
  primeConductor_of e19 (by norm_num) (Or.inr (by rw [e19_Δ.1]; norm_num)) (by rw [e19_Δ.2]; norm_num)

/-! ## 4. The fluids, with no hypothesis -/

/-- **The fluid of `y² + y = x³ − x²`, with no hypothesis**: one speed `u ≠ 0` on the supersingular points of characteristic `11`;
at every prime `ℓ ≠ 11` the gas with speeds `u` on the `ℓ`-network has one echo and viscosity `(c²/r)⟨u²⟩(ℓ + 1)/#E(𝔽_ℓ)`. -/
theorem fluid_eleven (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces 11 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces 11 1 (IsLocalRing.ResidueField A))] :
    type_of% (curve_fluid (e11.baseChange ℚ) (by norm_num : Nat.Prime 11) conductor_eleven RH.RootTriangle.first_wave.2 A hA) :=
  curve_fluid (e11.baseChange ℚ) (by norm_num) conductor_eleven RH.RootTriangle.first_wave.2 A hA

/-- **The fluid of `y² + xy + y = x³ − x² − x`**, at every prime `ℓ ≠ 17`. -/
theorem fluid_seventeen (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 17) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces 17 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces 17 1 (IsLocalRing.ResidueField A))] :
    type_of% (curve_fluid (e17.baseChange ℚ) (by norm_num : Nat.Prime 17) conductor_seventeen finrank_seventeen A hA) :=
  curve_fluid (e17.baseChange ℚ) (by norm_num) conductor_seventeen finrank_seventeen A hA

/-- **The fluid of `y² + y = x³ + x² + x`**, at every prime `ℓ ≠ 19`. -/
theorem fluid_nineteen (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 19) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces 19 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces 19 1 (IsLocalRing.ResidueField A))] :
    type_of% (curve_fluid (e19.baseChange ℚ) (by norm_num : Nat.Prime 19) conductor_nineteen finrank_nineteen A hA) :=
  curve_fluid (e19.baseChange ℚ) (by norm_num) conductor_nineteen finrank_nineteen A hA

end RH.CurveFluid

#print axioms RH.CurveFluid.primeConductor_of
#print axioms RH.CurveFluid.conductor_eleven
#print axioms RH.CurveFluid.fluid_eleven
#print axioms RH.CurveFluid.fluid_seventeen
#print axioms RH.CurveFluid.fluid_nineteen
