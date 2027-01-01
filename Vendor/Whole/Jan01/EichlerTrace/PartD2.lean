import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerPlace
import Vendor.Whole.Dec15.CdData.LocalIso

/-!
# Part D2: the ramified place `p`

At the place `v` over `p`, `B_v = B ⊗ ℚ_p` is a division algebra (`IsDefiniteRamifiedExactlyAt`), its valuation
`w = v_p ∘ nrd` takes every value in `ℤ`, and the local box of any maximal order is the valuation ring
`{y : w(y) ≥ 0}`, normalised by every unit (**D2a**). So every embedding of `ℚ_p(α)` is integral and optimal at `p` when
`p` does not divide the conductor, and the local embedding number is the number of double cosets
`ℚ_p(α)^× \ B_v^× / Λ_v^×`, which `w` identifies with `ℤ / w(ℚ_p(α)^×)`: `2` when `ℚ_p(α)/ℚ_p` is unramified
(`(−e/p) = −1`: norms have even valuation), `1` when ramified (`p ∥ e`: `α − t/2` has norm of valuation `1`) (**D2b**).
That is `1 − {O/p}`.

Uses: FLT's `IsMaximalOrder.exists_units_forall_mem_localBox_iff_of_mem_asIdeal` (every right ideal is principal at `p`),
`IsMaximalOrder.exists_conjByFiniteIdele_eq_of_isDefiniteRamifiedExactlyAt`, `Submodule.localBox`, `localBoxUnits`,
`QuaternionAlgebra.baseChangeRight` (FLT) for `nrd` on `B_v`, `RH.OggTheorem.DeuringEichlerAdic` (`ℤ_p ⊂ ℚ_p` as completions).
Proof, as written here. **D2a**: FLT's `IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit`
(`Λ_v = {nrd integral}`) and `nrd(xyx⁻¹) = nrd y`. **D2b**: `w = v_p ∘ nrd ∘ Θ` (`Θ`, `N`, `mem_localBoxUnits_iff_N` of
FLT's `RamMaxIdele.Tr`, as in `RH.OggTheorem.Root.key_ram_place`) is a homomorphism `B_v^× → ℤ` with kernel `Λ_v^×`, so the
double cosets are `ℤ / w(ℚ_p(α)^×)` (`D2.card_doubleCoset_of_val`). Ramified: `w(α − t/2) = v_p(e/4) = 1`. Inert: an
element commuting with the pure quaternion `β = α − t/2` is `x + zβ` (`D2.exists_nrd_eq_of_commute`), of norm
`x² + (e/4) z²`, of even valuation since `−e` is not a square mod `p` (`D2.even_valuation_sq_add`); and `w` takes an odd
value because `ℍ[ℚ_p, a, b]` is a division algebra: were `v_p(a)`, `v_p(b)` both even, the unit-coefficient algebra would
split by `FiniteField.exists_root_sum_quadratic` and Hensel (`D2.odd_padicValRat_of_aniso`, with the tree's
`RH.CdData.exists_sq_eq_of_norm`, `exists_scaled`, `not_aniso_of_sq`, `aniso_adicCompletion_iff`,
`forall_isUnit_tensor_iff`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace.D2

/-! ## The double-coset count from a valuation -/

theorem card_doubleCoset_of_val {G : Type*} [Group G] (HS US : Subgroup G) (val : G →* Multiplicative ℤ)
    (d : ℕ) [NeZero d] (hU : ∀ u, u ∈ US ↔ Multiplicative.toAdd (val u) = 0)
    (hH : ∀ h ∈ HS, (d : ℤ) ∣ Multiplicative.toAdd (val h))
    (h0 : ∃ h ∈ HS, Multiplicative.toAdd (val h) = d)
    (hsurj : ∀ z : ZMod d, ∃ g, ((Multiplicative.toAdd (val g) : ℤ) : ZMod d) = z) :
    Nat.card (DoubleCoset.Quotient (HS : Set G) US) = d := by
  classical
  let f : DoubleCoset.Quotient (HS : Set G) US → ZMod d :=
    Quotient.lift (s := DoubleCoset.setoid (HS : Set G) US)
      (fun g => ((Multiplicative.toAdd (val g) : ℤ) : ZMod d)) (by
      intro g g' hgg'
      obtain ⟨h, hh, u, hu, rfl⟩ := DoubleCoset.rel_iff.1 hgg'
      obtain ⟨k, hk⟩ := hH h hh
      simp only [map_mul, toAdd_mul, Int.cast_add, (hU u).1 hu, hk]
      push_cast
      simp)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with | h g => ?_
      induction y using Quotient.inductionOn with | h g' => ?_
      apply Quotient.sound
      change ((Multiplicative.toAdd (val g) : ℤ) : ZMod d) = ((Multiplicative.toAdd (val g') : ℤ) : ZMod d) at hxy
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
      obtain ⟨m, hm⟩ := hxy
      obtain ⟨h, hh, hvh⟩ := h0
      refine DoubleCoset.rel_iff.2 ⟨h ^ m, HS.zpow_mem hh m, (h ^ m * g)⁻¹ * g', (hU _).2 ?_,
        (mul_inv_cancel_left _ _).symm⟩
      simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, hvh, smul_eq_mul]
      linear_combination hm
    · intro z
      obtain ⟨g, hg⟩ := hsurj z
      exact ⟨Quotient.mk _ g, hg⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_zmod]

/-! ## Local arithmetic over `ℚ_q` -/

section Padic

variable {q : ℕ} [hq : Fact q.Prime]

theorem valuation_eq_zero_of_norm_eq_one {x : ℚ_[q]} (hx : ‖x‖ = 1) : x.valuation = 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx
  have h1 : (1 : ℝ) < q := by exact_mod_cast hq.out.one_lt
  have := (zpow_right_inj₀ (by linarith : (0 : ℝ) < q) h1.ne').1 (hx.trans (zpow_zero _).symm)
  omega

theorem norm_eq_one_of_toZMod_ne_zero (y : ℤ_[q]) (h : PadicInt.toZMod y ≠ 0) : ‖y‖ = 1 := by
  refine le_antisymm y.norm_le_one (not_lt.1 fun hlt => h ?_)
  exact (RH.CdData.toZMod_eq_zero_iff y).2 ((PadicInt.norm_lt_one_iff_dvd y).1 hlt)

/-- **Norms from an unramified quadratic extension have even valuation.** If `s² + c t² = 0` only at `0` mod `q`,
every nonzero `X² + c Z²` over `ℚ_q` has even valuation. -/
theorem even_valuation_sq_add (c : ℤ) (hc : ∀ s t : ZMod q, s ^ 2 + (c : ZMod q) * t ^ 2 = 0 → s = 0 ∧ t = 0)
    (X Z : ℚ_[q]) (h0 : X ^ 2 + (c : ℚ_[q]) * Z ^ 2 ≠ 0) : Even (X ^ 2 + (c : ℚ_[q]) * Z ^ 2).valuation := by
  have hx : ![X, Z, 0, 0] ≠ 0 := by
    intro h
    apply h0
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rw [e0, e1]
    ring
  obtain ⟨t, ht0, hle, i₀, hi₀⟩ := RH.CdData.exists_scaled _ hx
  have hle0 : ‖t * X‖ ≤ 1 := by simpa using hle 0
  have hle1 : ‖t * Z‖ ≤ 1 := by simpa using hle 1
  set x' : ℤ_[q] := ⟨t * X, hle0⟩ with hx'
  set z' : ℤ_[q] := ⟨t * Z, hle1⟩ with hz'
  have hY : ((x' ^ 2 + (c : ℤ_[q]) * z' ^ 2 : ℤ_[q]) : ℚ_[q]) = t ^ 2 * (X ^ 2 + (c : ℚ_[q]) * Z ^ 2) := by
    rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_intCast]
    show (t * X) ^ 2 + (c : ℚ_[q]) * (t * Z) ^ 2 = _
    ring
  have hunit : PadicInt.toZMod (x' ^ 2 + (c : ℤ_[q]) * z' ^ 2) ≠ 0 := by
    intro h
    simp only [map_add, map_mul, map_pow, map_intCast] at h
    obtain ⟨h1, h2⟩ := hc _ _ h
    have d1 := (PadicInt.norm_lt_one_iff_dvd _).2 ((RH.CdData.toZMod_eq_zero_iff x').1 h1)
    have d2 := (PadicInt.norm_lt_one_iff_dvd _).2 ((RH.CdData.toZMod_eq_zero_iff z').1 h2)
    rw [PadicInt.norm_def] at d1 d2
    change ‖t * X‖ < 1 at d1
    change ‖t * Z‖ < 1 at d2
    fin_cases i₀
    · simp at hi₀
      rw [hi₀, norm_one] at d1
      exact lt_irrefl _ d1
    · simp at hi₀
      rw [hi₀, norm_one] at d2
      exact lt_irrefl _ d2
    · simp at hi₀
    · simp at hi₀
  have hn := norm_eq_one_of_toZMod_ne_zero _ hunit
  rw [PadicInt.norm_def, hY] at hn
  have hv := valuation_eq_zero_of_norm_eq_one hn
  rw [Padic.valuation_mul (pow_ne_zero 2 ht0) h0, Padic.valuation_pow] at hv
  exact ⟨-(t.valuation), by push_cast at hv; linarith⟩

/-- **A unit-coefficient quaternion algebra over `ℚ_q`, `q` odd, is split.** -/
theorem not_aniso_of_norm_eq_one (hq2 : q ≠ 2) (u w : ℚ_[q]) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ¬ RH.CdData.Aniso ℚ_[q] u w := by
  set U : ℤ_[q] := ⟨u, hu.le⟩ with hUdef
  set W : ℤ_[q] := ⟨w, hw.le⟩ with hWdef
  have hU : PadicInt.toZMod U ≠ 0 := by
    intro h
    have := (PadicInt.norm_lt_one_iff_dvd U).2 ((RH.CdData.toZMod_eq_zero_iff U).1 h)
    rw [PadicInt.norm_def] at this
    change ‖u‖ < 1 at this
    linarith
  have hW : PadicInt.toZMod W ≠ 0 := by
    intro h
    have := (PadicInt.norm_lt_one_iff_dvd W).2 ((RH.CdData.toZMod_eq_zero_iff W).1 h)
    rw [PadicInt.norm_def] at this
    change ‖w‖ < 1 at this
    linarith
  have hf : Polynomial.degree (Polynomial.C (PadicInt.toZMod U) * Polynomial.X ^ 2) = 2 := by
    rw [Polynomial.degree_C_mul_X_pow 2 hU]
    rfl
  have hg : Polynomial.degree (Polynomial.C (PadicInt.toZMod W) * Polynomial.X ^ 2 + Polynomial.C (-1)) = 2 := by
    rw [Polynomial.degree_add_C, Polynomial.degree_C_mul_X_pow 2 hW]
    · rfl
    · rw [Polynomial.degree_C_mul_X_pow 2 hW]
      exact compareOfLessAndEq_eq_lt.mp rfl
  have hcard : Fintype.card (ZMod q) % 2 = 1 := by
    rw [ZMod.card]
    exact (hq.out.eq_two_or_odd).resolve_left hq2
  obtain ⟨s, t, hst⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hst
  set r : ℤ_[q] := U * ((s.val : ℕ) : ℤ_[q]) ^ 2 + W * ((t.val : ℕ) : ℤ_[q]) ^ 2 with hr
  have hr1 : PadicInt.toZMod r = 1 := by
    rw [hr]
    simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
    linear_combination hst
  have h2 : ‖(2 : ℤ_[q]) * 1‖ = 1 := by
    rw [mul_one]
    have hc : q.Coprime 2 := (Nat.coprime_primes hq.out Nat.prime_two).mpr hq2
    have := (PadicInt.norm_natCast_eq_one_iff (p := q) (n := 2)).mpr hc
    exact_mod_cast this
  obtain ⟨z, hz⟩ := RH.CdData.exists_sq_eq_of_norm r 1 (by
    rw [h2]; simp only [one_pow]
    apply (PadicInt.norm_lt_one_iff_dvd _).2
    apply (RH.CdData.toZMod_eq_zero_iff _).1
    rw [map_sub, map_one, hr1]
    ring)
  have hz0 : (z : ℚ_[q]) ≠ 0 := by
    intro h0
    have hz00 : z = 0 := PadicInt.ext (by rw [h0]; rfl)
    rw [hz00, zero_pow two_ne_zero] at hz
    rw [← hz, map_zero] at hr1
    exact zero_ne_one hr1
  refine RH.CdData.not_aniso_of_sq u w (z : ℚ_[q]) ((s.val : ℕ) : ℚ_[q]) ((t.val : ℕ) : ℚ_[q]) 0 ?_ hz0
  have := congrArg (fun y : ℤ_[q] => (y : ℚ_[q])) hz
  simp only [hr, PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast] at this
  rw [this]
  show u * _ + w * _ = _
  ring

/-- A nonzero element of even valuation is a square times a unit. -/
theorem exists_sq_mul_of_even {x : ℚ_[q]} (hx : x ≠ 0) (he : Even x.valuation) :
    ∃ s u : ℚ_[q], s ≠ 0 ∧ ‖u‖ = 1 ∧ x = s ^ 2 * u := by
  obtain ⟨k, hk⟩ := he
  have hq0 : (q : ℚ_[q]) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  have hs0 : ((q : ℚ_[q]) ^ k) ≠ 0 := zpow_ne_zero _ hq0
  refine ⟨(q : ℚ_[q]) ^ k, x / ((q : ℚ_[q]) ^ k) ^ 2, hs0, ?_, ?_⟩
  · rw [norm_div, norm_pow, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, hk,
      div_eq_one_iff_eq (by positivity), inv_zpow', ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  · field_simp

/-- Anisotropy survives removing square factors from the coefficients. -/
theorem aniso_of_aniso_sq_mul {K : Type*} [Field K] (s t u w : K) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : RH.CdData.Aniso K (s ^ 2 * u) (t ^ 2 * w)) : RH.CdData.Aniso K u w := by
  rw [RH.CdData.aniso_iff_coords] at h ⊢
  intro x₀ x₁ x₂ x₃ hx
  have e : x₀ ^ 2 - s ^ 2 * u * (x₁ / s) ^ 2 - t ^ 2 * w * (x₂ / t) ^ 2 +
      s ^ 2 * u * (t ^ 2 * w) * (x₃ / (s * t)) ^ 2 = x₀ ^ 2 - u * x₁ ^ 2 - w * x₂ ^ 2 + u * w * x₃ ^ 2 := by
    field_simp
  obtain ⟨h0, h1, h2, h3⟩ := h x₀ (x₁ / s) (x₂ / t) (x₃ / (s * t)) (by rw [e, hx])
  refine ⟨h0, ?_, ?_, ?_⟩
  · simpa [hs] using h1
  · simpa [ht] using h2
  · simpa [hs, ht] using h3

/-- **At an odd prime where `ℍ[ℚ_q, a, b]` is a division algebra, `a` or `b` has odd valuation.** -/
theorem odd_padicValRat_of_aniso (hq2 : q ≠ 2) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : RH.CdData.Aniso ℚ_[q] (a : ℚ_[q]) (b : ℚ_[q])) :
    ¬ Even (padicValRat q a) ∨ ¬ Even (padicValRat q b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hea, heb⟩ := hcon
  have ha' : (a : ℚ_[q]) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ_[q]) ≠ 0 := by exact_mod_cast hb
  rw [← Padic.valuation_ratCast] at hea heb
  obtain ⟨s, u, hs, hu, hsu⟩ := exists_sq_mul_of_even ha' hea
  obtain ⟨t, w, ht, hw, htw⟩ := exists_sq_mul_of_even hb' heb
  rw [hsu, htw] at h
  exact not_aniso_of_norm_eq_one hq2 u w hu hw (aniso_of_aniso_sq_mul s t u w hs ht h)

end Padic

/-! ## Elements commuting with a pure quaternion -/

/-- **The centralizer of a pure quaternion `c ≠ 0` is `F + F c`**, read through the norm:
`nrd y = x² + z² nrd c`. -/
theorem exists_nrd_eq_of_commute {F : Type*} [Field F] {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) (h2 : (2 : F) ≠ 0)
    (y c : ℍ[F, A, B]) (hc0 : c.re = 0) (hc : c ≠ 0) (hyc : y * c = c * y) :
    ∃ x z : F, nrd y = x ^ 2 + z ^ 2 * nrd c := by
  obtain ⟨y₀, y₁, y₂, y₃⟩ := y
  obtain ⟨c₀, c₁, c₂, c₃⟩ := c
  simp only at hc0
  subst hc0
  have e1 := congrArg QuaternionAlgebra.imI hyc
  have e2 := congrArg QuaternionAlgebra.imJ hyc
  have e3 := congrArg QuaternionAlgebra.imK hyc
  simp only [QuaternionAlgebra.mk_mul_mk] at e1 e2 e3
  have k1' : B * (2 * (y₃ * c₂ - y₂ * c₃)) = 0 := by linear_combination e1
  have k2' : A * (2 * (y₁ * c₃ - y₃ * c₁)) = 0 := by linear_combination e2
  have k3' : 2 * (y₁ * c₂ - y₂ * c₁) = 0 := by linear_combination e3
  have k1 : y₃ * c₂ = y₂ * c₃ := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 k1').resolve_left hB)).resolve_left h2
    linear_combination this
  have k2 : y₁ * c₃ = y₃ * c₁ := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 k2').resolve_left hA)).resolve_left h2
    linear_combination this
  have k3 : y₁ * c₂ = y₂ * c₁ := by
    have := (mul_eq_zero.1 k3').resolve_left h2
    linear_combination this
  suffices hz : ∃ z : F, y₁ = z * c₁ ∧ y₂ = z * c₂ ∧ y₃ = z * c₃ by
    obtain ⟨z, hz1, hz2, hz3⟩ := hz
    refine ⟨y₀, z, ?_⟩
    rw [nrd_mk, nrd_mk, hz1, hz2, hz3]
    ring
  by_cases h1 : c₁ = 0
  · by_cases h2' : c₂ = 0
    · have h3 : c₃ ≠ 0 := by
        intro h3
        apply hc
        rw [h1, h2', h3]
        rfl
      refine ⟨y₃ / c₃, ?_, ?_, by field_simp⟩
      · have : y₁ * c₃ = 0 := by rw [k2, h1, mul_zero]
        rw [h1, mul_zero]
        exact (mul_eq_zero.1 this).resolve_right h3
      · have : y₂ * c₃ = 0 := by rw [← k1, h2', mul_zero]
        rw [h2', mul_zero]
        exact (mul_eq_zero.1 this).resolve_right h3
    · refine ⟨y₂ / c₂, ?_, by field_simp, ?_⟩
      · have : y₁ * c₂ = 0 := by rw [k3, h1, mul_zero]
        rw [h1, mul_zero]
        exact (mul_eq_zero.1 this).resolve_right h2'
      · field_simp
        linear_combination k1
  · refine ⟨y₁ / c₁, by field_simp, ?_, ?_⟩
    · field_simp
      linear_combination -k3
    · field_simp
      linear_combination -k2


variable {a b : ℚ}

/-- The quadratic element `α` has trace `t` and norm `n`: its pure part `β = α − t/2` has `nrd β = e/4`. -/
theorem quadraticDatum_pure (t n : ℤ) (α : ℍ[ℚ, a, b]) (hα : IsQuadraticDatum t n α) (e : ℕ)
    (he : (e : ℤ) = 4 * n - t ^ 2) (he0 : 0 < e) :
    α = algebraMap ℚ ℍ[ℚ, a, b] ((t : ℚ) / 2) + ⟨0, α.imI, α.imJ, α.imK⟩ ∧
      nrd (⟨0, α.imI, α.imJ, α.imK⟩ : ℍ[ℚ, a, b]) = (e : ℚ) / 4 := by
  obtain ⟨r, x, y, z⟩ := α
  have h0 := congrArg QuaternionAlgebra.re hα
  have h1 := congrArg QuaternionAlgebra.imI hα
  have h2 := congrArg QuaternionAlgebra.imJ hα
  have h3 := congrArg QuaternionAlgebra.imK hα
  simp only [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_sub,
    QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, smul_eq_mul] at h0 h1 h2 h3
  have heq : (e : ℚ) = 4 * n - t ^ 2 := by exact_mod_cast he
  have he0' : (0 : ℚ) < e := by exact_mod_cast he0
  have hr : 2 * r = t := by
    by_contra hne
    have hne' : 2 * r - t ≠ 0 := sub_ne_zero.2 hne
    have hx : x = 0 := by
      have : (2 * r - t) * x = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left hne'
    have hy : y = 0 := by
      have : (2 * r - t) * y = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left hne'
    have hz : z = 0 := by
      have : (2 * r - t) * z = 0 := by linear_combination h3
      exact (mul_eq_zero.1 this).resolve_left hne'
    subst hx hy hz
    have : (2 * r - t) ^ 2 + e = 0 := by linear_combination 4 * h0 + heq
    nlinarith [sq_nonneg (2 * r - t)]
  refine ⟨?_, ?_⟩
  · rw [QuaternionAlgebra.algebraMap_eq]
    ext <;> simp; linarith
  · rw [nrd_mk]
    linear_combination -h0 + (r - t / 2) / 2 * hr - heq / 4

end RH.EichlerTrace.D2

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele
open Rat.HeightOneSpectrum Tr

namespace RH.EichlerTrace

variable {a b : ℚ}

/-- **D2a. At `p` the maximal order is normalised by every unit.** -/
theorem localBox_conj_of_ramified (p : ℕ) [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ) (y : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) :
    y ∈ Submodule.localBox Λ v ↔
      (x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) * y * ((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ) :
        ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) ∈ Submodule.localBox Λ v := by
  classical
  set K := v.adicCompletion ℚ
  have hdiv : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] K, z ≠ 0 → IsUnit z := (hdef.2.2 v).mpr hpv
  obtain ⟨φ, -, hφ⟩ := QuaternionAlgebra.exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
    (R := ℚ) (S := K) (c₁ := a) (c₂ := (0 : ℚ)) (c₃ := b) (d₁ := algebraMap ℚ K a) (d₂ := (0 : K))
    (d₃ := algebraMap ℚ K b) rfl (map_zero _) rfl
    (AlgEquiv.refl : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] ≃ₐ[K] ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b])
  have hφ' : ∀ (z : ℍ[ℚ, a, b]) (r : K),
      φ (z ⊗ₜ[ℚ] r) = r • (⟨algebraMap ℚ K z.re, algebraMap ℚ K z.imI, algebraMap ℚ K z.imJ, algebraMap ℚ K z.imK⟩ :
        ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) := by
    intro z r; rw [hφ]; rfl
  have hbox := fun z => QuaternionAlgebra.IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit
    hΛ v hdiv φ hφ' z
  rw [hbox, hbox, map_mul, map_mul, nrd_mul', nrd_mul']
  have h1 : nrd (φ (x : ℍ[ℚ, a, b] ⊗[ℚ] K)) * nrd (φ ((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K)) = 1 := by
    rw [← nrd_mul', ← map_mul, Units.mul_inv, map_one, nrd_one]
  rw [show nrd (φ (x : ℍ[ℚ, a, b] ⊗[ℚ] K)) * nrd (φ y) *
      nrd (φ ((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K)) = nrd (φ y) by
    linear_combination nrd (φ y) * h1]

/-- **D2b. The local embedding number at `p` is `1 − {O/p}`.** For `α` a root of `X² − tX + n`, `e = 4n − t² > 0`,
`p² ∤ e`: the double cosets `ℚ_p(α)^× \ B_v^× / Λ_v^×` number `2` if `(−e/p) = −1` and `1` if `p ∣ e`. -/
theorem card_doubleCoset_ramified (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (t n : ℤ) (α : ℍ[ℚ, a, b]) (hα : IsQuadraticDatum t n α) (e : ℕ) (he : (e : ℤ) = 4 * n - t ^ 2) (he0 : 0 < e)
    (hpe : ¬ p ^ 2 ∣ e) (hsplit : eichlerSym p e ≠ 1) :
    Nat.card (DoubleCoset.Quotient
        {x : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ |
          (x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) * (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) =
            (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * x}
        (Submodule.localBoxUnits Λ v)) = (1 - eichlerSym p e).toNat := by
  classical
  have hq := (RH.CdData.mem_asIdeal_iff v p (Fact.out)).1 hpv
  subst hq
  set K := v.adicCompletion ℚ
  have hdiv : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] K, z ≠ 0 → IsUnit z := (hdef.2.2 v).mpr hpv
  obtain ⟨φ, -, hφ⟩ := QuaternionAlgebra.exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
    (R := ℚ) (S := K) (c₁ := a) (c₂ := (0 : ℚ)) (c₃ := b) (d₁ := algebraMap ℚ K a) (d₂ := (0 : K))
    (d₃ := algebraMap ℚ K b) rfl (map_zero _) rfl
    (AlgEquiv.refl : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] ≃ₐ[K] ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b])
  have hφ' : ∀ (z : ℍ[ℚ, a, b]) (r : K),
      φ (z ⊗ₜ[ℚ] r) = r • (⟨algebraMap ℚ K z.re, algebraMap ℚ K z.imI, algebraMap ℚ K z.imJ, algebraMap ℚ K z.imK⟩ :
        ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) := by
    intro z r; rw [hφ]; rfl
  have hΛv : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] K, z ∈ Submodule.localBox Λ v ↔ N v φ z ≤ 1 := by
    intro z
    rw [QuaternionAlgebra.IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit hΛ v hdiv
        φ hφ' z, ← eK_mem_iff, ← nrd_Θ]
    rfl
  have hUN := mem_localBoxUnits_iff_N v φ Λ hΛv
  have hnrd1 : ∀ z : ℍ[ℚ, a, b], nrd (Θ v φ (z ⊗ₜ[ℚ] (1 : K))) = ((nrd z : ℚ) : ℚ_[(primesEquiv v : ℕ)]) := by
    intro z
    rw [nrd_Θ, nrd_φ_tmul v φ hφ', one_pow, one_mul, eK_algebraMap]
  have hne0 : ∀ g : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ, nrd (Θ v φ (g : ℍ[ℚ, a, b] ⊗[ℚ] K)) ≠ 0 := by
    intro g h
    apply N_unit_ne_zero v φ g
    unfold N
    rw [h, norm_zero]
  -- the valuation of the reduced norm, a homomorphism `B_v^× → ℤ`
  let vH : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (nrd (Θ v φ (g : ℍ[ℚ, a, b] ⊗[ℚ] K))).valuation
      map_one' := by
        simp only [Units.val_one, map_one, nrd_one, Padic.valuation_one, ofAdd_zero]
      map_mul' := fun g h => by
        simp only [Units.val_mul, map_mul, nrd_mul']
        rw [Padic.valuation_mul (hne0 g) (hne0 h), ofAdd_add] }
  have hvH : ∀ g : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ,
      Multiplicative.toAdd (vH g) = (nrd (Θ v φ (g : ℍ[ℚ, a, b] ⊗[ℚ] K))).valuation := fun g => rfl
  have hvalU : ∀ u, u ∈ Submodule.localBoxUnits Λ v ↔ Multiplicative.toAdd (vH u) = 0 := by
    intro u
    rw [hUN, hvH]
    show ‖nrd (Θ v φ (u : ℍ[ℚ, a, b] ⊗[ℚ] K))‖ = 1 ↔ _
    constructor
    · exact D2.valuation_eq_zero_of_norm_eq_one
    · intro h
      rw [Padic.norm_eq_zpow_neg_valuation (hne0 u), h, neg_zero, zpow_zero]
  have hunit : ∀ z : ℍ[ℚ, a, b], nrd z ≠ 0 → ∃ g : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ,
      (g : ℍ[ℚ, a, b] ⊗[ℚ] K) = z ⊗ₜ[ℚ] (1 : K) ∧
        Multiplicative.toAdd (vH g) = padicValRat (primesEquiv v : ℕ) (nrd z) := by
    intro z hz
    have h0 : z ⊗ₜ[ℚ] (1 : K) ≠ 0 := by
      intro h
      have := hnrd1 z
      rw [h, map_zero, nrd_zero] at this
      exact hz (by exact_mod_cast this.symm)
    refine ⟨(hdiv _ h0).unit, (hdiv _ h0).unit_spec, ?_⟩
    rw [hvH, (hdiv _ h0).unit_spec, hnrd1, Padic.valuation_ratCast]
  -- the two subgroups
  let HS : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ :=
    { carrier := {x | (x : ℍ[ℚ, a, b] ⊗[ℚ] K) * (α ⊗ₜ[ℚ] (1 : K)) = (α ⊗ₜ[ℚ] (1 : K)) * x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, Units.val_mul] at *
        rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      one_mem' := by simp
      inv_mem' := fun {x} hx => Commute.units_inv_left hx }
  let US : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ :=
    { carrier := Submodule.localBoxUnits Λ v
      mul_mem' := fun {x y} hx hy => (hUN _).2 (by
        rw [Units.val_mul, N_mul, (hUN _).1 hx, (hUN _).1 hy, mul_one])
      one_mem' := (hUN 1).2 (by rw [Units.val_one, N_one])
      inv_mem' := fun {x} hx => (hUN _).2 (by rw [N_inv, (hUN _).1 hx, inv_one]) }
  show Nat.card (DoubleCoset.Quotient (HS : Set (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) (US : Set (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ)) = _
  have hvalU' : ∀ u, u ∈ US ↔ Multiplicative.toAdd (vH u) = 0 := hvalU
  -- the pure part `β = α − t/2`
  obtain ⟨hαβ, hnβ⟩ := D2.quadraticDatum_pure t n α hα e he he0
  set β : ℍ[ℚ, a, b] := ⟨0, α.imI, α.imJ, α.imK⟩ with hβdef
  have hb : β = α - algebraMap ℚ ℍ[ℚ, a, b] ((t : ℚ) / 2) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact hαβ.symm
  have he0' : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
  have hβne : nrd β ≠ 0 := by rw [hnβ]; exact div_ne_zero he0' four_ne_zero
  have hβcomm : (β ⊗ₜ[ℚ] (1 : K)) * (α ⊗ₜ[ℚ] (1 : K)) = (α ⊗ₜ[ℚ] (1 : K)) * (β ⊗ₜ[ℚ] (1 : K)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    rw [hb]
    exact (Commute.refl α).sub_left (Algebra.commute_algebraMap_left _ _)
  have hq5 : 5 ≤ (primesEquiv v : ℕ) := hp
  have h4 : padicValNat (primesEquiv v : ℕ) 4 = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
  -- the arithmetic of `{O/p}`
  rw [eichlerSym, if_neg hpe] at hsplit ⊢
  rw [eulerSym] at hsplit ⊢
  by_cases hz : (((-(e : ℤ)) : ℤ) : ZMod (primesEquiv v : ℕ)) = 0
  · -- `p ∣ e`: `ℚ_p(α)` is ramified, `w(β) = 1`, one double coset
    rw [if_pos hz]
    norm_num
    have : NeZero 1 := ⟨one_ne_zero⟩
    obtain ⟨g, hg, hvg⟩ := hunit β hβne
    refine D2.card_doubleCoset_of_val HS US vH 1 hvalU' (fun _ _ => one_dvd _) ⟨g, ?_, ?_⟩
      (fun _ => ⟨1, Subsingleton.elim _ _⟩)
    · show (g : ℍ[ℚ, a, b] ⊗[ℚ] K) * (α ⊗ₜ[ℚ] (1 : K)) = (α ⊗ₜ[ℚ] (1 : K)) * g
      rw [hg]; exact hβcomm
    · rw [hvg, hnβ]
      have hdvd : (primesEquiv v : ℕ) ∣ e := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
        rw [dvd_neg] at this
        exact_mod_cast this
      have hv1 : padicValNat (primesEquiv v : ℕ) e = 1 := by
        have h1 := (padicValNat_dvd_iff_le (p := (primesEquiv v : ℕ)) (n := 1) he0.ne').1 (by rw [pow_one]; exact hdvd)
        have h2 : ¬ 2 ≤ padicValNat (primesEquiv v : ℕ) e := fun h => hpe ((padicValNat_dvd_iff_le (p := (primesEquiv v : ℕ)) (n := 2) he0.ne').2 h)
        omega
      rw [padicValRat.div he0' four_ne_zero, show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValRat.of_nat, hv1, h4]
      norm_num
  · -- `(−e/p) = −1`: `ℚ_p(α)` is unramified, norms have even valuation, two double cosets
    rw [if_neg hz] at hsplit ⊢
    have hpow : ¬ (((-(e : ℤ)) : ℤ) : ZMod (primesEquiv v : ℕ)) ^ (((primesEquiv v : ℕ) - 1) / 2) = 1 := by
      intro h; rw [if_pos h] at hsplit; exact hsplit rfl
    rw [if_neg hpow]
    norm_num
    have : NeZero 2 := ⟨two_ne_zero⟩
    have hodd : (primesEquiv v : ℕ) % 2 = 1 :=
      Nat.odd_iff.1 ((Fact.out : (primesEquiv v : ℕ).Prime).odd_of_ne_two (by omega))
    -- `−e` is not a square mod `p`
    have hc : ∀ s u : ZMod (primesEquiv v : ℕ), s ^ 2 + ((e : ℤ) : ZMod (primesEquiv v : ℕ)) * u ^ 2 = 0 →
        s = 0 ∧ u = 0 := by
      intro s u hsu
      by_cases hu : u = 0
      · subst hu
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          pow_eq_zero_iff] at hsu
        exact ⟨hsu, rfl⟩
      · exfalso
        apply hpow
        have hsq : (s * u⁻¹) ^ 2 = (((-(e : ℤ)) : ℤ) : ZMod (primesEquiv v : ℕ)) := by
          field_simp
          push_cast at hsu ⊢
          linear_combination hsu
        have hsu0 : s * u⁻¹ ≠ 0 := by
          intro h0
          rw [h0] at hsq
          exact hz (by rw [← hsq]; ring)
        rw [← hsq, ← pow_mul, show 2 * (((primesEquiv v : ℕ) - 1) / 2) = (primesEquiv v : ℕ) - 1 by omega,
          ZMod.pow_card_sub_one_eq_one hsu0]
    -- the scalar `p`
    obtain ⟨gq, hgq, hvgq⟩ := hunit (algebraMap ℚ ℍ[ℚ, a, b] ((primesEquiv v : ℕ) : ℚ)) (by
      rw [QuaternionAlgebra.algebraMap_eq, nrd_mk]
      have : ((primesEquiv v : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : (primesEquiv v : ℕ).Prime).ne_zero
      simpa using this)
    have hA : eK v (algebraMap ℚ K a) ≠ 0 := by
      rw [eK_algebraMap]; exact_mod_cast hdef.1.ne
    have hB : eK v (algebraMap ℚ K b) ≠ 0 := by
      rw [eK_algebraMap]; exact_mod_cast hdef.2.1.ne
    refine D2.card_doubleCoset_of_val HS US vH 2 hvalU' ?_ ⟨gq, ?_, ?_⟩ ?_
    · -- every element commuting with `α` has norm of even valuation
      intro h hh
      have hh' : Commute (h : ℍ[ℚ, a, b] ⊗[ℚ] K) (α ⊗ₜ[ℚ] (1 : K)) := hh
      have hcomm : (h : ℍ[ℚ, a, b] ⊗[ℚ] K) * (β ⊗ₜ[ℚ] (1 : K)) = (β ⊗ₜ[ℚ] (1 : K)) * h := by
        have : β ⊗ₜ[ℚ] (1 : K) = α ⊗ₜ[ℚ] (1 : K) - algebraMap ℚ (ℍ[ℚ, a, b] ⊗[ℚ] K) ((t : ℚ) / 2) := by
          rw [Algebra.TensorProduct.algebraMap_apply, ← TensorProduct.sub_tmul, hb]
        rw [this]
        exact hh'.sub_right (Algebra.commute_algebraMap_right _ _)
      have hΘc : Θ v φ (h : ℍ[ℚ, a, b] ⊗[ℚ] K) * Θ v φ (β ⊗ₜ[ℚ] (1 : K)) =
          Θ v φ (β ⊗ₜ[ℚ] (1 : K)) * Θ v φ (h : ℍ[ℚ, a, b] ⊗[ℚ] K) := by
        rw [← map_mul, ← map_mul, hcomm]
      have hCre : (Θ v φ (β ⊗ₜ[ℚ] (1 : K))).re = 0 := by
        show (eK v).toRingEquiv ((φ (β ⊗ₜ[ℚ] (1 : K))).re) = 0
        rw [hφ', one_smul]
        show (eK v).toRingEquiv (algebraMap ℚ K 0) = 0
        simp
      have hCne : Θ v φ (β ⊗ₜ[ℚ] (1 : K)) ≠ 0 := by
        intro h0
        have := hnrd1 β
        rw [h0, nrd_zero] at this
        exact hβne (by exact_mod_cast this.symm)
      obtain ⟨x, z, hxz⟩ := D2.exists_nrd_eq_of_commute hA hB two_ne_zero _ _ hCre hCne hΘc
      rw [hnrd1 β, hnβ] at hxz
      rw [hvH, hxz]
      have hne : x ^ 2 + z ^ 2 * (((e : ℚ) / 4 : ℚ) : ℚ_[(primesEquiv v : ℕ)]) ≠ 0 := hxz ▸ hne0 h
      have key : (2 * x) ^ 2 + (((e : ℤ) : ℚ_[(primesEquiv v : ℕ)])) * z ^ 2 =
          4 * (x ^ 2 + z ^ 2 * (((e : ℚ) / 4 : ℚ) : ℚ_[(primesEquiv v : ℕ)])) := by
        push_cast; ring
      have h4ne : (4 : ℚ_[(primesEquiv v : ℕ)]) ≠ 0 := by norm_num
      have hev := D2.even_valuation_sq_add (e : ℤ) hc (2 * x) z (by rw [key]; exact mul_ne_zero h4ne hne)
      rw [key, Padic.valuation_mul h4ne hne, Padic.valuation_ofNat, h4, Nat.cast_zero, zero_add] at hev
      exact even_iff_two_dvd.1 hev
    · show (gq : ℍ[ℚ, a, b] ⊗[ℚ] K) * (α ⊗ₜ[ℚ] (1 : K)) = (α ⊗ₜ[ℚ] (1 : K)) * gq
      rw [hgq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        (Algebra.commute_algebraMap_left _ α).eq]
    · rw [hvgq, QuaternionAlgebra.algebraMap_eq, nrd_mk]
      have hp1 : 1 < (primesEquiv v : ℕ) := (Fact.out : (primesEquiv v : ℕ).Prime).one_lt
      have : (((primesEquiv v : ℕ) : ℚ) ^ 2 - a * 0 ^ 2 - b * 0 ^ 2 + a * b * 0 ^ 2) = ((primesEquiv v : ℕ) : ℚ) ^ 2 := by
        ring
      rw [this, padicValRat.pow, padicValRat.self hp1]
      norm_num
    · -- an element of odd valuation, from the division algebra
      have hAn : RH.CdData.Aniso ℚ_[(primesEquiv v : ℕ)] (a : ℚ_[(primesEquiv v : ℕ)]) (b : ℚ_[(primesEquiv v : ℕ)]) :=
        (RH.CdData.aniso_adicCompletion_iff v a b).1 ((RH.CdData.forall_isUnit_tensor_iff K a b).1 hdiv)
      have hcast : ∀ k : ℤ, ¬ Even k → ((k : ℤ) : ZMod 2) = 1 := by
        intro k hk
        rw [Int.not_even_iff_odd] at hk
        obtain ⟨m, rfl⟩ := hk
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl]
        ring
      have hg1 : ∃ g : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ, ((Multiplicative.toAdd (vH g) : ℤ) : ZMod 2) = 1 := by
        rcases D2.odd_padicValRat_of_aniso (by omega) hdef.1.ne hdef.2.1.ne hAn with hodd | hodd
        · obtain ⟨g, -, hvg⟩ := hunit (⟨0, 1, 0, 0⟩ : ℍ[ℚ, a, b]) (by
            rw [nrd_mk]; simpa using hdef.1.ne)
          refine ⟨g, ?_⟩
          rw [hvg, nrd_mk, show (0 : ℚ) ^ 2 - a * 1 ^ 2 - b * 0 ^ 2 + a * b * 0 ^ 2 = -a by ring, padicValRat.neg]
          exact hcast _ hodd
        · obtain ⟨g, -, hvg⟩ := hunit (⟨0, 0, 1, 0⟩ : ℍ[ℚ, a, b]) (by
            rw [nrd_mk]; simpa using hdef.2.1.ne)
          refine ⟨g, ?_⟩
          rw [hvg, nrd_mk, show (0 : ℚ) ^ 2 - a * 0 ^ 2 - b * 1 ^ 2 + a * b * 0 ^ 2 = -b by ring, padicValRat.neg]
          exact hcast _ hodd
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      intro z
      rcases h01 z with rfl | rfl
      · exact ⟨1, by rw [map_one, toAdd_one, Int.cast_zero]⟩
      · exact hg1



end RH.EichlerTrace
