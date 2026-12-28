import Vendor.Whole.Dec28.FrobeniusCount.FixedPoints
import Vendor.FLT.Definitions.Def_TateCurve_TateParameter

/-!
# Banach's fixed points at both kinds of prime: the unit root of Frobenius and the Tate parameter

**At a good ordinary prime.** For an integer `a` with `p ∤ a`, the map `x ↦ a − p/x` sends the unit sphere of `ℚ_p` to
itself and contracts by `1/p`. Its Banach fixed point (`ContractingWith.fixedPoint`) is the **unit root** `u` of the
Frobenius polynomial `X² − aX + p` (`unit_root`). The other root `p/u` has norm `1/p`. So the Newton slopes of Frobenius
are `0` and `1`, the Hodge numbers `h^{1,0} = h^{0,1} = 1` of `H¹`: Mazur's "Newton above Hodge", with equality, exactly
at the ordinary curves. A unit root exists exactly when `p ∤ a` (`ordinary_iff_unit_root`). At `a = 0`, the
supersingular trace, both roots have `‖x‖² = 1/p`: slope `1/2` (`supersingular_slope`). For an elliptic curve over
`𝔽_p` with `p ∤ a_p` this is the unit root of its Frobenius, and with `t = a_p` (`frobeniusTrace_eq_traceOfFrobenius`)
the unit root of the Galois Frobenius (`galois_unit_root`).

**At a prime of `ABC`.** There the Frey curve `E_{A,B}` has `|j|_p > 1`: `c₄ = 16(A² + AB + B²)` is a unit and `p`
divides `Δ = 16(ABC)²` (`frey_norm_j`). So it is a Tate curve: the FLT tree's Tate parameter `q` with `j(E_q) = j` is
the Banach fixed point of `jInversionStep` (`TateCurve.exists_tateParameter_of_isElliptic`), with `|q| = |j|⁻¹`
(`frey_tateParameter`). The node of `RH.FreyCollapse.frey_node_mod_p` is the reduction of this Tate curve.

So both kinds of prime of the Frey curve carry a Banach fixed point. At the corners it is the unit root of Frobenius,
and at the primes of `rad(ABC)` it is the Tate parameter.
-/

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace RH.FrobeniusCount

section UnitRoot

variable {p : ℕ} [Fact p.Prime]

theorem norm_intCast_eq_one {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : ‖(a : ℚ_[p])‖ = 1 :=
  le_antisymm (Padic.norm_int_le_one a) (not_lt.mp fun h => ha (Padic.norm_intCast_lt_one_iff.mp h))

theorem inv_p_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- **The unit root of Frobenius is a Banach fixed point.** For `p ∤ a`, `x ↦ a − p/x` contracts the unit sphere of
`ℚ_p` by `1/p`. Its fixed point `u` is the unique root of `X² − aX + p` of norm `1`. The other root `p/u` has norm
`1/p`: Newton slopes `0` and `1`. -/
theorem unit_root (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ u : ℚ_[p], ‖u‖ = 1 ∧ u ^ 2 - a * u + p = 0 ∧
      (∀ x : ℚ_[p], ‖x‖ = 1 → x ^ 2 - a * x + p = 0 → x = u) ∧
      ‖(p : ℚ_[p]) / u‖ = (p : ℝ)⁻¹ ∧ u + p / u = a ∧ u * (p / u) = p := by
  set S : Set ℚ_[p] := {x | ‖x‖ = 1} with hS
  have hSclosed : IsClosed S := isClosed_eq continuous_norm continuous_const
  have : CompleteSpace S := hSclosed.completeSpace_coe
  have h1S : (1 : ℚ_[p]) ∈ S := by simp [hS]
  have : Nonempty S := ⟨⟨1, h1S⟩⟩
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_p_lt_one
  have han : ‖(a : ℚ_[p])‖ = 1 := norm_intCast_eq_one ha
  have hx0 : ∀ x : S, (x : ℚ_[p]) ≠ 0 := fun x h0 => by
    have hx : ‖(x : ℚ_[p])‖ = 1 := x.2
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have hmaps : ∀ x : S, (a : ℚ_[p]) - p / (x : ℚ_[p]) ∈ S := by
    intro x
    have hx : ‖(x : ℚ_[p])‖ = 1 := x.2
    have hq : ‖-((p : ℚ_[p]) / x)‖ = (p : ℝ)⁻¹ := by rw [norm_neg, norm_div, hpn, hx, div_one]
    show ‖(a : ℚ_[p]) - p / x‖ = 1
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rw [han, hq]; exact hp1.ne'), han, hq]
    exact max_eq_left hp1.le
  let φ : S → S := fun x => ⟨(a : ℚ_[p]) - p / (x : ℚ_[p]), hmaps x⟩
  have hK : (((p : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (p : ℝ)⁻¹ := by push_cast; rfl
  have hlip : LipschitzWith (p : ℝ≥0)⁻¹ φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hx : ‖(x : ℚ_[p])‖ = 1 := x.2
    have hy : ‖(y : ℚ_[p])‖ = 1 := y.2
    have e : ((a : ℚ_[p]) - p / x) - (a - p / y) = p * ((x : ℚ_[p]) - y) / (x * y) := by
      field_simp [hx0 x, hx0 y]
      ring
    show dist ((a : ℚ_[p]) - p / x) (a - p / y) ≤ (((p : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (x : ℚ_[p]) y
    rw [hK, dist_eq_norm, dist_eq_norm, e, norm_div, norm_mul, norm_mul, hpn, hx, hy, mul_one, div_one]
  have hcontract : ContractingWith (p : ℝ≥0)⁻¹ φ :=
    ⟨inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt), hlip⟩
  set u := ContractingWith.fixedPoint φ hcontract with hu
  have hfix : φ u = u := hcontract.fixedPoint_isFixedPt
  have hueq : (a : ℚ_[p]) - p / (u : ℚ_[p]) = u := congrArg Subtype.val hfix
  have hun : ‖(u : ℚ_[p])‖ = 1 := u.2
  have hu0 := hx0 u
  have hpu : (p : ℚ_[p]) / u = a - u := by linear_combination -hueq
  refine ⟨u, hun, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (· * (u : ℚ_[p])) hueq
    simp only [sub_mul, div_mul_cancel₀ _ hu0] at h
    linear_combination -h
  · intro x hx heq
    have hxS : x ∈ S := hx
    have hx0' : x ≠ 0 := hx0 ⟨x, hxS⟩
    have hpx : (p : ℚ_[p]) / x = a - x := by
      rw [div_eq_iff hx0']
      linear_combination heq
    have hfx : Function.IsFixedPt φ ⟨x, hxS⟩ := by
      apply Subtype.ext
      show (a : ℚ_[p]) - p / x = x
      rw [hpx]
      ring
    exact congrArg Subtype.val (hcontract.fixedPoint_unique hfx)
  · rw [norm_div, hpn, hun, div_one]
  · rw [hpu]
    ring
  · exact mul_div_cancel₀ _ hu0

/-- **A root of norm `1` forces `p ∤ a`**: `a x = x² + p` has norm `1`. -/
theorem not_dvd_of_unit_root {a : ℤ} {x : ℚ_[p]} (hx : ‖x‖ = 1) (h : x ^ 2 - a * x + p = 0) : ¬ (p : ℤ) ∣ a := by
  intro hd
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_p_lt_one
  have hlt : ‖(a : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.mpr hd
  have e : (a : ℚ_[p]) * x = x ^ 2 + p := by linear_combination -h
  have h1 : ‖x ^ 2 + (p : ℚ_[p])‖ = 1 := by
    rw [Padic.add_eq_max_of_ne (by rw [norm_pow, hx, one_pow, Padic.norm_p]; exact hp1.ne'), norm_pow, hx,
      one_pow, Padic.norm_p]
    exact max_eq_left hp1.le
  have h2 : ‖(a : ℚ_[p]) * x‖ < 1 := by
    rw [norm_mul, hx, mul_one]
    exact hlt
  rw [e, h1] at h2
  exact lt_irrefl _ h2

/-- **Ordinary exactly when Frobenius has a unit root**: Newton slopes `0, 1`, equal to the Hodge numbers, exactly
when `p ∤ a`. -/
theorem ordinary_iff_unit_root (a : ℤ) :
    ¬ (p : ℤ) ∣ a ↔ ∃ x : ℚ_[p], ‖x‖ = 1 ∧ x ^ 2 - a * x + p = 0 := by
  constructor
  · intro ha
    obtain ⟨u, hu, hroot, -⟩ := unit_root (p := p) a ha
    exact ⟨u, hu, hroot⟩
  · rintro ⟨x, hx, h⟩
    exact not_dvd_of_unit_root hx h

/-- **The supersingular slope is `1/2`**: a root of `X² + p` has `‖x‖² = 1/p`. -/
theorem supersingular_slope (x : ℚ_[p]) (h : x ^ 2 + p = 0) : ‖x‖ ^ 2 = (p : ℝ)⁻¹ := by
  have e : x ^ 2 = -(p : ℚ_[p]) := by linear_combination h
  rw [← norm_pow, e, norm_neg, Padic.norm_p]

end UnitRoot

section Curves

/-- **The unit root of the Frobenius of an ordinary curve over `𝔽_p`**: the Banach fixed point for `a = a_p`. -/
theorem curve_unit_root {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) (hord : ¬ (p : ℤ) ∣ W.traceOfFrobenius) :
    ∃ u : ℚ_[p], ‖u‖ = 1 ∧ u ^ 2 - W.traceOfFrobenius * u + p = 0 ∧ ‖(p : ℚ_[p]) / u‖ = (p : ℝ)⁻¹ := by
  obtain ⟨u, hu, hroot, -, hw, -⟩ := unit_root (p := p) W.traceOfFrobenius hord
  exact ⟨u, hu, hroot, hw⟩

/-- **The unit root of the Galois Frobenius**: its degree trace is `a_p`, so where `p ∤ a_p` its characteristic polynomial
`X² − tX + p` has the Banach unit root. -/
theorem galois_unit_root {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k]
    [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (hord : ¬ (p : ℤ) ∣ W.traceOfFrobenius) :
    ∃ u : ℚ_[p], ‖u‖ = 1 ∧ u ^ 2 - WeilPos.frobeniusTrace k W * u + p = 0 := by
  obtain ⟨u, hu, hroot, -⟩ := curve_unit_root W hord
  exact ⟨u, hu, by rw [frobeniusTrace_eq_traceOfFrobenius]; exact hroot⟩

end Curves

section Frey

/-- At a prime of `AB(A + B)`, for coprime `A, B`, the value `A² + AB + B²` is prime to `p`. -/
theorem not_dvd_c₄ {p : ℕ} (hp : p.Prime) {A B : ℤ} (hAB : IsCoprime A B) (hdvd : (p : ℤ) ∣ A * B * (A + B)) :
    ¬ (p : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hc
  rcases hpZ.dvd_or_dvd hdvd with h | hC
  · rcases hpZ.dvd_or_dvd h with hA | hB
    · have h2 : (p : ℤ) ∣ B ^ 2 := by
        have e : B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by ring
        rw [e]
        exact dvd_sub hc (dvd_mul_of_dvd_left hA _)
      exact hpZ.not_isUnit (hAB.isUnit_of_dvd' hA (hpZ.dvd_of_dvd_pow h2))
    · have h2 : (p : ℤ) ∣ A ^ 2 := by
        have e : A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by ring
        rw [e]
        exact dvd_sub hc (dvd_mul_of_dvd_left hB _)
      exact hpZ.not_isUnit (hAB.isUnit_of_dvd' (hpZ.dvd_of_dvd_pow h2) hB)
  · have h2 : (p : ℤ) ∣ A ^ 2 := by
      have e : A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by ring
      rw [e]
      exact dvd_sub hc (dvd_mul_of_dvd_right hC _)
    have hA := hpZ.dvd_of_dvd_pow h2
    have hB : (p : ℤ) ∣ B := by
      have := dvd_sub hC hA
      simpa using this
    exact hpZ.not_isUnit (hAB.isUnit_of_dvd' hA hB)

/-- **At a prime of `ABC` the Frey curve has `|j|_p > 1`.** `c₄ = 16(A² + AB + B²)` is a unit at odd `p`, and `p`
divides `Δ = 16(AB(A + B))²`. -/
theorem frey_norm_j {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B : ℤ} (hAB : IsCoprime A B)
    (hdvd : (p : ℤ) ∣ A * B * (A + B)) [(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).IsElliptic] :
    1 < ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).j‖₊ := by
  have hp := (Fact.out : p.Prime)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h16 : ¬ (p : ℤ) ∣ 16 := by
    intro h
    have h2 : (p : ℤ) ∣ 2 := hpZ.dvd_of_dvd_pow (show (p : ℤ) ∣ 2 ^ 4 by norm_num; exact h)
    have h2' : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
  have hc4 : ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).c₄‖ = 1 := by
    rw [RH.FreyStitch.freyAB_c₄]
    have e : (16 : ℚ_[p]) * ((A : ℚ_[p]) ^ 2 + A * B + (B : ℚ_[p]) ^ 2) =
        ((16 * (A ^ 2 + A * B + B ^ 2) : ℤ) : ℚ_[p]) := by push_cast; ring
    rw [e]
    refine norm_intCast_eq_one fun h => ?_
    rcases hpZ.dvd_or_dvd h with h | h
    · exact h16 h
    · exact not_dvd_c₄ hp hAB hdvd h
  have hΔ0 : (RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).Δ ≠ 0 :=
    (WeierstrassCurve.isUnit_Δ (W := RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p]))).ne_zero
  have hΔlt : ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).Δ‖ < 1 := by
    rw [RH.FreyStitch.freyAB_Δ]
    have e : (16 : ℚ_[p]) * ((A : ℚ_[p]) * B * (A + B)) ^ 2 = ((16 * (A * B * (A + B)) ^ 2 : ℤ) : ℚ_[p]) := by
      push_cast; ring
    rw [e]
    exact Padic.norm_intCast_lt_one_iff.mpr (dvd_mul_of_dvd_right (dvd_pow hdvd two_ne_zero) _)
  have hΔpos : 0 < ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).Δ‖ := norm_pos_iff.mpr hΔ0
  have hj : ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).j‖ =
      ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).Δ‖⁻¹ := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', norm_mul, norm_inv, norm_pow, hc4,
      one_pow, mul_one]
  have h1 : 1 < ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).j‖ := by
    rw [hj]
    exact one_lt_inv₀ hΔpos |>.mpr hΔlt
  exact_mod_cast h1

/-- **At a prime of `ABC` the Frey curve is a Tate curve, its parameter a Banach fixed point.** The FLT tree's Tate
parameter (`TateCurve.exists_tateParameter_of_isElliptic`, the fixed point of the contraction `jInversionStep`) gives
`q` with `|q| = |j|⁻¹ < 1` and `j(E_q) = j(E_{A,B})`. -/
theorem frey_tateParameter {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B : ℤ} (hAB : IsCoprime A B)
    (hdvd : (p : ℤ) ∣ A * B * (A + B)) [(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).IsElliptic] :
    ∃ q : ℚ_[p], ∃ (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1),
      ‖q‖₊ = ‖(RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).j‖₊⁻¹ ∧
        (haveI := TateCurve.isElliptic hq0 hq; (TateCurve.curve q).j) =
          (RH.FreyStitch.freyAB (A : ℚ_[p]) (B : ℚ_[p])).j :=
  TateCurve.exists_tateParameter_of_isElliptic _ (frey_norm_j hp2 hAB hdvd)

end Frey

end RH.FrobeniusCount
