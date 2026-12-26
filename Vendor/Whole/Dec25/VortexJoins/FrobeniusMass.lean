import Vendor.Whole.Dec25.HiggsTorus.HiggsTorus
import Vendor.Whole.Dec25.GaussianFrobenius.FrobeniusSign
import Vendor.Whole.Dec25.NumberFieldAbc.QuadraticNorm
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw

/-!
# The mass of a Frobenius turn is a square with an arithmetic floor

Put the trace `a` of a curve over `𝔽_q` on the `SU(2)` torus as the turn `cartan (arccos (a / (2√q)))` (`turnOf`, `curveTurn`,
`frobTurn`). Its half-trace is `a / (2√q)` and its Higgs mass (`RH.HiggsTorus.higgsMass`, `4 (1 − (½ Re tr)²)`) is
`4 − a²/q = (4q − a²)/q` (`higgsMass_turnOf`, `higgsMass_frobTurn`). For `y² = x³ − x`:

* **`frob_mass_eq_sq`** (`q ≡ 1 mod 4`): `a = 2A`, `q = A² + B²`, `A` odd, `B` even, and the mass is `4B²/q`;
  `sixteen_dvd_mass_num`: `16 ∣ 4q − a²`.
* **`frob_mass_dichotomy`**: the mass is `0` or at least `16/q`. **`frob_mass_zero`**: mass `0` forces `q` to be a square
  and the turn to be central (`±1`). The converse fails: `q = 25 = 3² + 4²` has `a = −6`, mass `64/25`.
* **`frob_mass_prime`**, **`frob_mass_zmod`**: for `q = p` prime, `p ≡ 1 mod 4`, the mass is at least `16/p` (so positive)
  and the turn is neither `1` nor `−1`. **`frob_mass_thirteen`**: at `p = 13` the mass is `16/13`, the floor itself.
* **`frob_vortex`** (`q ≡ 3 mod 4`): `a = 0`, the turn is `cartan (π/2)`, mass `4`, it has a vortex partner, and the torus
  involution acts on it as the centre.
* **`twist_mass_eq`**, **`twist_mass_prime`**: every congruent-number curve `y² = x³ − d²x` gives the same mass.
* **`card_mul_card_twist`**: for `d` a non-square, `#E · #E^d = (q − 1)² + q · mass`, and in Kesten–McKay form
  `q² − 2q(2c² − 1) + 1` with `c` the half-trace of the turn (`card_mul_card_twist_plancherel`); `vacuum_gap_le_card`:
  `(√q − 1)² ≤ #E` and `≤ #E^d`.
* **`quad_mass_floor`**, **`quad_turn_mass`**: for `β` in an imaginary quadratic field outside `ℤ`, the turn of `(Tr β, N β)`
  has mass `(4N − Tr²)/N ≥ |disc F| / N`.
* **`floor_tendsto_zero`**: the floor `16/p` tends to `0`.

**Used by name.** `RH.HiggsTorus.higgsMass`, `higgsMass_cartan`, `massless_iff_central`, `vortex_iff_heaviest`,
`centre_iff_heaviest` (`Dec25/HiggsTorus/HiggsTorus.lean`); `YMCentre.Toy2D.halfReTr_cartan`
(`Dec18/SethWilsonNotes/Seth/YMCentre/Toy2D/SU2Diag.lean`); `RH.CongruentNumber.trace`, `shortCurve`, `trace_twist`
(`Dec25/CongruentNumbers/PointCount.lean`); `RH.GaussianFrobenius.trace_sq_le`, `trace_eq_zero_of_mod_four`,
`isElliptic_one`, `isElliptic_d` (`Dec25/GaussianFrobenius/GaussianFrobenius.lean`); `frobenius_pinned`, `odd_even_of_sq`,
`trace_thirteen` (`Dec25/GaussianFrobenius/FrobeniusSign.lean`); `RH.NumberFieldAbc.abs_discr_add_trace_sq_le`
(`Dec25/NumberFieldAbc/QuadraticNorm.lean`); `RH.BoostRotation.gap_ge` (`Dec13/BoostRotation/BoostRotation.lean`);
`RH.HeckeAngleLaw.plancherel_is_haar_times_adjoint_letter` (`Dec14/HeckeAngleLaw/HeckeAngleLaw.lean`). Mathlib:
`Real.cos_arccos`, `Prime.not_isSquare`, `NumberField.discr_ne_zero`, `quadraticChar_sq_one`.

**New here.** The turn of a trace and its mass; the mass as `4B²/q` with `B` even; the floor `16/q` and the dichotomy; the
non-central turn at split primes; the vortex at inert primes read through the Higgs torus; the product identity tying the
vacuum gap of `BoostRotation` to the mass; the quadratic-field floor in divided form.

**How thin.** Every step is algebra on proved statements. The mass formula is `cos (arccos x) = x`. `4B²/q` is a rewrite of
`frobenius_pinned`; the floor is "an even nonzero integer has square at least `4`". The product identity is true by `ring`
once both point counts are written as `q + 1 ∓ a`. The quadratic floor is a division of `abs_discr_add_trace_sq_le`.
What is not by construction: the floor `16/p` is four times the discriminant floor `|disc ℚ(i)|/p = 4/p` that the field alone
gives, and the extra `4` comes from the parity of the trace (`4 ∣ #E`, the full two-torsion, is enough; `frobenius_pinned` has the
stronger `8 ∣ #E`, which uses a point of order four); it is attained (`p = 13` in Lean; `p = 5, 29` by point count). The inert
value agrees with the tree's `U(1)` statement `RH.HiggsTorus.quadratic_mass` (`4` in both); the split value does not (mass `0`
there, a massive non-central turn here), and no theorem joins the two. The mass formula and the product identity hold for any
curve with `a² ≤ 4q` and its twist of opposite trace; only the `16` and the vortex at `q ≡ 3 mod 4` use `y² = x³ − x`. Mass
`0` does occur: at `q = 9` and `49` the trace is `−6` and `−14` (the independent checker proved both from `frobenius_pinned`
alone, in its check file).

**What it does not say.** That the Frobenius *is* this element of `SU(2)` is a choice made in words: `turnOf` is defined from
the trace, and nothing here builds a representation in which Frobenius acts as `cartan θ`. No statement about curves is new.
The floor `16/p` tends to `0` as `p` grows (`floor_tendsto_zero`), so it is no uniform mass gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open RH.HiggsTorus RH.CongruentNumber RH.GaussianFrobenius YMCentre.Compactified YMCentre.Toy2D YMIRBasin.ConcreteHaar
open StatementsV3 NumberField Module

/-! ## The turn of a trace -/

/-- The torus element whose half-trace is `a / (2√q)`. -/
def turnOf (a q : ℝ) : SUN 2 := cartan (Real.arccos (a / (2 * √q)))

theorem turn_bound {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) : -1 ≤ a / (2 * √q) ∧ a / (2 * √q) ≤ 1 := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  have h1 : (a / (2 * √q)) ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, hss, div_le_one (by positivity)]; linarith
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)

theorem halfReTr_turnOf {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) : halfReTr (turnOf a q) = a / (2 * √q) := by
  obtain ⟨h1, h2⟩ := turn_bound hq h
  rw [turnOf, halfReTr_cartan, Real.cos_arccos h1 h2]

/-- **The mass of the turn**: `4 − a²/q`. -/
theorem higgsMass_turnOf {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) : higgsMass (turnOf a q) = 4 - a ^ 2 / q := by
  rw [higgsMass, halfReTr_turnOf hq h, div_pow, mul_pow, Real.sq_sqrt hq.le]
  field_simp
  ring

theorem higgsMass_turnOf' {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) :
    higgsMass (turnOf a q) = (4 * q - a ^ 2) / q := by
  rw [higgsMass_turnOf hq h]; field_simp

/-! ## The Frobenius turn -/

section curves

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The turn of a curve over `F`: `cartan (arccos (a / (2√q)))`, `a` its trace. -/
def curveTurn (W : WeierstrassCurve F) : SUN 2 := turnOf (trace W : ℝ) (Fintype.card F : ℝ)

/-- The turn of `y² = x³ − x` over `F`. -/
def frobTurn (F : Type*) [Field F] [Fintype F] [DecidableEq F] : SUN 2 := curveTurn (shortCurve (-1 : F) 0)

omit [DecidableEq F] in
theorem card_pos_real : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos

theorem trace_sq_le_real [Fact (ringChar F ≠ 2)] :
    ((trace (shortCurve (-1 : F) 0) : ℤ) : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
  exact_mod_cast trace_sq_le (F := F)

/-- **The mass of the Frobenius turn**: `4 − a²/q`. -/
theorem higgsMass_frobTurn [Fact (ringChar F ≠ 2)] :
    higgsMass (frobTurn F) = 4 - ((trace (shortCurve (-1 : F) 0) : ℤ) : ℝ) ^ 2 / (Fintype.card F : ℝ) :=
  higgsMass_turnOf card_pos_real trace_sq_le_real

theorem halfReTr_frobTurn [Fact (ringChar F ≠ 2)] :
    halfReTr (frobTurn F) = ((trace (shortCurve (-1 : F) 0) : ℤ) : ℝ) / (2 * √(Fintype.card F : ℝ)) :=
  halfReTr_turnOf card_pos_real trace_sq_le_real

/-- **The mass is `4B²/q` with `B` even** (`q ≡ 1 mod 4`). -/
theorem frob_mass_eq_sq [Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = Fintype.card F ∧ trace (shortCurve (-1 : F) 0) = 2 * A ∧ Odd A ∧ Even B ∧
      higgsMass (frobTurn F) = 4 * (B : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
  obtain ⟨A, B, h, ht, hA, -⟩ := frobenius_pinned hq (F := F)
  have hq' : ((Fintype.card F : ℕ) : ℤ) % 4 = 1 := by exact_mod_cast hq
  have hB := odd_even_of_sq h hq' hA
  refine ⟨A, B, h, ht, hA, hB, ?_⟩
  have hR : (A : ℝ) ^ 2 + (B : ℝ) ^ 2 = (Fintype.card F : ℝ) := by exact_mod_cast h
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := card_pos_real.ne'
  rw [higgsMass_frobTurn, ht, eq_div_iff hq0, sub_mul, div_mul_cancel₀ _ hq0]
  push_cast
  linear_combination (-4) * hR

/-- **`16 ∣ 4q − a²`**: the numerator of the mass `(4q − a²)/q`. -/
theorem sixteen_dvd_mass_num [Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) :
    (16 : ℤ) ∣ 4 * (Fintype.card F : ℤ) - trace (shortCurve (-1 : F) 0) ^ 2 := by
  obtain ⟨A, B, h, ht, hA, -⟩ := frobenius_pinned hq (F := F)
  have hq' : ((Fintype.card F : ℕ) : ℤ) % 4 = 1 := by exact_mod_cast hq
  obtain ⟨k, rfl⟩ := odd_even_of_sq h hq' hA
  exact ⟨k ^ 2, by rw [ht, ← h]; ring⟩

theorem one_le_sq_of_ne {k : ℤ} (hk : k ≠ 0) : (1 : ℤ) ≤ k ^ 2 := by
  have := Int.one_le_abs hk
  nlinarith [sq_abs k, abs_nonneg k]

/-- **The dichotomy**: over every field with `q ≡ 1 mod 4` the mass of the Frobenius turn is `0` or at least `16/q`. -/
theorem frob_mass_dichotomy [Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) :
    higgsMass (frobTurn F) = 0 ∨ 16 / (Fintype.card F : ℝ) ≤ higgsMass (frobTurn F) := by
  obtain ⟨A, B, -, -, -, ⟨k, rfl⟩, hm⟩ := frob_mass_eq_sq hq (F := F)
  rw [hm]
  by_cases hk : k = 0
  · left; subst hk; simp
  · right
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast one_le_sq_of_ne hk
    rw [div_le_div_iff_of_pos_right card_pos_real]
    push_cast
    nlinarith

/-- **Mass `0` forces `q` a square and the turn central.** -/
theorem frob_mass_zero [Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 1) (h0 : higgsMass (frobTurn F) = 0) :
    IsSquare (Fintype.card F : ℤ) ∧ (frobTurn F = 1 ∨ frobTurn F = negOne) := by
  refine ⟨?_, (massless_iff_central _).1 h0⟩
  obtain ⟨A, B, h, -, -, -, hm⟩ := frob_mass_eq_sq hq (F := F)
  rw [hm, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · have hB : (B : ℝ) = 0 := by nlinarith [sq_nonneg (B : ℝ)]
    have hB' : B = 0 := by exact_mod_cast hB
    exact ⟨A, by rw [← h, hB']; ring⟩
  · exact absurd h0 card_pos_real.ne'

/-- **At a prime `p ≡ 1 mod 4` the Frobenius turn is massive, with mass at least `16/p`, and not central.** -/
theorem frob_mass_prime [Fact (ringChar F ≠ 2)] (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 4 = 1) :
    16 / (Fintype.card F : ℝ) ≤ higgsMass (frobTurn F) ∧ 0 < higgsMass (frobTurn F) ∧
      frobTurn F ≠ 1 ∧ frobTurn F ≠ negOne := by
  have hns : ¬ IsSquare (Fintype.card F : ℤ) := (Nat.prime_iff_prime_int.mp hp).not_isSquare
  have hne : higgsMass (frobTurn F) ≠ 0 := fun h0 => hns (frob_mass_zero hq h0).1
  have hfl : 16 / (Fintype.card F : ℝ) ≤ higgsMass (frobTurn F) := (frob_mass_dichotomy hq).resolve_left hne
  have hpos : 0 < 16 / (Fintype.card F : ℝ) := div_pos (by norm_num) card_pos_real
  refine ⟨hfl, by linarith, fun h1 => hne ((massless_iff_central _).2 (Or.inl h1)),
    fun h1 => hne ((massless_iff_central _).2 (Or.inr h1))⟩

/-- **The vortex at `q ≡ 3 mod 4`**: `a = 0`, the turn is `cartan (π/2)`, its mass is `4`, it has a vortex partner, and the
torus involution acts on it as the centre. -/
theorem frob_vortex [Fact (ringChar F ≠ 2)] (hq : Fintype.card F % 4 = 3) :
    frobTurn F = cartan (Real.pi / 2) ∧ higgsMass (frobTurn F) = 4 ∧ (∃ Y, TwinObjects.Rel 1 (frobTurn F) Y) ∧
      cartan (-(Real.pi / 2)) = negOne * cartan (Real.pi / 2) := by
  have ht := trace_eq_zero_of_mod_four hq (F := F)
  have hturn : frobTurn F = cartan (Real.pi / 2) := by
    rw [frobTurn, curveTurn, turnOf, ht]; simp [Real.arccos_zero]
  have hm : higgsMass (frobTurn F) = 4 := by rw [higgsMass_frobTurn, ht]; simp
  refine ⟨hturn, hm, (vortex_iff_heaviest _).2 hm, (centre_iff_heaviest _).2 ?_⟩
  rw [← higgsMass_cartan, ← hturn, hm]

/-! ## Every congruent-number curve -/

theorem trace_twist_sq [Fact (ringChar F ≠ 2)] {d : F} [hd : Fact (d ≠ 0)] :
    trace (shortCurve (-d ^ 2) (0 : F)) ^ 2 = trace (shortCurve (-1 : F) 0) ^ 2 := by
  rw [trace_twist (Fact.out) hd.out, mul_pow, quadraticChar_sq_one hd.out, one_mul]

/-- **The twist does not change the mass**: `y² = x³ − d²x` has the same turn mass as `y² = x³ − x`. -/
theorem twist_mass_eq [Fact (ringChar F ≠ 2)] {d : F} [Fact (d ≠ 0)] :
    higgsMass (curveTurn (shortCurve (-d ^ 2) (0 : F))) = higgsMass (frobTurn F) := by
  have hsq : ((trace (shortCurve (-d ^ 2) (0 : F)) : ℤ) : ℝ) ^ 2 = ((trace (shortCurve (-1 : F) 0) : ℤ) : ℝ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, trace_twist_sq]
  have hle : ((trace (shortCurve (-d ^ 2) (0 : F)) : ℤ) : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
    rw [hsq]; exact trace_sq_le_real
  rw [curveTurn, higgsMass_turnOf card_pos_real hle, higgsMass_frobTurn, hsq]

theorem twist_mass_prime [Fact (ringChar F ≠ 2)] {d : F} [Fact (d ≠ 0)] (hp : (Fintype.card F).Prime)
    (hq : Fintype.card F % 4 = 1) :
    16 / (Fintype.card F : ℝ) ≤ higgsMass (curveTurn (shortCurve (-d ^ 2) (0 : F))) ∧
      curveTurn (shortCurve (-d ^ 2) (0 : F)) ≠ 1 ∧ curveTurn (shortCurve (-d ^ 2) (0 : F)) ≠ negOne := by
  obtain ⟨h1, h2, -, -⟩ := frob_mass_prime hp hq (F := F)
  rw [← twist_mass_eq (d := d)] at h1 h2
  exact ⟨h1, fun h => h2.ne' ((massless_iff_central _).2 (Or.inl h)),
    fun h => h2.ne' ((massless_iff_central _).2 (Or.inr h))⟩

/-! ## The vacuum gap and the mass -/

omit [DecidableEq F] in
theorem card_eq_real (W : WeierstrassCurve F) :
    (Nat.card W.toAffine.Point : ℝ) = (Fintype.card F : ℝ) + 1 - ((trace W : ℤ) : ℝ) := by
  have h : (Nat.card W.toAffine.Point : ℤ) = Fintype.card F + 1 - trace W := by unfold trace; ring
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  exact this

/-- **Point counts times the twist's**: for a non-square `d`, `#E · #E^d = (q − 1)² + q · mass`. -/
theorem card_mul_card_twist [Fact (ringChar F ≠ 2)] {d : F} [hd : Fact (d ≠ 0)] (hχ : quadraticChar F d = -1) :
    (Nat.card (shortCurve (-1 : F) 0).toAffine.Point : ℝ) * (Nat.card (shortCurve (-d ^ 2) (0 : F)).toAffine.Point : ℝ) =
      ((Fintype.card F : ℝ) - 1) ^ 2 + (Fintype.card F : ℝ) * higgsMass (frobTurn F) := by
  have ht : trace (shortCurve (-d ^ 2) (0 : F)) = - trace (shortCurve (-1 : F) 0) := by
    rw [trace_twist (Fact.out) hd.out, hχ]; ring
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := card_pos_real.ne'
  rw [card_eq_real, card_eq_real, ht, higgsMass_frobTurn]
  push_cast
  field_simp
  ring

/-- **The same in Kesten–McKay form**: `#E · #E^d = q² − 2q(2c² − 1) + 1`, `c` the half-trace of the turn. -/
theorem card_mul_card_twist_plancherel [Fact (ringChar F ≠ 2)] {d : F} [Fact (d ≠ 0)] (hχ : quadraticChar F d = -1) :
    (Nat.card (shortCurve (-1 : F) 0).toAffine.Point : ℝ) * (Nat.card (shortCurve (-d ^ 2) (0 : F)).toAffine.Point : ℝ) =
      (Fintype.card F : ℝ) ^ 2 - 2 * (Fintype.card F : ℝ) * (2 * halfReTr (frobTurn F) ^ 2 - 1) + 1 := by
  rw [RH.HeckeAngleLaw.plancherel_is_haar_times_adjoint_letter, card_mul_card_twist hχ, higgsMass]
  ring

/-- **The vacuum gap bounds both point counts**: `(√q − 1)² ≤ #E` and `(√q − 1)² ≤ #E^d` (`BoostRotation.gap_ge`). -/
theorem vacuum_gap_le_card [Fact (ringChar F ≠ 2)] {d : F} [Fact (d ≠ 0)] :
    (√(Fintype.card F : ℝ) - 1) ^ 2 ≤ (Nat.card (shortCurve (-1 : F) 0).toAffine.Point : ℝ) ∧
      (√(Fintype.card F : ℝ) - 1) ^ 2 ≤ (Nat.card (shortCurve (-d ^ 2) (0 : F)).toAffine.Point : ℝ) := by
  have hq := card_pos_real (F := F)
  have hs : 0 < 2 * √(Fintype.card F : ℝ) := by positivity
  have hsq : ((trace (shortCurve (-d ^ 2) (0 : F)) : ℤ) : ℝ) ^ 2 = ((trace (shortCurve (-1 : F) 0) : ℤ) : ℝ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, trace_twist_sq]
  have hb1 := (turn_bound hq (trace_sq_le_real (F := F))).2
  have hb2 := (turn_bound hq (hsq ▸ trace_sq_le_real (F := F))).2
  rw [div_le_one hs] at hb1 hb2
  rw [card_eq_real, card_eq_real]
  exact ⟨RH.BoostRotation.gap_ge hq hb1, RH.BoostRotation.gap_ge hq hb2⟩

end curves

/-! ## Over `ℤ/p`, and the check at `13` -/

/-- **Over `ℤ/p`**, `p ≡ 1 mod 4`: the Frobenius turn has mass at least `16/p` and is not central. -/
theorem frob_mass_zmod {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    16 / (p : ℝ) ≤ higgsMass (frobTurn (ZMod p)) ∧ frobTurn (ZMod p) ≠ 1 ∧ frobTurn (ZMod p) ≠ negOne := by
  have : Fact (ringChar (ZMod p) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; omega⟩
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨h1, -, h3, h4⟩ := frob_mass_prime (F := ZMod p) (by rw [hc]; exact hp.out) (by rw [hc]; exact hp4)
  rw [hc] at h1
  exact ⟨h1, h3, h4⟩

/-- **The floor is attained**: over `ℤ/13`, `a = 6` and the mass is `16/13`. -/
theorem frob_mass_thirteen : haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩;
    higgsMass (frobTurn (ZMod 13)) = 16 / 13 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (ringChar (ZMod 13) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; norm_num⟩
  have ht : trace (shortCurve (-1 : ZMod 13) 0) = 6 := trace_thirteen
  rw [higgsMass_frobTurn, ht, ZMod.card]
  norm_num

/-- The floor `16/p` tends to `0`: it is no uniform gap. -/
theorem floor_tendsto_zero : Filter.Tendsto (fun n : ℕ => (16 : ℝ) / n) Filter.atTop (nhds 0) :=
  tendsto_const_div_atTop_nhds_zero_nat 16

/-! ## The floor in an imaginary quadratic field -/

section quad

variable {F : Type} [Field F] [NumberField F]

/-- **`|disc F| / N(β) ≤ (4N(β) − Tr(β)²)/N(β)`**, with `N(β) > 0`, for `β ∈ 𝓞 F \ ℤ`, `F` imaginary quadratic. -/
theorem quad_mass_floor (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    0 < Algebra.norm ℚ (β : F) ∧
      |((discr F : ℤ) : ℚ)| / Algebra.norm ℚ (β : F) ≤
        (4 * Algebra.norm ℚ (β : F) - Algebra.trace ℚ F β ^ 2) / Algebra.norm ℚ (β : F) := by
  have h := RH.NumberFieldAbc.abs_discr_add_trace_sq_le h2 hc hβ
  have hd : 0 < |((discr F : ℤ) : ℚ)| := abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero F)
  have hN : 0 < Algebra.norm ℚ (β : F) := by nlinarith [sq_nonneg (Algebra.trace ℚ F β)]
  refine ⟨hN, (div_le_div_iff_of_pos_right hN).2 (by linarith)⟩

/-- **The turn of `(Tr β, N β)`** has mass `(4N − Tr²)/N ≥ |disc F| / N`. -/
theorem quad_turn_mass (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    higgsMass (turnOf ((Algebra.trace ℚ F β : ℚ) : ℝ) ((Algebra.norm ℚ (β : F) : ℚ) : ℝ)) =
        (4 * ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) - ((Algebra.trace ℚ F β : ℚ) : ℝ) ^ 2) /
          ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) ∧
      (|((discr F : ℤ) : ℝ)|) / ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) ≤
        higgsMass (turnOf ((Algebra.trace ℚ F β : ℚ) : ℝ) ((Algebra.norm ℚ (β : F) : ℚ) : ℝ)) := by
  have h := RH.NumberFieldAbc.abs_discr_add_trace_sq_le h2 hc hβ
  obtain ⟨hN, -⟩ := quad_mass_floor h2 hc hβ
  have hNr : (0 : ℝ) < ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) := by exact_mod_cast hN
  have hr : |((discr F : ℤ) : ℝ)| + ((Algebra.trace ℚ F β : ℚ) : ℝ) ^ 2 ≤ 4 * ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    exact this
  have hle : ((Algebra.trace ℚ F β : ℚ) : ℝ) ^ 2 ≤ 4 * ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) := by
    linarith [abs_nonneg ((discr F : ℤ) : ℝ)]
  have hm := higgsMass_turnOf' hNr hle
  refine ⟨hm, ?_⟩
  rw [hm, div_le_div_iff_of_pos_right hNr]
  linarith

end quad

end RH.VortexJoins

end

#print axioms RH.VortexJoins.higgsMass_frobTurn
#print axioms RH.VortexJoins.frob_mass_eq_sq
#print axioms RH.VortexJoins.sixteen_dvd_mass_num
#print axioms RH.VortexJoins.frob_mass_dichotomy
#print axioms RH.VortexJoins.frob_mass_zero
#print axioms RH.VortexJoins.frob_mass_prime
#print axioms RH.VortexJoins.frob_vortex
#print axioms RH.VortexJoins.twist_mass_eq
#print axioms RH.VortexJoins.twist_mass_prime
#print axioms RH.VortexJoins.card_mul_card_twist
#print axioms RH.VortexJoins.card_mul_card_twist_plancherel
#print axioms RH.VortexJoins.vacuum_gap_le_card
#print axioms RH.VortexJoins.frob_mass_zmod
#print axioms RH.VortexJoins.frob_mass_thirteen
#print axioms RH.VortexJoins.floor_tendsto_zero
#print axioms RH.VortexJoins.quad_mass_floor
#print axioms RH.VortexJoins.quad_turn_mass
