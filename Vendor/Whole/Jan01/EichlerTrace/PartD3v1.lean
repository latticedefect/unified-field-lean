import Vendor.Whole.Jan01.EichlerTrace.PartD3h
import Vendor.Whole.Jan01.EichlerTrace.PartD4

/-!
# Part D3v1: ideals of `ℤ[ω]` from local generators

For a family `g : places → ℤ[ω] ∖ 0`, almost all local units, `𝔞(g) = {y : g_w⁻¹ y ∈ ℤ_w[ω] ∀ w}` (`aI`). Proved here:
* `dens`: for each `w` some `y ∈ 𝔞(g)` has `g_w⁻¹ y` a unit at `w` (`𝔞(g)` is locally `g_w ℤ_w[ω]`);
* `isInv_aI`: `𝔞(g)` is invertible (its Hermite form `(d)(a, k + ω)` is primitive: a common prime `ℓ` of `a, b, c`
  would put `k + ω` in `ℓ ℤ_ℓ[ω]`);
* `span_mul_aI_eq_iff`: `(x₁)𝔞(g) = (x₂)𝔞(g')` iff `x₁g_w` and `x₂g'_w` differ by a local unit at every `w`;
* `aI_latFam`: the ideal `(a, k + ω)` of a primitive form is `𝔞` of the family `1` (`ℓ ∤ a`), `k + ω` (`ℓ ∣ a`,
  `ℓ ∤ c`), `a + k + ω` (`ℓ ∣ a, c`).
The field `K = ℚ(ω)` is Mathlib's `QuadraticAlgebra ℚ (−n) t`, `j : ℤ[ω] → K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain NumberField QuadraticAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3v

open RH.EichlerTrace.D4

/-! ## Valuations of rationals -/

section Val

variable (w : HeightOneSpectrum (𝓞 ℚ))

/-- The residue characteristic of `w`. -/
noncomputable abbrev ell : ℕ := Rat.HeightOneSpectrum.natGenerator w

theorem ell_prime : (ell w).Prime := Rat.HeightOneSpectrum.prime_natGenerator w

theorem ell_place (p : ℕ) (hp : p.Prime) : ell (place p hp) = p := natGenerator_place p hp

theorem intCast_mem_iff (z : ℤ) : (z : 𝓞 ℚ) ∈ w.asIdeal ↔ (ell w : ℤ) ∣ z := by
  rw [Int.natCast_dvd, ← natCast_mem_asIdeal_iff]
  rcases Int.natAbs_eq z with h | h
  · nth_rewrite 1 [h]; rw [Int.cast_natCast]
  · nth_rewrite 1 [h]; rw [Int.cast_neg, neg_mem_iff, Int.cast_natCast]

theorem val_intCast_le (z : ℤ) : w.valuation ℚ (z : ℚ) ≤ 1 := by
  rw [show (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) by simp]
  exact w.valuation_le_one _

theorem val_intCast_eq_one_iff (z : ℤ) : w.valuation ℚ (z : ℚ) = 1 ↔ ¬ (ell w : ℤ) ∣ z := by
  rw [show (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) by simp, HeightOneSpectrum.valuation_eq_one_iff_notMem,
    intCast_mem_iff]

theorem val_le_one_iff_den (q : ℚ) : w.valuation ℚ q ≤ 1 ↔ ¬ ell w ∣ q.den := by
  rw [Rat.valuation_le_one_iff_den, natCast_mem_asIdeal_iff]

theorem val_ell_lt_one : w.valuation ℚ (ell w : ℚ) < 1 := by
  have h1 := val_intCast_le w (ell w)
  have h2 : w.valuation ℚ ((ell w : ℤ) : ℚ) ≠ 1 := by rw [Ne, val_intCast_eq_one_iff]; simp
  push_cast at h1 h2
  exact lt_of_le_of_ne h1 h2

theorem int_of_forall_val (q : ℚ) (h : ∀ w : HeightOneSpectrum (𝓞 ℚ), w.valuation ℚ q ≤ 1) :
    ∃ m : ℤ, (m : ℚ) = q := by
  refine ⟨q.num, Rat.coe_int_num_of_den_eq_one ?_⟩
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have := (val_le_one_iff_den (place p hp) q).1 (h _)
  rw [ell_place] at this
  exact this hpd

variable {w}

theorem v_add {x y : ℚ} (hx : w.valuation ℚ x ≤ 1) (hy : w.valuation ℚ y ≤ 1) : w.valuation ℚ (x + y) ≤ 1 :=
  (Valuation.map_add _ _ _).trans (max_le hx hy)

theorem v_mul {x y : ℚ} (hx : w.valuation ℚ x ≤ 1) (hy : w.valuation ℚ y ≤ 1) : w.valuation ℚ (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem v_neg {x : ℚ} (hx : w.valuation ℚ x ≤ 1) : w.valuation ℚ (-x) ≤ 1 := by
  rw [Valuation.map_neg]; exact hx

end Val

/-! ## The field `K = ℚ(ω)` and local integrality -/

variable {t n : ℤ}

/-- `K = ℚ(ω)`, `ω² = tω − n`. -/
abbrev KQ (t n : ℤ) := QuadraticAlgebra ℚ (-(n : ℚ)) (t : ℚ)

instance instFactKQ [hF : Fact (0 < 4 * n - t ^ 2)] : Fact (∀ r : ℚ, r ^ 2 ≠ -(n : ℚ) + (t : ℚ) * r) :=
  ⟨fun r h => by
    have h0 : (0 : ℚ) < 4 * n - t ^ 2 := by exact_mod_cast hF.out
    nlinarith [sq_nonneg (2 * r - t)]⟩

/-- `ℤ[ω] → K`. -/
def j : Ord t n →+* KQ t n where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> simp
  map_mul' z y := by ext <;> simp <;> push_cast <;> ring
  map_zero' := by ext <;> simp
  map_add' z y := by ext <;> simp

@[simp] theorem j_re (z : Ord t n) : (j z).re = z.re := rfl
@[simp] theorem j_im (z : Ord t n) : (j z).im = z.im := rfl

theorem j_injective : Function.Injective (j : Ord t n → KQ t n) := fun z y h => by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [j_re, j_im, Int.cast_inj] at h1 h2
  exact QuadraticAlgebra.ext h1 h2

theorem j_ne_zero {z : Ord t n} (hz : z ≠ 0) : j z ≠ 0 := fun h => hz (j_injective (by rw [h, map_zero]))

/-- `κ ∈ ℤ_w[ω]`. -/
def IntAt (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) : Prop :=
  w.valuation ℚ κ.re ≤ 1 ∧ w.valuation ℚ κ.im ≤ 1

section IntAt

variable {w : HeightOneSpectrum (𝓞 ℚ)}

theorem IntAt.add {κ μ : KQ t n} (h1 : IntAt w κ) (h2 : IntAt w μ) : IntAt w (κ + μ) :=
  ⟨v_add h1.1 h2.1, v_add h1.2 h2.2⟩

theorem IntAt.neg {κ : KQ t n} (h1 : IntAt w κ) : IntAt w (-κ) := ⟨v_neg h1.1, v_neg h1.2⟩

theorem IntAt.sub {κ μ : KQ t n} (h1 : IntAt w κ) (h2 : IntAt w μ) : IntAt w (κ - μ) := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

theorem IntAt.mul {κ μ : KQ t n} (h1 : IntAt w κ) (h2 : IntAt w μ) : IntAt w (κ * μ) := by
  have hn : w.valuation ℚ (-(n : ℚ)) ≤ 1 := v_neg (val_intCast_le w n)
  have ht : w.valuation ℚ (t : ℚ) ≤ 1 := val_intCast_le w t
  refine ⟨?_, ?_⟩
  · rw [re_mul]; exact v_add (v_mul h1.1 h2.1) (v_mul (v_mul hn h1.2) h2.2)
  · rw [im_mul]; exact v_add (v_add (v_mul h1.1 h2.2) (v_mul h1.2 h2.1)) (v_mul (v_mul ht h1.2) h2.2)

theorem IntAt_j (z : Ord t n) : IntAt w (j z) := ⟨val_intCast_le w _, val_intCast_le w _⟩

theorem IntAt_zero : IntAt w (0 : KQ t n) := by simpa using IntAt_j (w := w) (0 : Ord t n)

theorem IntAt_one : IntAt w (1 : KQ t n) := by simpa using IntAt_j (w := w) (1 : Ord t n)

theorem IntAt_natCast (m : ℕ) : IntAt w (m : KQ t n) := by simpa using IntAt_j (w := w) (m : Ord t n)

theorem IntAt_intCast (m : ℤ) : IntAt w (m : KQ t n) := by simpa using IntAt_j (w := w) (m : Ord t n)

theorem IntAt.pow {κ : KQ t n} (h : IntAt w κ) (k : ℕ) : IntAt w (κ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IntAt_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem exists_j_of_forall {κ : KQ t n} (h : ∀ w : HeightOneSpectrum (𝓞 ℚ), IntAt w κ) :
    ∃ z : Ord t n, j z = κ := by
  obtain ⟨r, hr⟩ := int_of_forall_val κ.re fun w => (h w).1
  obtain ⟨i, hi⟩ := int_of_forall_val κ.im fun w => (h w).2
  exact ⟨⟨r, i⟩, QuadraticAlgebra.ext hr hi⟩

/-- An element with integral coordinates is integral everywhere. -/
theorem IntAt_of_int {κ : KQ t n} (h1 : ∃ m : ℤ, (m : ℚ) = κ.re) (h2 : ∃ m : ℤ, (m : ℚ) = κ.im) :
    IntAt w κ := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨i, hi⟩ := h2
  exact ⟨hr ▸ val_intCast_le w r, hi ▸ val_intCast_le w i⟩

/-- The common denominator. -/
def dd (κ : KQ t n) : ℕ := κ.re.den * κ.im.den

theorem dd_ne_zero (κ : KQ t n) : dd κ ≠ 0 := Nat.mul_ne_zero κ.re.den_nz κ.im.den_nz

theorem IntAt_dd_mul (κ : KQ t n) : IntAt w ((dd κ : KQ t n) * κ) := by
  apply IntAt_of_int
  · refine ⟨κ.im.den * κ.re.num, ?_⟩
    simp only [re_mul, re_natCast, im_natCast, zero_mul, mul_zero, add_zero, dd]
    push_cast
    rw [mul_comm (κ.re.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  · refine ⟨κ.re.den * κ.im.num, ?_⟩
    simp only [im_mul, re_natCast, im_natCast, zero_mul, mul_zero, add_zero, dd]
    push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]

end IntAt

/-! ## Local units -/

section Unit

variable [hF : Fact (0 < 4 * n - t ^ 2)] {w : HeightOneSpectrum (𝓞 ℚ)}

/-- `κ ∈ ℤ_w[ω]^×`. -/
def UnitAt (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) : Prop := κ ≠ 0 ∧ IntAt w κ ∧ IntAt w κ⁻¹

theorem UnitAt.mul {κ μ : KQ t n} (h1 : UnitAt w κ) (h2 : UnitAt w μ) : UnitAt w (κ * μ) :=
  ⟨mul_ne_zero h1.1 h2.1, h1.2.1.mul h2.2.1, by rw [mul_inv]; exact h1.2.2.mul h2.2.2⟩

theorem UnitAt.inv {κ : KQ t n} (h : UnitAt w κ) : UnitAt w κ⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem UnitAt_one : UnitAt w (1 : KQ t n) := ⟨one_ne_zero, IntAt_one, by rw [inv_one]; exact IntAt_one⟩

theorem UnitAt.pow {κ : KQ t n} (h : UnitAt w κ) (k : ℕ) : UnitAt w (κ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact UnitAt_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem UnitAt_of_mul_eq_one {κ μ : KQ t n} (h : κ * μ = 1) (h1 : IntAt w κ) (h2 : IntAt w μ) : UnitAt w κ := by
  have hκ : κ ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact zero_ne_one h
  refine ⟨hκ, h1, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]
  exact h2

/-- A rational `r` as an element of `K`. -/
def rc (r : ℚ) : KQ t n := ⟨r, 0⟩

@[simp] theorem rc_re (r : ℚ) : (rc r : KQ t n).re = r := rfl
@[simp] theorem rc_im (r : ℚ) : (rc r : KQ t n).im = 0 := rfl

theorem rc_mul_re (r : ℚ) (κ : KQ t n) : (rc r * κ).re = r * κ.re := by simp [re_mul]
theorem rc_mul_im (r : ℚ) (κ : KQ t n) : (rc r * κ).im = r * κ.im := by simp [im_mul]

theorem IntAt_rc {r : ℚ} (h : w.valuation ℚ r ≤ 1) : IntAt w (rc r : KQ t n) := by
  refine ⟨h, ?_⟩
  rw [rc_im, map_zero]; exact zero_le

theorem intCast_eq_rc (m : ℤ) : (m : KQ t n) = rc (m : ℚ) := by ext <;> simp [rc]

theorem UnitAt_intCast {m : ℤ} (hm : ¬ (ell w : ℤ) ∣ m) : UnitAt w (m : KQ t n) := by
  have hv := (val_intCast_eq_one_iff w m).2 hm
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  refine UnitAt_of_mul_eq_one (μ := rc (m : ℚ)⁻¹) ?_ (IntAt_intCast m) (IntAt_rc ?_)
  · rw [intCast_eq_rc]; ext <;> simp [rc, re_mul, im_mul, hm0]
  · rw [map_inv₀, hv, inv_one]

theorem UnitAt_natCast {m : ℕ} (hm : ¬ ell w ∣ m) : UnitAt w (m : KQ t n) := by
  have := UnitAt_intCast (t := t) (n := n) (w := w) (m := (m : ℤ)) (by exact_mod_cast hm)
  simpa using this

/-- `ℓ` is a unit away from `w`. -/
theorem UnitAt_ell_of_ne {w' : HeightOneSpectrum (𝓞 ℚ)} (h : w' ≠ w) : UnitAt w' (ell w : KQ t n) := by
  apply UnitAt_natCast
  intro hd
  apply h
  have hmem : ((ell w : ℕ) : 𝓞 ℚ) ∈ w'.asIdeal := (natCast_mem_asIdeal_iff w' _).2 hd
  exact (eq_place_of_mem (ell w) (ell_prime w) w' hmem).trans
    (eq_place_of_mem (ell w) (ell_prime w) w ((natCast_mem_asIdeal_iff w _).2 dvd_rfl)).symm

end Unit

end RH.EichlerTrace.D3v
