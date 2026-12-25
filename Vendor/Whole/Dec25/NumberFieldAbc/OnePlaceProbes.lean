import Vendor.Whole.Dec25.NumberFieldAbc.IdealFactors
import Vendor.Whole.Dec25.NumberFieldAbc.SavingIdeal
import Vendor.Whole.Dec25.NumberFieldAbc.ReplacementNF
import Vendor.Whole.Dec25.NumberFieldAbc.DimensionsNF
import Vendor.Whole.Dec25.NumberFieldAbc.ImagQuadratic
import OAI.NumberTheory.ABC.Residual.HassePower

/-!
# The open step at one infinite place, at exponent `201`

The number-field form of OpenAI's `build` (`Effective/Rational/Deduction.lean`) at fields with one infinite place,
assembled from the seven steps (`TripleNF`, `IdealFactors`, `QuadCoords`, `ArchNF`, `SavingIdeal`, `ReplacementNF`,
`DimensionsNF`):

* the triple `a₀ + a₁ = a₂` of `x`, smallest entry first, scaled by `λ`;
* its digit form over the frame `1, ω` (`frameForm`), target point from `exists_frameRecord` in base `exp(H/k)`;
* the cheap replacements from `exists_replacement` with `N = λ N 𝔡`;
* the archimedean bounds (`FormR.place_S_le`), the divisor ideals (`NFFactors.J`), the gain (`gain_balance`, OpenAI's
  `gain` with the discriminant terms), and the dimensions (`frame_fits`).

* **`probesOnePlace_201 : NFProbesOnePlace 201`**.
* **`relativeAbc_imagQuadratic_201`**: Alpöge's relative inequality uniformly over imaginary quadratic fields with
  `(1 + log |disc F|)^201`.

Where the discriminant enters: the gcd `𝔡`, the cofactors (through `λ`), and the frame (`log C ≤ 20(1 + log|D|)`)
each cost `O(s²(1 + log |D|))` in the target height; `IsBad.disc` pays for them. The replacements cost
`k² (s log H + s² (1 + log |D|))` in `log |y′|`, against OpenAI's `X⁵ = H^{1/200}`: this needs
`(1 + log |D|)^{200+} ≲ H`, which is the hypothesis `exp(k³)(1 + log|D|)^201 ≤ ht x`.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module Ideal MvPolynomial
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.Transcendence.PolyAction
open Alpoge.AbcStatement

namespace RH.NumberFieldAbc

/-! ## Divisibility of the probes -/

/-- Copied from OAI `Rational/ProbesDivisor.lean` (`Factors.divisor_dvd_probe`), for forms over a ring: the
entries of block `ℓ` are divisible by `∏ₓ gₓ(z)^{remain x}`. -/
theorem FormR.prod_dvd_S {R : Type} [CommRing R] {σ : Type} {E : ℕ} (G : FormR R σ E) (ε : ℝ) (T J : ℕ)
    (z : σ → ℤ) (ℓ : Fin 3) (r : G.Row ε T J) (c : Mon σ J) :
    (∏ x, (eval (fun i => (z i : R)) (G.g ℓ x)) ^ remain ε T J x) ∣ G.S ε T J z ℓ r c := by
  rw [FormR.S_apply]
  split
  case isFalse => exact dvd_zero _
  rw [coeff_translate]
  unfold FormR.h remain
  simp_rw [← map_pow, ← map_prod]
  exact map_dvd _ (OAI.NumberTheory.ABC.Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)

/-! ## The gain (OpenAI's `gain` and `per_entry`, with the discriminant terms) -/

/-- The balance from the gain: OpenAI's private `gain` (`Rational/ProbesMain.lean`) with `Λ` the cost of the gcd
and the scaling. -/
theorem gain_balance {ε s H A₀ A₁ A₂ R Λ T a Q : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hs0 : 0 < s)
    (hs : 1 / s ≤ ε) (hT : 0 < T) (hA₀ : 0 ≤ A₀) (hA₀H : A₀ ≤ H) (hA₁ : H - Real.log 2 ≤ A₁)
    (hA₂ : H - Real.log 2 ≤ A₂) (hR : R ≤ (1 - 100 * ε) * H) (hΛ : 0 ≤ Λ)
    (hsmall : Real.log 2 + Λ ≤ 30 * ε * H)
    (hQ : T * ((1 / 2 - 4 * ε) * (A₀ + A₁ + A₂ - Λ) - R / 2) ≤ Q)
    (ha : a ≤ T * ((H + A₀) / 2 + 5 * ε * H)) :
    a - Q ≤ -(1 / s) * (T * H) := by
  have hH : 0 ≤ H := hA₀.trans hA₀H
  have hc : 0 ≤ 1 / 2 - 4 * ε := by linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : (1 / 2 - 4 * ε) * (2 * H - 2 * Real.log 2) ≤ (1 / 2 - 4 * ε) * (A₁ + A₂) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : ε * A₀ ≤ ε * H := mul_le_mul_of_nonneg_left hA₀H hε.le
  have h3 : 1 / s * H ≤ ε * H := mul_le_mul_of_nonneg_right hs hH
  have h4 : (1 / 2 - 4 * ε) * Λ ≤ 1 / 2 * Λ := by nlinarith
  have h5 : (1 - 8 * ε) * Real.log 2 ≤ Real.log 2 := by nlinarith
  have hY : (H + A₀) / 2 + 5 * ε * H - ((1 / 2 - 4 * ε) * (A₀ + A₁ + A₂ - Λ) - R / 2) ≤ -(1 / s) * H := by
    nlinarith
  calc a - Q ≤ T * ((H + A₀) / 2 + 5 * ε * H) - T * ((1 / 2 - 4 * ε) * (A₀ + A₁ + A₂ - Λ) - R / 2) := by
        linarith
    _ = T * ((H + A₀) / 2 + 5 * ε * H - ((1 / 2 - 4 * ε) * (A₀ + A₁ + A₂ - Λ) - R / 2)) := by ring
    _ ≤ T * (-(1 / s) * H) := mul_le_mul_of_nonneg_left hY hT.le
    _ = -(1 / s) * (T * H) := by ring

variable {F : Type} [Field F] [NumberField F]

/-- **The divisor ideals pay for the entries** (OpenAI's `per_entry`, with ideals): with `Aℓ = log w(λ aℓ)`,
`Λ = 3 (log λ + log N 𝔡)`, the mean of `−log N 𝔍` is at most `−T((1/2 − 4ε)(∑ Aℓ − Λ) − R/2)`. -/
theorem J_lb (hF : Fintype.card (InfinitePlace F) = 1) {x : F} (t : NFTriple x) {E : ℕ}
    (f : NFFactors t E) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hE : 3 / ε ≤ E) {T Jt : ℕ}
    (hJ : 3 * (Jt : ℝ) + 1 ≤ ε * T) (w : InfinitePlace F) :
    T * ((1 / 2 - 4 * ε) * (∑ ℓ, Real.log (w (((f.lam : 𝓞 F) * t.a ℓ : 𝓞 F) : F)) -
        3 * (Real.log f.lam + Real.log (absNorm t.𝔡))) - logarithmicRadical x / 2) ≤
      (∑ ℓ, Real.log (absNorm (f.J ε T Jt ℓ) : ℝ)) / finrank ℚ F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hEpos : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) hE
  have hEinv : 1 / (E : ℝ) ≤ ε / 3 := by
    rw [div_le_div_iff₀ hEpos (by norm_num)]
    have := mul_le_mul_of_nonneg_left hE hε.le
    rw [mul_div_assoc', mul_comm ε 3, mul_div_assoc, div_self hε.ne', mul_one] at this
    linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hlam : (1 : ℝ) ≤ f.lam := by exact_mod_cast f.lam_pos
  have hN𝔡 : 0 ≤ Real.log (absNorm t.𝔡 : ℝ) := log_absNorm_nonneg _
  -- per entry
  have hper : ∀ ℓ, T * ((1 / 2 - 4 * ε) * Real.log (absNorm (t.𝔞 ℓ) : ℝ) -
      1 / 2 * ∑ v ∈ primesOf (t.𝔞 ℓ), Real.log (absNorm v.asIdeal : ℝ)) ≤
      Real.log (absNorm (f.J ε T Jt ℓ) : ℝ) := by
    intro ℓ
    have h1 := f.log_J_lb hε.le hJ ℓ
    have h2 := f.overhead ℓ
    have hN := log_absNorm_nonneg (t.𝔞 ℓ)
    have hG : ∑ y, Real.log (absNorm (f.g ℓ y) : ℝ) ≤
        ∑ v ∈ primesOf (t.𝔞 ℓ), Real.log (absNorm v.asIdeal : ℝ) +
          ε / 3 * Real.log (absNorm (t.𝔞 ℓ) : ℝ) := by
      have : ∑ y, Real.log (absNorm (f.g ℓ y) : ℝ) ≤
          ∑ v ∈ primesOf (t.𝔞 ℓ), Real.log (absNorm v.asIdeal : ℝ) +
            1 / E * Real.log (absNorm (t.𝔞 ℓ) : ℝ) := by
        rw [← mul_le_mul_iff_of_pos_left hEpos]
        rw [mul_add, ← mul_assoc, mul_one_div_cancel hEpos.ne', one_mul]
        exact h2
      have h3 : 1 / (E : ℝ) * Real.log (absNorm (t.𝔞 ℓ) : ℝ) ≤ ε / 3 * Real.log (absNorm (t.𝔞 ℓ) : ℝ) :=
        mul_le_mul_of_nonneg_right hEinv hN
      linarith
    refine le_trans ?_ h1
    apply mul_le_mul_of_nonneg_left _ hT0
    nlinarith
  -- the entries
  have hent : ∀ ℓ, (finrank ℚ F : ℝ) * Real.log (w ((t.a ℓ : 𝓞 F) : F)) =
      Real.log (absNorm t.𝔡 : ℝ) + Real.log (absNorm (t.𝔞 ℓ) : ℝ) := by
    intro ℓ
    have h := absNorm_span_eq_pow hF w (t.a ℓ)
    rw [t.span_eq ℓ, map_mul, Nat.cast_mul] at h
    have hpos : 0 < w ((t.a ℓ : 𝓞 F) : F) := lt_of_lt_of_le one_pos (one_le_place hF w (t.ne ℓ))
    have := congrArg Real.log h
    rw [Real.log_mul (by exact_mod_cast (absNorm_pos t.𝔡_ne).ne')
      (by exact_mod_cast (absNorm_pos (t.𝔞_ne ℓ)).ne'), Real.log_pow] at this
    linarith
  have hlamw : ∀ ℓ, Real.log (w (((f.lam : 𝓞 F) * t.a ℓ : 𝓞 F) : F)) =
      Real.log f.lam + Real.log (w ((t.a ℓ : 𝓞 F) : F)) := by
    intro ℓ
    have hpos : 0 < w ((t.a ℓ : 𝓞 F) : F) := lt_of_lt_of_le one_pos (one_le_place hF w (t.ne ℓ))
    rw [show (((f.lam : 𝓞 F) * t.a ℓ : 𝓞 F) : F) = (f.lam : F) * ((t.a ℓ : 𝓞 F) : F) by push_cast; rfl,
      map_mul, InfinitePlace.map_natCast, Real.log_mul (by positivity) hpos.ne']
  have hrad := t.rad
  -- sum
  have hsum := Finset.sum_le_sum (fun ℓ (_ : ℓ ∈ Finset.univ) => hper ℓ)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [le_div_iff₀ hd]
  simp_rw [hlamw]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsN : (finrank ℚ F : ℝ) * ∑ ℓ, Real.log (w ((t.a ℓ : 𝓞 F) : F)) =
      3 * Real.log (absNorm t.𝔡 : ℝ) + ∑ ℓ, Real.log (absNorm (t.𝔞 ℓ) : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [hent]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hc : 0 ≤ 1 / 2 - 4 * ε := by linarith
  have hR0 : 0 ≤ logarithmicRadical x := logarithmicRadical_nonneg x
  have hS : ∑ ℓ, Real.log (absNorm (t.𝔞 ℓ) : ℝ) = (finrank ℚ F : ℝ) * ∑ ℓ, Real.log (w ((t.a ℓ : 𝓞 F) : F)) -
      3 * Real.log (absNorm t.𝔡 : ℝ) := by linarith
  rw [hS] at hsum
  -- `T ((1/2 − 4ε)(∑ log w a − 3 log N𝔡/d... ) − R/2) d ≤ ...`
  have key : (finrank ℚ F : ℝ) * (T * ((1 / 2 - 4 * ε) * ((3 : ℕ) • Real.log f.lam +
      ∑ ℓ, Real.log (w ((t.a ℓ : 𝓞 F) : F)) - 3 * (Real.log f.lam + Real.log (absNorm t.𝔡))) -
        logarithmicRadical x / 2)) ≤
      T * ((1 / 2 - 4 * ε) * ((finrank ℚ F : ℝ) * ∑ ℓ, Real.log (w ((t.a ℓ : 𝓞 F) : F)) -
        3 * Real.log (absNorm t.𝔡 : ℝ)) -
        1 / 2 * ∑ ℓ, ∑ v ∈ primesOf (t.𝔞 ℓ), Real.log (absNorm v.asIdeal : ℝ)) := by
    rw [nsmul_eq_mul]
    push_cast
    have e1 : (finrank ℚ F : ℝ) * (T * ((1 / 2 - 4 * ε) * (3 * Real.log f.lam +
        ∑ ℓ, Real.log (w ((t.a ℓ : 𝓞 F) : F)) - 3 * (Real.log f.lam + Real.log (absNorm t.𝔡))) -
          logarithmicRadical x / 2)) =
        T * ((1 / 2 - 4 * ε) * ((finrank ℚ F : ℝ) * ∑ ℓ, Real.log (w ((t.a ℓ : 𝓞 F) : F)) -
          3 * (finrank ℚ F : ℝ) * Real.log (absNorm t.𝔡)) -
          (finrank ℚ F : ℝ) * logarithmicRadical x / 2) := by ring
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hT0
    have h3 : 3 * Real.log (absNorm t.𝔡 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) * Real.log (absNorm t.𝔡) := by
      nlinarith
    have h4 : (1 / 2 - 4 * ε) * (3 * Real.log (absNorm t.𝔡 : ℝ)) ≤
        (1 / 2 - 4 * ε) * (3 * (finrank ℚ F : ℝ) * Real.log (absNorm t.𝔡)) :=
      mul_le_mul_of_nonneg_left h3 hc
    nlinarith
  linarith

/-! ## The costs of the record -/

theorem log_prod_pow_place (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) {E : ℕ}
    (ρ : Fin E → 𝓞 F) (hρ : ∀ x, ρ x ≠ 0) :
    Real.log (w ((∏ x, ρ x ^ powIdx x : 𝓞 F) : F)) = ∑ x, (powIdx x : ℝ) * Real.log (w (ρ x : F)) := by
  rw [show ((∏ x, ρ x ^ powIdx x : 𝓞 F) : F) = ∏ x, ((ρ x : 𝓞 F) : F) ^ powIdx x by push_cast; rfl,
    map_prod, Real.log_prod (fun x _ => by
      rw [map_pow]; exact pow_ne_zero _ (lt_of_lt_of_le one_pos (one_le_place hF w (hρ x))).ne')]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_pow, Real.log_pow]

/-- **The entry costs of the encoding** (OpenAI's private `cost_entry`): `k_ℓ h ≤ log w(∏ ρ^{x+1}) +
(∑ (x+1)) (log 2C + h)`. -/
theorem record_cost (hF : Fintype.card (InfinitePlace F) = 1) {E k : ℕ} (fr : Frame F)
    {ρ : Fin 3 → Fin E → 𝓞 F} {h : ℝ} (hh : 0 < h) (rec : FRecord fr E k ρ h)
    (hρ : ∀ ℓ x, ρ ℓ x ≠ 0) (w : InfinitePlace F) (ℓ : Fin 3) :
    ((frameForm fr rec.c).skel.k ℓ : ℝ) * h ≤
      Real.log (w ((∏ x, ρ ℓ x ^ powIdx x : 𝓞 F) : F)) +
        (∑ x : Fin E, (powIdx x : ℝ)) * (Real.log (2 * fr.C) + h) := by
  have hC := fr.two_le_C
  rw [log_prod_pow_place hF w _ (hρ ℓ)]
  change ((∑ x, powIdx x * flen rec.c ℓ x : ℕ) : ℝ) * h ≤ _
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw1 := one_le_place hF w (hρ ℓ x)
  have hc := rec.cost ℓ x w
  have hlog : Real.log (fr.C * w (ρ ℓ x : F) + 1) ≤ Real.log (2 * fr.C) + Real.log (w (ρ ℓ x : F)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hp : (0 : ℝ) ≤ powIdx x := Nat.cast_nonneg _
  calc (powIdx x : ℝ) * flen rec.c ℓ x * h = (powIdx x : ℝ) * ((flen rec.c ℓ x : ℝ) * h) := by ring
    _ ≤ (powIdx x : ℝ) * (Real.log (2 * fr.C) + Real.log (w (ρ ℓ x : F)) + h) :=
        mul_le_mul_of_nonneg_left (hc.trans (by linarith)) hp
    _ = _ := by ring

/-! ## The sizes of the entries -/

/-- The sizes of the scaled triple at the infinite place. -/
theorem entry_sizes (hF : Fintype.card (InfinitePlace F) = 1) {x : F} (t : NFTriple x)
    (hsmall : ∀ w : InfinitePlace F, w (t.a 0 : F) ≤ w (t.a 1 : F) ∧ w (t.a 0 : F) ≤ w (t.a 2 : F))
    {lam : ℕ} (hlam : 0 < lam) (w : InfinitePlace F) :
    let A : Fin 3 → ℝ := fun ℓ => Real.log (w (((lam : 𝓞 F) * t.a ℓ : 𝓞 F) : F))
    let H : ℝ := Real.log (max (w (((lam : 𝓞 F) * t.a 1 : 𝓞 F) : F)) (w (((lam : 𝓞 F) * t.a 2 : 𝓞 F) : F)))
    (∀ ℓ, A ℓ ≤ H) ∧ H - Real.log 2 ≤ A 1 ∧ H - Real.log 2 ≤ A 2 ∧ 0 ≤ A 0 ∧ ht x ≤ H := by
  intro A H
  haveI := subsingleton_of_card_eq_one hF
  have hw : ∀ ℓ, w (((lam : 𝓞 F) * t.a ℓ : 𝓞 F) : F) = lam * w (t.a ℓ : F) := by
    intro ℓ
    rw [show (((lam : 𝓞 F) * t.a ℓ : 𝓞 F) : F) = (lam : F) * ((t.a ℓ : 𝓞 F) : F) by push_cast; rfl,
      map_mul, InfinitePlace.map_natCast]
  have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have h1 : ∀ ℓ, 1 ≤ w (t.a ℓ : F) := fun ℓ => one_le_place hF w (t.ne ℓ)
  have hpos : ∀ ℓ, 0 < (lam : ℝ) * w (t.a ℓ : F) := fun ℓ => by nlinarith [h1 ℓ]
  have hsm := hsmall w
  have hadd : ∀ a b : F, w (a + b) ≤ w a + w b := fun a b => w.1.add_le a b
  have hneg : ∀ a : F, w (-a) = w a := fun a => w.1.map_neg a
  -- the triangle inequality
  have htri1 : w (t.a 2 : F) ≤ 2 * w (t.a 1 : F) := by
    have : ((t.a 2 : 𝓞 F) : F) = (t.a 0 : F) + (t.a 1 : F) := by rw [← t.add]; push_cast; rfl
    rw [this]
    linarith [hadd ((t.a 0 : 𝓞 F) : F) ((t.a 1 : 𝓞 F) : F), hsm.1]
  have htri2 : w (t.a 1 : F) ≤ 2 * w (t.a 2 : F) := by
    have : ((t.a 1 : 𝓞 F) : F) = (t.a 2 : F) + (-(t.a 0 : F)) := by rw [← t.add]; push_cast; ring
    rw [this]
    have := hadd ((t.a 2 : 𝓞 F) : F) (-((t.a 0 : 𝓞 F) : F))
    rw [hneg] at this
    linarith [hsm.2]
  simp only [A, H, hw]
  have hmax : ∀ ℓ, (lam : ℝ) * w (t.a ℓ : F) ≤ max ((lam : ℝ) * w (t.a 1 : F)) ((lam : ℝ) * w (t.a 2 : F)) := by
    intro ℓ
    fin_cases ℓ
    · exact (mul_le_mul_of_nonneg_left hsm.1 (by positivity)).trans (le_max_left _ _)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hmpos : 0 < max ((lam : ℝ) * w (t.a 1 : F)) ((lam : ℝ) * w (t.a 2 : F)) :=
    lt_of_lt_of_le (hpos 1) (le_max_left _ _)
  have hl2 : ∀ ℓ, ℓ = 1 ∨ ℓ = 2 → Real.log (max ((lam : ℝ) * w (t.a 1 : F)) ((lam : ℝ) * w (t.a 2 : F))) -
      Real.log 2 ≤ Real.log ((lam : ℝ) * w (t.a ℓ : F)) := by
    intro ℓ hℓ
    rw [← Real.log_div hmpos.ne' (by norm_num)]
    apply Real.log_le_log (div_pos hmpos (by norm_num))
    rw [div_le_iff₀ (by norm_num)]
    rcases hℓ with rfl | rfl
    · exact max_le (by nlinarith [hpos 1]) (by nlinarith)
    · exact max_le (by nlinarith) (by nlinarith [hpos 2])
  refine ⟨fun ℓ => Real.log_le_log (hpos ℓ) (hmax ℓ), hl2 1 (Or.inl rfl), hl2 2 (Or.inr rfl),
    Real.log_nonneg (by nlinarith [h1 0]), ?_⟩
  obtain ⟨i, hi⟩ := t.ht_le
  refine (hi w).trans (Real.log_le_log (lt_of_lt_of_le one_pos (h1 i)) ?_)
  exact (le_mul_of_one_le_left (by linarith [h1 i]) hlam1).trans (hmax i)

/-- A factor is no larger than the entry it divides. -/
theorem factor_le_entry (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) {E : ℕ}
    (ρ : Fin E → 𝓞 F) (hρ : ∀ x, ρ x ≠ 0) (x : Fin E) :
    w (ρ x : F) ≤ w ((∏ y, ρ y ^ powIdx y : 𝓞 F) : F) := by
  rw [show ((∏ y, ρ y ^ powIdx y : 𝓞 F) : F) = ∏ y, ((ρ y : 𝓞 F) : F) ^ powIdx y by push_cast; rfl,
    map_prod]
  simp_rw [map_pow]
  have h1 : ∀ y, 1 ≤ w (ρ y : F) := fun y => one_le_place hF w (hρ y)
  have hrest : (1 : ℝ) ≤ ∏ y ∈ Finset.univ.erase x, w (ρ y : F) ^ powIdx y := by
    have := Finset.prod_le_prod (s := Finset.univ.erase x) (f := fun _ => (1 : ℝ))
      (g := fun y => w (ρ y : F) ^ powIdx y) (fun _ _ => zero_le_one) (fun y _ => one_le_pow₀ (h1 y))
    simpa using this
  calc w (ρ x : F) ≤ w (ρ x : F) ^ powIdx x := le_self_pow₀ (h1 x) (powIdx_pos x).ne'
    _ ≤ w (ρ x : F) ^ powIdx x * ∏ y ∈ Finset.univ.erase x, w (ρ y : F) ^ powIdx y :=
        le_mul_of_one_le_right (by positivity) hrest
    _ = ∏ y, w (ρ y : F) ^ powIdx y :=
        Finset.mul_prod_erase Finset.univ (fun y => w (ρ y : F) ^ powIdx y) (Finset.mem_univ x)

/-! ## The exponent `201` -/

/-- **Where `201` enters**: `(1 + L)^201 e^{k³} ≤ X^{1000}` gives `200 k⁴ (1 + L) ≤ X⁵`. -/
theorem theta_bound {k X L : ℝ} (hk : 40 ≤ k) (hX : 1 ≤ X) (hL : 0 ≤ L)
    (h : Real.exp (k ^ 3) * (1 + L) ^ (201 : ℕ) ≤ X ^ 1000) :
    200 * k ^ 4 * (1 + L) ≤ X ^ 5 := by
  by_contra hc
  push Not at hc
  have hX0 : 0 < X := by linarith
  have hlogk : Real.log (200 * k ^ 4) ≤ 6 + 4 * k := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h200 : Real.log 200 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have e1 := Real.exp_one_gt_d9
      have h : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      norm_num at h
      rw [e]; linarith
    have := Real.log_le_sub_one_of_pos (show 0 < k by linarith)
    push_cast
    linarith
  have hpow : (200 * k ^ 4) ^ (201 : ℕ) ≤ Real.exp (k ^ 3) := by
    rw [← Real.exp_log (show (0 : ℝ) < (200 * k ^ 4) ^ (201 : ℕ) by positivity), Real.exp_le_exp,
      Real.log_pow]
    push_cast
    have hk2 : (1600 : ℝ) ≤ k ^ 2 := by nlinarith
    have hk3 : 1600 * k ≤ k ^ 3 := by nlinarith
    nlinarith
  have h1 : (X ^ 5) ^ (201 : ℕ) < (200 * k ^ 4 * (1 + L)) ^ (201 : ℕ) :=
    pow_lt_pow_left₀ hc (by positivity) (by norm_num)
  have h2 : (200 * k ^ 4 * (1 + L)) ^ (201 : ℕ) ≤ X ^ 1000 := by
    rw [mul_pow]
    calc (200 * k ^ 4) ^ (201 : ℕ) * (1 + L) ^ (201 : ℕ) ≤ Real.exp (k ^ 3) * (1 + L) ^ (201 : ℕ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ X ^ 1000 := h
  have h3 : X ^ 1000 ≤ (X ^ 5) ^ (201 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hX (by norm_num)
  linarith

/-! ## The data -/

theorem span_pair_eq_d {x : F} (t : NFTriple x) : span {t.a 0, t.a 1} = t.𝔡 := by
  rw [span_insert, t.span_eq 0, t.span_eq 1, ← Ideal.mul_sup,
    Ideal.isCoprime_iff_sup_eq.mp (t.cop (by decide : (0 : Fin 3) ≠ 1)), Ideal.mul_top]

/-! ## Arithmetic of the scales -/

theorem scale_H {k ε L H : ℝ} (hk : 40 ≤ k) (hεk : 40 ≤ ε * k) (hL : 0 ≤ L)
    (h : Real.exp (k ^ 3) * (1 + L) ≤ H) :
    3 * k ^ 4 * (1 + L) ≤ H ∧ 100 * k ^ 3 * (1 + L) ≤ ε * H := by
  have hk0 : 0 ≤ k := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg (pow_nonneg hk0 3)
  have hk2 : 6 ≤ k ^ 2 := by nlinarith only [hk]
  have hk4 : 0 ≤ k ^ 4 := pow_nonneg hk0 4
  have h6 : 3 * k ^ 4 ≤ (k ^ 3) ^ 2 / 2 := by
    have e : (k ^ 3) ^ 2 = k ^ 2 * k ^ 4 := by ring
    rw [e]; nlinarith only [hk2, hk4]
  have hk6 : 3 * k ^ 4 ≤ Real.exp (k ^ 3) := by
    have : 0 ≤ k ^ 3 := pow_nonneg hk0 3
    linarith only [hq, h6, this]
  have h1 : 3 * k ^ 4 * (1 + L) ≤ H := (mul_le_mul_of_nonneg_right hk6 (by linarith)).trans h
  refine ⟨h1, ?_⟩
  have hε0 : 0 < ε := by nlinarith only [hεk, hk]
  have hX : 0 ≤ 3 * k ^ 3 * (1 + L) := by positivity
  calc 100 * k ^ 3 * (1 + L) ≤ ε * k * (3 * k ^ 3 * (1 + L)) := by nlinarith only [hεk, hX]
    _ = ε * (3 * k ^ 4 * (1 + L)) := by ring
    _ ≤ ε * H := mul_le_mul_of_nonneg_left h1 hε0.le

theorem scale_step {k L H : ℝ} (hk : 40 ≤ k) (hL : 0 ≤ L) (h1 : 3 * k ^ 4 * (1 + L) ≤ H) :
    1 ≤ H / k ∧ 21 * (1 + L) ≤ H / k := by
  have hk0 : 0 < k := by linarith
  have hk3 : 7 ≤ k ^ 3 := by
    have : (40 : ℝ) ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ (by norm_num) hk 3
    norm_num at this; linarith
  have h2 : 21 * (1 + L) * k ≤ H := by
    have : 21 * k ≤ 3 * k ^ 4 := by nlinarith only [hk3, hk]
    nlinarith only [this, h1, hL]
  have h3 : 21 * (1 + L) ≤ H / k := by rw [le_div_iff₀ hk0]; exact h2
  exact ⟨le_trans (by nlinarith only [hL]) h3, h3⟩

theorem scale_cost {k s ε L H C : ℝ} (hk : 40 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hhead : 100 * s ^ 2 ≤ ε * k) (hL : 0 ≤ L) (hM : 100 * k ^ 3 * (1 + L) ≤ ε * H) (hH : 0 ≤ H)
    (hlog2C : Real.log (2 * C) ≤ 21 * (1 + L)) (hC0 : 0 ≤ Real.log (2 * C)) :
    s ^ 2 * (Real.log (2 * C) + H / k) ≤ ε * H := by
  have hk0 : 0 < k := by linarith
  have hs2k : s ^ 2 ≤ k ^ 3 := by
    have h1 : s ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by linarith) hsk 2
    have h2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have e1 : s ^ 2 * (H / k) ≤ ε * H / 100 := by
    rw [mul_div_assoc', div_le_div_iff₀ hk0 (by norm_num)]
    have := mul_le_mul_of_nonneg_right hhead hH
    nlinarith only [this]
  have e2 : s ^ 2 * Real.log (2 * C) ≤ 21 * (k ^ 3 * (1 + L)) := by
    have h1 : s ^ 2 * Real.log (2 * C) ≤ s ^ 2 * (21 * (1 + L)) :=
      mul_le_mul_of_nonneg_left hlog2C (by positivity)
    have h2 : s ^ 2 * (21 * (1 + L)) ≤ k ^ 3 * (21 * (1 + L)) :=
      mul_le_mul_of_nonneg_right hs2k (by positivity)
    linarith only [h1, h2]
  have hεH : 0 ≤ ε * H := le_trans (by positivity) hM
  nlinarith only [e1, e2, hM, hεH]

theorem scale_pay {k ε L H cF μ : ℝ} (hk : 40 ≤ k) (hεk : 40 ≤ ε * k) (hL : 0 ≤ L)
    (hM : 100 * k ^ 3 * (1 + L) ≤ ε * H) (hcF : cF ≤ 22 * (1 + L)) (hcF0 : 0 ≤ cF) (hμ : 0 ≤ μ)
    (hμk : μ + 2 ≤ k ^ 2) (hH : 0 ≤ H) :
    2 * (H / k) ≤ ε * H ∧ (2 + cF) * (μ + 2) ≤ 2 * (ε * H) := by
  have hk0 : 0 < k := by linarith
  constructor
  · rw [mul_div_assoc', div_le_iff₀ hk0]
    have := mul_le_mul_of_nonneg_right hεk hH
    nlinarith only [this, hH]
  · have h1 : (2 + cF) * (μ + 2) ≤ 24 * (1 + L) * k ^ 2 :=
      mul_le_mul (by linarith) hμk (by linarith) (by positivity)
    have h2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 24 * (1 + L) * k ^ 2 ≤ 24 * (1 + L) * k ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hεH : 0 ≤ ε * H := le_trans (by positivity) hM
    nlinarith only [h1, h3, hM, hεH]

theorem scale_Λ {k s ε L H lgl lgd : ℝ} (hk : 40 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k) (hL : 0 ≤ L)
    (hM : 100 * k ^ 3 * (1 + L) ≤ ε * H) (hlam : lgl ≤ 3 / 2 * s ^ 2 * L) (h𝔡 : lgd ≤ L / 2) :
    Real.log 2 + 3 * (lgl + lgd) ≤ 30 * ε * H := by
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hs2k : s ^ 2 ≤ k ^ 3 := by
    have h1 : s ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by linarith) hsk 2
    have h2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hsL : L ≤ s ^ 2 * L := by nlinarith only [hs2, hL]
  have h7 : 7 * s ^ 2 * (1 + L) ≤ 7 * k ^ 3 * (1 + L) := by nlinarith only [hs2k, hL]
  have hεH : 0 ≤ ε * H := le_trans (by positivity) hM
  nlinarith only [hl2, hs2, hsL, h7, hlam, h𝔡, hM, hεH]

theorem scale_some {k s L X logM K cF logC : ℝ} (hk : 40 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k) (hkX : k ≤ X)
    (hX : 200 ≤ X) (hL : 0 ≤ L) (hθ : 200 * k ^ 4 * (1 + L) ≤ X ^ 5) (hlogC : logC ≤ 20 * (1 + L))
    (hcF : cF ≤ 22 * (1 + L)) (hcF0 : 0 ≤ cF) (hK0 : 0 ≤ K) (hKk : K + 2 ≤ k ^ 2) (hM0 : 0 ≤ logM)
    (hM : logM ≤ 100 * s * X + 2 * s ^ 2 * (1 + L)) :
    Real.log 32 + 3 * logC + (K + 2) * logM + cF * K ≤ X ^ 5 := by
  have h32 : Real.log 32 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 := Real.exp_one_gt_d9
    have e : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    norm_num at this; rw [e]; linarith
  have hk0 : 0 ≤ k := by linarith
  have t1 : (K + 2) * logM ≤ k ^ 2 * (100 * s * X + 2 * s ^ 2 * (1 + L)) :=
    mul_le_mul hKk hM hM0 (by positivity)
  have t2 : cF * K ≤ 22 * (1 + L) * k ^ 2 :=
    mul_le_mul hcF (by linarith) hK0 (by positivity)
  have hs2 : s ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by linarith) hsk 2
  have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ (by linarith)
  have h4 : k ^ 2 * k ^ 2 = k ^ 4 := by ring
  have hA : k ^ 2 * (100 * s * X) ≤ X ^ 5 / 2 := by
    have h1 : s * k ^ 2 ≤ X ^ 3 := by
      have hx2 : k ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hk0 hkX 2
      have : s ≤ X := hsk.trans hkX
      calc s * k ^ 2 ≤ X * X ^ 2 := mul_le_mul this hx2 (by positivity) (by linarith)
        _ = X ^ 3 := by ring
    have h2 : 200 * X ^ 4 ≤ X ^ 5 := by
      have := pow_nonneg (show (0 : ℝ) ≤ X by linarith) 4
      nlinarith only [this, hX]
    have : k ^ 2 * (100 * s * X) = 100 * (s * k ^ 2) * X := by ring
    rw [this]
    have h3 : 100 * (s * k ^ 2) * X ≤ 100 * X ^ 3 * X :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith only [h3, h2]
  have hB : k ^ 2 * (2 * s ^ 2 * (1 + L)) ≤ 2 * k ^ 4 * (1 + L) := by
    rw [← h4]; nlinarith only [mul_le_mul_of_nonneg_left hs2 (show (0:ℝ) ≤ k ^ 2 by positivity), hL]
  have hk24 : k ^ 2 ≤ k ^ 4 := by rw [← h4]; nlinarith only [hk2]
  have hC : 4 + 3 * (20 * (1 + L)) + 22 * (1 + L) * k ^ 2 ≤ 98 * k ^ 4 * (1 + L) := by
    have h1 : 1 ≤ k ^ 4 := by nlinarith only [hk2, hk24]
    nlinarith only [h1, hk24, hL]
  nlinarith only [h32, hlogC, t1, t2, hA, hB, hC, hθ]

theorem scale_some_probe {X cF μ T : ℝ} (hX : 200 ≤ X) (hcF : cF ≤ X ^ 5) (hcF0 : 0 ≤ cF) (hμ : 0 ≤ μ)
    (hμX : μ + 2 ≤ X) (hT : 0 ≤ T) :
    (X ^ 5 + 2 + cF) * (μ + 2) * T ≤ 3 * (T * X ^ 995) := by
  have hX1 : 1 ≤ X := by linarith
  have h2X : 2 ≤ X ^ 5 := le_trans (by norm_num) (le_trans hX (le_self_pow₀ hX1 (by norm_num)))
  have h6 : X ^ 6 ≤ X ^ 995 := pow_le_pow_right₀ hX1 (by norm_num)
  calc (X ^ 5 + 2 + cF) * (μ + 2) * T ≤ (3 * X ^ 5) * X * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hμX (by linarith) (by positivity)) hT
    _ = 3 * (T * X ^ 6) := by ring
    _ ≤ 3 * (T * X ^ 995) := by gcongr

set_option maxHeartbeats 2000000 in
/-- **The one-target data at a bad point of a field with one infinite place.** -/
theorem exists_dataI (hF : Fintype.card (InfinitePlace F) = 1) (P : Params) {ε : ℝ} {x : F}
    (hb : IsBad ε P.s P.k F x)
    (hd : Real.exp ((P.k : ℝ) ^ 3) * (1 + Real.log |(discr F : ℝ)|) ^ (201 : ℝ) ≤ ht x)
    (t : NFTriple x)
    (hsmall : ∀ w : InfinitePlace F, w (t.a 0 : F) ≤ w (t.a 1 : F) ∧ w (t.a 0 : F) ≤ w (t.a 2 : F))
    (f : NFFactors t ⌈3 / ε⌉₊) (w₀ : InfinitePlace F)
    (hH : P.H = Real.log (max (w₀ (((f.lam : 𝓞 F) * t.a 1 : 𝓞 F) : F))
      (w₀ (((f.lam : 𝓞 F) * t.a 2 : 𝓞 F) : F)))) :
    Nonempty (NFDataI P ε F) := by
  classical
  haveI := subsingleton_of_card_eq_one hF
  have hall : ∀ w : InfinitePlace F, w = w₀ := fun w => Subsingleton.elim w w₀
  let E : ℕ := ⌈3 / ε⌉₊
  have hεpos := hb.εpos
  have hεle := hb.εle
  have hE0 : 0 < E := Nat.ceil_pos.mpr (div_pos (by norm_num) hεpos)
  have hklim : (P.s : ℝ) ^ 10 ≤ P.k := (pow_le_pow_right₀ P.one_le_s (by norm_num)).trans P.s_pow
  let Pm : Param := ⟨ε, P.s, P.k, hεpos, hεle, hb.init, hklim⟩
  obtain ⟨fr⟩ := exists_frame hF
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := log_abs_discr_nonneg F
  obtain ⟨hAH, hA1, hA2, hA0, hxH⟩ := entry_sizes hF t hsmall f.lam_pos w₀
  rw [← hH] at hAH hA1 hA2 hxH
  simp only at hAH hA1 hA2 hA0
  -- the scales
  have hk40 : (40 : ℝ) ≤ P.k := ((by norm_num : (40 : ℝ) ≤ 10 ^ 10).trans P.s_lo).trans P.s_le_k
  have hk1 : (1 : ℝ) ≤ P.k := P.one_le_k
  have hsk : (P.s : ℝ) ≤ P.k := P.s_le_k
  have hs1 : (1 : ℝ) ≤ P.s := P.one_le_s
  have hεk : 40 ≤ ε * P.k := by
    have h1 := hb.init
    have h2 : Real.log P.s ≤ P.s := Real.log_le_self (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hεpos.le
    have h4 := mul_le_mul_of_nonneg_left hsk hεpos.le
    linarith only [h1, h3, h4]
  have hdisc : Real.exp ((P.k : ℝ) ^ 3) * (1 + Real.log |(discr F : ℝ)|) ≤ P.H := hb.disc.trans hxH
  obtain ⟨hH3, hM1⟩ := scale_H hk40 hεk hL hdisc
  have hHpos : 0 < P.H := lt_of_lt_of_le (by positivity) hH3
  obtain ⟨hh1, hh21⟩ := scale_step hk40 hL hH3
  have hh0 : 0 < P.H / P.k := by linarith only [hh1]
  -- the frame constants
  have hC := fr.two_le_C
  have hlogC := fr.log_C
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlog2C : Real.log (2 * fr.C) ≤ 21 * (1 + Real.log |(discr F : ℝ)|) := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith only [hl2, hlogC, hL]
  have hlog2C0 : 0 ≤ Real.log (2 * fr.C) := Real.log_nonneg (by linarith)
  have hcF : 1 + Real.log (1 + fr.C) ≤ 22 * (1 + Real.log |(discr F : ℝ)|) := by
    have : Real.log (1 + fr.C) ≤ Real.log (2 * fr.C) := Real.log_le_log (by linarith) (by linarith)
    linarith only [this, hlog2C, hL]
  have hcF0 : 0 ≤ 1 + Real.log (1 + fr.C) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + fr.C by linarith); linarith
  -- the record
  have hρne := f.ρ_ne
  have hρle : ∀ ℓ y, Real.log (w₀ (f.ρ ℓ y : F)) ≤ P.H := by
    intro ℓ y
    have h1 := factor_le_entry hF w₀ (f.ρ ℓ) (hρne ℓ) y
    rw [f.prod_ρ ℓ] at h1
    exact (Real.log_le_log (lt_of_lt_of_le one_pos (one_le_place hF w₀ (hρne ℓ y))) h1).trans (hAH ℓ)
  have hsize : ∀ ℓ y (w : InfinitePlace F),
      Real.log (fr.C * w (f.ρ ℓ y : F) + 1) ≤ (P.k + 1) * (P.H / P.k) := by
    intro ℓ y w
    rw [hall w]
    have hw1 := one_le_place hF w₀ (hρne ℓ y)
    have h1 : Real.log (fr.C * w₀ (f.ρ ℓ y : F) + 1) ≤
        Real.log (2 * fr.C) + Real.log (w₀ (f.ρ ℓ y : F)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      have : 2 ≤ fr.C * w₀ (f.ρ ℓ y : F) := by nlinarith only [hC, hw1]
      exact Real.log_le_log (by positivity) (by nlinarith only [this])
    have h2 : (P.k + 1 : ℝ) * (P.H / P.k) = P.H + P.H / P.k := by field_simp
    linarith only [h1, h2, hρle ℓ y, hlog2C, hh21]
  obtain ⟨rec⟩ := exists_frameRecord (k := P.k) fr hF f.ρ hh0 hsize
  set c := rec.c
  set z₀ := rec.z
  have hg : ∀ ℓ x, eval (fun i => (z₀ i : 𝓞 F)) ((frameForm fr c).g ℓ x) = f.ρ ℓ x := rec.eval_g
  -- the target label
  have hval : ∀ ℓ, (frameForm fr c).val z₀ ℓ = (f.lam : 𝓞 F) * t.a ℓ := by
    intro ℓ
    rw [FormR.val, FormR.a, map_prod]
    simp only [map_pow, hg]
    exact f.prod_ρ ℓ
  have hα'ne : ∀ ℓ, (f.lam : 𝓞 F) * t.a ℓ ≠ 0 := fun ℓ =>
    mul_ne_zero (by exact_mod_cast f.lam_pos.ne') (t.ne ℓ)
  have hlab : (frameForm fr c).IsLabel z₀ := by
    refine ⟨?_, fun ℓ => by rw [hval]; exact hα'ne ℓ⟩
    rw [hval, hval, hval, ← mul_add, t.add]
  -- `N = λ N 𝔡`
  have hN0 : f.lam * absNorm t.𝔡 ≠ 0 := Nat.mul_ne_zero f.lam_pos.ne' (absNorm_pos t.𝔡_ne).ne'
  have hNmem : ((f.lam * absNorm t.𝔡 : ℕ) : 𝓞 F) ∈
      span {(frameForm fr c).val z₀ 0, (frameForm fr c).val z₀ 1} := by
    rw [hval, hval]
    have hm : ((absNorm t.𝔡 : ℕ) : 𝓞 F) ∈ span {t.a 0, t.a 1} := by
      rw [span_pair_eq_d]; exact Ideal.absNorm_mem _
    obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.mp hm
    refine Ideal.mem_span_pair.mpr ⟨c₁, c₂, ?_⟩
    push_cast
    rw [← hc]; ring
  have hs0 : 0 < P.s := NeZero.pos P.s
  have hrep := fun ℓp : P.primes => exists_replacement hF fr c hE0 z₀ hlab hN0 hNmem (P.prime ℓp) hs0
  choose y' hy'lab hy'cong hy'size using hrep
  let zz : P.Label → FAxis E P.k → ℤ := fun i => Option.elim i z₀ y'
  -- the sizes of `λ` and `N 𝔡`
  have hsumP : (∑ y : Fin E, (powIdx y : ℝ)) ≤ (P.s : ℝ) ^ 2 := by exact_mod_cast sum_powIdx Pm
  have hsqrtD : Real.log √|(discr F : ℝ)| = Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_sqrt (abs_nonneg _)]
  have hloglam : Real.log (f.lam : ℝ) ≤ 3 / 2 * (P.s : ℝ) ^ 2 * Real.log |(discr F : ℝ)| := by
    have h1 := f.log_lam_le
    rw [hsqrtD] at h1
    have h2 : (3 * ∑ y : Fin E, (powIdx y : ℝ)) * (Real.log |(discr F : ℝ)| / 2) ≤
        (3 * (P.s : ℝ) ^ 2) * (Real.log |(discr F : ℝ)| / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hsumP]) (by linarith only [hL])
    linarith only [h1, h2]
  have hlog𝔡 : Real.log (absNorm t.𝔡 : ℝ) ≤ Real.log |(discr F : ℝ)| / 2 := by
    rw [← hsqrtD]
    exact Real.log_le_log (by exact_mod_cast absNorm_pos t.𝔡_ne) t.d_le
  have hlam1 : (1 : ℝ) ≤ f.lam := by exact_mod_cast f.lam_pos
  have hlogN : Real.log ((f.lam * absNorm t.𝔡 : ℕ) : ℝ) ≤ 2 * (P.s : ℝ) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    rw [Nat.cast_mul, Real.log_mul (by linarith) (by exact_mod_cast (absNorm_pos t.𝔡_ne).ne')]
    have hs2 : 1 ≤ (P.s : ℝ) ^ 2 := one_le_pow₀ hs1
    have hsL : Real.log |(discr F : ℝ)| ≤ (P.s : ℝ) ^ 2 * Real.log |(discr F : ℝ)| := by
      nlinarith only [hs2, hL]
    nlinarith only [hloglam, hlog𝔡, hsL, hs2]
  -- the exponent `201`
  have hX1 : 1 ≤ P.X := P.one_le_X
  have hkX : (P.k : ℝ) ≤ P.X := P.k_le_X
  have hθ : 200 * (P.k : ℝ) ^ 4 * (1 + Real.log |(discr F : ℝ)|) ≤ P.X ^ 5 := by
    refine theta_bound hk40 hX1 hL ?_
    have h1 : (1 + Real.log |(discr F : ℝ)|) ^ (201 : ℝ) = (1 + Real.log |(discr F : ℝ)|) ^ (201 : ℕ) := by
      rw [show (201 : ℝ) = ((201 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h1, ← P.H_eq]
    exact hd.trans hxH
  have hX200 : (200 : ℝ) ≤ P.X := le_trans (by norm_num) (P.s_lo.trans (P.s_le_k.trans hkX))
  -- the costs
  have hcostE : (∑ y : Fin E, (powIdx y : ℝ)) * (Real.log (2 * fr.C) + P.H / P.k) ≤ ε * P.H := by
    have h1 := scale_cost hk40 hs1 hsk (headroom Pm) hL hM1 hHpos.le hlog2C hlog2C0
    have h0 : 0 ≤ Real.log (2 * fr.C) + P.H / P.k := by linarith only [hlog2C0, hh0]
    exact (mul_le_mul_of_nonneg_right hsumP h0).trans h1
  have hcost : ∀ ℓ, ((frameForm fr c).skel.k ℓ : ℝ) * (P.H / P.k) ≤
      Real.log (w₀ ((((f.lam : 𝓞 F) * t.a ℓ) : 𝓞 F) : F)) + ε * P.H := by
    intro ℓ
    have h1 := record_cost hF fr hh0 rec hρne w₀ ℓ
    rw [f.prod_ρ ℓ] at h1
    linarith only [h1, hcostE]
  have hK : ((frameForm fr c).skel.K : ℝ) * (P.H / P.k) ≤ P.H + ε * P.H :=
    frame_cost_global fr c (fun ℓ => (hcost ℓ).trans (by linarith only [hAH ℓ]))
  have hmu0 : (frameForm fr c).skel.mu ε 0 * (P.H / P.k) ≤
      (P.H + Real.log (w₀ ((((f.lam : 𝓞 F) * t.a 0) : 𝓞 F) : F))) / 2 + 2 * ε * P.H :=
    frame_cost_first (frameForm fr c).skel hεpos.le (by linarith only [hεle]) hh0.le hK (hcost 0) hA0
  have hKr := frame_K_rough (P := Pm) fr c
  have hmuK : ∀ l, (frameForm fr c).skel.mu ε l ≤ (frameForm fr c).skel.K := fun l =>
    mu_le (frameForm fr c).skel (by linarith only [hεle]) l
  have hmu0' : ∀ l, 0 ≤ (frameForm fr c).skel.mu ε l := fun l =>
    (Nat.cast_nonneg _).trans (k_le_mu (frameForm fr c).skel hεpos.le l)
  have hKk : ((frameForm fr c).skel.K : ℝ) + 2 ≤ (P.k : ℝ) ^ 2 := by
    have : (((frameForm fr c).skel.K + 3 : ℕ) : ℝ) ≤ ((P.k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hKr
    push_cast at this
    linarith only [this]
  have hmuk : ∀ l, (frameForm fr c).skel.mu ε l + 2 ≤ (P.k : ℝ) ^ 2 := fun l => by
    linarith only [hmuK l, hKk]
  have hpay : ∀ l, (P.H / P.k + 2 + (1 + Real.log (1 + fr.C))) * ((frameForm fr c).skel.mu ε l + 2) ≤
      (frameForm fr c).skel.mu ε l * (P.H / P.k) + 3 * (ε * P.H) := by
    intro l
    obtain ⟨h1, h2⟩ := scale_pay hk40 hεk hL hM1 hcF hcF0 (hmu0' l) (hmuk l) hHpos.le
    exact frame_pay_errors h1 h2
  -- the target probes
  have hT0 : 0 < P.T := NeZero.pos P.T
  have hTR : (0 : ℝ) < P.T := by exact_mod_cast hT0
  have hupper_none : ∀ l (r : (frameForm fr c).Row ε P.T (Jof P)) (cc : Mon (FAxis E P.k) (Jof P)),
      w₀ (((frameForm fr c).S ε P.T (Jof P) z₀ l r cc : 𝓞 F) : F) ≤
        exp ((P.H / P.k + 2 + (1 + Real.log (1 + fr.C))) * ((frameForm fr c).skel.mu ε l + 2) * P.T) :=
    fun l r cc => FormR.place_S_le (frameForm fr c) w₀ hεpos.le hT0 hh0.le hcF0 rec.z_bound l
      (fun y => norm_map_fpoly fr c l y w₀) r cc
  have hcoef : ∀ l, (P.H / P.k + 2 + (1 + Real.log (1 + fr.C))) * ((frameForm fr c).skel.mu ε l + 2) ≤
      3 * P.H := by
    intro l
    have h2 : (frameForm fr c).skel.mu ε l * (P.H / P.k) ≤ (frameForm fr c).skel.K * (P.H / P.k) :=
      mul_le_mul_of_nonneg_right (hmuK l) hh0.le
    nlinarith only [hpay l, h2, hK, hεle, hεpos, hHpos]
  -- the replacement probes
  have hysize : ∀ ℓp j, |(y' ℓp j : ℝ)| ≤ exp (P.X ^ 5) := by
    intro ℓp j
    refine (hy'size ℓp j).trans ?_
    have hp := P.prime ℓp
    have hp1 : (1 : ℝ) < ℓp.val := by exact_mod_cast hp.one_lt
    have hlogp : Real.log ℓp.val ≤ 100 * P.X := by
      have h1 := Real.log_le_log (by linarith) (P.prime_hi ℓp)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith only [h1, P.log_H]
    set v := (f.lam * absNorm t.𝔡).factorization ℓp.val with hvdef
    have hv : (v : ℝ) * Real.log ℓp.val ≤ Real.log ((f.lam * absNorm t.𝔡 : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      apply Real.log_le_log (pow_pos (by linarith) _)
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.ordProj_dvd _ ℓp.val)
    have hM1' : (1 : ℝ) ≤ (((ℓp.val ^ (P.s + v) : ℕ)) : ℝ) := by
      push_cast; exact one_le_pow₀ hp1.le
    have hlogM0 : 0 ≤ Real.log ((ℓp.val ^ (P.s + v) : ℕ) : ℝ) := Real.log_nonneg hM1'
    have hlogM : Real.log ((ℓp.val ^ (P.s + v) : ℕ) : ℝ) ≤
        100 * P.s * P.X + 2 * (P.s : ℝ) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      have h0 : 0 ≤ Real.log (ℓp.val : ℝ) := Real.log_nonneg hp1.le
      have h1 : (P.s : ℝ) * Real.log ℓp.val ≤ P.s * (100 * P.X) := mul_le_mul_of_nonneg_left hlogp (by positivity)
      nlinarith only [h1, hv, hlogN]
    rw [← Real.exp_log (show (0 : ℝ) < 32 * fr.C ^ 3 * (((ℓp.val ^ (P.s + v) : ℕ)) : ℝ) ^ ((frameForm fr c).skel.K + 2) *
      exp ((1 + Real.log (1 + fr.C)) * (frameForm fr c).skel.K) by positivity), Real.exp_le_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    have := scale_some hk40 hs1 hsk hkX hX200 hL hθ hlogC hcF hcF0 (Nat.cast_nonneg _) hKk hlogM0 hlogM
    push_cast at this ⊢
    linarith only [this]
  have hupper_some : ∀ (ℓp : P.primes) l (r : (frameForm fr c).Row ε P.T (Jof P))
      (cc : Mon (FAxis E P.k) (Jof P)),
      w₀ (((frameForm fr c).S ε P.T (Jof P) (y' ℓp) l r cc : 𝓞 F) : F) ≤ exp (3 * (P.T * P.X ^ 995)) := by
    intro ℓp l r cc
    refine (FormR.place_S_le (frameForm fr c) w₀ hεpos.le hT0 (by positivity) hcF0
      (fun j => (hysize ℓp j).trans (le_add_of_nonneg_right zero_le_one)) l
      (fun y => norm_map_fpoly fr c l y w₀) r cc).trans (exp_le_exp.mpr ?_)
    have hcFX : 1 + Real.log (1 + fr.C) ≤ P.X ^ 5 := by
      have : 22 * (1 + Real.log |(discr F : ℝ)|) ≤ 200 * (P.k : ℝ) ^ 4 * (1 + Real.log |(discr F : ℝ)|) := by
        have : (22 : ℝ) ≤ 200 * (P.k : ℝ) ^ 4 := by nlinarith only [one_le_pow₀ (n := 4) hk1]
        exact mul_le_mul_of_nonneg_right this (by linarith only [hL])
      linarith only [hcF, this, hθ]
    have hmuX : (frameForm fr c).skel.mu ε l + 2 ≤ P.X := (hmuk l).trans (by
      have h1 := P.k_pow_le
      have h2 : (P.k : ℝ) ^ 2 ≤ (P.k : ℝ) ^ 10000 := pow_le_pow_right₀ hk1 (by norm_num)
      linarith only [h1, h2])
    exact scale_some_probe hX200 hcFX hcF0 (hmu0' l) hmuX hTR.le
  -- the divisor ideals
  have hJt : 3 * ((Jof P : ℕ) : ℝ) + 1 ≤ ε * P.T := by
    have j : ((Jof P : ℕ) : ℝ) ≤ Pm.rho * P.T := Nat.floor_le (mul_nonneg Pm.rho_pos.le (by positivity))
    have hkT : (P.k : ℝ) ≤ P.T := by
      have h1 := k_cube_le_T P
      have h2 : (P.k : ℝ) ≤ (P.k : ℝ) ^ 3 := le_self_pow₀ hk1 (by norm_num)
      linarith only [h1, h2]
    have jt : 100 ≤ ε * P.T := by
      have h1 := hundred_le_eps_mul_k Pm
      have h2 := mul_le_mul_of_nonneg_left hkT hεpos.le
      change 100 ≤ ε * P.k at h1
      linarith only [h1, h2]
    have h3 := mul_le_mul_of_nonneg_right Pm.rho_le (show (0 : ℝ) ≤ P.T by positivity)
    change ε / 1000 * P.T ≥ Pm.rho * P.T at h3
    linarith only [j, jt, h3]
  have hmemJ : ∀ l (r : (frameForm fr c).Row ε P.T (Jof P)) (cc : Mon (FAxis E P.k) (Jof P)),
      (frameForm fr c).S ε P.T (Jof P) z₀ l r cc ∈ f.J ε P.T (Jof P) l := by
    intro l r cc
    have hdvd := FormR.prod_dvd_S (frameForm fr c) ε P.T (Jof P) z₀ l r cc
    simp only [hg] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hle := f.span_prod_le_J hεpos.le P.T (Jof P) l
    rw [hq]
    exact hle (Ideal.mul_mem_right _ _ (mem_span_singleton_self _))
  -- the dimensions
  have hkT2 : P.k ^ 2 ≤ P.T := by
    have h1 := k_cube_le_T P
    have h2 : ((P.k ^ 2 : ℕ) : ℝ) ≤ P.T := by
      push_cast
      have : (P.k : ℝ) ^ 2 ≤ (P.k : ℝ) ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
      linarith only [h1, this]
    exact_mod_cast h2
  obtain ⟨hrow, hcol, hasp⟩ := frame_fits (P := Pm) fr c hkT2
  -- assemble
  have hdiag : ∀ (i : P.Label) l (r : (frameForm fr c).Row ε P.T (Jof P)) (cc : Mon (FAxis E P.k) (Jof P)),
      (Matrix.diagonal (fun _ : (frameForm fr c).Row ε P.T (Jof P) => (1 : 𝓞 F)) *
        (frameForm fr c).S ε P.T (Jof P) (zz i) l) r cc = (frameForm fr c).S ε P.T (Jof P) (zz i) l r cc := by
    intro i l r cc
    rw [diagonal_S_apply, one_mul]
  refine ⟨{
    σ := FAxis E P.k
    E := E
    G := frameForm fr c
    rs := fun _ => 1
    rs_ne := fun _ => one_ne_zero
    z := zz
    label := ?_
    axis_bound := ?_
    z_none := ?_
    z_some := ?_
    z_congr := ?_
    row := ?_
    col := ?_
    aspect := ?_
    upper_inf := ?_
    J := f.J ε P.T (Jof P)
    J_ne := fun l => f.J_ne ε P.T (Jof P) l
    J_coprime := f.J_coprime ε P.T (Jof P)
    J_mem := ?_
    a := fun _ => (P.H / P.k + 2 + (1 + Real.log (1 + fr.C))) * ((frameForm fr c).skel.mu ε 0 + 2) * P.T
    choice := fun _ => 0
    arch := ?_
    balance := ?_ }⟩
  · rintro (_ | ℓp)
    · exact hlab
    · exact hy'lab ℓp
  · exact (fcard_axis_le Pm).trans (Nat.pow_le_pow_right (NeZero.pos P.k) (by norm_num))
  · intro j
    refine (rec.z_bound j).trans ?_
    rw [show 2 * P.H / P.k = P.H / P.k + P.H / P.k by ring, Real.exp_add]
    have := Real.add_one_le_exp (P.H / P.k)
    nlinarith only [this, hh1]
  · intro ℓp j
    exact hysize ℓp j
  · intro ℓp j
    exact hy'cong ℓp j
  · exact params_log_dimension_bound P Fintype.card_pos hrow
  · exact params_log_dimension_bound P Fintype.card_pos hcol
  · refine hasp.trans (add_le_add ?_ le_rfl)
    change (P.k : ℝ) ^ 5 ≤ (P.k ^ 6 : ℕ)
    push_cast
    exact pow_le_pow_right₀ hk1 (by norm_num)
  · rintro (_ | ℓp) l w r cc
    · rw [hdiag, hall w]
      refine (hupper_none l r cc).trans (exp_le_exp.mpr ?_)
      change _ ≤ 3 * (P.T * P.H)
      have := mul_le_mul_of_nonneg_right (hcoef l) hTR.le
      linarith only [this]
    · rw [hdiag, hall w]
      exact hupper_some ℓp l r cc
  · intro l r cc
    rw [hdiag]
    exact hmemJ l r cc
  · intro w r cc
    rw [hdiag, hall w]
    exact hupper_none 0 r cc
  · -- the balance
    have hd0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hsum : ∀ a0 : ℝ, ∑ w : InfinitePlace F, ((w.mult : ℝ) / finrank ℚ F) * a0 = a0 := by
      intro a0
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have := sum_mult_eq (K := F)
      rw [show (∑ w : InfinitePlace F, (w.mult : ℝ)) = (finrank ℚ F : ℝ) by exact_mod_cast this,
        div_self hd0.ne', one_mul]
    rw [hsum]
    have hQ := J_lb hF t f hεpos hεle (Nat.le_ceil _) hJt w₀
    rw [Fin.sum_univ_three] at hQ
    have hR : logarithmicRadical x ≤ (1 - 100 * ε) * P.H :=
      hb.deficit.trans (mul_le_mul_of_nonneg_left hxH (by linarith only [hεle]))
    have hΛ0 : 0 ≤ 3 * (Real.log f.lam + Real.log (absNorm t.𝔡 : ℝ)) := by
      have := Real.log_nonneg hlam1
      have := log_absNorm_nonneg t.𝔡
      positivity
    have hΛ := scale_Λ hk40 hs1 hsk hL hM1 hloglam hlog𝔡
    have hs' : 1 / (P.s : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by linarith only [hs1])]
      have := Pm.s_mul
      change 10 ^ 6 ≤ ε * P.s at this
      linarith only [this]
    have ha : (P.H / P.k + 2 + (1 + Real.log (1 + fr.C))) * ((frameForm fr c).skel.mu ε 0 + 2) * P.T ≤
        P.T * ((P.H + Real.log (w₀ ((((f.lam : 𝓞 F) * t.a 0) : 𝓞 F) : F))) / 2 + 5 * ε * P.H) := by
      have h1 := mul_le_mul_of_nonneg_right (hpay 0) hTR.le
      have h2 := mul_le_mul_of_nonneg_right hmu0 hTR.le
      nlinarith only [h1, h2]
    have hg := gain_balance hεpos hεle (by linarith only [hs1] : (0 : ℝ) < P.s) hs' hTR hA0 (hAH 0)
      hA1 hA2 hR hΛ0 (by linarith only [hΛ]) hQ ha
    change _ - _ ≤ -(1 / (P.s : ℝ)) * (P.T * P.H)
    exact hg

/-! ## The open step and the inequality -/

/-- **The open step at one infinite place, at exponent `201`.** -/
theorem probesOnePlace_201 : NFProbesOnePlace 201 := by
  intro ε s k F _ _ x hF hb hd
  classical
  haveI := subsingleton_of_card_eq_one hF
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨t, hsmall⟩ := exists_triple_small hF x hb.ne_zero hb.ne_one
  have hE : 0 < ⌈3 / ε⌉₊ := Nat.ceil_pos.mpr (div_pos (by norm_num) hb.εpos)
  obtain ⟨f⟩ := exists_factors hF t hE
  refine ⟨Real.log (max (w₀ (((f.lam : 𝓞 F) * t.a 1 : 𝓞 F) : F))
    (w₀ (((f.lam : 𝓞 F) * t.a 2 : 𝓞 F) : F))), ?_, fun P hs hk hH => ?_⟩
  · exact (entry_sizes hF t hsmall f.lam_pos w₀).2.2.2.2
  · subst hs hk
    exact (exists_dataI hF P hb hd t hsmall f w₀ hH).map NFDataI.toNFData

/-- **Alpöge's relative inequality over imaginary quadratic fields, with `(1 + log |disc F|)^201`**, through
OpenAI's one-target obstruction. -/
theorem relativeAbc_imagQuadratic_201 :
    ∀ ε > 0, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → IsTotallyComplex F →
      ∀ x : F, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) ^ (201 : ℝ) :=
  relativeAbc_imagQuadratic_pow_of_probes 201 (by norm_num) probesOnePlace_201

/-- The same over every field with one infinite place (`ℚ` and the imaginary quadratic fields). -/
theorem relativeAbc_onePlace_201 :
    ∀ ε > 0, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      Fintype.card (InfinitePlace F) = 1 → ∀ x : F, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) ^ (201 : ℝ) :=
  relativeAbc_onePlace_pow_of_probes 201 (by norm_num) probesOnePlace_201

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.probesOnePlace_201
#print axioms RH.NumberFieldAbc.relativeAbc_imagQuadratic_201
#print axioms RH.NumberFieldAbc.relativeAbc_onePlace_201
