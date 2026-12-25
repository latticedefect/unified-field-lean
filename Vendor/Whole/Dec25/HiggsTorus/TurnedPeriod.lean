import Vendor.Whole.Dec25.HiggsTorus.HiggsTorus
import Vendor.Whole.Nov08.KnotsPrimes

/-!
# What comes home turned has a mass: one theorem for the vortex box, the flow and Frobenius

Tom, 2026-12-25: "can you try a bit more there should be more", after `HiggsTorus.lean`.

* **`turned_poincare`**: if `X` comes home after `L` steps turned by an isometry `R`, then
  `Σ ‖R X − X‖² ≤ L² Σ ‖X(n+1) − X(n)‖²` over one period. The tree had this for a sign, `R = −1`
  (`YMCentre.Compactified.antiperiodic_poincare`, gap `4/ℓ²`). It is used on three things.
* **The vortex box.** `vortex_average`: for every pair `A B = −B A` in `SU(2)` the four words `1, A, B, AB` average every field value
  to zero. **`vortex_floor_all`**: so every such pair moves every value by at least `4` times its squared size (`vortex_floor` had one
  pair). **`twisted_box_gap`**: on a plane box of side `L` with that twist, the step energy of a field is at least `4/L²` times its
  size. Without the twist a constant field costs nothing (`periodic_zero_mode`): the vortex removes the zero mode, light included.
* **The flow.** `arms_iff_frameFreq`: the arms of a flow turned by `θ` in the period `P` fit exactly at the frequencies
  `2πn/P + a m`, `a = −θ/P`, the `frameFreq` of Alpöge and Buckmaster's `CoerciveChallenge.lean`. `TurnedPeriod.axis_energy`: on the
  axis of `R` a flow with their turned period obeys `turned_poincare`.
* **Frobenius.** `fits_iff_euler_pole`: with period `log p` and turn `χ(p)⁻¹` the wave `e^{iωu}` fits exactly when the Euler factor
  `1 − χ(p) p^{iω}` vanishes. **`massless_characters_eq_primes`**: the characters of `(ℤ/m)ˣ` with no mass at `p` are as many as the
  primes of `ℚ(ζ_m)` over `p` (through `primesOver_eq_components`, the components of the mapping torus of `Frob_p`).
  `quadratic_mass`: for a character with values `±1` the mass is `0` or `4`: split is massless, inert is the vortex value.

**Is it trivial?** `turned_poincare` is a telescoping sum and Cauchy–Schwarz; `fits_iff_euler_pole` and `arms_iff_frameFreq` are one
equation `e^{iωP} = z` read twice. `vortex_floor_all` and the count of characters use what the pair and the Frobenius torus are.

**What is not here.** `twisted_box_gap` is the free field on a twisted box: it falls like `1/L²` and is not the mass gap, and the
family of boxes of the existence proof is untwisted. Nothing is shown about whether the profile of the blow-up theorem exists.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HiggsTorus

open StatementsV3 YMCentre.Compactified YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.TwinObjects
open Finset hiding offDiag
open scoped ComplexConjugate Matrix.Norms.Frobenius

/-! ## One theorem for every turn -/

theorem sum_shift {g : ℕ → ℝ} {L : ℕ} (hg : ∀ n, g (n + L) = g n) (n : ℕ) :
    ∑ k ∈ range L, g (n + k) = ∑ k ∈ range L, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun k => g (n + k)) L
    have h2 := sum_range_succ' (fun k => g (n + k)) L
    rw [h1] at h2
    rw [hg, add_zero] at h2
    have h3 : ∑ k ∈ range L, g (n + 1 + k) = ∑ k ∈ range L, g (n + (k + 1)) :=
      sum_congr rfl fun k _ => by rw [add_right_comm, add_assoc]
    rw [h3]; linarith

/-- **What comes home turned costs energy.** If `X` comes home after `L` steps turned by an isometry `R`, the energy of its steps
over one period is at least `L⁻²` times the squared distance `R` moves it. -/
theorem turned_poincare {V : Type*} [SeminormedAddCommGroup V] {R : V → V} (hR : ∀ u v, ‖R u - R v‖ = ‖u - v‖) {L : ℕ}
    {X : ℕ → V} (hX : ∀ n, X (n + L) = R (X n)) :
    ∑ n ∈ range L, ‖R (X n) - X n‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ n ∈ range L, ‖X (n + 1) - X n‖ ^ 2 := by
  set g : ℕ → ℝ := fun n => ‖X (n + 1) - X n‖ ^ 2 with hg
  have hper : ∀ n, g (n + L) = g n := fun n => by
    simp only [hg]; rw [add_right_comm, hX, hX, hR]
  have hone : ∀ n, ‖R (X n) - X n‖ ^ 2 ≤ (L : ℝ) * ∑ k ∈ range L, g k := fun n => by
    have h1 : R (X n) - X n = ∑ k ∈ range L, (X (n + k + 1) - X (n + k)) := by
      have h := sum_range_sub (fun k => X (n + k)) L
      rw [add_zero] at h
      rw [← hX, ← h]
      exact sum_congr rfl fun k _ => by rw [add_assoc]
    have h2 : ‖R (X n) - X n‖ ≤ ∑ k ∈ range L, ‖X (n + k + 1) - X (n + k)‖ := by rw [h1]; exact norm_sum_le _ _
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun k => ‖X (n + k + 1) - X (n + k)‖)
    rw [card_range] at h4
    calc _ ≤ _ := h3
      _ ≤ _ := h4
      _ = (L : ℝ) * ∑ k ∈ range L, g k := by rw [← sum_shift hper n]
  calc ∑ n ∈ range L, ‖R (X n) - X n‖ ^ 2 ≤ ∑ _n ∈ range L, (L : ℝ) * ∑ k ∈ range L, g k := sum_le_sum fun n _ => hone n
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## Every vortex pair -/

/-- The real inner product `Re tr(X* Y)`. -/
def ip (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (Matrix.trace (star X * Y)).re

theorem ip_self (X : Matrix (Fin 2) (Fin 2) ℂ) : ip X X = ‖X‖ ^ 2 := by
  have h : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp
  rw [h, ip]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem ip_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ip X Y = ip Y X := by
  simp only [ip, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem ip_add_right (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) : ip X (Y + Z) = ip X Y + ip X Z := by
  simp [ip, mul_add, Matrix.trace_add]

theorem norm_add_sq' (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + 2 * ip X Y + ‖Y‖ ^ 2 := by
  rw [← ip_self, ip_add_right, ip_comm (X + Y) X, ip_comm (X + Y) Y, ip_add_right, ip_add_right, ip_self, ip_self, ip_comm Y X]
  ring

theorem norm_sub_sq' (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ‖X - Y‖ ^ 2 = ‖X‖ ^ 2 - 2 * ip X Y + ‖Y‖ ^ 2 := by
  have h : ip X (-Y) = -ip X Y := by simp [ip]
  rw [sub_eq_add_neg, norm_add_sq', h, norm_neg]; ring

theorem star_mul_self_SUN (U : SUN 2) : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1

theorem ad_mul (U V : SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) : ad (U * V) X = ad U (ad V X) := by
  simp only [ad, coe_mul_SUN, star_mul, mul_assoc]

theorem ad_add (U : SUN 2) (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ad U (X + Y) = ad U X + ad U Y := by
  simp only [ad, mul_add, add_mul]

theorem ad_sub (U : SUN 2) (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ad U (X - Y) = ad U X - ad U Y := by
  simp only [ad, mul_sub, sub_mul]

theorem norm_ad (U : SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) : ‖ad U X‖ = ‖X‖ := by
  have h : ‖ad U X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← ip_self, ← ip_self, ip, ip, ad]
    have e : star ((U : Matrix (Fin 2) (Fin 2) ℂ) * X * star (U : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * X * star (U : Matrix (Fin 2) (Fin 2) ℂ)) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * (star X * X * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [star_mul, star_mul, star_star]
      calc _ = (U : Matrix (Fin 2) (Fin 2) ℂ) * (star X * ((star (U : Matrix (Fin 2) (Fin 2) ℂ) *
            (U : Matrix (Fin 2) (Fin 2) ℂ)) * (X * star (U : Matrix (Fin 2) (Fin 2) ℂ)))) := by simp only [mul_assoc]
        _ = _ := by rw [star_mul_self_SUN, one_mul]; simp only [mul_assoc]
    rw [e, Matrix.trace_mul_comm, mul_assoc, star_mul_self_SUN, mul_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem ad_cs (z : ZMod 2) (U : SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) : ad (cs z * U) X = ad U X := by
  rcases zmod2_cases z with rfl | rfl
  · rw [cs_zero, one_mul]
  · rw [cs_one]; simp only [ad, coe_negOne_mul, star_neg, neg_mul, mul_neg, neg_neg]

theorem rel_comm_ad {A B : SUN 2} (h : TwinObjects.Rel 1 A B) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ad A (ad B X) = ad B (ad A X) := by
  rw [← ad_mul, ← ad_mul, show A * B = cs 1 * (B * A) from h, ad_cs]

/-- The square of an element with a vortex partner acts trivially. -/
theorem ad_sq {A B : SUN 2} (h : TwinObjects.Rel 1 A B) (X : Matrix (Fin 2) (Fin 2) ℂ) : ad A (ad A X) = X := by
  have hAA : TwinObjects.Rel 0 (A * A) A := by unfold TwinObjects.Rel; rw [cs_zero, one_mul, mul_assoc]
  have hAB : TwinObjects.Rel 0 (A * A) B := by
    have := (h.symm.mul h.symm).symm; rwa [one_add_one_two] at this
  have hc := central_of_rel hAA hAB h
  have key : ∀ Y : SUN 2, ((A * A : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ) =
      (Y : Matrix (Fin 2) (Fin 2) ℂ) * ((A * A : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro Y
    have := hc Y
    unfold TwinObjects.Rel at this
    rw [cs_zero, one_mul] at this
    simpa only [coe_mul_SUN] using congrArg (fun Z : SUN 2 => (Z : Matrix (Fin 2) (Fin 2) ℂ)) this
  have hne : (A : Matrix (Fin 2) (Fin 2) ℂ) * B ≠ (B : Matrix (Fin 2) (Fin 2) ℂ) * A := by
    intro e
    have h0 : TwinObjects.Rel 0 A B := by
      unfold TwinObjects.Rel; rw [cs_zero, one_mul]; exact Subtype.ext (by simpa only [coe_mul_SUN] using e)
    exact absurd (h.unique h0) (by decide)
  obtain ⟨c1, c2, c3⟩ := scalar_of_commute (key A) (key B) hne
  set C := ((A * A : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) with hC
  have hs : C * X = X * C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c2, c3]
    · ring
    · linear_combination (X 0 1) * c1
    · linear_combination -(X 1 0) * c1
    · ring
  rw [← ad_mul, ad, ← hC, hs, mul_assoc]
  have : C * star C = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (A * A).2).1
  rw [this, mul_one]

/-- A sum over the four words of a vortex pair kills every field value. -/
theorem vortex_average {A B : SUN 2} (hAB : TwinObjects.Rel 1 A B) (h : ℝ) (w : ℂ) :
    field h w + ad A (field h w) + ad B (field h w) + ad A (ad B (field h w)) = 0 := by
  set X := field h w with hX
  set Y := X + ad A X + ad B X + ad A (ad B X) with hY
  have hYA : ad A Y = Y := by
    rw [hY, ad_add, ad_add, ad_add, ad_sq hAB, ad_sq hAB]; abel
  have hYB : ad B Y = Y := by
    rw [hY, ad_add, ad_add, ad_add, ad_sq hAB.symm, ← rel_comm_ad hAB X, ← rel_comm_ad hAB (ad B X), ad_sq hAB.symm]; abel
  -- `Y` is again a field value
  have anti : ∀ U : SUN 2, ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, star Z = -Z → star (ad U Z) = -ad U Z := by
    intro U Z hZ
    simp only [ad, star_mul, star_star, hZ, neg_mul, mul_neg, mul_assoc]
  have trz : ∀ U : SUN 2, ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (ad U Z) = Matrix.trace Z := by
    intro U Z
    rw [ad, Matrix.trace_mul_comm, ← mul_assoc, star_mul_self_SUN, one_mul]
  have hX1 : star X = -X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hX, field, pauli3, offDiag, Matrix.star_apply]
  have hX2 : Matrix.trace X = 0 := by simp [hX, field, pauli3, offDiag, Matrix.trace_fin_two]
  have hY1 : star Y = -Y := by
    rw [hY]; simp only [star_add, anti A X hX1, anti B X hX1, anti A _ (anti B X hX1), hX1]; abel
  have hY2 : Matrix.trace Y = 0 := by
    rw [hY]; simp only [Matrix.trace_add, trz, hX2, add_zero]
  have hYf : Y = field (Y 0 0).im (Y 0 1) := by
    have e00 := congrFun (congrFun hY1 0) 0
    have e01 := congrFun (congrFun hY1 1) 0
    simp only [Matrix.star_apply, Matrix.neg_apply, Complex.star_def] at e00 e01
    rw [Matrix.trace_fin_two] at hY2
    have r0 : (Y 0 0).re = 0 := by have := congrArg Complex.re e00; simp at this; linarith
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [field, pauli3, offDiag, r0]
    · simp [field, pauli3, offDiag]
    · simp only [field, pauli3, offDiag, Matrix.add_apply, Matrix.smul_apply]
      simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
      have : Y 1 0 = -conj (Y 0 1) := by rw [e01, neg_neg]
      rw [this]; simp
    · have : Y 1 1 = -Y 0 0 := by linear_combination hY2
      simp only [Fin.mk_one, Fin.isValue]
      rw [this]
      apply Complex.ext <;> simp [field, pauli3, offDiag, r0]
  rw [hYf] at hYA hYB ⊢
  obtain ⟨z1, z2⟩ := no_light hAB hYA hYB
  rw [z1, z2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [field, pauli3, offDiag]

/-- **Every vortex pair gives every part of the field a mass, with the same floor `4`.** -/
theorem vortex_floor_all {A B : SUN 2} (hAB : TwinObjects.Rel 1 A B) (h : ℝ) (w : ℂ) :
    4 * ‖field h w‖ ^ 2 ≤ ‖ad A (field h w) - field h w‖ ^ 2 + ‖ad B (field h w) - field h w‖ ^ 2 := by
  set X := field h w
  have h0 : ip X (X + ad A X + ad B X + ad A (ad B X)) = 0 := by rw [vortex_average hAB]; simp [ip]
  rw [ip_add_right, ip_add_right, ip_add_right, ip_self] at h0
  have h1 : 0 ≤ ‖X + ad A (ad B X)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq', norm_ad, norm_ad] at h1
  rw [norm_sub_sq', norm_sub_sq', norm_ad, norm_ad, ip_comm (ad A X), ip_comm (ad B X)]
  linarith

/-! ## The twisted box has no zero mode -/

/-- **On a box with a vortex through it every small field costs energy.** A field on the plane that comes home after `L` steps in
the first direction turned by `A`, and in the second turned by `B`, with `A B = −B A`, has step energy at least `4/L²` times its
size. -/
theorem twisted_box_gap {A B : SUN 2} (hAB : TwinObjects.Rel 1 A B) {L : ℕ} (hL : 0 < L) (h : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℂ)
    (h1 : ∀ m n, field (h (m + L) n) (w (m + L) n) = ad A (field (h m n) (w m n)))
    (h2 : ∀ m n, field (h m (n + L)) (w m (n + L)) = ad B (field (h m n) (w m n))) :
    4 / (L : ℝ) ^ 2 * ∑ m ∈ range L, ∑ n ∈ range L, ‖field (h m n) (w m n)‖ ^ 2 ≤
      ∑ m ∈ range L, ∑ n ∈ range L, (‖field (h (m + 1) n) (w (m + 1) n) - field (h m n) (w m n)‖ ^ 2 +
        ‖field (h m (n + 1)) (w m (n + 1)) - field (h m n) (w m n)‖ ^ 2) := by
  have iso : ∀ U : SUN 2, ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, ‖ad U X - ad U Y‖ = ‖X - Y‖ := fun U X Y => by
    rw [← ad_sub, norm_ad]
  have p1 : ∀ n, _ := fun n => turned_poincare (iso A) (L := L) (X := fun m => field (h m n) (w m n)) fun m => h1 m n
  have p2 : ∀ m, _ := fun m => turned_poincare (iso B) (L := L) (X := fun n => field (h m n) (w m n)) fun n => h2 m n
  have s1 := sum_le_sum fun n (_ : n ∈ range L) => p1 n
  have s2 := sum_le_sum fun m (_ : m ∈ range L) => p2 m
  rw [← mul_sum] at s1 s2
  rw [sum_comm, sum_comm (s := range L) (t := range L) (f := fun n m =>
    ‖field (h (m + 1) n) (w (m + 1) n) - field (h m n) (w m n)‖ ^ 2)] at s1
  have fl : 4 * ∑ m ∈ range L, ∑ n ∈ range L, ‖field (h m n) (w m n)‖ ^ 2 ≤
      ∑ m ∈ range L, ∑ n ∈ range L, ‖ad A (field (h m n) (w m n)) - field (h m n) (w m n)‖ ^ 2 +
        ∑ m ∈ range L, ∑ n ∈ range L, ‖ad B (field (h m n) (w m n)) - field (h m n) (w m n)‖ ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun n _ => vortex_floor_all hAB _ _
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hL2]
  simp only [sum_add_distrib]
  linarith

/-! ## Frobenius is a turn -/

/-- The squared mass of a phase. -/
def phaseMass (z : ℂ) : ℝ := Complex.normSq (z - 1)

theorem phaseMass_turn (a : ℝ) : phaseMass (turn a) = massSq a := rfl

theorem phaseMass_eq_zero {z : ℂ} : phaseMass z = 0 ↔ z = 1 := by
  rw [phaseMass, Complex.normSq_eq_zero, sub_eq_zero]

theorem phaseMass_eq_four {z : ℂ} (hz : ‖z‖ = 1) : phaseMass z = 4 ↔ z = -1 := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this; linarith
  rw [phaseMass, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  constructor
  · intro h4
    have hr : z.re = -1 := by linarith
    have hi : z.im = 0 := by rw [hr] at h; nlinarith
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  · rintro rfl; norm_num

/-- **A wave comes home turned by `z` exactly at a pole of the Euler factor.** With period `log p` and turn `χ(p)⁻¹`, the wave
`e^{iωu}` fits exactly when `1 − χ(p) p^{iω} = 0`. -/
theorem fits_iff_euler_pole {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z ≠ 0) (ω : ℝ) :
    (∀ u : ℝ, Complex.exp (((ω * (u + Real.log p) : ℝ) : ℂ) * Complex.I) =
      z⁻¹ * Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I)) ↔ 1 - z * (p : ℂ) ^ ((ω : ℂ) * Complex.I) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have e : (p : ℂ) ^ ((ω : ℂ) * Complex.I) = Complex.exp (((ω * Real.log p : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]; congr 1; push_cast; ring
  rw [e, sub_eq_zero]
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    rw [h0, mul_inv_cancel₀ hz]
  · intro h u
    have h1 : Complex.exp (((ω * Real.log p : ℝ) : ℂ) * Complex.I) = z⁻¹ := by
      field_simp; rw [mul_comm]; exact h.symm
    rw [← h1, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **The arms of a flow turned by `θ` fit exactly at Alpöge and Buckmaster's frame frequencies** `2πn/P + a m`, `a = −θ/P`. -/
theorem arms_iff_frameFreq {m : ℤ} {ω P θ : ℝ} (hP : P ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    (∀ s φ : ℝ, arms m ω c (s + P) φ = arms m ω c s (φ - θ)) ↔ ∃ n : ℤ, ω = 2 * Real.pi * n / P + -θ / P * m := by
  have key : (∀ s φ : ℝ, arms m ω c (s + P) φ = arms m ω c s (φ - θ)) ↔
      Complex.exp (((ω * P + m * θ : ℝ) : ℂ) * Complex.I) = 1 := by
    constructor
    · intro h
      have h0 := mul_right_cancel₀ hc (h 0 θ)
      rw [sub_self, mul_zero, mul_zero, add_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, zero_add] at h0
      exact h0
    · intro h s φ
      unfold arms
      rw [← one_mul (Complex.exp (((ω * s + m * (φ - θ) : ℝ) : ℂ) * Complex.I)), ← h, ← Complex.exp_add]
      congr 2; push_cast; ring
  rw [key, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((ω * P + m * θ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring : _ = ((n : ℂ) * (2 * Real.pi)) * Complex.I))
      rw [this]; push_cast; ring
    have h2 := Complex.ofReal_injective h1
    field_simp; linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ω * P + m * θ = n * (2 * Real.pi) := by rw [hn]; field_simp; ring
    rw [h1]; push_cast; ring

section Frobenius

open RH.KnotsPrimes NumberField

/-- The characters that a group element does not turn are as many as its cosets. -/
theorem card_unturned {G : Type*} [CommGroup G] [Finite G] (g : G) :
    Nat.card {χ : G →* ℂˣ // χ g = 1} = Nat.card (G ⧸ Subgroup.zpowers g) := by
  have e : {χ : G →* ℂˣ // χ g = 1} ≃ ((G ⧸ Subgroup.zpowers g) →* ℂˣ) :=
    { toFun := fun χ => QuotientGroup.lift _ χ.1 (by
        intro x hx
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        exact MonoidHom.mem_ker.2 (by rw [map_zpow, χ.2, one_zpow]))
      invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' _), by
        have : (QuotientGroup.mk' (Subgroup.zpowers g)) g = 1 :=
          (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_zpowers g)
        rw [MonoidHom.comp_apply, this, map_one]⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun x => rfl)
      right_inv := fun ψ => by
        refine MonoidHom.ext fun x => ?_
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        rfl }
  rw [Nat.card_congr e]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _

/-- **The massless characters at `p` are the primes above `p`.** A character `χ` of `(ℤ/m)ˣ` goes round the mapping torus of
`Frob_p` turned by `χ(p)`; those with no mass are as many as the primes of `ℚ(ζ_m)` over `p`. -/
theorem massless_characters_eq_primes (m p : ℕ) [NeZero m] [hp : Fact p.Prime] (hpm : ¬ p ∣ m)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    Nat.card {χ : (ZMod m)ˣ →* ℂˣ // phaseMass (χ (frob m p hpm) : ℂˣ) = 0} =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  rw [primesOver_eq_components m p hpm K, ← card_unturned]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun χ => ?_)
  rw [phaseMass_eq_zero, Units.val_eq_one]

/-- **Split is massless and inert is the vortex value**: for a character with values `±1` the mass at `p` is `0` or `4`. -/
theorem quadratic_mass {G : Type*} [Group G] (χ : G →* ℂˣ) (hχ : ∀ x, χ x = 1 ∨ χ x = -1) (g : G) :
    (χ g = 1 ∧ phaseMass (χ g : ℂˣ) = 0) ∨ (χ g = -1 ∧ phaseMass (χ g : ℂˣ) = 4) := by
  rcases hχ g with h | h
  · left; refine ⟨h, ?_⟩; rw [h]; simp [phaseMass]
  · right; refine ⟨h, ?_⟩; rw [h]
    simp [phaseMass, Complex.normSq_apply]; norm_num

end Frobenius

/-- On the axis of `R` the value of a flow with a turned period is itself turned by `R`, as a gauge field is by its Higgs value. -/
theorem TurnedPeriod.axis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : ℝ} {R : V ≃ₗᵢ[ℝ] V} {W : ℝ → V → V}
    (h : TurnedPeriod P R W) {y : V} (hy : R y = y) (s : ℝ) : W (s + P) y = R (W s y) := by
  rw [h s y, show R.symm y = y by rw [← hy, R.symm_apply_apply, hy]]

/-- **On the axis the flow has the mass of its turn**: sampled `L` times in a period, its steps have energy at least `L⁻²` times the
squared distance `R` moves it. -/
theorem TurnedPeriod.axis_energy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : ℝ} {R : V ≃ₗᵢ[ℝ] V} {W : ℝ → V → V}
    (h : TurnedPeriod P R W) {y : V} (hy : R y = y) {L : ℕ} (hL : 0 < L) :
    ∑ n ∈ range L, ‖R (W (n * (P / L)) y) - W (n * (P / L)) y‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ n ∈ range L, ‖W ((n + 1 : ℕ) * (P / L)) y - W (n * (P / L)) y‖ ^ 2 := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  refine turned_poincare (R := R) (fun u v => by rw [← map_sub, R.norm_map]) (X := fun n : ℕ => W (n * (P / L)) y) fun n => ?_
  rw [← h.axis hy]
  congr 1
  push_cast; field_simp

end RH.HiggsTorus

#print axioms RH.HiggsTorus.turned_poincare
#print axioms RH.HiggsTorus.vortex_floor_all
#print axioms RH.HiggsTorus.twisted_box_gap
#print axioms RH.HiggsTorus.fits_iff_euler_pole
#print axioms RH.HiggsTorus.arms_iff_frameFreq
#print axioms RH.HiggsTorus.massless_characters_eq_primes
#print axioms RH.HiggsTorus.quadratic_mass
#print axioms RH.HiggsTorus.TurnedPeriod.axis_energy
