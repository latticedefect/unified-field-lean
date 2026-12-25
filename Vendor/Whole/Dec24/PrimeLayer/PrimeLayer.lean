import Vendor.Whole.Dec12.OpenaiErh.DoublingChain
import Vendor.Whole.Dec14.CodeDescent.CodeDescent
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Whole.Dec24.InversionPath.HoleJoin
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov16.ModularBootstrap.Midpoint
import Vendor.Whole.Nov17.YmGapNewer.GoldenTree

/-!
# The layer of a prime: a black hole, a φ box, a tensor chain, and one Kuramoto orbit

Tom, 2026-12-24: "if tis a phi box and the layers are kumanto drilling then yes", "my shit is primes blackhokles, geometric tesnors and
codes". One number of the hole of rung `D` carries all four readings: `shrink D = √(r₋/r₊)`, the square root of the inner horizon over
the outer. At the rung of a prime `p`, `D = p + 1`, it is `1/√p` (`shrink_prime`).

**The φ box.** A φ box writes a form as `‖A f‖² − ‖K (A f)‖²` with `K` contracting by `φ⁻¹` (`YangMills.GoldenTree.golden_fold`,
`RH.Window.zeta_ne_zero_of_golden_fold`).
* `prime_fold`: on the `(p + 1)`-regular tree of the prime, with the horizon ratio as the weight of a step, the reflected form less its
  translate by one layer is physical less internal, and the internal map contracts by exactly `shrink (p + 1)`.
* `box_iff`, `box_eq_iff`: the contraction is at most `φ⁻¹` exactly from the rung `φ² + 1` on, and equal to it only there.
* **`prime_box_iff`**: every prime's layer is inside the φ box except the prime 2. `two_layers`: at 2 it takes two layers.

**The tensor chain and the codes.** `m` holes are the rung `D = 2^m`, whose tensor is the code (`RH.OpenAIERH.Tensor.code_eq_tpow`).
* `chain_box_iff`: `m ≥ 1` holes are inside the φ box exactly when `m ≥ 2`: `D₄` and `E₈` are in; one hole is extremal, with contraction
  `1` (`one_hole`).

**The layers are Kuramoto's.** The prime's kernel is Poisson's kernel of radius `shrink (p + 1)` (`prime_kernel`, on
`RH.Bootstrap.Kerr.kerr_poisson`). Read it as a density of phases on the circle.
* `order_parameter`: its order parameter, the mean of `e^{iθ}`, is its radius. So the synchrony of the prime's phases is the contraction of
  its φ box.
* `Kuramoto K ρ`: `ρ` solves Kuramoto's equation for identical phase oscillators, `∂ₜρ = −∂_θ(ρ v)`,
  `v(θ) = K · mean of sin(φ − θ)`.
* **`orbit_kuramoto`**: the kernels of the rungs `D(t) = 2 + (D₀ − 2) e^{−Kt}` solve it. The distance of the rung from the extremal hole
  decays exponentially.
* **`one_orbit`**: the kernels of all the rungs above `2`, so of all the primes and of all the codes with two holes or more, are points of
  one orbit; from `p` to `q` it takes the time `log ((p − 1)/(q − 1))/K`.
* `orbit_extremal`: it ends at the extremal hole, contraction `1`, all phases together. `orbit_golden`: from the prime 3 it meets the exact φ
  box at the time `log (2/φ)`, before the prime 2.
* **`layer_time`**: at coupling `1` the time between the layers `p^(k+1)` and `p^k` tends to `log p`, the clock step of the covers of degree
  `p` in `RH.GravityLaw.HoleLattice.hecke_covers`.

What is a reading and what is not. That the phases of a prime's kernel are oscillators, and that their time is the clock of the covers, is
a reading: the theorems are about these kernels and this equation. The form of a phase density that stays Poisson's under Kuramoto's equation
is Ott and Antonsen's (2008); it is proved here for identical oscillators. Not here: the operator of a prime on the quantum lattice theory
(`RH.GravityLaw.CoverPlanck`), and any statement that its evolution is this flow.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology RH.OpenAIERH.Tensor RH.Hammer.WeilCohnElkies OAI.NumberTheory.Transcendence.Tensor

/-! ## 1. The contraction of a rung -/

/-- The square root of the inner horizon over the outer, at the rung `D`. -/
def shrink (D : ℝ) : ℝ := √(kerrRm (rungMass D) (rungSpin D) / kerrRp (rungMass D) (rungSpin D))

theorem shrink_eq {D : ℝ} (hD : 2 ≤ D) : shrink D = 1 / √(D - 1) := by
  obtain ⟨h1, h2⟩ := rung_horizons hD
  have h : (0 : ℝ) < D - 1 := by linarith
  rw [shrink, h1, h2, show (1 / 2 : ℝ) / ((D - 1) / 2) = 1 / (D - 1) by field_simp, sqrt_div zero_le_one, sqrt_one]

theorem shrink_pos {D : ℝ} (hD : 2 ≤ D) : 0 < shrink D := by
  rw [shrink_eq hD]; exact div_pos one_pos (sqrt_pos.2 (by linarith))

theorem shrink_sq {D : ℝ} (hD : 2 ≤ D) : shrink D ^ 2 = 1 / (D - 1) := by
  rw [shrink_eq hD, div_pow, one_pow, sq_sqrt (by linarith)]

/-- **At a prime** the contraction is `1/√p`. -/
theorem shrink_prime {p : ℝ} (hp : 1 ≤ p) : shrink (p + 1) = 1 / √p := by
  rw [shrink_eq (by linarith), add_sub_cancel_right]

/-- It is the spin of the hole over its outer horizon. -/
theorem shrink_eq_spin {D : ℝ} (hD : 2 ≤ D) : shrink D = rungSpin D / kerrRp (rungMass D) (rungSpin D) := by
  have h : (0 : ℝ) < D - 1 := by linarith
  have hs := sqrt_pos.2 h
  rw [shrink_eq hD, (rung_horizons hD).2, rungSpin]
  field_simp
  exact (sq_sqrt h.le).symm

/-- **One hole is extremal**: its contraction is `1`. -/
theorem one_hole : shrink 2 = 1 := by rw [shrink_eq le_rfl]; norm_num

/-! ## 2. The φ box -/

/-- The contraction is within the golden one exactly from the golden rung `φ² + 1` on. -/
theorem box_iff {D : ℝ} (hD : 2 ≤ D) : shrink D ≤ goldenRatio⁻¹ ↔ goldenRatio ^ 2 + 1 ≤ D := by
  have h0 := goldenRatio_pos
  have h : (0 : ℝ) < D - 1 := by linarith
  rw [shrink_eq hD, one_div, inv_le_inv₀ (sqrt_pos.2 h) h0, le_sqrt h0.le h.le]
  constructor <;> intro h <;> linarith

/-- It is the golden one only at the golden rung. -/
theorem box_eq_iff {D : ℝ} (hD : 2 ≤ D) : shrink D = goldenRatio⁻¹ ↔ D = goldenRatio ^ 2 + 1 := by
  have h0 := goldenRatio_pos
  have h : (0 : ℝ) < D - 1 := by linarith
  rw [shrink_eq hD, one_div, inv_inj, sqrt_eq_iff_eq_sq h.le h0.le]
  constructor <;> intro h <;> linarith

theorem golden_sq_bounds : 2 < goldenRatio ^ 2 ∧ goldenRatio ^ 2 < 3 := by
  rw [goldenRatio_sq]
  exact ⟨by linarith [one_lt_goldenRatio], by linarith [goldenRatio_lt_two]⟩

/-- **The layer of every prime is inside the φ box, except that of 2.** -/
theorem prime_box_iff {p : ℕ} (hp : p.Prime) : shrink ((p : ℝ) + 1) ≤ goldenRatio⁻¹ ↔ p ≠ 2 := by
  obtain ⟨h2, h3⟩ := golden_sq_bounds
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [box_iff (by linarith)]
  constructor
  · rintro h rfl
    push_cast at h
    linarith
  · intro h
    have : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast this
    linarith

/-- `k` layers of a prime contract as the one layer of `p^k`. -/
theorem shrink_layers {p : ℝ} (hp : 1 ≤ p) (k : ℕ) : shrink (p + 1) ^ k = shrink (p ^ k + 1) := by
  rw [shrink_prime hp, shrink_prime (one_le_pow₀ hp), div_pow, one_pow]
  congr 1
  rw [eq_comm, sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm k 2, pow_mul, sq_sqrt (by linarith)]

/-- **At the prime 2** two layers are inside the φ box, and one is not. -/
theorem two_layers (k : ℕ) : shrink ((2 : ℝ) + 1) ^ k ≤ goldenRatio⁻¹ ↔ 2 ≤ k := by
  obtain ⟨h2, h3⟩ := golden_sq_bounds
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  rw [shrink_layers one_le_two, box_iff (by linarith)]
  constructor
  · intro h
    by_contra hk
    have : (2 : ℝ) ^ k ≤ 2 ^ 1 := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  · intro h
    have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two h
    linarith

/-- **The fold of a prime's layer.** On the `(p + 1)`-regular tree cut at an edge, with the horizon ratio `r₋/r₊` of the prime's hole as the
weight of a step: the reflected form of `f` less its reflected form against the translate one layer deeper is physical less internal, and
the internal map contracts by exactly the contraction of the hole. -/
theorem prime_fold {p : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C) (c : Fin p) (S : Finset (List (Fin p))) (f : List (Fin p) → ℂ) :
    let u : ℝ := shrink ((p : ℝ) + 1) ^ 2
    (∑ v ∈ S, ∑ w ∈ S, (starRingEnd ℂ) (f v) *
          ((YangMills.GoldenTree.kernel C u (YangMills.GoldenTree.reflect (YangMills.GoldenTree.future v)) (YangMills.GoldenTree.future w) : ℝ) : ℂ) * f w)
        - ∑ v ∈ S, ∑ w ∈ S, (starRingEnd ℂ) (f v) *
          ((YangMills.GoldenTree.kernel C u (YangMills.GoldenTree.reflect (YangMills.GoldenTree.future v))
            (YangMills.GoldenTree.future (YangMills.GoldenTree.shift c w)) : ℝ) : ℂ) * f w
        = ((‖YangMills.GoldenTree.physical C u S f‖ ^ 2 -
            ‖YangMills.GoldenTree.internal u (YangMills.GoldenTree.physical C u S f)‖ ^ 2 : ℝ) : ℂ) ∧
      ∀ z : ℂ, ‖YangMills.GoldenTree.internal u z‖ = shrink ((p : ℝ) + 1) * ‖z‖ := by
  intro u
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨YangMills.GoldenTree.tree_fold hC (sq_nonneg _) c S f, fun z => by
    rw [YangMills.GoldenTree.norm_internal, sqrt_sq (shrink_pos (by linarith)).le]⟩

/-! ## 3. The tensor chain and the codes -/

/-- **`m` holes are inside the φ box exactly from two holes on**: the rungs of `D₄`, `E₈` and every later code of the chain are in, one hole
is not. -/
theorem chain_box_iff {m : ℕ} (hm : 1 ≤ m) : shrink ((2 : ℝ) ^ m) ≤ goldenRatio⁻¹ ↔ 2 ≤ m := by
  obtain ⟨h2, h3⟩ := golden_sq_bounds
  have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hm
  rw [box_iff (by linarith)]
  constructor
  · intro h
    by_contra hk
    have : (2 : ℝ) ^ m ≤ 2 ^ 1 := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  · intro h
    have : (2 : ℝ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ one_le_two h
    linarith

/-- The lattices of the first two rungs inside the box, with the tensor that makes each code: `24` shortest vectors with two holes, `240` with
three, and unimodular exactly with three. -/
theorem codes_in_box :
    (shrink ((2 : ℝ) ^ 2) ≤ goldenRatio⁻¹ ∧ {y | y ∈ RH.CodeDescent.lam 2 ∧ y ⬝ᵥ y = 2}.ncard = 24) ∧
      (shrink ((2 : ℝ) ^ 3) ≤ goldenRatio⁻¹ ∧ {y | y ∈ RH.CodeDescent.lam 3 ∧ y ⬝ᵥ y = 4}.ncard = 240) ∧
      (∀ m, RH.CodeDescent.latDet m = 1 ↔ m = 3) ∧
      ∀ (m : ℕ) (a x : Cube m), code ℝ m (a, x) = tpow (hole ℝ) m fun i => (a i, x i) :=
  ⟨⟨(chain_box_iff (by norm_num)).2 le_rfl, RH.CodeDescent.units_tower.2.2.1⟩,
    ⟨(chain_box_iff (by norm_num)).2 (by norm_num), RH.CodeDescent.units_tower.2.2.2⟩, RH.CodeDescent.latDet_eq_one_iff,
    fun m a x => code_eq_tpow ℝ m a x⟩

/-! ## 4. The kernel of a rung and its order parameter -/

theorem denom_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < 1 - 2 * r * cos θ + r ^ 2 := by
  nlinarith [cos_le_one θ, mul_nonneg h0 (sub_nonneg.2 (cos_le_one θ)), sq_pos_of_pos (sub_pos.2 h1)]

/-- **The kernel of a rung's hole** is Poisson's kernel whose radius is the contraction. -/
theorem prime_kernel {D : ℝ} (hD : 2 < D) (θ : ℝ) :
    poissonK (shrink D) θ = RH.KerrComplexTime.D (rungMass D) (rungSpin D) / (rungMass D - rungSpin D * cos θ) := by
  have h : (0 : ℝ) < D - 1 := by linarith
  have ha : 0 < rungSpin D := by unfold rungSpin; exact div_pos (sqrt_pos.2 h) two_pos
  have hlt : rungSpin D < rungMass D := by
    unfold rungSpin rungMass
    have : √(D - 1) < D / 2 := by
      rw [sqrt_lt' (by linarith)]
      nlinarith [sq_pos_of_pos (show (0 : ℝ) < D - 2 by linarith)]
    linarith
  rw [shrink_eq_spin hD.le, RH.InversionPath.kerrRp_eq_rp, RH.Bootstrap.Kerr.kerr_poisson hlt ha]

theorem continuous_poissonK {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Continuous (poissonK r) := by
  unfold poissonK
  exact continuous_const.div (by fun_prop) fun θ => (denom_pos h0 h1 θ).ne'

/-- The total mass, against `dθ`. -/
theorem integral_poissonK {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∫ θ in (0 : ℝ)..2 * π, poissonK r θ = 2 * π := by
  have hr : 0 < 1 - r ^ 2 := by nlinarith
  have h := RH.HeckeAngleLaw.integral_inv_letter (r := r) (by rwa [abs_of_nonneg h0])
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := π) (fun φ => 1 / (1 - 2 * r * cos φ + r ^ 2)) (two_ne_zero (α := ℝ))
  simp only [mul_zero, smul_eq_mul] at h2
  have h3 : ∫ φ in (0 : ℝ)..2 * π, 1 / (1 - 2 * r * cos φ + r ^ 2) = 2 * (π / (1 - r ^ 2)) := by
    rw [← h]
    have : ∫ x in (0 : ℝ)..π, 1 / RH.HeckeAngleLaw.letter r x = 2⁻¹ * ∫ φ in (0 : ℝ)..2 * π, 1 / (1 - 2 * r * cos φ + r ^ 2) := h2
    rw [this]; ring
  have e : ∀ θ, poissonK r θ = (1 - r ^ 2) * (1 / (1 - 2 * r * cos θ + r ^ 2)) := fun θ => by unfold poissonK; ring
  simp only [e, intervalIntegral.integral_const_mul]
  rw [h3]; field_simp

theorem integral_cos_poissonK {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∫ θ in (0 : ℝ)..2 * π, cos θ * poissonK r θ = 2 * π * r := by
  have e : ∀ θ, cos θ * poissonK r θ = (1 + r ^ 2) / (2 * r) * poissonK r θ - (1 - r ^ 2) / (2 * r) := fun θ => by
    have hm : poissonK r θ * (1 - 2 * r * cos θ + r ^ 2) = 1 - r ^ 2 := div_mul_cancel₀ _ (denom_pos h0.le h1 θ).ne'
    have h2 : cos θ * poissonK r θ = ((1 + r ^ 2) * poissonK r θ - (1 - r ^ 2)) / (2 * r) := by
      rw [eq_div_iff (by positivity)]; linear_combination -hm
    rw [h2]; ring
  have hi : IntervalIntegrable (fun θ => (1 + r ^ 2) / (2 * r) * poissonK r θ) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_poissonK h0.le h1)).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_poissonK h0.le h1,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem integral_sin_poissonK (r : ℝ) : ∫ θ in (0 : ℝ)..2 * π, sin θ * poissonK r θ = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ => sin θ * poissonK r θ) (2 * π)
  simp only [sub_self, sub_zero] at h
  have e : ∀ θ, sin (2 * π - θ) * poissonK r (2 * π - θ) = -(sin θ * poissonK r θ) := fun θ => by
    unfold poissonK
    rw [sin_two_pi_sub, cos_two_pi_sub]; ring
  simp only [e, intervalIntegral.integral_neg] at h
  linarith

/-- **The order parameter of a rung's kernel is its contraction**: the mean of `e^{iθ}` is `shrink D`, a real number, with mean `1` for the
density itself. The synchrony of the phases is the contraction of the φ box. -/
theorem order_parameter {D : ℝ} (hD : 2 < D) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, poissonK (shrink D) θ = 1 ∧
      1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, cos θ * poissonK (shrink D) θ = shrink D ∧
      1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, sin θ * poissonK (shrink D) θ = 0 := by
  have h0 := shrink_pos hD.le
  have h1 : shrink D < 1 := by
    rw [shrink_eq hD.le, div_lt_one (sqrt_pos.2 (by linarith)), lt_sqrt zero_le_one]; linarith
  have hπ := pi_pos
  refine ⟨?_, ?_, by rw [integral_sin_poissonK, mul_zero]⟩
  · rw [integral_poissonK h0.le h1]; field_simp
  · rw [integral_cos_poissonK h0 h1]; field_simp

/-! ## 5. Kuramoto's equation, and the rungs as one orbit -/

/-- Kuramoto's velocity at the phase `θ`: `K` times the mean of `sin (φ − θ)` over the density. -/
def drift (K : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ := K * (1 / (2 * π) * ∫ φ in (0 : ℝ)..2 * π, sin (φ - θ) * ρ φ)

/-- **Kuramoto's equation** for a density of identical phase oscillators: `∂ₜρ = −∂_θ(ρ v)`. -/
def Kuramoto (K : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ, ∃ d, HasDerivAt (fun x => ρ t x * drift K (ρ t) x) d θ ∧ HasDerivAt (fun s => ρ s θ) (-d) t

theorem drift_poissonK (K : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) : drift K (poissonK r) θ = -(K * r * sin θ) := by
  have hc := continuous_poissonK h0.le h1
  have e : ∀ φ, sin (φ - θ) * poissonK r φ = cos θ * (sin φ * poissonK r φ) - sin θ * (cos φ * poissonK r φ) := fun φ => by
    rw [sin_sub]; ring
  have i1 : IntervalIntegrable (fun φ => cos θ * (sin φ * poissonK r φ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_sin.mul hc)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ => sin θ * (cos φ * poissonK r φ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_cos.mul hc)).intervalIntegrable _ _
  have hπ := pi_pos
  unfold drift
  simp only [e]
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_poissonK, integral_cos_poissonK h0 h1]
  field_simp
  ring

/-- **Poisson's kernel stays Poisson's under Kuramoto's equation** (Ott and Antonsen's form, for identical oscillators): its radius obeys
`r' = (K/2) r (1 − r²)`. -/
theorem poissonK_kuramoto {K : ℝ} {r : ℝ → ℝ} (h0 : ∀ t, 0 < r t) (h1 : ∀ t, r t < 1)
    (hr : ∀ t, HasDerivAt r (K / 2 * (r t * (1 - r t ^ 2))) t) : Kuramoto K fun t => poissonK (r t) := by
  intro t θ
  set R := r t with hR
  have hq := denom_pos (h0 t).le (h1 t) θ
  rw [← hR] at hq
  have hQ : HasDerivAt (fun x => 1 - 2 * R * cos x + R ^ 2) (2 * R * sin θ) θ := by
    have h := (((hasDerivAt_cos θ).const_mul (2 * R)).const_sub 1).add_const (R ^ 2)
    exact h.congr_deriv (by ring)
  have hP : HasDerivAt (fun x => poissonK R x) (-((1 - R ^ 2) * (2 * R * sin θ)) / (1 - 2 * R * cos θ + R ^ 2) ^ 2) θ := by
    have h := (hasDerivAt_const θ (1 - R ^ 2)).div hQ hq.ne'
    exact h.congr_deriv (by ring)
  have hv : HasDerivAt (fun x => -(K * R * sin x)) (-(K * R * cos θ)) θ := ((hasDerivAt_sin θ).const_mul (K * R)).neg
  refine ⟨-((1 - R ^ 2) * (2 * R * sin θ)) / (1 - 2 * R * cos θ + R ^ 2) ^ 2 * -(K * R * sin θ) + poissonK R θ * -(K * R * cos θ), ?_, ?_⟩
  · have e : (fun x => poissonK (r t) x * drift K (poissonK (r t)) x) = fun x => poissonK R x * -(K * R * sin x) := by
      funext x; rw [drift_poissonK K (h0 t) (h1 t)]
    rw [e]; exact hP.mul hv
  · have hn : HasDerivAt (fun s => 1 - r s ^ 2) (-(2 * R * (K / 2 * (R * (1 - R ^ 2))))) t := by
      have h := ((hr t).pow 2).const_sub 1
      exact h.congr_deriv (by rw [← hR]; push_cast; ring)
    have hd : HasDerivAt (fun s => 1 - 2 * r s * cos θ + r s ^ 2)
        (-(2 * (K / 2 * (R * (1 - R ^ 2))) * cos θ) + 2 * R * (K / 2 * (R * (1 - R ^ 2)))) t := by
      have h := ((((hr t).const_mul 2).mul_const (cos θ)).const_sub 1).add ((hr t).pow 2)
      exact h.congr_deriv (by rw [← hR]; push_cast; ring)
    have h := hn.div hd (by rw [← hR]; exact hq.ne')
    refine h.congr_deriv ?_
    simp only [← hR]
    unfold poissonK
    have hs := sin_sq_add_cos_sq θ
    have hs' : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith
    field_simp
    ring_nf
    rw [hs']
    ring

/-- The rung on the orbit through the rung `D₀`, after the time `t`. -/
def rungAt (K D₀ t : ℝ) : ℝ := 2 + (D₀ - 2) * exp (-(K * t))

theorem rungAt_zero (K D₀ : ℝ) : rungAt K D₀ 0 = D₀ := by simp [rungAt]

theorem two_lt_rungAt (K : ℝ) {D₀ : ℝ} (h : 2 < D₀) (t : ℝ) : 2 < rungAt K D₀ t := by
  have : 0 < (D₀ - 2) * exp (-(K * t)) := mul_pos (by linarith) (exp_pos _)
  unfold rungAt; linarith

/-- **The kernels of the rungs move by Kuramoto's equation**, with the distance of the rung from the extremal hole decaying as `e^{−Kt}`. -/
theorem orbit_kuramoto (K : ℝ) {D₀ : ℝ} (h : 2 < D₀) : Kuramoto K fun t => poissonK (shrink (rungAt K D₀ t)) := by
  have hD := two_lt_rungAt K h
  refine poissonK_kuramoto (fun t => shrink_pos (hD t).le) (fun t => ?_) fun t => ?_
  · rw [shrink_eq (hD t).le, div_lt_one (sqrt_pos.2 (by linarith [hD t])), lt_sqrt zero_le_one]; linarith [hD t]
  · have hx : 0 < rungAt K D₀ t - 1 := by linarith [hD t]
    have hs := sqrt_pos.2 hx
    have hsq := sq_sqrt hx.le
    have h1 : HasDerivAt (fun s => rungAt K D₀ s - 1) (-(K * (rungAt K D₀ t - 2))) t := by
      have he : HasDerivAt (fun s => exp (-(K * s))) (exp (-(K * t)) * -(K * 1)) t := (((hasDerivAt_id t).const_mul K).neg).exp
      have h := ((he.const_mul (D₀ - 2)).const_add 2).sub_const 1
      exact h.congr_deriv (by unfold rungAt; ring)
    have h2 := (h1.sqrt hx.ne').inv hs.ne'
    have e : (fun s => shrink (rungAt K D₀ s)) = (fun s => √(rungAt K D₀ s - 1))⁻¹ := by
      funext s; rw [shrink_eq (hD s).le, one_div]; rfl
    rw [e]
    refine h2.congr_deriv ?_
    rw [shrink_eq (hD t).le, one_div, inv_pow, hsq]
    field_simp
    ring

/-- **All the rungs above `2` are on one orbit**: from the rung `D₀` to the rung `D₁` in the time `log ((D₀ − 2)/(D₁ − 2))/K`. -/
theorem one_orbit {K D₀ D₁ : ℝ} (hK : K ≠ 0) (h0 : 2 < D₀) (h1 : 2 < D₁) : rungAt K D₀ (log ((D₀ - 2) / (D₁ - 2)) / K) = D₁ := by
  have a0 : 0 < D₀ - 2 := by linarith
  have a1 : 0 < D₁ - 2 := by linarith
  unfold rungAt
  rw [mul_div_cancel₀ _ hK, ← log_inv, exp_log (by positivity), inv_div, mul_div_cancel₀ _ a0.ne']
  ring

/-- **The orbit ends at the extremal hole**, with contraction `1` and all the phases together. -/
theorem orbit_extremal {K : ℝ} (hK : 0 < K) {D₀ : ℝ} (h : 2 < D₀) :
    Tendsto (rungAt K D₀) atTop (𝓝 2) ∧ Tendsto (fun t => shrink (rungAt K D₀ t)) atTop (𝓝 1) := by
  have h1 : Tendsto (rungAt K D₀) atTop (𝓝 2) := by
    have he : Tendsto (fun t => exp (-(K * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hK)
    have h2 := (he.const_mul (D₀ - 2)).const_add 2
    rw [mul_zero, add_zero] at h2
    exact h2
  refine ⟨h1, ?_⟩
  have e : (fun t => shrink (rungAt K D₀ t)) = fun t => 1 / √(rungAt K D₀ t - 1) := by
    funext t; rw [shrink_eq (two_lt_rungAt K h t).le]
  rw [e]
  have h2 : Tendsto (fun t => √(rungAt K D₀ t - 1)) atTop (𝓝 1) := by
    have h := (continuous_sqrt.tendsto (2 - 1)).comp (h1.sub_const 1)
    rw [show √(2 - 1 : ℝ) = 1 by norm_num] at h
    exact h
  simpa using h2.inv₀ one_ne_zero

/-- **From the prime 3 the orbit meets the exact φ box** at the time `log (2/φ)`, before it reaches the prime 2 at the time `log 2`. -/
theorem orbit_golden :
    shrink (rungAt 1 (3 + 1) (log (2 / goldenRatio))) = goldenRatio⁻¹ ∧ rungAt 1 (3 + 1) (log 2) = 2 + 1 ∧
      log (2 / goldenRatio) < log 2 := by
  have hφ := goldenRatio_pos
  have hs := goldenRatio_sq
  refine ⟨?_, ?_, log_lt_log (by positivity) (div_lt_self two_pos one_lt_goldenRatio)⟩
  · have h := one_orbit (K := 1) (D₀ := 3 + 1) (D₁ := goldenRatio ^ 2 + 1) one_ne_zero (by norm_num) (by linarith [golden_sq_bounds.1])
    rw [show ((3 : ℝ) + 1 - 2) / (goldenRatio ^ 2 + 1 - 2) = 2 / goldenRatio by rw [hs]; congr 1 <;> ring, div_one] at h
    rw [h]
    exact (box_eq_iff (by linarith [golden_sq_bounds.1])).2 rfl
  · unfold rungAt
    rw [one_mul, ← log_inv, exp_log (by norm_num)]; norm_num

/-- **Deep in the layers of a prime one layer takes the time `log p`**, at coupling `1`: the clock step between a universe and its covers of
degree `p`. -/
theorem layer_time {p : ℝ} (hp : 1 < p) :
    Tendsto (fun k : ℕ => log ((p ^ (k + 1) + 1 - 2) / (p ^ k + 1 - 2))) atTop (𝓝 (log p)) := by
  have hp0 : 0 < p := by linarith
  have hi : Tendsto (fun k : ℕ => (p⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hp0).le (inv_lt_one_of_one_lt₀ hp)
  have h : Tendsto (fun k : ℕ => (p - (p⁻¹) ^ k) / (1 - (p⁻¹) ^ k)) atTop (𝓝 ((p - 0) / (1 - 0))) :=
    (tendsto_const_nhds.sub hi).div (tendsto_const_nhds.sub hi) (by norm_num)
  rw [sub_zero, sub_zero, div_one] at h
  refine ((continuousAt_log hp0.ne').tendsto.comp h).congr fun k => ?_
  have hk : p ^ k ≠ 0 := (pow_pos hp0 k).ne'
  show log _ = log _
  congr 1
  beta_reduce
  rw [inv_pow, show p - (p ^ k)⁻¹ = (p ^ (k + 1) + 1 - 2) / p ^ k by rw [pow_succ]; field_simp; ring,
    show 1 - (p ^ k)⁻¹ = (p ^ k + 1 - 2) / p ^ k by field_simp; ring, div_div_div_cancel_right₀ hk]

/-- **The layer of a prime.** For a prime `p` with hole of horizons `½` and `p/2`:
its contraction `1/√p` is the order parameter of its kernel; it is inside the φ box exactly when `p ≠ 2`; its kernel lies on the Kuramoto orbit
through any other prime's; and its deep layers are `log p` apart in the time of that orbit. -/
theorem prime_layer {p : ℕ} (hp : p.Prime) :
    (kerrRm (rungMass ((p : ℝ) + 1)) (rungSpin ((p : ℝ) + 1)) = 1 / 2 ∧ kerrRp (rungMass ((p : ℝ) + 1)) (rungSpin ((p : ℝ) + 1)) = p / 2) ∧
      shrink ((p : ℝ) + 1) = 1 / √p ∧
      1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, cos θ * poissonK (shrink ((p : ℝ) + 1)) θ = shrink ((p : ℝ) + 1) ∧
      (shrink ((p : ℝ) + 1) ≤ goldenRatio⁻¹ ↔ p ≠ 2) ∧
      (Kuramoto 1 (fun t => poissonK (shrink (rungAt 1 ((p : ℝ) + 1) t))) ∧
        ∀ q : ℕ, q.Prime → rungAt 1 ((p : ℝ) + 1) (log (((p : ℝ) + 1 - 2) / ((q : ℝ) + 1 - 2)) / 1) = (q : ℝ) + 1) ∧
      Tendsto (fun k : ℕ => log (((p : ℝ) ^ (k + 1) + 1 - 2) / ((p : ℝ) ^ k + 1 - 2))) atTop (𝓝 (log p)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hD : (2 : ℝ) < (p : ℝ) + 1 := by linarith
  refine ⟨?_, shrink_prime h1.le, (order_parameter hD).2.1, prime_box_iff hp, ⟨orbit_kuramoto 1 hD, fun q hq => ?_⟩, layer_time h1⟩
  · obtain ⟨a, b⟩ := rung_horizons hD.le
    exact ⟨a, by rw [b, add_sub_cancel_right]⟩
  · have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    exact one_orbit one_ne_zero hD (by linarith)

end RH.PrimeLayer
