import Vendor.Whole.Dec24.PrimeLayer.TwoClocks
import Vendor.Whole.Dec24.GravityLaw.CoverSum
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan
import Vendor.Whole.Dec24.GravityLaw.DeWittWave
import Vendor.Whole.Dec24.SpectralShtuka.SpectralLevels
import Theorems.Thm_RH_riemann_hypothesis

/-!
# Inside the light cone everything decays at the rate ½

Tom, 2026-12-24: "mayb ethe decay", "or the light cone stuff". The two are one statement.

**The rate ½ on the gravity side.** In area time `τ = log s`:
* the Big Bang waves decay as `e^{−τ/2}` (`wave_decay`, from `RH.GravityLaw.DeWittWave.wdw_time`);
* the synchrony of the rung at area time `τ` is `e^{−τ/2}` (`RH.PrimeLayer.shrink_area`), and so is the weight of a cover.

**The covers.** The sum of a wave over all the covers of degree `pᵏ` of a universe, which live `k log p` later, is `U_{k+1}(λ_p, p)` times the
wave (`RH.GravityLaw.HoleLattice.wave_coverSum`), with `U_{k+1} = Σ_{j ≤ k} αʲ β^{k−j}` in the two roots `α + β = λ`, `αβ = p`.

* `Rate a p`: in area time `τ = k log p` the covers grow no faster than `e^{(½ + ε)τ}`, for every `ε > 0` from some `k` on.
* **`cone_iff_rate`**: for real `λ` and `p > 1`, the covers grow at the rate at most `½` exactly when `λ² ≤ 4p`: inside the light cone, where
  both roots have modulus `√p` (`norm_roots`).
* `outside_rate`: outside it the larger root `R > √p` sets a rate `log R/log p > ½`, and the other `1 − ` that.
* **`cone_iff_balanced`**: so the decay `e^{−τ/2}` of a universe holds its summed covers to a growth slower than every exponential exactly
  inside the cone: the decay and the covers balance.
* `cone_iff_local_rh`, `cone_iff_no_horizon`: inside the light cone is where the local factor's zeros are on `Re s = ½`
  (`RH.SpectralShtuka.local_rh_iff_sq`), and where the black hole of `λ` has no two distinct real horizons.

**The boost of a zero** (Tom: "with a zero's boost (Re ρ − ½) log x"). `boost ρ x = (Re ρ − ½) log x`.
* `zero_term`: `‖x^ρ‖ = e^{τ/2 + boost}`, `τ = log x`: the term of `ρ` is the rate `½` and its boost; weighted by the decay it is `e^{boost}`.
* `balanced_iff_boost`: it balances the decay exactly when `Re ρ ≤ ½`. `rh_iff_boosts`: RH is that every nontrivial zero of `ζ` has boost
  zero. **`zeros_unboosted`**: from the tree's RH, every nontrivial zero's term has modulus exactly `√x`.
* `cone_iff_local_boost`: inside the light cone every zero of the local factor at `p` has boost zero at `x = p`. **`outside_boost`**: outside,
  the summed covers outrun the decay by `e^{k b}` after `k` layers, `b = (σ − ½) log p > 0` the boost of the larger root's exponent `σ`.

**For the waves.** `wave_cover_rate`: for an odd Hecke wave and a prime `p`, the summed covers of the universe at `p` balance the decay exactly when
`λ_p` is inside the cone. **`rp_iff_balanced`**: `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`, the open input of the folder, is the statement that for every
wave and every prime the covers of a universe never outgrow its own decay `e^{−τ/2}`.

`decay_cone` puts these together.

What is not here: a proof of `RamanujanPetersson`. The theorems turn it into the balance of the decay and the covers; they do not prove the balance.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset RH.LucasDiophantine RH.GravityLaw.HoleLattice

/-! ## 1. The two roots -/

/-- The sum over the covers of degree `pᵏ`, in the two roots. -/
def layerSum (α β : ℂ) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j)

/-- **Inside the cone both roots have modulus `√p`.** -/
theorem norm_roots {a p : ℝ} (hp : 0 < p) {α β : ℂ} (hs : α + β = a) (hm : α * β = p) (hc : a ^ 2 ≤ 4 * p) :
    ‖α‖ = √p ∧ ‖β‖ = √p := by
  have hq := sqrt_pos.2 hp
  have hq' : ((√p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hss : (√p : ℂ) * √p = p := by rw [← Complex.ofReal_mul, mul_self_sqrt hp.le]
  have h1 : α / √p + β / √p = ((a / √p : ℝ) : ℂ) := by rw [← add_div, hs]; push_cast; rfl
  have h2 : α / √p * (β / √p) = 1 := by
    rw [div_mul_div_comm, hm, hss, div_self (by exact_mod_cast hp.ne')]
  have h3 : (a / √p) ^ 2 ≤ 4 := by rw [div_pow, sq_sqrt hp.le, div_le_iff₀ hp]; linarith
  obtain ⟨n1, n2⟩ := RH.BilliardBound.norm_satake_of_sq_le h1 h2 h3
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, div_eq_one_iff_eq hq.ne'] at n1 n2
  exact ⟨n1, n2⟩

theorem norm_layerSum_le {a p : ℝ} (hp : 0 < p) {α β : ℂ} (hs : α + β = a) (hm : α * β = p) (hc : a ^ 2 ≤ 4 * p) (k : ℕ) :
    ‖layerSum α β k‖ ≤ (k + 1) * √p ^ k := by
  obtain ⟨n1, n2⟩ := norm_roots hp hs hm hc
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ j ∈ range (k + 1), ‖α ^ j * β ^ (k - j)‖ = √p ^ k := fun j hj => by
    rw [norm_mul, norm_pow, norm_pow, n1, n2, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
  push_cast; rfl

/-- **Outside the cone the roots are real, of one sign, and one exceeds `√p`.** -/
theorem outside_roots {a p : ℝ} (hp : 0 < p) (hc : 4 * p < a ^ 2) :
    ∃ x y : ℝ, (x : ℂ) + y = a ∧ (x : ℂ) * y = p ∧ √p < |x| ∧ 0 < x * y := by
  have hd : 0 < a ^ 2 - 4 * p := by linarith
  set d := √(a ^ 2 - 4 * p) with hdd
  have hd0 := sqrt_pos.2 hd
  have hdsq : d ^ 2 = a ^ 2 - 4 * p := sq_sqrt hd.le
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨(a + d) / 2, (a - d) / 2, by push_cast; ring, ?_, ?_, ?_⟩
    · have : (a + d) / 2 * ((a - d) / 2) = p := by linear_combination (-1 / 4 : ℝ) * hdsq
      exact_mod_cast this
    · rw [abs_of_pos (by linarith), lt_div_iff₀ two_pos]
      have hs := sqrt_pos.2 hp
      have h1 : (2 * √p) ^ 2 < (a + d) ^ 2 := by
        rw [mul_pow, sq_sqrt hp.le]; nlinarith
      nlinarith [sq_nonneg (2 * √p), sq_nonneg (a + d)]
    · nlinarith
  · refine ⟨(a - d) / 2, (a + d) / 2, by push_cast; ring, ?_, ?_, ?_⟩
    · have : (a - d) / 2 * ((a + d) / 2) = p := by linear_combination (-1 / 4 : ℝ) * hdsq
      exact_mod_cast this
    · rw [abs_of_neg (by linarith)]
      have hs := sqrt_pos.2 hp
      have h1 : (2 * √p) ^ 2 < (d - a) ^ 2 := by
        rw [mul_pow, sq_sqrt hp.le]; nlinarith [mul_pos (neg_pos.2 ha) hd0]
      have h2 : 2 * √p < d - a := (pow_lt_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h1
      linarith
    · nlinarith

/-- With two real roots of one sign the sum over the covers is at least the larger root to the `k`. -/
theorem layerSum_ge {x y : ℝ} (hxy : 0 < x * y) (k : ℕ) : |x| ^ k ≤ ‖layerSum x y k‖ := by
  have hsum : layerSum x y k = ((∑ j ∈ range (k + 1), x ^ j * y ^ (k - j) : ℝ) : ℂ) := by
    unfold layerSum; push_cast; rfl
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hxy) with hx | hx
  · have hy : y < 0 := by nlinarith
    have e : ∑ j ∈ range (k + 1), x ^ j * y ^ (k - j) = (-1) ^ k * ∑ j ∈ range (k + 1), (-x) ^ j * (-y) ^ (k - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have e1 : (-x) ^ j * (-y) ^ (k - j) = (-1) ^ k * (x ^ j * y ^ (k - j)) := by
        rw [neg_pow x, neg_pow y, show (-1 : ℝ) ^ k = (-1) ^ j * (-1) ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk]]
        ring
      rw [e1, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
    have hpos : ∀ j ∈ range (k + 1), 0 ≤ (-x) ^ j * (-y) ^ (k - j) := fun j _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (sum_nonneg hpos), abs_of_neg hx]
    have := single_le_sum hpos (self_mem_range_succ k)
    simpa using this
  · have hy : 0 < y := by nlinarith
    have hpos : ∀ j ∈ range (k + 1), 0 ≤ x ^ j * y ^ (k - j) := fun j _ =>
      mul_nonneg (pow_nonneg hx.le _) (pow_nonneg hy.le _)
    rw [abs_of_nonneg (sum_nonneg hpos), abs_of_pos hx]
    have := single_le_sum hpos (self_mem_range_succ k)
    simpa using this

/-! ## 2. The rate ½ -/

/-- **The covers grow at the rate at most `½` in area time**: `‖U_{k+1}‖ ≤ p^{k(½ + ε)} = e^{(½ + ε) τ}`, `τ = k log p`, for every `ε > 0`
from some `k` on. -/
def Rate (α β : ℂ) (p : ℝ) : Prop := ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ‖layerSum α β k‖ ≤ p ^ ((k : ℝ) * (1 / 2 + ε))

theorem eventually_le_pow {r : ℝ} (hr : 1 < r) : ∃ K : ℕ, ∀ k ≥ K, (k : ℝ) + 1 ≤ r ^ k := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have h := (h1.add h0).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < 1 by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine ⟨K, fun k hk => ?_⟩
  have h2 := hK k hk
  have hpos : 0 < r ^ k := pow_pos (by linarith) k
  simp only [pow_one, pow_zero] at h2
  rw [← add_div, div_lt_one hpos] at h2
  exact h2.le

/-- **Inside the light cone the covers grow at the rate `½`; outside they do not.** -/
theorem cone_iff_rate {a p : ℝ} (hp : 1 < p) {α β : ℂ} (hs : α + β = a) (hm : α * β = p) : a ^ 2 ≤ 4 * p ↔ Rate α β p := by
  have hp0 : 0 < p := by linarith
  have hl := log_pos hp
  constructor
  · intro hc ε hε
    obtain ⟨K, hK⟩ := eventually_le_pow (one_lt_rpow hp hε)
    refine ⟨K, fun k hk => (norm_layerSum_le hp0 hs hm hc k).trans ?_⟩
    have e : p ^ ((k : ℝ) * (1 / 2 + ε)) = (p ^ ε) ^ k * √p ^ k := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hp0.le, ← rpow_mul hp0.le, ← rpow_add hp0]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (hK k hk) (pow_nonneg (sqrt_nonneg _) _)
  · intro hR
    by_contra hc
    obtain ⟨x, y, hxs, hxm, hx, hxy⟩ := outside_roots hp0 (lt_of_not_ge hc)
    have hsame : layerSum α β = layerSum x y := by
      funext k
      unfold layerSum
      rw [← lucasU_eq_sum_of_roots hs hm, ← lucasU_eq_sum_of_roots hxs hxm]
    set R := |x| with hRdef
    have hR0 : 0 < R := (sqrt_pos.2 hp0).trans hx
    have hlR : log (√p) < log R := log_lt_log (sqrt_pos.2 hp0) hx
    set ε := (log R - log √p) / (2 * log p) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨K, hK⟩ := hR ε hε0
    have h1 := hK (K + 1) (by omega)
    rw [hsame] at h1
    have h2 := (layerSum_ge hxy (K + 1)).trans h1
    have hsq : log √p = log p / 2 := log_sqrt hp0.le
    have key : log p * (1 / 2 + ε) = log p / 4 + log R / 2 := by rw [hε, hsq]; field_simp; ring
    have hlt : log p * (1 / 2 + ε) < log R := by rw [key]; rw [hsq] at hlR; linarith
    have h3 : p ^ (((K + 1 : ℕ) : ℝ) * (1 / 2 + ε)) < R ^ (K + 1) := by
      rw [← rpow_natCast R, rpow_def_of_pos hp0, rpow_def_of_pos hR0, exp_lt_exp]
      have hk : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      calc log p * (((K + 1 : ℕ) : ℝ) * (1 / 2 + ε)) = ((K + 1 : ℕ) : ℝ) * (log p * (1 / 2 + ε)) := by ring
        _ < ((K + 1 : ℕ) : ℝ) * log R := mul_lt_mul_of_pos_left hlt hk
        _ = log R * ((K + 1 : ℕ) : ℝ) := by ring
    linarith

/-- **Outside the cone the rate splits**: the larger root `R > √p` sets the rate `log R/log p > ½`, the other root the rate `1 − log R/log p`. -/
theorem outside_rate {a p : ℝ} (hp : 1 < p) (hc : 4 * p < a ^ 2) :
    ∃ x y : ℝ, (x : ℂ) + y = a ∧ (x : ℂ) * y = p ∧ 1 / 2 < log |x| / log p ∧ log |y| / log p = 1 - log |x| / log p ∧
      ∀ k, |x| ^ k ≤ ‖layerSum x y k‖ := by
  have hp0 : 0 < p := by linarith
  have hl := log_pos hp
  obtain ⟨x, y, hxs, hxm, hx, hxy⟩ := outside_roots hp0 hc
  have hxy' : x * y = p := by exact_mod_cast hxm
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hxy
  refine ⟨x, y, hxs, hxm, ?_, ?_, layerSum_ge hxy⟩
  · rw [lt_div_iff₀ hl]
    have := log_lt_log (sqrt_pos.2 hp0) hx
    rw [log_sqrt hp0.le] at this
    linarith
  · have h : log |x| + log |y| = log p := by
      rw [← log_mul (abs_ne_zero.2 hx0) (abs_ne_zero.2 hy0), ← abs_mul, hxy', abs_of_pos hp0]
    field_simp
    linarith

/-! ## 3. The decay and the covers -/

/-- **The decay and the covers balance exactly inside the cone**: weighted by the decay `e^{−τ/2} = p^{−k/2}` of a universe, the summed covers of
degree `pᵏ` grow slower than every exponential `e^{ετ}` exactly when `λ² ≤ 4p`. -/
theorem cone_iff_balanced {a p : ℝ} (hp : 1 < p) {α β : ℂ} (hs : α + β = a) (hm : α * β = p) :
    a ^ 2 ≤ 4 * p ↔
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log p) / 2)) * ‖layerSum α β k‖ ≤ exp (ε * (k * log p)) := by
  have hp0 : 0 < p := by linarith
  rw [cone_iff_rate hp hs hm]
  refine forall₂_congr fun ε _ => exists_congr fun K => forall₂_congr fun k _ => ?_
  rw [rpow_def_of_pos hp0, show log p * ((k : ℝ) * (1 / 2 + ε)) = (k * log p) / 2 + ε * (k * log p) by ring, exp_add, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)]

/-- Inside the cone is where the local factor's zeros are on `Re s = ½`. -/
theorem cone_iff_local_rh {a : ℝ} {p : ℕ} (hp : 1 < p) :
    a ^ 2 ≤ 4 * p ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → s.re = 1 / 2 :=
  (RH.SpectralShtuka.local_rh_iff_sq hp).symm

/-- Inside the cone the black hole of `λ` at `p` has no two distinct real horizons. -/
theorem cone_iff_no_horizon {a p : ℝ} (hp : 0 ≤ p) :
    a ^ 2 ≤ 4 * p ↔ ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta (a / 4) (√p / 2) r₁ = 0 ∧
      RH.HeckeHoles.kerrDelta (a / 4) (√p / 2) r₂ = 0 := by
  rw [RH.HeckeHoles.hole_two_horizons_iff hp, not_lt]

/-! ## 4. The boost of a zero -/

/-- **The boost of `ρ` at `x`**: `(Re ρ − ½) log x`, how far the term `x^ρ` runs ahead of the decay `½` in area time `τ = log x`. -/
def boost (ρ : ℂ) (x : ℝ) : ℝ := (ρ.re - 1 / 2) * log x

/-- **A zero's term is the rate `½` and its boost**: `‖x^ρ‖ = e^{τ/2 + boost}`, so weighted by the decay `e^{−τ/2}` it is `e^{boost}`. -/
theorem zero_term {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    ‖(x : ℂ) ^ ρ‖ = exp (log x / 2 + boost ρ x) ∧ exp (-(log x / 2)) * ‖(x : ℂ) ^ ρ‖ = exp (boost ρ x) := by
  have h : ‖(x : ℂ) ^ ρ‖ = exp (log x / 2 + boost ρ x) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, rpow_def_of_pos hx, boost]; ring_nf
  refine ⟨h, ?_⟩
  rw [h, ← exp_add]; ring_nf

/-- The boost vanishes exactly on the critical line, at every `x > 1`. -/
theorem boost_eq_zero_iff {x : ℝ} (hx : 1 < x) (ρ : ℂ) : boost ρ x = 0 ↔ ρ.re = 1 / 2 := by
  rw [boost, mul_eq_zero, sub_eq_zero, or_iff_left (log_pos hx).ne']

/-- **A term balances the decay, growing slower than every `x^ε`, exactly when its boost is not positive.** -/
theorem balanced_iff_boost (ρ : ℂ) : (∀ ε > 0, ∀ x > 1, exp (-(log x / 2)) * ‖(x : ℂ) ^ ρ‖ ≤ exp (ε * log x)) ↔ ρ.re ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hc
    have hε : 0 < (ρ.re - 1 / 2) / 2 := by linarith
    have h1 := h _ hε (exp 1) (one_lt_exp_iff.2 one_pos)
    rw [(zero_term (exp_pos 1) ρ).2, boost, log_exp, exp_le_exp] at h1
    linarith
  · intro hc ε hε x hx
    rw [(zero_term (by linarith) ρ).2, boost, exp_le_exp]
    nlinarith [log_pos hx]

/-- **RH is: every nontrivial zero of `ζ` has boost zero**, at every `x > 1`. -/
theorem rh_iff_boosts : RiemannHypothesis ↔
    ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 → ∀ x > 1, boost ρ x = 0 := by
  constructor
  · intro h ρ h0 ht h1 x hx
    exact (boost_eq_zero_iff hx ρ).2 (h ρ h0 ht h1)
  · intro h ρ h0 ht h1
    exact (boost_eq_zero_iff (one_lt_exp_iff.2 one_pos) ρ).1 (h ρ h0 ht h1 _ (one_lt_exp_iff.2 one_pos))

/-- **No zero of `ζ` is boosted**: from the tree's RH, every nontrivial zero's term `x^ρ` has modulus exactly `√x`, at every `x > 0`. -/
theorem zeros_unboosted (ρ : ℂ) (h0 : riemannZeta ρ = 0) (ht : ¬∃ n : ℕ, ρ = -2 * (n + 1)) (h1 : ρ ≠ 1) {x : ℝ} (hx : 0 < x) :
    boost ρ x = 0 ∧ ‖(x : ℂ) ^ ρ‖ = √x := by
  have hre := RH.riemann_hypothesis ρ h0 ht h1
  have hb : boost ρ x = 0 := by rw [boost, hre, sub_self, zero_mul]
  refine ⟨hb, ?_⟩
  rw [(zero_term hx ρ).1, hb, add_zero, sqrt_eq_rpow, rpow_def_of_pos hx]; ring_nf

/-- **Inside the light cone the local zeros are unboosted**: at a prime `p`, `λ² ≤ 4p` exactly when every zero `s` of the local factor
`1 − λ p^{−s} + p p^{−2s}` has boost zero at `x = p`. -/
theorem cone_iff_local_boost {a : ℝ} {p : ℕ} (hp : 1 < p) :
    a ^ 2 ≤ 4 * p ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → boost s p = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [cone_iff_local_rh hp]
  exact forall_congr' fun s => imp_congr_right fun _ => (boost_eq_zero_iff hp1 s).symm

/-- **Outside the cone the covers outgrow the decay by a boost per layer**: with the larger root `|x| = p^σ`, `σ > ½`, the summed covers of degree
`pᵏ`, weighted by `e^{−τ/2}`, `τ = k log p`, are at least `e^{k b}` with `b = (σ − ½) log p > 0`, the boost of `σ` at `p`. -/
theorem outside_boost {a p : ℝ} (hp : 1 < p) (hc : 4 * p < a ^ 2) :
    ∃ x y : ℝ, (x : ℂ) + y = a ∧ (x : ℂ) * y = p ∧ 0 < boost (log |x| / log p : ℝ) p ∧
      ∀ k : ℕ, exp (k * boost (log |x| / log p : ℝ) p) ≤ exp (-((k * log p) / 2)) * ‖layerSum x y k‖ := by
  have hp0 : 0 < p := by linarith
  have hl := log_pos hp
  obtain ⟨x, y, hxs, hxm, hσ, -, hge⟩ := outside_rate hp hc
  have hx0 : 0 < |x| := by
    by_contra h0
    have : |x| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
    rw [this, log_zero, zero_div] at hσ; linarith
  have hb : boost (log |x| / log p : ℝ) p = log |x| - log p / 2 := by
    rw [boost, Complex.ofReal_re]; field_simp
  refine ⟨x, y, hxs, hxm, by rw [hb]; rw [lt_div_iff₀ hl] at hσ; linarith, fun k => ?_⟩
  have e : exp (k * (log |x| - log p / 2)) = exp (-((k * log p) / 2)) * |x| ^ k := by
    rw [← rpow_natCast, rpow_def_of_pos hx0, ← exp_add]; congr 1; ring
  rw [hb, e]
  exact mul_le_mul_of_nonneg_left (hge k) (exp_pos _).le

/-! ## 5. The Big Bang waves -/

/-- **The waves decay at the rate `½` in area time**: at `s = e^τ` a Wheeler–DeWitt solution of a Hecke wave has modulus `e^{−τ/2} |ψ|`. -/
theorem wave_decay {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam) (τ x y : ℝ) (hy : 0 < y) :
    ‖RH.GravityLaw.DeWittWave.wdwWave ψ s₀ (RH.WallLattice.betaVec (exp τ) x y)‖ = exp (-(τ / 2)) * ‖ψ (x + y * Complex.I)‖ := by
  rw [(RH.GravityLaw.DeWittWave.wdw_time h).2.1 (exp τ) x y (exp_pos τ) hy, rpow_def_of_pos (exp_pos τ), log_exp]
  ring_nf

/-- **For a wave and a prime, the summed covers balance the decay exactly when `λ_p` is in the cone**: the sum of the wave over the covers of
degree `pᵏ`, weighted by `e^{−τ/2}`, `τ = k log p`, grows slower than every exponential exactly when `(Re λ_p)² ≤ 4p`. -/
theorem wave_cover_rate {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam) {p : ℕ} (hp : p.Prime) {z : ℂ}
    (hz : 0 < z.im) (hψ : ψ z ≠ 0) :
    (lam p).re ^ 2 ≤ 4 * p ↔
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log p) / 2)) * ‖coverSum p k ψ z‖ ≤ exp (ε * (k * log p)) * ‖ψ z‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨α, β, hs, hm⟩ := RH.SpectralShtuka.exists_satake_complex (lam p).re p
  have hl : ((lam p).re : ℂ) = lam p := Complex.ext rfl (by simp [h.lam_real hp])
  have hs' : α + β = lam p := by rw [hs, hl]
  have hm' : α * β = (p : ℂ) := by rw [hm]; push_cast; rfl
  have hn := norm_pos_iff.2 hψ
  rw [cone_iff_balanced hp1 hs hm]
  refine forall₂_congr fun ε _ => exists_congr fun K => forall₂_congr fun k _ => ?_
  rw [wave_coverSum_horizons h hp hs' hm' k hz, norm_mul, ← mul_assoc (exp (-((k * log p) / 2))), mul_le_mul_iff_left₀ hn]
  rfl

/-- **Ramanujan–Petersson for the Big Bang waves is the balance of the decay and the covers**: for every odd Hecke wave and every prime, the sum of
the wave over the covers of a universe never outgrows the universe's own decay `e^{−τ/2}` by an exponential. -/
theorem rp_iff_balanced : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s₀ : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s₀ lam → ∀ p : ℕ, p.Prime → ∀ z : ℂ, 0 < z.im → ψ z ≠ 0 →
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log p) / 2)) * ‖coverSum p k ψ z‖ ≤ exp (ε * (k * log p)) * ‖ψ z‖ := by
  constructor
  · intro hRP ψ s₀ lam h p hp z hz hψ
    exact (wave_cover_rate h hp hz hψ).1 (hRP ψ s₀ lam h p hp)
  · intro hB ψ s₀ lam h p hp
    obtain ⟨q, hq, hne⟩ := h.ne
    have hz : 0 < ((q.1 : ℂ) + q.2 * Complex.I).im := by simpa using hq.2.2.1
    exact (wave_cover_rate h hp hz hne).2 (hB ψ s₀ lam h p hp _ hz hne)

/-- **The light cone and the rate ½.** For real `λ` and a prime `p`, with `α + β = λ`, `αβ = p`: inside the light cone, `λ² ≤ 4p`, is where the
roots have modulus `√p`, the summed covers grow at the rate `½` in area time, which the decay `e^{−τ/2}` of a universe balances, the local factor's
zeros are on `Re s = ½`, and the black hole of `λ` has no two distinct real horizons; and the waves decay at that rate. -/
theorem decay_cone {a : ℝ} {p : ℕ} (hp : p.Prime) {α β : ℂ} (hs : α + β = a) (hm : α * β = p) :
    (a ^ 2 ≤ 4 * p ↔ Rate α β p) ∧
      (a ^ 2 ≤ 4 * p ↔ ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, exp (-((k * log p) / 2)) * ‖layerSum α β k‖ ≤ exp (ε * (k * log p))) ∧
      (a ^ 2 ≤ 4 * p ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → s.re = 1 / 2) ∧
      (a ^ 2 ≤ 4 * p ↔ ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta (a / 4) (√(p : ℝ) / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta (a / 4) (√(p : ℝ) / 2) r₂ = 0) ∧
      (a ^ 2 ≤ 4 * p ↔ ∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → boost s p = 0) ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 → ∀ x > 0, boost ρ x = 0) ∧
      (∀ τ : ℝ, 0 ≤ τ → shrink (exp τ + 1) = exp (-(τ / 2))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨cone_iff_rate hp1 hs hm, cone_iff_balanced hp1 hs hm, cone_iff_local_rh hp.one_lt, cone_iff_no_horizon (by positivity),
    cone_iff_local_boost hp.one_lt, fun ρ h0 ht h1 x hx => (zeros_unboosted ρ h0 ht h1 hx).1, fun τ hτ => shrink_area hτ⟩

end RH.PrimeLayer
