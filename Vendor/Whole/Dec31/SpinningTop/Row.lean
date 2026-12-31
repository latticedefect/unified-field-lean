import Vendor.Whole.Dec31.SpinningTop.Joins
import Vendor.Whole.Dec31.SpinningTop.Universe
import Vendor.Whole.Dec25.PictureJoins.EpochCurve

/-!
# The closed universe's whole row of bounces, thrown with one racket

Tom, 2026-12-31: "Chase the bounces: Try the closed universe's whole row of bounces, not just one".

`Root.lean` gives every epoch of the closed universe a root `s₀ + s₁ + s₂ = 0` and shows that the row is Euclid's algorithm on it.

* **`epoch_is_flip`**: for every epoch and its growing wall, and any top `0 < p < q < r`, the bounce is a flip of that top whose growth rate is twice the product of the wall's two numbers. The same racket serves the whole row; only its speed changes.
* **`row_is_flips`**: for every start `P₀ ≥ Q₀ ≥ 0` and every `n` at which the row still goes on, the `n`th bounce is a flip of this racket with the growth rate `2 Pₙ Qₙ`; the rates fall strictly, and `∑ Qₙ² = P₀ Q₀`.
* `last_curve`: a row that ends goes out through `P = Q`, whose curve is `y² = x³ − x`, of rank `0`.

**Not here.** The exact solution between two bounces, which follows the row only in the limit at the singularity.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real

/-- **Every epoch's bounce is a flip of the racket.** Let `s` be the root of an epoch and `i` its growing wall, and take any top `0 < p < q < r`. There is a vacuum Bianchi II universe that goes from the epoch `s` to the epoch `flipAt i s` (its time
runs from the singularity, so the later velocity is the one of `s`), and it is a flip of that top whose growth rate is `2 sⱼ sₖ`. -/
theorem epoch_is_flip {s : Fin 3 → ℝ} (h : ∑ j, s j = 0) {i : Fin 3} (hi : vel s i < 0) {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) :
    ∃ (b : Fin 3 → ℝ → ℝ) (w : ℝ) (x y z : ℝ → ℝ), RH.GravityLaw.IsVacuum (RH.GravityLaw.BianchiTwo.gauged b) Set.univ ∧
      Tendsto (fun t k => deriv (b k) t) atTop (𝓝 fun k => vel s (Equiv.swap 0 i k)) ∧ Tendsto (fun t k => deriv (b k) t) atBot (𝓝 fun k => vel (flipAt i s) (Equiv.swap 0 i k)) ∧
      0 < w ∧ Motion p q r x y z ∧ Tendsto (fun t => (x t, y t, z t)) atBot (𝓝 (0, -w, 0)) ∧ Tendsto (fun t => (x t, y t, z t)) atTop (𝓝 (0, w, 0)) ∧
      sig p q r w = 2 * (s (i + 1) * s (i + 2)) ∧ ∃ κ > 0, ∀ t, deriv (b 0) t = -κ * y t := by
  obtain ⟨b, hb, hV, h1, h2⟩ := RH.GravityLaw.BianchiNine.bounce_is_bianchiTwo (vel_null h) hi
  rw [flip_is_sign i h] at h2
  obtain ⟨w, x, y, z, w0, hm, l1, l2, κ₁, κ₂, κ₃, -, k2, -, hs, he⟩ := bounce_is_flip hb hV hp hpq hqr
  refine ⟨b, w, x, y, z, hV, h1, h2, w0, hm, l1, l2, ?_, κ₂, k2, fun t => (he t).1⟩
  have a1 : Tendsto (fun t => deriv (b 0) t) atTop (𝓝 (vel s i)) := by simpa using (tendsto_pi_nhds.1 h1) 0
  have a2 : Tendsto y atTop (𝓝 w) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp l2
  have a3 := tendsto_nhds_unique (a1.congr fun t => (he t).1) (a2.const_mul (-κ₂))
  rw [hs, show κ₂ * w = -vel s i by rw [a3]; ring, vel, neg_neg]

/-- **The whole row is flips of one racket.** Take any top `0 < p < q < r` and any start `P₀ ≥ Q₀ ≥ 0`. At every step `n` with `Qₙ ≠ 0` there is a flip of that top with the growth rate `2 Pₙ Qₙ`, which is the bounce from the epoch `(Pₙ, Qₙ)`; the
next flip is strictly slower; and the squares `Qₙ²` that the flips take off add up to `P₀ Q₀`. -/
theorem row_is_flips {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) {s : ℝ × ℝ} (h : Ordered s) :
    HasSum (fun n => (euc^[n] s).2 ^ 2) (area s) ∧ ∀ n, (euc^[n] s).2 ≠ 0 →
      area (euc^[n + 1] s) < area (euc^[n] s) ∧
        ∃ (b : Fin 3 → ℝ → ℝ) (w : ℝ) (x y z : ℝ → ℝ), RH.GravityLaw.IsVacuum (RH.GravityLaw.BianchiTwo.gauged b) Set.univ ∧
          Tendsto (fun t k => deriv (b k) t) atTop (𝓝 (vel (root (euc^[n] s).1 (euc^[n] s).2))) ∧
          Tendsto (fun t k => deriv (b k) t) atBot (𝓝 (vel (flipAt 0 (root (euc^[n] s).1 (euc^[n] s).2)))) ∧
          0 < w ∧ Motion p q r x y z ∧ Tendsto (fun t => (x t, y t, z t)) atBot (𝓝 (0, -w, 0)) ∧ Tendsto (fun t => (x t, y t, z t)) atTop (𝓝 (0, w, 0)) ∧
          sig p q r w = 2 * area (euc^[n] s) ∧ ∃ κ > 0, ∀ t, deriv (b 0) t = -κ * y t := by
  refine ⟨(squares_fill h).1, fun n hn => ⟨rates_fall hn, ?_⟩⟩
  obtain ⟨h1, h2⟩ := row_ordered h n
  generalize euc^[n] s = t at hn h1 h2 ⊢
  have q0 : 0 < t.2 := lt_of_le_of_ne h1 hn.symm
  have p0 : 0 < t.1 := q0.trans_le h2
  have hi : vel (root t.1 t.2) 0 < 0 := by rw [vel_root]; show -(t.1 * t.2) < 0; linarith [mul_pos p0 q0]
  obtain ⟨b, w, x, y, z, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := epoch_is_flip (root_sum t.1 t.2) hi hp hpq hqr
  refine ⟨b, w, x, y, z, k1, by simpa using k2, by simpa using k3, k4, k5, k6, k7, k8, k9⟩

/-- The curve of that last epoch is `y² = x³ − x`, and it has rank `0`. -/
theorem last_curve : RH.FreyStitch.freyAB (1 : ℚ) 1 = RH.CongruentNumber.cn 1 ∧ Module.finrank ℤ (RH.CongruentNumber.cn 1).toAffine.Point = 0 :=
  ⟨RH.PictureJoins.schwarzschild_frey_eq_cn_one, RH.CongruentNumber.finrank_cn_one⟩

end RH.SpinningTop
