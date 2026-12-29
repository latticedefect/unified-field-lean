import Vendor.Whole.Dec28.DensityFabric.DoublingDefect
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# The densities' defect is the Yang–Mills box defect

Tom, 2026-12-28: "tie the defect to the Yang–Mills box defect".

The tree's Yang–Mills criterion (`RH.OneBox`, Seth Schultz's statement for `SU(2)`) is one number on one box:
`boxDefect N β L₀ = 1 − Z(2L₀, 2L₀, 2L₀, 2L₀)/Z(L₀, 2L₀, 2L₀, 2L₀)²`, and `boxDefect < 1/80` gives the gap at every larger volume
(`uniformGap_of_box`), with the rate `−log(80u)/L₀` (`transfer_hasRatio_of_box`). It runs on any `RH.OneBox.Box Z`, a positive
function of four periods, symmetric, and a sum of powers in each (`Spectral`). The densities' defect of `DoublingDefect.lean` is the
same functional, `1 − Z(2t)/Z(t)² = 1 − e^{−(2 log Z(t) − log Z(2t))}`, for the Bose mode of a prime and for the primon gas.

* **`boxDefect_eq_exp`**: the Yang–Mills box defect is `1 − e^{−D}`, `D = 2 log Z(L₀, 2L₀, 2L₀, 2L₀) − log Z(2L₀, …)`, the
  doubling defect of the slice's transfer spectrum at the period `L₀`.
* **`boseBox_defect`**, **`boseBox_defect_tanh`**: for one prime's Bose mode at the period `t`, the box defect is
  `2p^{−t}/(1 + p^{−t})`; at `t = 2σ` it is `1 − tanh(σ log p) = 1 − 1/purity`: the box defect of the density at `σ`.
* **`spectral_bose`**: the mode is `RH.OneBox.Spectral` in the tree's sense, at every time step `h > 0`.
* **`bose_smallBox_iff`**: the mode passes the one-box test `< 1/80` exactly when `p^{2σ} > 159`.
* **`bose_box_rate_tendsto`**: the one-box rate `−log(80u)/t` of the mode tends to its gap `log p` as the period grows: the
  criterion is sharp on the primes.
* **`box_primonBox`**: `primonBox s t a b c = ζ(s·tabc)` (`1` on an empty box) is an `RH.OneBox.Box` for `s > 1`, so the one-box
  theorems run on it (`primonBox_purity_cube`, from `Box.purity_cube`).
* **`primonBox_purity`**, **`hasProd_tanh`**, **`primonBox_defect_prod`**: the box purity of the primon box at the side `L₀` is
  `ζ(4σ)/ζ(2σ)² = e^{−Σ_p log coth(σ log p)} = ∏_p tanh(σ log p)` with `σ = 4sL₀⁴`: its box defect is `1 − ∏_p tanh(σ log p)`, the
  densities of all the primes at `σ`.

**What it teaches.** The box defect and the density defect are one functional of a partition function that is a sum of powers:
`1 − Z(2t)/Z(t)²`, the weight off a pure state when the period is doubled. For one prime the transfer operator is `p^{−N}`, the period
is `2σ`, the gap is `log p`, and the box defect is `1 − tanh(σ log p)`: small when `σ log p` is large, `1` at the line `σ = 0`. The
one-box test asks `p^{2σ} > 159`, and the rate it returns tends to the true gap `log p`. For all the primes the box defect is
`1 − ∏_p tanh(σ log p)`, and `σ` is the volume of the box times `s`. In Yang–Mills the same number on one box decides the gap; here
it is computed exactly, and the gap it certifies is `log p` for one prime and `log 2` for the gas.

**What is not trivial and what is.** `boxDefect_eq_exp` is `exp ∘ log`; the Bose formulas are algebra after `purity_eq`; the rate is
a limit of elementary functions. `box_primonBox` checks the four axioms of the tree's `Box` for the primon gas, so that
`Box.purity_cube` applies with nothing to translate; `primonBox_defect_prod` is Euler's product through `totalDefect_eq_doubling`.
The primon box is not Yang–Mills: its energies `s·abc·log n` grow with the slice, so its gap grows with the volume. What is shared
is the functional and the criterion, not the theory.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology RH.DensityFunctional

/-! ## 1. The Yang–Mills box defect is a doubling defect -/

theorem exp_two_log {A : ℝ} (hA : 0 < A) : Real.exp (2 * Real.log A) = A ^ 2 := by
  rw [show (2 : ℝ) * Real.log A = Real.log (A ^ 2) by rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hA 2)]

/-- **The Yang–Mills box defect is `1 − e^{−D}`**, `D` the doubling defect of the slice `(2L₀)³` at the period `L₀`. -/
theorem boxDefect_eq_exp (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (L₀ : ℕ) :
    RH.OneBox.boxDefect N β L₀ = 1 - Real.exp (-(2 * Real.log (RH.OneBox.boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) -
      Real.log (RH.OneBox.boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)))) := by
  have hA := (RH.OneBox.box_boxZ N hβ).pos L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have hB := (RH.OneBox.box_boxZ N hβ).pos (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)
  unfold RH.OneBox.boxDefect
  rw [neg_sub, Real.exp_sub, Real.exp_log hB, exp_two_log hA]

/-! ## 2. One prime: the Bose mode in a box -/

theorem bose_period {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    RH.DensityFabric.boseZ p (2 * t) / RH.DensityFabric.boseZ p t ^ 2 =
      (1 - (p : ℝ) ^ (-t)) / (1 + (p : ℝ) ^ (-t)) := by
  obtain ⟨h0, h1⟩ := radius_mem hp ht
  have h2 : (p : ℝ) ^ (-(2 * t)) = ((p : ℝ) ^ (-t)) ^ 2 := (sq_rpow_neg ⟨p, hp⟩ t).symm
  unfold boseZ
  rw [h2]
  have hn : (1 : ℝ) - (p : ℝ) ^ (-t) ≠ 0 := by linarith
  have hn2 : (1 : ℝ) - ((p : ℝ) ^ (-t)) ^ 2 ≠ 0 := by nlinarith
  have hp1 : (1 : ℝ) + (p : ℝ) ^ (-t) ≠ 0 := by linarith
  field_simp
  ring

/-- **The box defect of one prime's Bose mode** at the period `t`: `2p^{−t}/(1 + p^{−t})`. -/
theorem boseBox_defect {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    1 - boseZ p (2 * t) / boseZ p t ^ 2 = 2 * (p : ℝ) ^ (-t) / (1 + (p : ℝ) ^ (-t)) := by
  obtain ⟨h0, _⟩ := radius_mem hp ht
  rw [bose_period hp ht]
  have hp1 : (1 : ℝ) + (p : ℝ) ^ (-t) ≠ 0 := by linarith
  field_simp
  ring

/-- **At the period `2σ` the box defect is `1 − tanh(σ log p) = 1 − 1/purity`**: the box defect of the density at `σ`. -/
theorem boseBox_defect_tanh (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    1 - boseZ p (2 * (2 * σ)) / boseZ p (2 * σ) ^ 2 = 1 - Real.tanh (σ * Real.log p) ∧
      1 - boseZ p (2 * (2 * σ)) / boseZ p (2 * σ) ^ 2 = 1 - (purity lam σ p)⁻¹ := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have h2 : (p : ℝ) ^ (-(2 * σ)) = ((p : ℝ) ^ (-σ)) ^ 2 := (sq_rpow_neg ⟨p, hp⟩ σ).symm
  have hpur : (purity lam σ p)⁻¹ = (1 - (p : ℝ) ^ (-(2 * σ))) / (1 + (p : ℝ) ^ (-(2 * σ))) := by
    rw [purity_eq lam hp hσ, h2, inv_div]
  have htanh : Real.tanh (σ * Real.log p) = (purity lam σ p)⁻¹ := by
    rw [purity_eq_coth lam hp hσ, inv_div, Real.tanh_eq_sinh_div_cosh]
  rw [bose_period hp (by linarith), ← hpur, htanh]
  exact ⟨rfl, rfl⟩

/-- **The mode is a sum of powers in the tree's sense**: `RH.OneBox.Spectral (n ↦ Z_p(n h))`, eigenvalues `p^{−kh}`. -/
theorem spectral_bose {p : ℕ} (hp : p.Prime) {h : ℝ} (hh : 0 < h) :
    RH.OneBox.Spectral fun n : ℕ => boseZ p (n * h) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hh
  refine ⟨ℕ, fun k => ((p : ℝ) ^ (-h)) ^ k, fun k => pow_nonneg h0.le k, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨q0, q1⟩ := radius_mem hp (mul_pos hn0 hh)
  have e : ∀ k : ℕ, (((p : ℝ) ^ (-h)) ^ k) ^ n = ((p : ℝ) ^ (-(n * h))) ^ k := by
    intro k
    rw [← pow_mul, mul_comm k n, pow_mul]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  simp only [e]
  exact hasSum_geometric_of_lt_one q0.le q1

/-- **The one-box test on one prime**: the box defect at the period `2σ` is below `1/80` exactly when `p^{2σ} > 159`. -/
theorem bose_smallBox_iff {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    1 - boseZ p (2 * (2 * σ)) / boseZ p (2 * σ) ^ 2 < 1 / 80 ↔ 159 < (p : ℝ) ^ (2 * σ) := by
  have ht : 0 < 2 * σ := by linarith
  obtain ⟨h0, _⟩ := radius_mem hp ht
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : (p : ℝ) ^ (-(2 * σ)) = ((p : ℝ) ^ (2 * σ))⁻¹ := Real.rpow_neg hp0.le _
  have hP : 0 < (p : ℝ) ^ (2 * σ) := Real.rpow_pos_of_pos hp0 _
  rw [boseBox_defect hp ht, hq, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra hc
    replace hc := not_lt.mp hc
    have : 159 * ((p : ℝ) ^ (2 * σ))⁻¹ ≥ 1 := by
      rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ hP]; linarith
    nlinarith
  · intro h
    have : 159 * ((p : ℝ) ^ (2 * σ))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hP]; linarith
    nlinarith

/-- **The one-box rate tends to the gap `log p`**: `−log(80u(t))/t → log p`, `u(t)` the mode's box defect at the period `t`. -/
theorem bose_box_rate_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun t : ℝ => -Real.log (80 * (1 - boseZ p (2 * t) / boseZ p t ^ 2)) / t) atTop (𝓝 (Real.log p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hq : ∀ t : ℝ, (p : ℝ) ^ (-t) = Real.exp (-(t * Real.log p)) := fun t => by
    rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hqt : Tendsto (fun t : ℝ => (p : ℝ) ^ (-t)) atTop (𝓝 0) := by
    simp only [hq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hlp)
  have hnum : Tendsto (fun t : ℝ => Real.log (1 + (p : ℝ) ^ (-t)) - Real.log 160) atTop (𝓝 (Real.log 1 - Real.log 160)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add hqt)
    rw [add_zero] at this
    exact (this.log one_ne_zero).sub tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ => Real.log p + (Real.log (1 + (p : ℝ) ^ (-t)) - Real.log 160) / t) atTop
      (𝓝 (Real.log p + 0)) :=
    tendsto_const_nhds.add (hnum.div_atTop tendsto_id)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨h0, _⟩ := radius_mem hp ht
  rw [boseBox_defect hp ht]
  have hq' : Real.log ((p : ℝ) ^ (-t)) = -(t * Real.log p) := by rw [hq, Real.log_exp]
  rw [show 80 * (2 * (p : ℝ) ^ (-t) / (1 + (p : ℝ) ^ (-t))) = 160 * (p : ℝ) ^ (-t) / (1 + (p : ℝ) ^ (-t)) by ring,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) h0.ne', hq']
  field_simp
  ring

/-! ## 3. All the primes: the primon gas in a box -/

/-- **The primon box**: `ζ(s · tabc)`, the primon gas at an inverse temperature `s` times the volume; `1` on an empty box. -/
def primonBox (s : ℝ) (t a b c : ℕ) : ℝ := if t * a * b * c = 0 then 1 else primonZ (s * ((t * a * b * c : ℕ) : ℝ))

theorem primonBox_congr (s : ℝ) {t a b c t' a' b' c' : ℕ} (h : t * a * b * c = t' * a' * b' * c') :
    primonBox s t a b c = primonBox s t' a' b' c' := by
  unfold primonBox; rw [h]

/-- **The primon box satisfies the tree's four box axioms**, for `s > 1`. -/
theorem box_primonBox {s : ℝ} (hs : 1 < s) : RH.OneBox.Box (primonBox s) where
  pos t a b c := by
    unfold primonBox
    split_ifs with h
    · exact one_pos
    · have hV : (1 : ℝ) ≤ ((t * a * b * c : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact primonZ_pos (by nlinarith)
  spec a b c := by
    by_cases habc : a * b * c = 0
    · refine ⟨Unit, fun _ => 1, fun _ => zero_le_one, fun n _ => ?_⟩
      have h0 : n * a * b * c = 0 := by
        rw [show n * a * b * c = n * (a * b * c) by ring, habc, mul_zero]
      simp only [primonBox, h0, if_true, one_pow]
      simp
    · refine ⟨ℕ, fun k => 1 / (k : ℝ) ^ (s * ((a * b * c : ℕ) : ℝ)), fun k => by positivity, fun n hn => ?_⟩
      have hn0 : n * a * b * c ≠ 0 := by
        rw [show n * a * b * c = n * (a * b * c) by ring]
        exact mul_ne_zero (by omega) habc
      have hV : (1 : ℝ) ≤ ((a * b * c : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr habc
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have e : ∀ k : ℕ, (1 / (k : ℝ) ^ (s * ((a * b * c : ℕ) : ℝ))) ^ n =
          1 / (k : ℝ) ^ (s * ((n * a * b * c : ℕ) : ℝ)) := by
        intro k
        rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; push_cast; ring
      simp only [e, primonBox, hn0, if_false]
      have hgt : 1 < s * ((n * a * b * c : ℕ) : ℝ) := by
        have : ((n * a * b * c : ℕ) : ℝ) = (n : ℝ) * ((a * b * c : ℕ) : ℝ) := by push_cast; ring
        rw [this]; nlinarith
      exact (Real.summable_one_div_nat_rpow.mpr hgt).hasSum
  swap₁ t a b c := primonBox_congr s (by ring)
  swap₂ t a b c := primonBox_congr s (by ring)
  swap₃ t a b c := primonBox_congr s (by ring)

/-- **The box purity of the primon box at the side `L₀` is `e^{−Σ_p log coth(σ log p)}`**, `σ = 4sL₀⁴`. -/
theorem primonBox_purity (lam : ℕ → ℂ) {s : ℝ} (hs : 1 < s) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) :
    primonBox s (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / primonBox s L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 =
      Real.exp (-totalDefect lam (4 * s * (L₀ : ℝ) ^ 4)) := by
  have hL : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have hσ : 1 / 2 < 4 * s * (L₀ : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ hL
    nlinarith
  have h1 : 2 * L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀) ≠ 0 := by positivity
  have h2 : L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀) ≠ 0 := by positivity
  have hZ2 := primonZ_pos (by linarith : 1 < 2 * (4 * s * (L₀ : ℝ) ^ 4))
  unfold primonBox
  rw [if_neg h1, if_neg h2]
  have e1 : s * ((2 * L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀) : ℕ) : ℝ) = 2 * (2 * (4 * s * (L₀ : ℝ) ^ 4)) := by
    push_cast; ring
  have e2 : s * ((L₀ * (2 * L₀) * (2 * L₀) * (2 * L₀) : ℕ) : ℝ) = 2 * (4 * s * (L₀ : ℝ) ^ 4) := by
    push_cast; ring
  rw [e1, e2, totalDefect_eq_doubling lam hσ, neg_sub, Real.exp_sub, Real.exp_log (primonZ_pos (by linarith)),
    exp_two_log hZ2]

/-- **The defects multiply as `∏_p tanh(σ log p) = e^{−Σ_p log coth(σ log p)}`**, for `σ > ½`. -/
theorem hasProd_tanh (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasProd (fun p : Nat.Primes => Real.tanh (σ * Real.log (p : ℕ))) (Real.exp (-totalDefect lam σ)) := by
  have hσ0 : 0 < σ := by linarith
  have h := ((summable_log_purity lam hσ).hasSum.neg).rexp
  refine h.congr_fun fun p => ?_
  have hpos : 0 < purity lam σ p := by linarith [one_le_purity lam p.2 hσ0]
  simp only [Function.comp_apply]
  rw [Real.exp_neg, Real.exp_log hpos, purity_eq_coth lam p.2 hσ0, inv_div, Real.tanh_eq_sinh_div_cosh]

/-- **The box defect of the primon box is `1 − ∏_p tanh(σ log p)`**, `σ = 4sL₀⁴`: the densities of all the primes at `σ`. -/
theorem primonBox_defect_prod (lam : ℕ → ℂ) {s : ℝ} (hs : 1 < s) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) :
    HasProd (fun p : Nat.Primes => Real.tanh (4 * s * (L₀ : ℝ) ^ 4 * Real.log (p : ℕ)))
      (1 - (1 - primonBox s (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / primonBox s L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2)) := by
  have hL : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have hσ : 1 / 2 < 4 * s * (L₀ : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ hL
    nlinarith
  rw [sub_sub_cancel, primonBox_purity lam hs hL₀]
  exact hasProd_tanh lam hσ

/-- **The one-box theorem runs on the primon box**: `RH.OneBox.Box.purity_cube` with nothing to translate. -/
theorem primonBox_purity_cube {s : ℝ} (hs : 1 < s) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (h0 : 1 - u ≤ primonBox s (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / primonBox s L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2)
    {L : ℕ} (hL : 2 * L₀ ≤ L) :
    ∃ k : ℕ, 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) ≤
      primonBox s (2 * (2 ^ (k + 1) * L₀)) L L L / primonBox s (2 ^ (k + 1) * L₀) L L L ^ 2 :=
  (box_primonBox hs).purity_cube hL₀ hu0 hu h0 hL

end RH.DensityFabric
