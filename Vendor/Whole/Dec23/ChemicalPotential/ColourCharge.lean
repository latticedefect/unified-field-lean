import Vendor.Whole.Dec23.CubeGlue.Colour
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas

/-!
# The chemical potential and the colour charge

Quarks in the colour group `SU(N)` of `RH.ColourGlue`, at a fugacity `z` for the quark number: `z = e^{μ/t}` is a real chemical potential,
`z = e^{iθ}` an imaginary one, and a quark enters by `z U`, an antiquark by `z⁻¹ U⁻¹`.

* `colour_twist`: averaged over `SU(N)`, every function of `z U` and `z⁻¹ U⁻¹` is unchanged by `z ↦ e^{2πi/N} z`: a step `2π/N` of the
  imaginary potential is an element of the centre. `quarkGas_period`: so the one-site quark gas has the period `2π/N` in `θ`.
* `word_charge`, `neutral_charge`: `a` quarks and `b` antiquarks carry `z^{a − b}`, the charge `Q = N₊ − N₋` of Hartnoll's gas, and their
  colour average is zero unless `N ∣ a − b`. `hadrons`: in `SU(3)` it is `1, 0, 1` at the charges `0` (meson), `2`, `3` (baryon).
* `centre_projection`: averaging Hartnoll's gas over the `N` centre twists keeps the charges divisible by `N`.
* `electric_turn`: with the electric charges `2/3` and `−1/3` a full electric turn multiplies both quarks by the same centre element, so
  the colour average has the period `2π` in the electric potential (`electric_period`), and a combination of quarks with non-zero
  colour average has an integral electric charge (`electric_integral`).

Why it is here: it joins the charge of Hartnoll's gas (`RH.ChemicalPotential.charge_expansion`) to the colour charge of the cube gluing
(`RH.ColourGlue.neutral`). The electric charges `2/3`, `−1/3` are put in, not derived.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChemicalPotential

open MeasureTheory StatementsV3 RH.ColourGlue

variable {N : ℕ} [NeZero N]

/-- The matrices of `SU(N)`. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-! ## 1. A step of the imaginary potential is the centre -/

theorem coe_centre_mul (U : SUN N) : ((centre N * U : SUN N) : Mat N) = root N • (U : Mat N) := by
  show (root N • (1 : Mat N)) * (U : Mat N) = _
  rw [Matrix.smul_mul, Matrix.one_mul]

theorem coe_centre_mul_inv (U : SUN N) : (((centre N * U)⁻¹ : SUN N) : Mat N) = (root N)⁻¹ • ((U⁻¹ : SUN N) : Mat N) := by
  have h1 : ((U⁻¹ : SUN N) : Mat N) = root N • (((centre N * U)⁻¹ : SUN N) : Mat N) := by
    rw [← coe_centre_mul, mul_inv_rev, ← mul_assoc, centre_comm, mul_assoc, mul_inv_cancel, mul_one]
  rw [h1, smul_smul, inv_mul_cancel₀ root_ne_zero, one_smul]

/-- **A step of the potential by `2πi/N` is absorbed by the colour average**, whatever the function of `zU` and `z⁻¹U⁻¹`. -/
theorem colour_twist (G : Mat N → Mat N → ℂ) (z : ℂ) :
    ∫ U, G ((root N * z) • (U : Mat N)) ((root N * z)⁻¹ • ((U⁻¹ : SUN N) : Mat N)) ∂sunHaar N =
      ∫ U, G (z • (U : Mat N)) (z⁻¹ • ((U⁻¹ : SUN N) : Mat N)) ∂sunHaar N := by
  rw [← integral_mul_left_eq_self (μ := sunHaar N) (fun U : SUN N => G (z • (U : Mat N)) (z⁻¹ • ((U⁻¹ : SUN N) : Mat N))) (centre N)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [coe_centre_mul, coe_centre_mul_inv, smul_smul, mul_inv, mul_comm z, mul_comm z⁻¹]

/-- The one-site gas of quarks and antiquarks of Boltzmann weight `x` at the quark-number fugacity `z`. -/
def quarkGas (N : ℕ) (x z : ℂ) : ℂ :=
  ∫ U : SUN N, (1 + x • (z • (U : Mat N))).det * (1 + x • (z⁻¹ • ((U⁻¹ : SUN N) : Mat N))).det ∂sunHaar N

/-- **The quark gas has the period `2π/N` in the imaginary potential**, at every real part `m` of the potential. -/
theorem quarkGas_period (x : ℂ) (m θ : ℝ) :
    quarkGas N x (Complex.exp (m + (θ + 2 * Real.pi / N) * Complex.I)) = quarkGas N x (Complex.exp (m + θ * Complex.I)) := by
  have e : Complex.exp (m + (θ + 2 * Real.pi / N) * Complex.I) = root N * Complex.exp (m + θ * Complex.I) := by
    rw [root, ← Complex.exp_add]; congr 1; ring
  rw [e]
  exact colour_twist (fun A B => (1 + x • A).det * (1 + x • B).det) _

/-! ## 2. The charge of a neutral combination -/

/-- **`a` quarks and `b` antiquarks carry the charge `a − b`** of Hartnoll's gas. -/
theorem word_charge {z : ℂ} (hz : z ≠ 0) (a b : ℕ) :
    ∫ U, (z * (quark N).char U) ^ a * (z⁻¹ * (quark N).bar.char U) ^ b ∂sunHaar N =
      z ^ ((a : ℤ) - b) * ∫ U, (quark N).char U ^ a * (quark N).bar.char U ^ b ∂sunHaar N := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [mul_pow, zpow_sub₀ hz, zpow_natCast, inv_pow]
  field_simp

/-- **A neutral combination has a charge divisible by `N`.** -/
theorem neutral_charge (a b : ℕ) (h : ∫ U, (quark N).char U ^ a * (quark N).bar.char U ^ b ∂sunHaar N ≠ 0) :
    (N : ℤ) ∣ (a : ℤ) - b := by
  have hN : 1 ≤ N := NeZero.one_le
  have h1 := neutral (N := N) (J := Fin a ⊕ Fin b) (Sum.elim (fun _ => quark N) fun _ => (quark N).bar)
    (Sum.elim (fun _ => 1) fun _ => N - 1) (by rintro (j | j) <;> [exact nality_quark; exact nality_bar nality_quark hN])
    (by simpa [Fintype.prod_sum_type] using h)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at h1
  have h2 : (N : ℤ) ∣ (a : ℤ) + b * ((N : ℤ) - 1) := by
    have := Int.natCast_dvd_natCast.2 h1
    push_cast [Nat.cast_sub hN] at this
    exact this
  have h3 : (a : ℤ) - b = (a + b * ((N : ℤ) - 1)) - N * b := by ring
  rw [h3]
  exact dvd_sub h2 (dvd_mul_right _ _)

/-- **The charges `0`, `2`, `3` of `SU(3)`**: a meson, no diquark, a baryon. -/
theorem hadrons {z : ℂ} (hz : z ≠ 0) :
    ∫ U, (z * (quark 3).char U) ^ 1 * (z⁻¹ * (quark 3).bar.char U) ^ 1 ∂sunHaar 3 = 1 ∧
      ∫ U, (z * (quark 3).char U) ^ 2 * (z⁻¹ * (quark 3).bar.char U) ^ 0 ∂sunHaar 3 = 0 ∧
      ∫ U, (z * (quark 3).char U) ^ 3 * (z⁻¹ * (quark 3).bar.char U) ^ 0 ∂sunHaar 3 = z ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [word_charge hz]
    simp only [pow_one, Nat.cast_one, sub_self, zpow_zero, one_mul]
    exact meson (quark 3)
  · rw [word_charge hz]
    simp only [pow_zero, mul_one, pow_two]
    rw [no_diquark, mul_zero]
  · rw [word_charge hz]
    simp only [pow_zero, mul_one, pow_succ, one_mul]
    rw [baryon, mul_one, Nat.cast_zero, sub_zero, zpow_natCast]
    ring

/-- **The average over the centre twists keeps the charges divisible by `N`** in Hartnoll's gas. -/
theorem centre_projection {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun Q : ℤ => if (N : ℤ) ∣ Q then ((r ^ Q.natAbs / (1 - r ^ 2) : ℝ) : ℂ) else 0)
      ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, 1 / (1 - (root N ^ k + (root N ^ k)⁻¹) * r + (r : ℂ) ^ 2)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hn : ‖root N‖ = 1 := (root_primitive (N := N)).norm'_eq_one (NeZero.ne N)
  have H := (hasSum_sum (s := Finset.range N) fun k _ => charge_expansion (z := root N ^ k) h0 h1 (pow_ne_zero k root_ne_zero)
    (by rw [norm_pow, hn, one_pow, one_mul]; exact h1) (by rw [norm_pow, hn, one_pow, inv_one, one_mul]; exact h1)).mul_left (N : ℂ)⁻¹
  refine H.congr_fun fun Q => ?_
  rw [← Finset.mul_sum]
  have e : ∀ k : ℕ, (root N ^ k) ^ Q = (root N ^ Q) ^ k := fun k => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  simp only [e]
  by_cases hQ : (N : ℤ) ∣ Q
  · have h2 : root N ^ Q = 1 := ((root_primitive (N := N)).zpow_eq_one_iff_dvd Q).2 hQ
    simp only [h2, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, if_pos hQ]
    field_simp
  · have h2 : root N ^ Q ≠ 1 := fun h => hQ (((root_primitive (N := N)).zpow_eq_one_iff_dvd Q).1 h)
    have h3 : (root N ^ Q) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, (root_primitive (N := N)).pow_eq_one, one_zpow]
    have h4 : ∑ k ∈ Finset.range N, (root N ^ Q) ^ k = 0 := by
      rw [geom_sum_eq h2, h3, sub_self, zero_div]
    rw [h4, mul_zero, mul_zero, if_neg hQ]

/-! ## 3. The electric charge -/

/-- The phase of a particle of electric charge `e` at the imaginary electric potential `φ`. -/
def phase (e φ : ℝ) : ℂ := Complex.exp ((e * φ : ℝ) * Complex.I)

/-- **A full electric turn is the centre**: it multiplies the quarks of charge `2/3` and of charge `−1/3` by the same `(e^{2πi/3})²`. -/
theorem electric_turn (φ : ℝ) :
    phase (2 / 3) (φ + 2 * Real.pi) = root 3 ^ 2 * phase (2 / 3) φ ∧
      phase (-1 / 3) (φ + 2 * Real.pi) = root 3 ^ 2 * phase (-1 / 3) φ := by
  unfold phase root
  refine ⟨?_, ?_⟩
  · rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩

/-- **The colour average has the period `2π` in the electric potential**, whatever the function of the two quarks and antiquarks. -/
theorem electric_period (G : Mat 3 → Mat 3 → Mat 3 → Mat 3 → ℂ) (φ : ℝ) :
    ∫ U : SUN 3, G (phase (2 / 3) (φ + 2 * Real.pi) • (U : Mat 3)) (phase (-1 / 3) (φ + 2 * Real.pi) • (U : Mat 3))
        ((phase (2 / 3) (φ + 2 * Real.pi))⁻¹ • ((U⁻¹ : SUN 3) : Mat 3)) ((phase (-1 / 3) (φ + 2 * Real.pi))⁻¹ • ((U⁻¹ : SUN 3) : Mat 3)) ∂sunHaar 3 =
      ∫ U : SUN 3, G (phase (2 / 3) φ • (U : Mat 3)) (phase (-1 / 3) φ • (U : Mat 3))
        ((phase (2 / 3) φ)⁻¹ • ((U⁻¹ : SUN 3) : Mat 3)) ((phase (-1 / 3) φ)⁻¹ • ((U⁻¹ : SUN 3) : Mat 3)) ∂sunHaar 3 := by
  obtain ⟨h1, h2⟩ := electric_turn φ
  have key := colour_twist (N := 3) (fun A B => G (phase (2 / 3) φ • A) (phase (-1 / 3) φ • A) ((phase (2 / 3) φ)⁻¹ • B) ((phase (-1 / 3) φ)⁻¹ • B))
  have k2 := (key (root 3 * 1)).trans (key 1)
  simp only [inv_one, one_smul] at k2
  rw [← k2, h1, h2]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [smul_smul, mul_one, mul_inv, pow_two]
  congr 1 <;> congr 1 <;> ring

/-- **Neutral combinations have integral electric charge**: `u, d` quarks and `u', d'` antiquarks of charges `±2/3`, `∓1/3` whose colour
average is not zero have an integral total charge. -/
theorem electric_integral (u d u' d' : ℕ)
    (h : ∫ U, (quark 3).char U ^ (u + d) * (quark 3).bar.char U ^ (u' + d') ∂sunHaar 3 ≠ 0) :
    ∃ k : ℤ, (2 / 3 : ℚ) * (u - u') + (-1 / 3 : ℚ) * (d - d') = k := by
  obtain ⟨j, hj⟩ := neutral_charge (N := 3) (u + d) (u' + d') h
  refine ⟨2 * j - (d - d'), ?_⟩
  have hq : ((u : ℚ) + d) - (u' + d') = 3 * j := by exact_mod_cast hj
  push_cast
  linarith

end RH.ChemicalPotential
