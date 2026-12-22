import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceForm
import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceLattice

/-!
# The reference potential in logarithmic coordinates

`chart z dx dy b` is the point whose lengths are the centre's times `e^{z₀}, …, e^{z₆}`, whose shears are `dx, dy` and
`(z₇ − d₀)e^{z₄ − z₅}`, and whose wall amplitude is `b`. `val` is the potential there, up to the factor
`e^{ev ellV z}` and a constant (`potential_chart`).

* `casimir_chart`: the Casimir term of `val` is the sum of the winding energies times their ratios.
* `shear`: the shears `d_x, d_y` and the amplitude `b` only add energy.
* `classic_ge`: the classical part of `val` in terms of the exponentials of the linear forms of `RH.ReferenceWell`.

Why it is here: it carries the paper's potential to the variables in which `RH.ReferenceWell.form_ge` is stated.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

/-! ## The centre and the chart -/

noncomputable def x0 : ℝ := 267756465904 / 10 ^ 6
noncomputable def y0 : ℝ := 1317228441 / 10 ^ 6
noncomputable def d0 : ℝ := 8960 / 14839138

theorem cast_x : (xq : ℝ) = x0 := by norm_num [xq, x0]
theorem cast_y : (yq : ℝ) = y0 := by norm_num [yq, y0]
theorem cast_u : (uq : ℝ) = u0 := by norm_num [uq, u0]
theorem cast_v : (vq : ℝ) = v0 := by norm_num [vq, v0]
theorem cast_f : (fq : ℝ) = f0 := by norm_num [fq, f0]
theorem cast_w : (wq : ℝ) = w0 := by norm_num [wq, w0]
theorem cast_z : (zq : ℝ) = z0 := by norm_num [zq, z0]
theorem cast_d : (dq : ℝ) = d0 := by norm_num [dq, d0]

theorem x0_pos : 0 < x0 := by norm_num [x0]
theorem y0_pos : 0 < y0 := by norm_num [y0]
theorem u0_pos : 0 < u0 := by norm_num [u0]
theorem v0_pos : 0 < v0 := by norm_num [v0]
theorem f0_pos : 0 < f0 := by norm_num [f0]
theorem w0_pos : 0 < w0 := by norm_num [w0]
theorem z0_pos : 0 < z0 := by norm_num [z0]
theorem d0_w0 : d0 * w0 = 8960 / 10 ^ 6 := by norm_num [d0, w0]

/-- The point with logarithmic coordinates `z`. -/
noncomputable def chart (z : Fin 8 → ℝ) (dx dy b : ℝ) : Fin 11 → ℝ :=
  ![2 * π * (x0 * exp (z 0)), 2 * π * (y0 * exp (z 1)), 2 * π * (u0 * exp (z 2)), 2 * π * (v0 * exp (z 3)),
    2 * π * (f0 * exp (z 4)), 2 * π * (w0 * exp (z 5)), 2 * π * (z0 * exp (z 6)), dx, dy,
    (z 7 - d0) * exp (z 4 - z 5), b]

/-- The bracket without its Casimir term. -/
noncomputable def classic (x y u v f w z dx dy dw b : ℝ) : ℝ :=
  1 / 4 * (4 * f / (x * y) - 8 / (u * v * f * z)) ^ 2
    + 1 / 4 * (8 / (u * v * f * z)) ^ 2 * (dx ^ 2 + dy ^ 2 + dw ^ 2)
    + 1 / 4 * (2 / 3 / (x * v * w * z) - 8 / (u * v * f * z) * dw * dx) ^ 2
    + 1 / 4 * (2 / 3 / (y * u * w * z) + 8 / (u * v * f * z) * dw * dy) ^ 2
    + 1 / 4 * ((79966 + 16 * b ^ 2) / (x * y * f * z) - 8 / (u * v * f * z) * dx * dy) ^ 2
    + 2 / z * (1 / (3 * (x * u) ^ 2) + 16 * b ^ 2 / (x * y) ^ 2)

/-- The classical part of the potential in the chart. -/
noncomputable def cl (z : Fin 8 → ℝ) (dx dy b : ℝ) : ℝ :=
  10 ^ 15 * exp (ev baseV z) * classic (x0 * exp (z 0)) (y0 * exp (z 1)) (u0 * exp (z 2)) (v0 * exp (z 3))
    (f0 * exp (z 4)) (w0 * exp (z 5)) (z0 * exp (z 6)) dx dy ((z 7 - d0) * exp (z 4 - z 5)) b

/-- The five exponents of the winding parts. -/
noncomputable def aa (z : Fin 8 → ℝ) (i : Fin 5) : ℝ := ev (bV i.castSucc) z

/-- The potential in the chart, in units of `10⁻¹⁵` and with the centring factor removed. -/
noncomputable def val (z : Fin 8 → ℝ) (dx dy b : ℝ) : ℝ := cl z dx dy b - ∑' j, energy j * ratio (aa z) (z 7) j

/-! ## Values of the linear forms -/

theorem ev_base (z : Fin 8 → ℝ) : ev baseV z =
    267 / 100 * z 2 + 133 / 100 * z 3 + 332 / 100 * z 4 + 67 / 100 * z 5 + 3 * z 6 := by
  simp [ev, Fin.sum_univ_eight, baseV]

theorem ev_ell (z : Fin 8 → ℝ) : ev ellV z =
    -(z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6) - ev baseV z := by
  rw [ev_base]
  simp [ev, Fin.sum_univ_eight, ellV]
  ring

theorem ev_gA (z : Fin 8 → ℝ) : ev gA z = ev baseV z - 2 * (z 2 + z 3 + z 4 + z 6) := by
  rw [ev_base]; simp [ev, Fin.sum_univ_eight, gA]; ring

theorem ev_gS (z : Fin 8 → ℝ) : ev gS z = ev baseV z - 2 * (z 2 + z 3 + z 4 + z 6) + 2 * (z 4 - z 5) := by
  rw [ev_base]; simp [ev, Fin.sum_univ_eight, gS]; ring

theorem ev_gW (z : Fin 8 → ℝ) : ev gW z = ev baseV z - z 6 - 2 * (z 0 + z 2) := by
  rw [ev_base]; simp [ev, Fin.sum_univ_eight, gW]; ring

theorem ev_g1 (z : Fin 8 → ℝ) : ev g1 z = ev baseV z - 2 * (z 0 + z 3 + z 5 + z 6) := by
  rw [ev_base]; simp [ev, Fin.sum_univ_eight, g1]; ring

theorem ev_g2 (z : Fin 8 → ℝ) : ev g2 z = ev baseV z - 2 * (z 1 + z 2 + z 5 + z 6) := by
  rw [ev_base]; simp [ev, Fin.sum_univ_eight, g2]; ring

theorem ev_g3 (z : Fin 8 → ℝ) : ev g3 z = ev baseV z - 2 * (z 0 + z 1 + z 4 + z 6) := by
  rw [ev_base]; simp [ev, Fin.sum_univ_eight, g3]; ring

theorem ev_s (z : Fin 8 → ℝ) : ev sV z = 2 * z 4 + z 2 + z 3 + z 6 - z 0 - z 1 := by
  simp [ev, Fin.sum_univ_eight, sV]; ring

theorem ev_h (z : Fin 8 → ℝ) : ev hV z = z 7 := by
  simp [ev, Fin.sum_univ_eight, hV]

theorem ev_b5 (z : Fin 8 → ℝ) : ev (bV 5) z = -11 * z 7 := by
  simp [ev, Fin.sum_univ_eight, bV]

theorem aa_eq (z : Fin 8 → ℝ) : aa z 0 = ev baseV z - 11 * z 2 ∧ aa z 1 = ev baseV z - 11 * z 3 ∧
    aa z 2 = ev baseV z - 11 * z 4 ∧ aa z 3 = ev baseV z - 11 * z 5 ∧ aa z 4 = ev baseV z - 11 * z 6 := by
  rw [ev_base]
  have c0 : (Fin.castSucc 0 : Fin 6) = 0 := rfl
  have c1 : (Fin.castSucc 1 : Fin 6) = 1 := rfl
  have c2 : (Fin.castSucc 2 : Fin 6) = 2 := rfl
  have c3 : (Fin.castSucc 3 : Fin 6) = 3 := rfl
  have c4 : (Fin.castSucc 4 : Fin 6) = 4 := rfl
  simp only [aa, c0, c1, c2, c3, c4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [ev, Fin.sum_univ_eight, bV] <;> ring

theorem expo_eq (z : Fin 8 → ℝ) (i : Fin 6) : expo (aa z) (z 7) i = ev (bV i) z := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (ev_b5 z).symm

/-! ## The Casimir term in the chart -/

/-- The bracket under the root of `ratio` is a square plus positive terms. -/
theorem inner_eq (a : Fin 5 → ℝ) (η : ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) :
    lenR j * (∑ i, share j i * exp (-(2 / 11) * a i) + exp (-(2 / 11) * a 2) * (2 * η * mixed j + η ^ 2 * share j 3)) =
      (u0 * (j.1 + 1 / 2)) ^ 2 * exp (-(2 / 11) * a 0) + (v0 * (j.2.1 + 1 / 2)) ^ 2 * exp (-(2 / 11) * a 1)
        + (compT j.2.2.2.1 j.2.2.2.2 + η * compS j.2.2.2.1) ^ 2 * exp (-(2 / 11) * a 2)
        + compS j.2.2.2.1 ^ 2 * exp (-(2 / 11) * a 3) + (z0 * (j.2.2.1 + 1 / 2)) ^ 2 * exp (-(2 / 11) * a 4) := by
  have hL := (lenR_pos j).ne'
  have s0 : share j 0 = (u0 * (j.1 + 1 / 2)) ^ 2 / lenR j := rfl
  have s1 : share j 1 = (v0 * (j.2.1 + 1 / 2)) ^ 2 / lenR j := rfl
  have s2 : share j 2 = compT j.2.2.2.1 j.2.2.2.2 ^ 2 / lenR j := rfl
  have s3 : share j 3 = compS j.2.2.2.1 ^ 2 / lenR j := rfl
  have s4 : share j 4 = (z0 * (j.2.2.1 + 1 / 2)) ^ 2 / lenR j := rfl
  have s5 : mixed j = compT j.2.2.2.1 j.2.2.2.2 * compS j.2.2.2.1 / lenR j := rfl
  rw [Fin.sum_univ_five, s0, s1, s2, s3, s4, s5]
  generalize lenR j = L at hL ⊢
  field_simp
  ring

theorem inner_pos (a : Fin 5 → ℝ) (η : ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) :
    0 < ∑ i, share j i * exp (-(2 / 11) * a i) + exp (-(2 / 11) * a 2) * (2 * η * mixed j + η ^ 2 * share j 3) := by
  have h1 : 0 < u0 * ((j.1 : ℝ) + 1 / 2) := mul_pos u0_pos (by positivity)
  have h := inner_eq a η j
  have h2 : 0 < lenR j * (∑ i, share j i * exp (-(2 / 11) * a i) +
      exp (-(2 / 11) * a 2) * (2 * η * mixed j + η ^ 2 * share j 3)) := by
    rw [h]
    positivity
  exact (mul_pos_iff_of_pos_left (lenR_pos j)).1 h2

/-- The squared length of a winding at a point of the chart. -/
noncomputable def chartSq (z : Fin 8 → ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) : ℝ :=
  redSq (u0 * exp (z 2)) (v0 * exp (z 3)) (z0 * exp (z 6)) (w0 * exp (z 5)) (f0 * exp (z 4))
    (shift (f0 * exp (z 4)) (w0 * exp (z 5)) ((z 7 - d0) * exp (z 4 - z 5))) j

theorem chartSq_eq (z : Fin 8 → ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) :
    lenR j * (∑ i, share j i * exp (-(2 / 11) * aa z i) +
      exp (-(2 / 11) * aa z 2) * (2 * z 7 * mixed j + z 7 ^ 2 * share j 3)) =
      exp (-(2 / 11) * ev baseV z) * chartSq z j := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := aa_eq z
  have he : ∀ t, exp (-(2 / 11) * (ev baseV z - 11 * t)) = exp (-(2 / 11) * ev baseV z) * exp t ^ 2 := by
    intro t
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [inner_eq, a0, a1, a2, a3, a4, he, he, he, he, he]
  have hT : f0 * exp (z 4) * ((j.2.2.2.2 : ℝ) + shift (f0 * exp (z 4)) (w0 * exp (z 5)) ((z 7 - d0) * exp (z 4 - z 5)) j.2.2.2.1)
      = -(exp (z 4) * (compT j.2.2.2.1 j.2.2.2.2 + z 7 * compS j.2.2.2.1)) := by
    have hf := f0_pos.ne'
    have e4 := (exp_pos (z 4)).ne'
    have e5 := (exp_pos (z 5)).ne'
    rw [shift, compT, compS, exp_sub, ← d0_w0]
    field_simp
    ring
  rw [chartSq, redSq, hT, compS]
  ring

theorem chartSq_pos (z : Fin 8 → ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) : 0 < chartSq z j := by
  have h := chartSq_eq z j
  have h1 := mul_pos (lenR_pos j) (inner_pos (aa z) (z 7) j)
  rw [h] at h1
  exact (mul_pos_iff_of_pos_left (exp_pos _)).1 h1

theorem weight_chart (z : Fin 8 → ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) :
    ((√(lenR j)) ^ 11)⁻¹ * ratio (aa z) (z 7) j = exp (ev baseV z) * ((√(chartSq z j)) ^ 11)⁻¹ := by
  have h := chartSq_eq z j
  have hR := inner_pos (aa z) (z 7) j
  unfold ratio
  generalize ∑ i, share j i * exp (-(2 / 11) * aa z i) +
      exp (-(2 / 11) * aa z 2) * (2 * z 7 * mixed j + z 7 ^ 2 * share j 3) = R at h hR ⊢
  have hE : √(exp (-(2 / 11) * ev baseV z)) ^ 11 = exp (-ev baseV z) := by
    rw [← exp_half, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← mul_inv, ← mul_pow, ← sqrt_mul (lenR_pos j).le, h, sqrt_mul (exp_pos _).le, mul_pow, hE, mul_inv, ← exp_neg, neg_neg]

/-- **The Casimir term in the chart.** -/
theorem casimir_chart {z : Fin 8 → ℝ} (ha : ∀ i, |aa z i| ≤ 1 / 40) (hη : |z 7| ≤ 1 / 20000) :
    10 ^ 15 * exp (ev baseV z) * (945 / π ^ 6 * windSum (u0 * exp (z 2)) (v0 * exp (z 3)) (f0 * exp (z 4))
      (w0 * exp (z 5)) (z0 * exp (z 6)) ((z 7 - d0) * exp (z 4 - z 5))) = ∑' j, energy j * ratio (aa z) (z 7) j := by
  have hB := exp_pos (ev baseV z)
  have hterm : ∀ j, energy j * ratio (aa z) (z 7) j =
      16 * 10 ^ 15 * (945 / π ^ 6) * exp (ev baseV z) * ((√(chartSq z j)) ^ 11)⁻¹ := by
    intro j
    rw [energy, mul_assoc, weight_chart]
    ring
  have hs := energy_ratio_summable ha le_rfl hη
  have hc : 16 * 10 ^ 15 * (945 / π ^ 6) * exp (ev baseV z) ≠ 0 := by positivity
  have hs' : Summable fun j => ((√(chartSq z j)) ^ 11)⁻¹ := by
    refine (summable_mul_left_iff hc).1 ?_
    exact hs.congr hterm
  have hf : f0 * exp (z 4) ≠ 0 := (mul_pos f0_pos (exp_pos _)).ne'
  rw [windSum_eq hf hs']
  simp only [hterm]
  rw [tsum_mul_left]
  unfold chartSq
  ring

/-- **The potential in the chart.** -/
theorem potential_chart {z : Fin 8 → ℝ} (ha : ∀ i, |aa z i| ≤ 1 / 40) (hη : |z 7| ≤ 1 / 20000) (dx dy b : ℝ) :
    potential (chart z dx dy b) =
      4 / π / (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0)) * (exp (ev ellV z) * val z dx dy b) := by
  have hx := mul_pos x0_pos (exp_pos (z 0))
  have hy := mul_pos y0_pos (exp_pos (z 1))
  have hu := mul_pos u0_pos (exp_pos (z 2))
  have hv := mul_pos v0_pos (exp_pos (z 3))
  have hf := mul_pos f0_pos (exp_pos (z 4))
  have hw := mul_pos w0_pos (exp_pos (z 5))
  have hz := mul_pos z0_pos (exp_pos (z 6))
  rw [chart, potential_eq hx hy hu hv hf hw hz, val, ← casimir_chart ha hη, cl]
  have hbr : ∀ x y u v f w z dx dy dw b, bracket x y u v f w z dx dy dw b =
      classic x y u v f w z dx dy dw b - 945 / π ^ 6 * windSum u v f w z dw := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  rw [hbr, ← mul_sub]
  have hexp : exp (ev ellV z) * exp (ev baseV z) *
      (exp (z 0) * exp (z 1) * exp (z 2) * exp (z 3) * exp (z 4) * exp (z 5) * exp (z 6)) = 1 := by
    simp only [← exp_add]
    rw [ev_ell, show ∀ B S0 S1 S2 S3 S4 S5 S6 : ℝ, -(S0 + S1 + S2 + S3 + S4 + S5 + S6) - B + B +
      (S0 + S1 + S2 + S3 + S4 + S5 + S6) = 0 by intros; ring, exp_zero]
  have p0 := x0_pos.ne'
  have p1 := y0_pos.ne'
  have p2 := u0_pos.ne'
  have p3 := v0_pos.ne'
  have p4 := f0_pos.ne'
  have p5 := w0_pos.ne'
  have p6 := z0_pos.ne'
  generalize classic (x0 * exp (z 0)) (y0 * exp (z 1)) (u0 * exp (z 2)) (v0 * exp (z 3)) (f0 * exp (z 4))
    (w0 * exp (z 5)) (z0 * exp (z 6)) dx dy ((z 7 - d0) * exp (z 4 - z 5)) b -
      945 / π ^ 6 * windSum (u0 * exp (z 2)) (v0 * exp (z 3)) (f0 * exp (z 4)) (w0 * exp (z 5)) (z0 * exp (z 6))
        ((z 7 - d0) * exp (z 4 - z 5)) = G
  have e0 := (exp_pos (z 0)).ne'
  have e1 := (exp_pos (z 1)).ne'
  have e2 := (exp_pos (z 2)).ne'
  have e3 := (exp_pos (z 3)).ne'
  have e4 := (exp_pos (z 4)).ne'
  have e5 := (exp_pos (z 5)).ne'
  have e6 := (exp_pos (z 6)).ne'
  field_simp
  linear_combination (-G) * hexp

/-! ## The classical part -/

/-- **The shears `d_x`, `d_y` and the amplitude `b` only add energy**, up to a fraction `1/2000000` of the two small
fluxes. -/
theorem shear {L R1 R2 R3 R0 dx dy dw : ℝ} (hL : 0 < L) (h3 : R0 ≤ R3) (hl : L / 10 ^ 6 ≤ R0) (hu : R0 ≤ L / 50)
    (hx : |dx| ≤ 1 / 1000) (hy : |dy| ≤ 1 / 1000) (hw : dw ^ 2 ≤ 45 / 10 ^ 8) :
    1 / 4 * L ^ 2 * dw ^ 2 + 1 / 4 * (R1 ^ 2 + R2 ^ 2) * (1 - 1 / 2000000) + 1 / 4 * R0 ^ 2
        + 1 / 100 * L ^ 2 * (dx ^ 2 + dy ^ 2) ≤
      1 / 4 * L ^ 2 * (dx ^ 2 + dy ^ 2 + dw ^ 2) + 1 / 4 * (R1 - L * dw * dx) ^ 2 + 1 / 4 * (R2 + L * dw * dy) ^ 2
        + 1 / 4 * (R3 - L * dx * dy) ^ 2 := by
  have k1 : R1 ^ 2 * (1 - 1 / 2000000) - 9 / 10 * L ^ 2 * dx ^ 2 ≤ (R1 - L * dw * dx) ^ 2 := by
    have := sq_nonneg (R1 - 2000000 * (L * dw * dx))
    have h2 := mul_le_mul_of_nonneg_right hw (sq_nonneg (L * dx))
    nlinarith [sq_nonneg (L * dw * dx)]
  have k2 : R2 ^ 2 * (1 - 1 / 2000000) - 9 / 10 * L ^ 2 * dy ^ 2 ≤ (R2 + L * dw * dy) ^ 2 := by
    have := sq_nonneg (R2 + 2000000 * (L * dw * dy))
    have h2 := mul_le_mul_of_nonneg_right hw (sq_nonneg (L * dy))
    nlinarith [sq_nonneg (L * dw * dy)]
  have hxy : |dx * dy| ≤ 1 / 10 ^ 6 := by
    rw [abs_mul]
    calc _ ≤ 1 / 1000 * (1 / 1000) := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  obtain ⟨p1, p2⟩ := abs_le.1 hxy
  have hd : L * dx * dy ≤ R0 := by
    have : L * (dx * dy) ≤ L * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left p2 hL.le
    linarith [show L * dx * dy = L * (dx * dy) by ring]
  have k3 : (R0 - L * dx * dy) ^ 2 ≤ (R3 - L * dx * dy) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hR0 : 0 ≤ R0 := by
    have : 0 < L / 10 ^ 6 := by positivity
    linarith
  have k4 : R0 ^ 2 - 1 / 50 * L ^ 2 * (dx ^ 2 + dy ^ 2) ≤ (R0 - L * dx * dy) ^ 2 := by
    have h5 : dx * dy ≤ (dx ^ 2 + dy ^ 2) / 2 := by nlinarith [sq_nonneg (dx - dy)]
    have h6 : 2 * R0 * L * (dx * dy) ≤ 1 / 50 * L ^ 2 * (dx ^ 2 + dy ^ 2) := by
      calc 2 * R0 * L * (dx * dy) ≤ 2 * R0 * L * ((dx ^ 2 + dy ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = R0 * (L * (dx ^ 2 + dy ^ 2)) := by ring
        _ ≤ L / 50 * (L * (dx ^ 2 + dy ^ 2)) := mul_le_mul_of_nonneg_right hu (by positivity)
        _ = _ := by ring
    nlinarith [sq_nonneg (L * dx * dy)]
  linarith [mul_nonneg (sq_nonneg L) (add_nonneg (sq_nonneg dx) (sq_nonneg dy))]

theorem K1_real : (K1 : ℝ) = 10 ^ 15 * (1 / 4 * (4 * f0 / (x0 * y0)) ^ 2) := by
  simp only [K1, aq]; push_cast; rw [cast_f, cast_x, cast_y]
theorem K6_real : (K6 : ℝ) = 10 ^ 15 * (1 / 4 * (8 / (u0 * v0 * f0 * z0)) ^ 2) := by
  simp only [K6, lq]; push_cast; rw [cast_f, cast_u, cast_v, cast_z]
theorem cW_real : (cW : ℝ) = 10 ^ 15 * (2 / z0 * (1 / (3 * (x0 * u0) ^ 2))) := by
  simp only [cW]; push_cast; rw [cast_x, cast_u, cast_z]
theorem c1_real : (c1 : ℝ) = 10 ^ 15 * (1 / 4 * (2 / 3 / (x0 * v0 * w0 * z0)) ^ 2) := by
  simp only [c1]; push_cast; rw [cast_x, cast_v, cast_w, cast_z]
theorem c2_real : (c2 : ℝ) = 10 ^ 15 * (1 / 4 * (2 / 3 / (y0 * u0 * w0 * z0)) ^ 2) := by
  simp only [c2]; push_cast; rw [cast_y, cast_u, cast_w, cast_z]
theorem c3_real : (c3 : ℝ) = 10 ^ 15 * (1 / 4 * (79966 / (x0 * y0 * f0 * z0)) ^ 2) := by
  simp only [c3]; push_cast; rw [cast_x, cast_y, cast_f, cast_z]
theorem D_real : 1 + (Dq : ℝ) = 8 / (u0 * v0 * f0 * z0) / (4 * f0 / (x0 * y0)) := by
  simp only [Dq, lq, aq]; push_cast; rw [cast_x, cast_y, cast_u, cast_v, cast_f, cast_z]; ring

/-- The classical part at the centre. -/
theorem cl_zero : cl 0 0 0 0 = K1 * (Dq : ℝ) ^ 2 + K6 * (dq : ℝ) ^ 2 + cW + c1 + c2 + c3 := by
  have hD : (Dq : ℝ) = 8 / (u0 * v0 * f0 * z0) / (4 * f0 / (x0 * y0)) - 1 := by linarith [D_real]
  have p0 := x0_pos.ne'
  have p1 := y0_pos.ne'
  have p2 := u0_pos.ne'
  have p3 := v0_pos.ne'
  have p4 := f0_pos.ne'
  have p5 := w0_pos.ne'
  have p6 := z0_pos.ne'
  have hb : ev baseV 0 = 0 := by rw [ev_base]; simp
  rw [cl, hb, hD, K1_real, K6_real, cW_real, c1_real, c2_real, c3_real, cast_d, classic]
  simp only [Pi.zero_apply, exp_zero, sub_self, mul_one, zero_sub]
  field_simp
  ring

/-- **The classical part from below.** -/
theorem classic_ge {z : Fin 8 → ℝ} (hz : ∀ i : Fin 7, |z i.castSucc| ≤ 1 / 100) (hη : |z 7| ≤ 1 / 20000) {dx dy : ℝ}
    (hx : |dx| ≤ 1 / 1000) (hy : |dy| ≤ 1 / 1000) (b : ℝ) :
    K1 * (exp (ev gA z) * (exp (ev sV z) - 1 - Dq) ^ 2) + K6 * (exp (ev gS z) * (z 7 - dq) ^ 2) + cW * exp (ev gW z)
        + (c1 * exp (ev g1 z) + c2 * exp (ev g2 z)) * (1 - 1 / 2000000) + c3 * exp (ev g3 z)
        + K6 / 25 * exp (ev gA z) * (dx ^ 2 + dy ^ 2) + 4 / 1000 * b ^ 2 ≤ cl z dx dy b := by
  obtain ⟨z01, z02⟩ := abs_le.1 (hz 0)
  obtain ⟨z11, z12⟩ := abs_le.1 (hz 1)
  obtain ⟨z21, z22⟩ := abs_le.1 (hz 2)
  obtain ⟨z31, z32⟩ := abs_le.1 (hz 3)
  obtain ⟨z41, z42⟩ := abs_le.1 (hz 4)
  obtain ⟨z51, z52⟩ := abs_le.1 (hz 5)
  obtain ⟨z61, z62⟩ := abs_le.1 (hz 6)
  change -(1 / 100) ≤ z 0 at z01
  change z 0 ≤ 1 / 100 at z02
  change -(1 / 100) ≤ z 1 at z11
  change z 1 ≤ 1 / 100 at z12
  change -(1 / 100) ≤ z 2 at z21
  change z 2 ≤ 1 / 100 at z22
  change -(1 / 100) ≤ z 3 at z31
  change z 3 ≤ 1 / 100 at z32
  change -(1 / 100) ≤ z 4 at z41
  change z 4 ≤ 1 / 100 at z42
  change -(1 / 100) ≤ z 5 at z51
  change z 5 ≤ 1 / 100 at z52
  change -(1 / 100) ≤ z 6 at z61
  change z 6 ≤ 1 / 100 at z62
  have p0 := x0_pos
  have p1 := y0_pos
  have p2 := u0_pos
  have p3 := v0_pos
  have p4 := f0_pos
  have p5 := w0_pos
  have p6 := z0_pos
  -- the exponentials of the linear forms
  have hexp : ∀ A B : ℝ, exp (A - B) = exp A / exp B := exp_sub
  have hE : ∀ (a b c d : ℝ), exp (2 * (a + b + c + d)) = (exp a * exp b * exp c * exp d) ^ 2 := by
    intro a b c d
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_nat_mul]
    push_cast
    rfl
  have xA : exp (ev gA z) = exp (ev baseV z) / (exp (z 2) * exp (z 3) * exp (z 4) * exp (z 6)) ^ 2 := by
    rw [ev_gA, hexp, hE]
  have xS : exp (ev gS z) = exp (ev baseV z) / (exp (z 2) * exp (z 3) * exp (z 4) * exp (z 6)) ^ 2 *
      exp (z 4 - z 5) ^ 2 := by
    rw [ev_gS, exp_add, hexp, hE, ← exp_nat_mul]
    push_cast
    rfl
  have xW : exp (ev gW z) = exp (ev baseV z) / (exp (z 6) * (exp (z 0) * exp (z 2)) ^ 2) := by
    rw [ev_gW, hexp, hexp, div_div]
    congr 2
    rw [← exp_add, ← exp_nat_mul]
    push_cast
    rfl
  have x1 : exp (ev g1 z) = exp (ev baseV z) / (exp (z 0) * exp (z 3) * exp (z 5) * exp (z 6)) ^ 2 := by
    rw [ev_g1, hexp, hE]
  have x2 : exp (ev g2 z) = exp (ev baseV z) / (exp (z 1) * exp (z 2) * exp (z 5) * exp (z 6)) ^ 2 := by
    rw [ev_g2, hexp, hE]
  have x3 : exp (ev g3 z) = exp (ev baseV z) / (exp (z 0) * exp (z 1) * exp (z 4) * exp (z 6)) ^ 2 := by
    rw [ev_g3, hexp, hE]
  have xs : exp (ev sV z) = exp (z 4) ^ 2 * exp (z 2) * exp (z 3) * exp (z 6) / (exp (z 0) * exp (z 1)) := by
    rw [ev_s, hexp, hexp, exp_add, exp_add, exp_add, div_div, ← exp_nat_mul]
    push_cast
    rfl
  -- the shear `dw`
  have hdw : ((z 7 - d0) * exp (z 4 - z 5)) ^ 2 ≤ 45 / 10 ^ 8 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hη
    have k1 : (z 7 - d0) ^ 2 ≤ (654 / 10 ^ 6) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_le]
      constructor <;> norm_num [d0] <;> linarith
    have k2 : exp (z 4 - z 5) ≤ 1 / (1 - 1 / 50) :=
      (exp_le_exp.2 (by linarith)).trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    have k3 : exp (z 4 - z 5) ^ 2 ≤ (1 / (1 - 1 / 50)) ^ 2 := pow_le_pow_left₀ (exp_pos _).le k2 2
    rw [mul_pow]
    refine (mul_le_mul k1 k3 (by positivity) (by positivity)).trans ?_
    norm_num
  -- the last flux against the first
  have hr : 8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) / 10 ^ 6 ≤
      79966 / (x0 * exp (z 0) * (y0 * exp (z 1)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) ∧
      79966 / (x0 * exp (z 0) * (y0 * exp (z 1)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) ≤
      8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) / 50 := by
    have q1 : exp (z 0) * exp (z 1) ≤ 1 / (1 - 1 / 50) := by
      rw [← exp_add]
      exact (exp_le_exp.2 (by linarith)).trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    have q2 : exp (z 2) * exp (z 3) ≤ 1 / (1 - 1 / 50) := by
      rw [← exp_add]
      exact (exp_le_exp.2 (by linarith)).trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    have q3 : 1 - 1 / 50 ≤ exp (z 0) * exp (z 1) := by
      rw [← exp_add]; linarith [add_one_le_exp (z 0 + z 1)]
    have q4 : 1 - 1 / 50 ≤ exp (z 2) * exp (z 3) := by
      rw [← exp_add]; linarith [add_one_le_exp (z 2 + z 3)]
    have r1 : 79966 / (x0 * exp (z 0) * (y0 * exp (z 1)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) =
        79966 / (x0 * y0) / (exp (z 0) * exp (z 1)) * (1 / (f0 * exp (z 4) * (z0 * exp (z 6)))) := by field_simp
    have r2 : 8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) =
        8 / (u0 * v0) / (exp (z 2) * exp (z 3)) * (1 / (f0 * exp (z 4) * (z0 * exp (z 6)))) := by field_simp
    have r3 : 0 < 1 / (f0 * exp (z 4) * (z0 * exp (z 6))) := by positivity
    have s1 : 79966 / (x0 * y0) / (exp (z 0) * exp (z 1)) ≤ 79966 / (x0 * y0) / (1 - 1 / 50) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) q3
    have s2 : 79966 / (x0 * y0) / (1 / (1 - 1 / 50)) ≤ 79966 / (x0 * y0) / (exp (z 0) * exp (z 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) q1
    have s3 : 8 / (u0 * v0) / (exp (z 2) * exp (z 3)) ≤ 8 / (u0 * v0) / (1 - 1 / 50) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) q4
    have s4 : 8 / (u0 * v0) / (1 / (1 - 1 / 50)) ≤ 8 / (u0 * v0) / (exp (z 2) * exp (z 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) q2
    have n1 : 8 / (u0 * v0) / (1 - 1 / 50) / 10 ^ 6 ≤ 79966 / (x0 * y0) / (1 / (1 - 1 / 50)) := by
      norm_num [u0, v0, x0, y0]
    have n2 : 79966 / (x0 * y0) / (1 - 1 / 50) ≤ 8 / (u0 * v0) / (1 / (1 - 1 / 50)) / 50 := by
      norm_num [u0, v0, x0, y0]
    rw [r1, r2, mul_div_right_comm, mul_div_right_comm]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ r3.le
      linarith [div_le_div_of_nonneg_right s3 (by norm_num : (0 : ℝ) ≤ 10 ^ 6)]
    · refine mul_le_mul_of_nonneg_right ?_ r3.le
      linarith [div_le_div_of_nonneg_right s4 (by norm_num : (0 : ℝ) ≤ 50)]
  have h3 : 79966 / (x0 * exp (z 0) * (y0 * exp (z 1)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) ≤
      (79966 + 16 * b ^ 2) / (x0 * exp (z 0) * (y0 * exp (z 1)) * (f0 * exp (z 4)) * (z0 * exp (z 6))) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg b]) (by positivity)
  have hsh := shear (R1 := 2 / 3 / (x0 * exp (z 0) * (v0 * exp (z 3)) * (w0 * exp (z 5)) * (z0 * exp (z 6))))
    (R2 := 2 / 3 / (y0 * exp (z 1) * (u0 * exp (z 2)) * (w0 * exp (z 5)) * (z0 * exp (z 6))))
    (by positivity : 0 < 8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6))))
    h3 hr.1 hr.2 hx hy hdw
  -- the amplitude
  have hb : 4 / 1000 * b ^ 2 ≤ 10 ^ 15 * exp (ev baseV z) *
      (2 / (z0 * exp (z 6)) * (16 * b ^ 2 / (x0 * exp (z 0) * (y0 * exp (z 1))) ^ 2)) := by
    have t1 : exp (ev baseV z) / (exp (z 6) * (exp (z 0) * exp (z 1)) ^ 2) =
        exp (ev baseV z - (z 6 + 2 * (z 0 + z 1))) := by
      rw [exp_sub, exp_add, ← exp_add (z 0), ← exp_nat_mul]
      push_cast
      rfl
    have t2 : (3 / 4 : ℝ) ≤ exp (ev baseV z - (z 6 + 2 * (z 0 + z 1))) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [ev_base]
      linarith
    have t3 : 10 ^ 15 * exp (ev baseV z) *
        (2 / (z0 * exp (z 6)) * (16 * b ^ 2 / (x0 * exp (z 0) * (y0 * exp (z 1))) ^ 2)) =
        32 * 10 ^ 15 / (z0 * (x0 * y0) ^ 2) * b ^ 2 *
          (exp (ev baseV z) / (exp (z 6) * (exp (z 0) * exp (z 1)) ^ 2)) := by
      field_simp
      ring
    rw [t3, t1]
    have t4 : (4 / 1000 : ℝ) / (3 / 4) ≤ 32 * 10 ^ 15 / (z0 * (x0 * y0) ^ 2) := by norm_num [z0, x0, y0]
    have t5 := mul_le_mul_of_nonneg_right t4 (sq_nonneg b)
    calc 4 / 1000 * b ^ 2 = 4 / 1000 / (3 / 4) * b ^ 2 * (3 / 4) := by ring
      _ ≤ _ := mul_le_mul t5 t2 (by norm_num) (by positivity)
  -- assemble
  have hD : (Dq : ℝ) = 8 / (u0 * v0 * f0 * z0) / (4 * f0 / (x0 * y0)) - 1 := by linarith [D_real]
  have hP : 0 < 10 ^ 15 * exp (ev baseV z) := by positivity
  have m := mul_le_mul_of_nonneg_left hsh hP.le
  have e1 : K1 * (exp (ev gA z) * (exp (ev sV z) - 1 - Dq) ^ 2) = 10 ^ 15 * exp (ev baseV z) *
      (1 / 4 * (4 * (f0 * exp (z 4)) / (x0 * exp (z 0) * (y0 * exp (z 1))) -
        8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6)))) ^ 2) := by
    rw [K1_real, xA, xs, hD]
    field_simp
    ring
  have e2 : K6 * (exp (ev gS z) * (z 7 - dq) ^ 2) = 10 ^ 15 * exp (ev baseV z) *
      (1 / 4 * (8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6)))) ^ 2 *
        ((z 7 - d0) * exp (z 4 - z 5)) ^ 2) := by
    rw [K6_real, xS, cast_d]
    field_simp
  have e3 : cW * exp (ev gW z) = 10 ^ 15 * exp (ev baseV z) *
      (2 / (z0 * exp (z 6)) * (1 / (3 * (x0 * exp (z 0) * (u0 * exp (z 2))) ^ 2))) := by
    rw [cW_real, xW]
    field_simp
  have e4 : c1 * exp (ev g1 z) = 10 ^ 15 * exp (ev baseV z) *
      (1 / 4 * (2 / 3 / (x0 * exp (z 0) * (v0 * exp (z 3)) * (w0 * exp (z 5)) * (z0 * exp (z 6)))) ^ 2) := by
    rw [c1_real, x1]
    field_simp
  have e5 : c2 * exp (ev g2 z) = 10 ^ 15 * exp (ev baseV z) *
      (1 / 4 * (2 / 3 / (y0 * exp (z 1) * (u0 * exp (z 2)) * (w0 * exp (z 5)) * (z0 * exp (z 6)))) ^ 2) := by
    rw [c2_real, x2]
    field_simp
  have e6 : c3 * exp (ev g3 z) = 10 ^ 15 * exp (ev baseV z) *
      (1 / 4 * (79966 / (x0 * exp (z 0) * (y0 * exp (z 1)) * (f0 * exp (z 4)) * (z0 * exp (z 6)))) ^ 2) := by
    rw [c3_real, x3]
    field_simp
  have e7 : K6 / 25 * exp (ev gA z) * (dx ^ 2 + dy ^ 2) = 10 ^ 15 * exp (ev baseV z) *
      (1 / 100 * (8 / (u0 * exp (z 2) * (v0 * exp (z 3)) * (f0 * exp (z 4)) * (z0 * exp (z 6)))) ^ 2 *
        (dx ^ 2 + dy ^ 2)) := by
    rw [K6_real, xA]
    field_simp
    ring
  rw [e1, e2, e3, e4, e5, e6, e7, cl, classic]
  linarith

end RH.ReferenceWell
