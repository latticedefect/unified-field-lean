import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 12 (September text), §12.1.6–12.1.6b: the effective bounce, the free boundary and the shear threshold

The chapter's effective flat Friedmann model with dust `M`, radiation `R_r`, vacuum `Lv` and a negative stiff term `−S a⁻⁶`
(`C = 8πG/3`). Everything here is conditional on that effective source, as the chapter says: the stiff term is inserted,
not derived from the seven negative modes.

* **The dust bounce** (`dust_solution`, `dust_even`, `dust_hdot`, `ha3`, `dust_sign`): `V = a³` obeys `V̇² = 9C(MV − S)` with the
  exact even solution `V(t) = S/M + (9/4)CMt²`; `a_min³ = S/M`; `Ḣ(0) = 3CM²/(2S) > 0`; `Ha³ = (3/2)CMt`, so the
  gravitational boundary momentum vanishes at the bounce; `H² < 0` below `a_min`.
* **The chapter's table** (`table_values`): its `H²` row is `100(x⁻³ − x⁻⁶)` at `x = a/a_min`.
* **Radiation and vacuum** (`turning_unique`, `hdot_min`, `radiation_min`): for `M, R_r, Lv ≥ 0`, one positive, and `S > 0`,
  `Ma³ + R_r a² + (Lv/3C)a⁶ = S` has exactly one positive root, `H² < 0` below it, and there
  `Ḣ = 3CM/(2a³) + CR_r/a⁴ + Lv > 0`; with radiation alone `a_min² = S/R_r`.
* **Boyle–Turok's positive-curvature root** (`bt_root`).
* **Curvature** (`bounce_curvature`, `curvature_unbounded`): `R(0) = 6Ḣ(0) = 9CM²/S = 24πGM²/S`, unbounded across the family as
  `S → 0`.
* **Mean expansion is not the tensor condition** (`traceless_counter`).
* **ECKS and the surrogate** (`ecks_coefficient`, `surrogate_density`): `ρ_spin = −κn₀²/(32a⁶)`; `ρ_χ = −q²/(2a⁶)`.
* **Bianchi I** (`bianchi_solution`, `bianchi_threshold`, `momentum_norm`, `momentum_zero_iff`, `shear_norm`, `ratio_const`): the
  mean bounce survives for `CS > Σ²/3` with `a³ = (CS − Σ²/3)/(CM) + (9/4)CMt²`; `‖a³(σ − 2Hδ)‖² = a⁶(‖σ‖² + 12H²)` for
  traceless `σ`, zero only at `H = 0`, `σ = 0`; the diagonal shear keeps norm `2Σ²`; stiff and shear terms keep a constant ratio.
-/

set_option autoImplicit false

namespace RH.ThesisCh12.Bounce

open Real

/-! ## 1. The dust bounce -/

/-- The dust volume `V(t) = S/M + (9/4)CMt²`. -/
noncomputable def vol (C M S t : ℝ) : ℝ := S / M + 9 / 4 * C * M * t ^ 2

theorem hasDerivAt_vol (C M S t : ℝ) : HasDerivAt (vol C M S) (9 / 2 * C * M * t) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul (9 / 4 * C * M)).const_add (S / M)
  refine h.congr_deriv ?_
  first | (norm_num; ring) | norm_num

/-- **The exact dust solution**: `V̇² = 9C(MV − S)`, and `V(0) = S/M` is `a_min³`. -/
theorem dust_solution (C M S t : ℝ) (hM : M ≠ 0) :
    (9 / 2 * C * M * t) ^ 2 = 9 * C * (M * vol C M S t - S) ∧ vol C M S 0 = S / M := by
  refine ⟨?_, by simp [vol]⟩
  unfold vol; field_simp <;> ring

/-- **The solution is even**: the smooth continuation through the bounce, not an odd one through `a = 0`. -/
theorem dust_even (C M S t : ℝ) : vol C M S (-t) = vol C M S t := by unfold vol; ring

/-- **`Ḣ(0) = 3CM²/(2S) > 0`** for `H = V̇/(3V)`. -/
theorem dust_hdot {C M S : ℝ} (hC : 0 < C) (hM : 0 < M) (hS : 0 < S) :
    HasDerivAt (fun t => (9 / 2 * C * M * t) / (3 * vol C M S t)) (3 * C * M ^ 2 / (2 * S)) 0 ∧
      0 < 3 * C * M ^ 2 / (2 * S) := by
  refine ⟨?_, by positivity⟩
  have hn : HasDerivAt (fun t => 9 / 2 * C * M * t) (9 / 2 * C * M) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (9 / 2 * C * M)
  have hd : HasDerivAt (fun t => 3 * vol C M S t) (3 * (9 / 2 * C * M * 0)) 0 := (hasDerivAt_vol C M S 0).const_mul 3
  have h0 : 3 * vol C M S 0 ≠ 0 := by
    have : 0 < S / M := div_pos hS hM
    have : 0 < 3 * (S / M + 9 / 4 * C * M * 0 ^ 2) := by positivity
    exact this.ne'
  refine (hn.div hd h0).congr_deriv ?_
  unfold vol; field_simp <;> ring

/-- **`Ha³ = (3/2)CMt → 0`**: at the bounce the gravitational boundary momentum vanishes. -/
theorem ha3 {C M S : ℝ} (hM : 0 < M) (hS : 0 < S) (hC : 0 ≤ C) (t : ℝ) :
    (9 / 2 * C * M * t) / (3 * vol C M S t) * vol C M S t = 3 / 2 * C * M * t := by
  have : 0 < vol C M S t := by unfold vol; positivity
  field_simp <;> ring

/-- **Below `a_min` the Friedmann equation has no real solution**: `H² = C(M/a³ − S/a⁶) = C(Ma³ − S)/a⁶` is negative exactly
when `a³ < S/M`. -/
theorem dust_sign {C M S a : ℝ} (hC : 0 < C) (hM : 0 < M) (ha : 0 < a) :
    C * (M / a ^ 3 - S / a ^ 6) = C * (M * a ^ 3 - S) / a ^ 6 ∧
      (C * (M / a ^ 3 - S / a ^ 6) < 0 ↔ a ^ 3 < S / M) := by
  have h6 : 0 < a ^ 6 := by positivity
  have e : C * (M / a ^ 3 - S / a ^ 6) = C * (M * a ^ 3 - S) / a ^ 6 := by field_simp <;> ring
  refine ⟨e, ?_⟩
  rw [e, div_lt_iff₀ h6, zero_mul, lt_div_iff₀ hM]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := mul_nonneg hC.le (by linarith : 0 ≤ M * a ^ 3 - S)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hC (by linarith)

/-- **The chapter's table** is `100(x⁻³ − x⁻⁶)`: `−5600`, `−27100000/531441 ≈ −51`, `0`, `15200/729 ≈ 20.9`,
`2600/729 ≈ 3.57`, `0.0999 ≈ 0.10` at `x = 0.5, 0.9, 1, 1.5, 3, 10`. -/
theorem table_values :
    (100 * ((1 / 2 : ℚ)⁻¹ ^ 3 - (1 / 2)⁻¹ ^ 6) = -5600) ∧
    (100 * ((9 / 10 : ℚ)⁻¹ ^ 3 - (9 / 10)⁻¹ ^ 6) = -27100000 / 531441) ∧
    (100 * ((1 : ℚ)⁻¹ ^ 3 - 1⁻¹ ^ 6) = 0) ∧
    (100 * ((3 / 2 : ℚ)⁻¹ ^ 3 - (3 / 2)⁻¹ ^ 6) = 15200 / 729) ∧
    (100 * ((3 : ℚ)⁻¹ ^ 3 - 3⁻¹ ^ 6) = 2600 / 729) ∧
    (100 * ((10 : ℚ)⁻¹ ^ 3 - 10⁻¹ ^ 6) = 999 / 10000) := by
  norm_num

/-! ## 2. Radiation and vacuum -/

/-- The turning polynomial `Ma³ + R a² + L a⁶`, `L = Lv/(3C)`. -/
def turn (M R L a : ℝ) : ℝ := M * a ^ 3 + R * a ^ 2 + L * a ^ 6

theorem turn_strictMono {M R L : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hL : 0 ≤ L) (hpos : 0 < M ∨ 0 < R ∨ 0 < L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : turn M R L a < turn M R L b := by
  unfold turn
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  rcases hpos with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_left h2.le hR, mul_le_mul_of_nonneg_left h6.le hL]
  · nlinarith [mul_le_mul_of_nonneg_left h3.le hM, mul_le_mul_of_nonneg_left h6.le hL]
  · nlinarith [mul_le_mul_of_nonneg_left h3.le hM, mul_le_mul_of_nonneg_left h2.le hR]

/-- **The turning point is unique**: for `M, R, L ≥ 0`, one positive, and `S > 0`, there is exactly one `a > 0` with
`Ma³ + Ra² + La⁶ = S`; below it the left side is `< S`. -/
theorem turning_unique {M R L S : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hL : 0 ≤ L) (hpos : 0 < M ∨ 0 < R ∨ 0 < L)
    (hS : 0 < S) :
    ∃! a : ℝ, 0 < a ∧ turn M R L a = S := by
  set K := M + R + L with hK
  have hKpos : 0 < K := by rcases hpos with h | h | h <;> linarith
  set b := max 1 (S / K + 1) with hb
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb2 : S / K + 1 ≤ b := le_max_right _ _
  have hfb : S < turn M R L b := by
    unfold turn
    have e2 : b ≤ b ^ 2 := by nlinarith
    have e3 : b ^ 2 ≤ b ^ 3 := by nlinarith
    have e6 : b ^ 3 ≤ b ^ 6 := by
      have : (1 : ℝ) ≤ b ^ 3 := one_le_pow₀ hb1
      nlinarith
    have hSK : S < K * b := by
      have := (div_lt_iff₀ hKpos).mp (show S / K < b by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (e2.trans e3) hM, mul_le_mul_of_nonneg_left e2 hR,
      mul_le_mul_of_nonneg_left (e2.trans (e3.trans e6)) hL]
  have hcont : ContinuousOn (turn M R L) (Set.Icc 0 b) := by unfold turn; fun_prop
  have h0 : turn M R L 0 = 0 := by simp [turn]
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by linarith) hcont ⟨by rw [h0]; exact hS.le, hfb.le⟩
  have ha0 : 0 < a := by
    rcases ha.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hfa; linarith
  refine ⟨a, ⟨ha0, hfa⟩, ?_⟩
  rintro c ⟨hc0, hfc⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := turn_strictMono hM hR hL hpos hc0.le h; linarith
  · have := turn_strictMono hM hR hL hpos ha0.le h; linarith

/-- **`Ḣ` at the turning point.** With `H = 0`, the Raychaudhuri form `Ḣ = −(C/2)(ρ + 3p) + Lv/3` for dust, radiation and the
stiff term (`ρ + 3p = M/a³ + 2R/a⁴ − 4S/a⁶`) and `S = Ma³ + Ra² + (Lv/3C)a⁶` give `Ḣ = 3CM/(2a³) + CR/a⁴ + Lv`, positive. -/
theorem hdot_min {C M R Lv a : ℝ} (hC : 0 < C) (ha : 0 < a) (hM : 0 ≤ M) (hR : 0 ≤ R) (hLv : 0 ≤ Lv)
    (hpos : 0 < M ∨ 0 < R ∨ 0 < Lv) :
    let S := M * a ^ 3 + R * a ^ 2 + Lv / (3 * C) * a ^ 6;
    -(C / 2) * (M / a ^ 3 + 2 * R / a ^ 4 - 4 * S / a ^ 6) + Lv / 3 = 3 * C * M / (2 * a ^ 3) + C * R / a ^ 4 + Lv ∧
      0 < 3 * C * M / (2 * a ^ 3) + C * R / a ^ 4 + Lv := by
  intro S
  constructor
  · simp only [S]; field_simp <;> ring
  · rcases hpos with h | h | h
    · have : 0 < 3 * C * M / (2 * a ^ 3) := by positivity
      have : 0 ≤ C * R / a ^ 4 := by positivity
      linarith
    · have : 0 ≤ 3 * C * M / (2 * a ^ 3) := by positivity
      have : 0 < C * R / a ^ 4 := by positivity
      linarith
    · have : 0 ≤ 3 * C * M / (2 * a ^ 3) := by positivity
      have : 0 ≤ C * R / a ^ 4 := by positivity
      linarith

/-- **Radiation alone**: `R a² = S` gives `a_min² = S/R`, not the dust cube root. -/
theorem radiation_min {R S a : ℝ} (hR : 0 < R) (h : turn 0 R 0 a = S) : a ^ 2 = S / R := by
  unfold turn at h
  rw [eq_div_iff hR.ne']; linarith

/-- **Boyle–Turok's positive-curvature branch**: `y = (3κ + √(9κ² − 4λr))/(2λ)` solves `λy² − 3κy + r = 0`. -/
theorem bt_root {κ lam r : ℝ} (hl : lam ≠ 0) (hD : 0 ≤ 9 * κ ^ 2 - 4 * lam * r) :
    lam * ((3 * κ + Real.sqrt (9 * κ ^ 2 - 4 * lam * r)) / (2 * lam)) ^ 2 -
      3 * κ * ((3 * κ + Real.sqrt (9 * κ ^ 2 - 4 * lam * r)) / (2 * lam)) + r = 0 := by
  have hs := Real.sq_sqrt hD
  generalize Real.sqrt (9 * κ ^ 2 - 4 * lam * r) = s at hs ⊢
  have e : lam * ((3 * κ + s) / (2 * lam)) ^ 2 - 3 * κ * ((3 * κ + s) / (2 * lam)) + r =
      (s ^ 2 - (9 * κ ^ 2 - 4 * lam * r)) / (4 * lam) := by
    field_simp <;> ring
  rw [e, hs, sub_self, zero_div]

/-! ## 3. Curvature -/

/-- **`R(0) = 6Ḣ(0) = 9CM²/S = 24πGM²/S`** (`R = 6(Ḣ + 2H²)` at `H = 0`, `C = 8πG/3`). -/
theorem bounce_curvature {G M S : ℝ} (hS : S ≠ 0) :
    let C := 8 * π * G / 3
    6 * (3 * C * M ^ 2 / (2 * S) + 2 * 0 ^ 2) = 9 * C * M ^ 2 / S ∧ 9 * C * M ^ 2 / S = 24 * π * G * M ^ 2 / S := by
  intro C
  constructor
  · field_simp <;> ring
  · simp only [C]; field_simp <;> ring

/-- **The bounce curvature is unbounded across the family**: for every bound there is `S > 0` past it. -/
theorem curvature_unbounded {C M : ℝ} (hC : 0 < C) (hM : 0 < M) (B : ℝ) : ∃ S : ℝ, 0 < S ∧ B < 9 * C * M ^ 2 / S := by
  have hk : 0 < 9 * C * M ^ 2 := by positivity
  refine ⟨9 * C * M ^ 2 / (|B| + 1), by positivity, ?_⟩
  have hb : 0 < |B| + 1 := by positivity
  have : 9 * C * M ^ 2 / (9 * C * M ^ 2 / (|B| + 1)) = |B| + 1 := by field_simp
  rw [this]; linarith [le_abs_self B]

/-- **Mean expansion is not the tensor condition**: `K = diag(s, −s, 0)` has trace zero and is nonzero for `s ≠ 0`. -/
theorem traceless_counter {s : ℝ} (hs : s ≠ 0) :
    (Matrix.diagonal ![s, -s, 0]).trace = 0 ∧ Matrix.diagonal ![s, -s, 0] ≠ 0 := by
  refine ⟨by simp [Matrix.trace, Fin.sum_univ_three], ?_⟩
  intro h
  have := congrFun (congrFun h 0) 0
  exact hs (by simpa using this)

/-! ## 4. ECKS, the surrogate, Bianchi I -/

/-- **The ECKS coefficient**: `s² = n²/8`, `ρ = −κs²/4` and `n = n₀a⁻³` give `ρ = −(κn₀²/32)a⁻⁶`. -/
theorem ecks_coefficient {κ n₀ a : ℝ} (ha : a ≠ 0) :
    let n := n₀ / a ^ 3
    let s2 := n ^ 2 / 8;
    -(κ * s2 / 4) = -(κ * n₀ ^ 2 / 32) / a ^ 6 := by
  intro n s2
  simp only [n, s2]; field_simp <;> ring

/-- **The wrong-sign scalar**: `a³χ̇ = q` gives `ρ = −χ̇²/2 = −q²/(2a⁶)`. -/
theorem surrogate_density {q a : ℝ} (ha : a ≠ 0) : -((q / a ^ 3) ^ 2 / 2) = -(q ^ 2 / (2 * a ^ 6)) := by
  field_simp <;> ring

/-- **Bianchi I dust solution**: `V = (CS − Σ²/3)/(CM) + (9/4)CMt²` obeys `V̇² = 9C(MV − S_eff)`, `S_eff = S − Σ²/(3C)`. -/
theorem bianchi_solution {C M S Sg t : ℝ} (hC : C ≠ 0) (hM : M ≠ 0) :
    let V := (C * S - Sg ^ 2 / 3) / (C * M) + 9 / 4 * C * M * t ^ 2
    (9 / 2 * C * M * t) ^ 2 = 9 * C * (M * V - (S - Sg ^ 2 / (3 * C))) := by
  intro V; simp only [V]; field_simp <;> ring

/-- **The shear threshold**: `S_eff > 0` iff `CS > Σ²/3`. -/
theorem bianchi_threshold {C S Sg : ℝ} (hC : 0 < C) : 0 < S - Sg ^ 2 / (3 * C) ↔ Sg ^ 2 / 3 < C * S := by
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **The boundary momentum norm**: for traceless `σ`, `Σ_{ij}(σ_ij − 2Hδ_ij)² = Σ σ_ij² + 12H²`. -/
theorem momentum_norm (σ : Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) (htr : σ.trace = 0) :
    ∑ i, ∑ j, (σ i j - 2 * H * (if i = j then 1 else 0)) ^ 2 = ∑ i, ∑ j, σ i j ^ 2 + 12 * H ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr
  simp only [Fin.sum_univ_three, Fin.isValue]
  simp
  linear_combination (-4 * H) * htr

/-- **It vanishes only at `H = 0` and `σ = 0`.** -/
theorem momentum_zero_iff (σ : Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) :
    ∑ i, ∑ j, σ i j ^ 2 + 12 * H ^ 2 = 0 ↔ σ = 0 ∧ H = 0 := by
  constructor
  · intro h
    have hs : ∀ i j, σ i j ^ 2 ≤ ∑ i, ∑ j, σ i j ^ 2 := fun i j =>
      (Finset.single_le_sum (f := fun j => σ i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, σ i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
    have hS : 0 ≤ ∑ i, ∑ j, σ i j ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hH : H ^ 2 = 0 := by nlinarith [sq_nonneg H]
    refine ⟨?_, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hH⟩
    ext i j
    have := hs i j
    have : σ i j ^ 2 = 0 := by nlinarith [sq_nonneg (σ i j), sq_nonneg H]
    simpa using this
  · rintro ⟨rfl, rfl⟩; simp

/-- **The conserved diagonal shear keeps its norm**: `a⁶ · ‖diag(Σ, −Σ, 0)/a³‖² = 2Σ²`. -/
theorem shear_norm {Sg a : ℝ} (ha : a ≠ 0) : a ^ 6 * ((Sg / a ^ 3) ^ 2 + (-Sg / a ^ 3) ^ 2 + 0 ^ 2) = 2 * Sg ^ 2 := by
  field_simp <;> ring

/-- **Both terms scale as `a⁻⁶`**: their ratio `(Σ²/(3a⁶))/(CS/a⁶) = Σ²/(3CS)` does not depend on `a`. -/
theorem ratio_const {C S Sg a : ℝ} (hC : C ≠ 0) (hS : S ≠ 0) (ha : a ≠ 0) :
    (Sg ^ 2 / (3 * a ^ 6)) / (C * S / a ^ 6) = Sg ^ 2 / (3 * C * S) := by
  field_simp

end RH.ThesisCh12.Bounce
