import Mathlib

/-!
# Thesis chapter 4 (September text): the φ identities and the closed-form algebra

Tom, 2026-12-31: "all the phi identities as well, we need these weird ones to prove Langlands and the physics"; "again you have
a habit of flattening things". One theorem per identity, numbered as in `dag/plans/2026-12-31_thesis_ch4_lean_todo.md`, each
with the section of `docs/thesis_ch4_substrate_september_2026-09-25.md` it comes from. `φ = (1 + √5)/2`, `ψ = (1 − √5)/2`.
-/

set_option autoImplicit false

namespace RH.ThesisCh4.Phi

open Real Matrix

theorem s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s5_pos : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
theorem s5_gt_one : 1 < √5 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
theorem phi_eq : goldenRatio = (1 + √5) / 2 := rfl

/-- **110** (§4.5.2c). `(1 + φ²)(3 − φ) = 5`, so `cos²θ_W = 1/(1 + φ²) = (3 − φ)/5`. -/
theorem i110 : (1 + goldenRatio ^ 2) * (3 - goldenRatio) = 5 := by
  rw [goldenRatio_sq]; rw [phi_eq]; nlinarith [s5]

theorem i110' : 1 / (1 + goldenRatio ^ 2) = (3 - goldenRatio) / 5 := by
  have h := i110
  have hp : 0 < 1 + goldenRatio ^ 2 := by positivity
  rw [div_eq_div_iff hp.ne' (by norm_num)]
  linarith

/-- **112** (§4.1.4c, §4.1.9). The two normalised shells `1 ∓ 1/√5`: sum `2`, product `4/5`, ratio `φ²`. -/
theorem i112 : (1 - 1/√5) + (1 + 1/√5) = 2 ∧ (1 - 1/√5) * (1 + 1/√5) = 4/5 ∧
    (1 + 1/√5) / (1 - 1/√5) = goldenRatio ^ 2 := by
  have h5 := s5; have hp := s5_pos; have h1 := s5_gt_one
  refine ⟨by ring, ?_, ?_⟩
  · field_simp; nlinarith
  · rw [goldenRatio_sq, phi_eq]
    have hd : (0 : ℝ) < 1 - 1/√5 := by
      rw [sub_pos, div_lt_one hp]; exact h1
    rw [div_eq_iff hd.ne']
    field_simp
    nlinarith

/-- **113** (§4.5.2b). The outer shell `4φ² = 6 + 2√5`, ratio `φ² = φ + 1`. -/
theorem i113 : 4 * goldenRatio ^ 2 = 6 + 2 * √5 := by rw [goldenRatio_sq, phi_eq]; ring

/-- **114** (§4.5.2c). The Newman–Janis shift between the shells, `4φ² − 4 = 4φ`. -/
theorem i114 : 4 * goldenRatio ^ 2 - 4 = 4 * goldenRatio := by rw [goldenRatio_sq]; ring

/-- **115** (§4.1.9). `(5 + √5)(5 − √5) = 20` and `20 · 4/5 = 16`, the mirror kernel on every root. -/
theorem i115 : (5 + √5) * (5 - √5) = 20 ∧ (20 : ℝ) * (4/5) = 16 := by
  constructor
  · nlinarith [s5]
  · norm_num

/-- **116** (§4.5.6 point 5). The golden shell's field norm `(6 + 2√5)(6 − 2√5) = 16 = σ₁²`. -/
theorem i116 : (6 + 2 * √5) * (6 - 2 * √5) = 16 := by nlinarith [s5]

/-- **117** (the rewrite of §4.5.6). The Galois trace separates the shells: `12` on the golden shell, `8` on the rational one. -/
theorem i117 : (6 + 2 * √5) + (6 - 2 * √5) = 12 ∧ (4 : ℝ) + 4 = 8 := by constructor <;> ring

/-- The norm on `ℤ[φ]`. -/
def nrm (a b : ℤ) : ℤ := a ^ 2 + a * b - b ^ 2

/-- **118** (§4.5.2c). `N(a + bφ) = (a + bφ)(a + bψ) = a² + ab − b²`. -/
theorem i118_norm (a b : ℤ) : ((a : ℝ) + b * goldenRatio) * (a + b * goldenConj) = nrm a b := by
  have h1 := goldenRatio_add_goldenConj
  have h2 := goldenRatio_mul_goldenConj
  simp only [nrm]; push_cast
  linear_combination (a * b : ℝ) * h1 + (b ^ 2 : ℝ) * h2

/-- **118** (§4.5.2c). The inflation norms: `N(2) = 4`, `N(2 + φ) = 5`, `N(3 + 2φ) = 11`. -/
theorem i118 : nrm 2 0 = 4 ∧ nrm 2 1 = 5 ∧ nrm 3 2 = 11 := by decide

/-- **119** (§4.5.2b). The nonzero entries of `R` are units: `N(±1) = 1`, `N(φ) = −1`, `N(1/φ) = N(−1 + φ) = −1`,
`N(φ²) = N(1 + φ) = 1`. -/
theorem i119 : nrm 1 0 = 1 ∧ nrm (-1) 0 = 1 ∧ nrm 0 1 = -1 ∧ nrm (-1) 1 = -1 ∧ nrm 1 1 = 1 := by decide

/-- **125** (§4.5.2d). At `cos θ = 1/√5` (the cell's extremality direction) the two-state odds `(1 + c)/(1 − c)` are `φ²`,
`p₀p₁ = (1 − c²)/4 = 1/5` and `sin²θ = 4/5`. -/
theorem i125 : (1 + 1/√5) / (1 - 1/√5) = goldenRatio ^ 2 ∧ (1 - (1/√5) ^ 2) / 4 = 1/5 ∧ 1 - (1/√5) ^ 2 = 4/5 := by
  refine ⟨i112.2.2, ?_, ?_⟩
  · rw [div_pow, s5]; norm_num
  · rw [div_pow, s5]; norm_num

/-- **126** (§4.5.2d). At the magic angle `cos θ = 1/√3` the odds are `2 + √3`. -/
theorem i126 : (1 + 1/√3) / (1 - 1/√3) = 2 + √3 := by
  have h3 := s3
  have hp : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h1 : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd : (0 : ℝ) < 1 - 1/√3 := by rw [sub_pos, div_lt_one hp]; exact h1
  rw [div_eq_iff hd.ne']
  field_simp
  nlinarith

/-- **128** (§4.3.2). The small icosahedron `t = 1/φ`: the twist `(1 + t)²/(4(t² − t + 1)) = (7 + 3√5)/16` (the same value as at
`t = φ`), and the octahedron-referenced twist `(2 − t)²/(4(t² − t + 1)) = 5/8`. -/
theorem i128 : (1 + goldenRatio⁻¹) ^ 2 / (4 * ((goldenRatio⁻¹) ^ 2 - goldenRatio⁻¹ + 1)) = (7 + 3 * √5) / 16 ∧
    (2 - goldenRatio⁻¹) ^ 2 / (4 * ((goldenRatio⁻¹) ^ 2 - goldenRatio⁻¹ + 1)) = 5 / 8 := by
  have h5 := s5
  rw [inv_goldenRatio, goldenConj]
  have hd : 0 < 4 * ((-((1 - √5) / 2)) ^ 2 - -((1 - √5) / 2) + 1) := by nlinarith [s5_pos]
  constructor
  · rw [div_eq_div_iff hd.ne' (by norm_num)]; nlinarith
  · rw [div_eq_div_iff hd.ne' (by norm_num)]; nlinarith

/-- **136** (§4.3.3, the thermal depth). `L₈ = φ⁸ + ψ⁸ = 47`. -/
theorem i136 : goldenRatio ^ 8 + goldenConj ^ 8 = 47 := by
  have a := goldenRatio_sq
  have b := goldenConj_sq
  have h1 := goldenRatio_add_goldenConj
  have e1 : goldenRatio ^ 8 = 21 * goldenRatio + 13 := by
    have : goldenRatio ^ 8 = (goldenRatio ^ 2) ^ 4 := by ring
    rw [this, a]; nlinarith [a]
  have e2 : goldenConj ^ 8 = 21 * goldenConj + 13 := by
    have : goldenConj ^ 8 = (goldenConj ^ 2) ^ 4 := by ring
    rw [this, b]; nlinarith [b]
  rw [e1, e2]; linarith

/-- **136** (§4.3.3). The Fibonacci square `F₁₂ = 144 = 12²`. -/
theorem i136_fib : Nat.fib 12 = 144 ∧ 144 = 12 ^ 2 := by decide

/-- **140** (§4.1.4d). `SU(2)₃`: the quantum dimension `2 cos(π/5) = φ`, the Fibonacci fusion `ε² = 1 + ε` at `ε = φ`, and
`D² = 1 + φ² = φ√5`. -/
theorem i140 : 2 * Real.cos (π / 5) = goldenRatio ∧ goldenRatio ^ 2 = 1 + goldenRatio ∧
    1 + goldenRatio ^ 2 = goldenRatio * √5 := by
  refine ⟨?_, by rw [goldenRatio_sq]; ring, ?_⟩
  · rw [Real.cos_pi_div_five, phi_eq]; ring
  · rw [goldenRatio_sq, phi_eq]; nlinarith [s5]

/-- **141** (§4.3.7). `2 cos 72° = 1/φ`, `2 cos 144° = −φ`; the pentagon–hexagon mismatch `72° − 60° = 12°` and `360/12 = 30 = h(E₈)`. -/
theorem i141 : 2 * Real.cos (2 * π / 5) = goldenRatio⁻¹ ∧ 2 * Real.cos (4 * π / 5) = -goldenRatio ∧
    (72 : ℕ) - 60 = 12 ∧ 360 / 12 = 30 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have : Real.cos (2 * π / 5) = 2 * Real.cos (π / 5) ^ 2 - 1 := by
      rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul]
    rw [this, Real.cos_pi_div_five, inv_goldenRatio, goldenConj]
    nlinarith [s5]
  · have : Real.cos (4 * π / 5) = -Real.cos (π / 5) := by
      rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub]
    rw [this, Real.cos_pi_div_five, phi_eq]; ring

/-- **144** (§4.1.9, §4.6.6). The gravitational depth `214 = 2 · 107` and the prefactor `25/27 = (25/21)(21/27)`. -/
theorem i144 : (214 : ℕ) = 2 * 107 ∧ (25 / 27 : ℚ) = (25 / 21) * (21 / 27) := by norm_num

/-! ## Kerr landmarks (§4.1.5–4.1.6) -/

/-- **27** (§4.1.5, OB-01). The retrograde photon orbit and ISCO of extremal Kerr: `y³ − 3y − 2 = (y − 2)(y + 1)²` and
`y⁴ − 6y² − 8y − 3 = (y − 3)(y + 1)³`, so `y = √x = 2, 3` and `x = 4, 9`. -/
theorem i27 (y : ℝ) : y ^ 3 - 3 * y - 2 = (y - 2) * (y + 1) ^ 2 ∧ y ^ 4 - 6 * y ^ 2 - 8 * y - 3 = (y - 3) * (y + 1) ^ 3 := by
  constructor <;> ring

/-- **27** (§4.1.5). The frequencies at the landmarks: `MΩ₋ = −1/(x^{3/2} − 1)` is `−1/7` at `x = 4` and `−1/26` at `x = 9`;
`MΩ₊ = 1/(x^{3/2} + 1)` is `1/9`, `1/28` there; the periods `x^{3/2} + 1 = 2, 9, 28` at `x = 1, 4, 9`. -/
theorem i27_freq : -(1 : ℝ) / (2 ^ 3 - 1) = -1/7 ∧ -(1 : ℝ) / (3 ^ 3 - 1) = -1/26 ∧ (1 : ℝ) / (2 ^ 3 + 1) = 1/9 ∧
    (1 : ℝ) / (3 ^ 3 + 1) = 1/28 ∧ (1 : ℝ) ^ 3 + 1 = 2 ∧ (2 : ℝ) ^ 3 + 1 = 9 ∧ (3 : ℝ) ^ 3 + 1 = 28 := by norm_num

/-- **29** (§4.1.6). The extremal Kerr–Schild profile `2r/(r² + cos²θ)` at `r = 1, 2, 4, 9`: equatorial `2, 1, 1/2, 2/9`, polar
`1, 4/5, 8/17, 9/41`. -/
theorem i29 : (2 * 1 / (1 ^ 2 + 0) : ℚ) = 2 ∧ (2 * 2 / (2 ^ 2 + 0) : ℚ) = 1 ∧ (2 * 4 / (4 ^ 2 + 0) : ℚ) = 1/2 ∧
    (2 * 9 / (9 ^ 2 + 0) : ℚ) = 2/9 ∧ (2 * 1 / (1 ^ 2 + 1) : ℚ) = 1 ∧ (2 * 2 / (2 ^ 2 + 1) : ℚ) = 4/5 ∧
    (2 * 4 / (4 ^ 2 + 1) : ℚ) = 8/17 ∧ (2 * 9 / (9 ^ 2 + 1) : ℚ) = 9/41 := by norm_num

/-- **30** (§4.1.9). Kerr's Hawking temperature: with `r± = M(1 ± ε)` and `a² = M²(1 − ε²)`,
`(r₊ − r₋)/(4π(r₊² + a²)) = ε/(4πM(1 + ε))`. -/
theorem i30 {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) :
    (M * (1 + ε) - M * (1 - ε)) / (4 * π * ((M * (1 + ε)) ^ 2 + M ^ 2 * (1 - ε ^ 2))) = ε / (4 * π * M * (1 + ε)) := by
  have hp := Real.pi_pos
  have e : (M * (1 + ε)) ^ 2 + M ^ 2 * (1 - ε ^ 2) = 2 * M ^ 2 * (1 + ε) := by ring
  rw [e, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **153** (§4.3.3). The Kerr–Newman discriminant `r² − 2Mr + a² + Q² = (r − M)² − Ξ`, `Ξ = M² − a² − Q²`. -/
theorem i153 (r M a Q : ℝ) : r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2 = (r - M) ^ 2 - (M ^ 2 - a ^ 2 - Q ^ 2) := by ring

/-! ## Parity of `H(p)` (§4.1.4c) -/

/-- The classical count `H(12q + r) = q + ε(r)`, `ε = 0, 1, 1, 2` at `r = 1, 5, 7, 11` (and `(24k + s) mod 12 = s mod 12`). -/
def eps12 (r : ℕ) : ℕ := if r = 1 then 0 else if r = 5 then 1 else if r = 7 then 1 else 2

/-- **23** (§4.1.4c). **The parity of `H(p)` is fixed by `p mod 24`**: with `p = 24k + s`, `H` is odd exactly when
`s ∈ {5, 7, 13, 23}`. -/
theorem i23 (k s : ℕ) (hs : s ∈ ({1, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) :
    Odd ((24 * k + s) / 12 + eps12 (s % 12)) ↔ s ∈ ({5, 7, 13, 23} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eps12, Nat.odd_iff] <;> omega

/-! ## The sheet (§4.3.3) -/

/-- **55** (§4.3.3). The flattening height: `R(s) = [a₁ − o(s) | a₂ − o(s) | a₃ − o(s)]` with `o(s) = (1 − s)(2/3)(1, 1, 1)`
has `det R(s) = −2s`; so the sheet `s = 0` has rank 2 and the mirror `s ↦ −s` reverses the orientation. -/
theorem i55 (s : ℝ) :
    let o := (1 - s) * (2 / 3)
    (!![1 - o, 1 - o, 0 - o; 1 - o, 0 - o, 1 - o; 0 - o, 1 - o, 1 - o] : Matrix (Fin 3) (Fin 3) ℝ).det = -2 * s := by
  intro o
  rw [Matrix.det_fin_three]
  simp [o]
  ring

/-- **56** (§4.3.3, receipt 189). The phase energies `ε₅ = 0`, `ε₃ = 2(μ − u)`, `ε₂ = 2μ + 1 − 3u`: the two decisive
differences `ε₃ − ε₅ = 2(μ − u)` and `ε₂ − ε₃ = 1 − u = δ_KN`. -/
theorem i56 (μ u : ℝ) : 2 * (μ - u) - 0 = 2 * (μ - u) ∧ (2 * μ + 1 - 3 * u) - 2 * (μ - u) = 1 - u := by
  constructor <;> ring

/-- **56** (§4.3.3). The sheet Hessian: with `Γ(u) = 4(√3 − 1)(u − μ)/(1 − μ)`, `4(1 − √3) + Γ(u) = −4(√3 − 1)(1 − u)/(1 − μ)`
(the second derivative of `(y − √3)² + (Γ/4)(y² − 1)` at the sheet, where `y = 1`, `y′ = 0`, `y″ = 2`). -/
theorem i56_hessian (μ u : ℝ) (hμ : μ < 1) :
    4 * (1 - √3) + 4 * (√3 - 1) * (u - μ) / (1 - μ) = -(4 * (√3 - 1)) * (1 - u) / (1 - μ) := by
  have h : (1 - μ) ≠ 0 := by linarith
  field_simp
  ring

/-- **59** (SP-04). The collective sheet: `4(m² − mj + j²) = (2m − j)² + 3j²`, so `m² − mj + j² ≥ 1` for every nonzero integer
pair, with equality at the six nearest displacements. -/
theorem i59 (m j : ℤ) (h : (m, j) ≠ (0, 0)) : 1 ≤ m ^ 2 - m * j + j ^ 2 := by
  have : 4 * (m ^ 2 - m * j + j ^ 2) = (2 * m - j) ^ 2 + 3 * j ^ 2 := by ring
  by_contra hc
  push_neg at hc
  have hj : j = 0 := by nlinarith [sq_nonneg (2 * m - j), sq_nonneg j]
  subst hj
  have : m = 0 := by nlinarith
  exact h (by simp [this])

theorem i59_six : ∀ p ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)),
    p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 1 := by decide

/-- **64** (§4.3.3, receipt 194). The perfect square `−½(x + λy)² = −½x² − λxy − (λ²/2)y²` locks its coefficients:
`B² = 4AC`. -/
theorem i64 (x y lam : ℝ) : -(1/2) * (x + lam * y) ^ 2 = -(1/2) * x ^ 2 + (-lam) * x * y + (-(lam ^ 2 / 2)) * y ^ 2 ∧
    (-lam) ^ 2 = 4 * (-(1/2)) * (-(lam ^ 2 / 2)) := by
  constructor <;> ring

/-- **80** (§4.5.2d). The shell adjacency `32I + 24σ_x` has eigenvalues `56` and `8` on `(|0⟩ ± |1⟩)/√2`. -/
theorem i80 : (!![32, 24; 24, 32] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 1] = (56 : ℤ) • ![1, 1] ∧
    (!![32, 24; 24, 32] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, -1] = (8 : ℤ) • ![1, -1] := by
  constructor <;> decide

/-- **97** (§4.6.5). The mode gas term by term: with `u = 1/x`, `x/(x − λ) − 1 = λ/(x − λ) = uλ/(1 − uλ)`, the occupation. -/
theorem i97 {x lam : ℝ} (hx : x ≠ 0) (hxl : x ≠ lam) :
    x / (x - lam) - 1 = lam / (x - lam) ∧ lam / (x - lam) = (1 / x) * lam / (1 - (1 / x) * lam) := by
  have h : x - lam ≠ 0 := sub_ne_zero.2 hxl
  constructor
  · field_simp; ring
  · field_simp

/-- **97** (§4.6.6). The flip-cost coordinate `x_q(s) = q^s + q^{1−s}`: `q + 1` at the photon `s = 1` and `2√q` at `s = ½`. -/
theorem i97_flip {q : ℝ} (hq : 0 < q) : q ^ (1 : ℝ) + q ^ (1 - 1 : ℝ) = q + 1 ∧
    q ^ (1/2 : ℝ) + q ^ (1 - 1/2 : ℝ) = 2 * √q := by
  constructor
  · simp
  · rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]; ring

/-- **151** (§4.1.8b). The digit vector `c* = (1, −2, 16, −8, −97, 113, 35, −26)` has norm `24404`. -/
theorem i151 : (1 : ℤ) ^ 2 + (-2) ^ 2 + 16 ^ 2 + (-8) ^ 2 + (-97) ^ 2 + 113 ^ 2 + 35 ^ 2 + (-26) ^ 2 = 24404 := by norm_num

end RH.ThesisCh4.Phi
