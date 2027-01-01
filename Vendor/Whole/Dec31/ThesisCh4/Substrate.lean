import Mathlib

/-!
# Thesis chapter 4 (September text): the substrate's derivations

Tom, 2026-12-31: "not just eigenvalue anything that is good", "derivations and stuff". Each item is the chapter's derivation,
proved as stated (`docs/thesis_ch4_substrate_september_2026-09-25.md`; the list `dag/plans/2026-12-31_thesis_ch4_lean_todo.md`).

* **§4.1.2, golden extremality forces `d = 8`.** For the equal-spin Myers–Perry horizon function `X(r) = (r² + a²)^N − μ r^p`, a
  double root (`X = X′ = 0`) at `r₀ > 0` gives `2N r₀² = p (r₀² + a²)`, i.e. `(r₀/a)² = p/(2N − p)` (`extremal_ratio`). In even
  `d` (`N = (d − 2)/2`, `p = 1`) this is `1/(d − 3)` (`extremal_even`), and `(r₀/a)² = 1/5`, the golden value
  `1/(φ + 1/φ)²`, holds exactly at `d = 8` (`golden_extremality_iff`).
* **§4.5.2c, Wick against magic.** `tan² θ_W − tan² θ_magic = φ² − 2 = 1/φ`, `1/φ + 1/φ² = 1`, and the norm
  `N(q − φ²) = q² − 3q + 1` (`wick_magic_gap`, `golden_partition`, `norm_q_sub_phi_sq`).
* **§4.3.2, the jitterbug's contact switch.** The two distance classes `4t²` and `2(t² − t + 1)` tie exactly at `t² + t − 1 = 0`
  (`contact_switch`), the twist `cos²θ(t) = (1 + t)²/(4(t² − t + 1))` is `(7 + 3√5)/16` at `t = φ` (`twist_at_phi`), and the
  deformed tetrahedron has Gram determinant `(1 + t³)²` (`tetra_gram_det`).
* **SP-04, the clock obstruction.** A real 2 × 2 matrix commuting with the three-fold turn `R₃ = [[−1, 1], [−1, 0]]` is
  `aI + bR₃`, with discriminant `−3b² ≤ 0`; the golden block has discriminant `5`, so it does not commute with `R₃`
  (`commutes_R3`, `clock_obstruction`).
* **§4.5.6, the colour hop.** `P = ½(J − I)` has the balanced line as its `1`-eigenspace and the imbalance plane as its
  `−1/2`-eigenspace; the imbalance energy `cᵀ(I − P)c = ½((r − g)² + (g − b)² + (b − r)²)` (`colour_hop`, `imbalance_energy`).
* **§4.5.6 point 1, the Boyle–Turok–Vaibhav anomalies.** The three anomaly coefficients vanish exactly on the ray
  `(n_A : n_F : n_{s,1} : n_{s,0}) = (1 : 4 : 0 : 3)`, so at `n_A = 12` the content is `(12, 48, 0, 36)` (`btv_nullspace`).
* **§4.5.7, the golden chemical factor.** `det(I − uB_g + 2u²I) = 1 + u + 3u² + 2u³ + 4u⁴` (`golden_chemical_factor`).
-/

set_option autoImplicit false

namespace RH.ThesisCh4

open Real

/-! ## Golden extremality forces `d = 8` -/

/-- **The double-root condition.** If `X(r) = (r² + a²)^N − μ r^p` and its derivative vanish at `r > 0`, then
`2N r² = p (r² + a²)`. -/
theorem extremal_ratio {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) {a r μ : ℝ} (hr : 0 < r)
    (hX : (r ^ 2 + a ^ 2) ^ N - μ * r ^ p = 0)
    (hX' : (N : ℝ) * (r ^ 2 + a ^ 2) ^ (N - 1) * (2 * r) - μ * p * r ^ (p - 1) = 0) :
    2 * N * r ^ 2 = p * (r ^ 2 + a ^ 2) := by
  have hA : 0 < r ^ 2 + a ^ 2 := by positivity
  have hμ : μ * r ^ p = (r ^ 2 + a ^ 2) ^ N := by linarith
  have e1 : (r ^ 2 + a ^ 2) ^ N = (r ^ 2 + a ^ 2) ^ (N - 1) * (r ^ 2 + a ^ 2) := by
    rw [← pow_succ]; congr 1; omega
  have e2 : r ^ p = r ^ (p - 1) * r := by rw [← pow_succ]; congr 1; omega
  have key : (N : ℝ) * (r ^ 2 + a ^ 2) ^ (N - 1) * (2 * r) * r = μ * p * r ^ (p - 1) * r := by linear_combination r * hX'
  have : (r ^ 2 + a ^ 2) ^ (N - 1) * (2 * N * r ^ 2) = (r ^ 2 + a ^ 2) ^ (N - 1) * (p * (r ^ 2 + a ^ 2)) := by
    have h3 : μ * p * r ^ (p - 1) * r = p * (μ * r ^ p) := by rw [e2]; ring
    rw [h3, hμ, e1] at key
    linarith [key]
  exact mul_left_cancel₀ (pow_pos hA _).ne' this

/-- **In even dimension** (`N = (d − 2)/2` planes, `p = 1`), `(r₀/a)² = 1/(d − 3)`. -/
theorem extremal_even {d : ℕ} (hd : 4 ≤ d) (heven : Even d) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : 2 * ((d - 2) / 2 : ℕ) * r ^ 2 = 1 * (r ^ 2 + a ^ 2)) : (r / a) ^ 2 = 1 / ((d : ℝ) - 3) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : ((k + k - 2) / 2 : ℕ) = k - 1 := by omega
  rw [hk] at h
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hk1] at h
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hden : (0 : ℝ) < ((k + k : ℕ) : ℝ) - 3 := by push_cast; linarith
  rw [div_pow, div_eq_div_iff (by positivity) hden.ne']
  push_cast at hden ⊢
  nlinarith

/-- **The golden value `(r₀/a)² = 1/5 = 1/(φ + 1/φ)²` holds exactly at `d = 8`** among even `d ≥ 4`. -/
theorem golden_extremality_iff {d : ℕ} (hd : 4 ≤ d) : 1 / ((d : ℝ) - 3) = 1 / 5 ↔ d = 8 := by
  have h : (0 : ℝ) < (d : ℝ) - 3 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  constructor
  · intro e
    have : (d : ℝ) - 3 = 5 := by
      field_simp at e
      linarith
    exact_mod_cast (by linarith : (d : ℝ) = 8)
  · rintro rfl; norm_num

/-- `φ + 1/φ = √5`, so `1/(φ + 1/φ)² = 1/5`. -/
theorem phi_add_inv : goldenRatio + goldenRatio⁻¹ = √5 := by
  rw [inv_goldenRatio, goldenRatio, goldenConj]
  ring

/-! ## Wick against magic -/

/-- **The tan²-gap between the Wick angle (`tan = φ`) and the magic angle (`tan = √2`) is `1/φ`.** -/
theorem wick_magic_gap : goldenRatio ^ 2 - (√2) ^ 2 = goldenRatio⁻¹ := by
  rw [goldenRatio_sq, Real.sq_sqrt (by norm_num), inv_goldenRatio, goldenConj, goldenRatio]
  ring

/-- **The golden partition of the unit Hecke step**: `1/φ + 1/φ² = 1`. -/
theorem golden_partition : goldenRatio⁻¹ + (goldenRatio ^ 2)⁻¹ = 1 := by
  rw [← inv_pow, inv_goldenRatio, neg_sq, goldenConj_sq]
  ring

/-- **`N(q − φ²) = q² − 3q + 1`**, the golden polynomial `T² + T − 1` at `T = q − 2`. -/
theorem norm_q_sub_phi_sq (q : ℝ) : (q - goldenRatio ^ 2) * (q - goldenConj ^ 2) = q ^ 2 - 3 * q + 1 := by
  rw [goldenRatio_sq, goldenConj_sq]
  linear_combination (1 - q) * goldenRatio_add_goldenConj + goldenRatio_mul_goldenConj

/-! ## The jitterbug -/

/-- **The contact switch**: the classes `4t²` and `2(t² − t + 1)` are equal exactly when `t² + t − 1 = 0`. -/
theorem contact_switch (t : ℝ) : 4 * t ^ 2 = 2 * (t ^ 2 - t + 1) ↔ t ^ 2 + t - 1 = 0 := by
  constructor <;> intro h <;> linarith

/-- **The face twist at the icosahedron `t = φ`**: `(1 + φ)²/(4(φ² − φ + 1)) = (7 + 3√5)/16`. -/
theorem twist_at_phi : (1 + goldenRatio) ^ 2 / (4 * (goldenRatio ^ 2 - goldenRatio + 1)) = (7 + 3 * √5) / 16 := by
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenRatio_sq, goldenRatio]
  rw [div_eq_div_iff (by nlinarith [Real.sqrt_nonneg 5]) (by norm_num)]
  nlinarith [h5]

/-- **The deformed tetrahedron's Gram determinant is `(1 + t³)²`.** -/
theorem tetra_gram_det (t : ℝ) :
    (!![1 + t ^ 2, t, t; t, 1 + t ^ 2, t; t, t, 1 + t ^ 2] : Matrix (Fin 3) (Fin 3) ℝ).det = (1 + t ^ 3) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-! ## The clock obstruction -/

/-- The three-fold turn on the transverse plane, `R₃² + R₃ + I = 0`. -/
def R3 : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; -1, 0]

theorem R3_cube_root : R3 * R3 + R3 + 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R3, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **A matrix commuting with `R₃` is `aI + bR₃`.** -/
theorem commutes_R3 (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A * R3 = R3 * A) :
    A = A 1 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A 0 1 • R3 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [R3, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j; fin_cases i <;> fin_cases j <;> simp [R3] <;> linarith

/-- **The clock obstruction**: a real matrix commuting with `R₃` has discriminant `(tr A)² − 4 det A ≤ 0`, while the golden
block `[[0, −1], [−1, −1]]` has discriminant `5`; so the golden block does not commute with `R₃`. -/
theorem clock_obstruction (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A * R3 = R3 * A) : A.trace ^ 2 - 4 * A.det ≤ 0 := by
  rw [commutes_R3 A h]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, R3]
  nlinarith [sq_nonneg (A 0 1)]

theorem golden_block_not_commute : (!![0, -1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) * R3 ≠ R3 * !![0, -1; -1, -1] := by
  intro h
  have := clock_obstruction _ h
  simp [Matrix.trace_fin_two, Matrix.det_fin_two] at this
  norm_num at this

/-! ## The colour hop -/

/-- The colour hop: a red neighbour continues through green or blue with equal weight. -/
noncomputable def Pcol : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1/2, 1/2; 1/2, 0, 1/2; 1/2, 1/2, 0]

/-- **The balanced line is the `1`-eigenspace and the imbalance plane the `−1/2`-eigenspace.** -/
theorem colour_hop (c : Fin 3 → ℝ) :
    Pcol.mulVec c = (1/2 : ℝ) • ((c 0 + c 1 + c 2) • (fun _ => (1 : ℝ))) - (1/2 : ℝ) • c := by
  ext i; fin_cases i <;> simp [Pcol, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The imbalance energy** `cᵀ(I − P)c = ½((r − g)² + (g − b)² + (b − r)²)`. -/
theorem imbalance_energy (c : Fin 3 → ℝ) :
    c ⬝ᵥ (c - Pcol.mulVec c) = (1/2) * ((c 0 - c 1) ^ 2 + (c 1 - c 2) ^ 2 + (c 2 - c 0) ^ 2) := by
  simp [Pcol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-! ## The Boyle–Turok–Vaibhav anomalies -/

/-- **The three anomalies vanish exactly on the ray `(1 : 4 : 0 : 3)`** (vacuum energy, Euler, Weyl², as quoted in §4.5.6). -/
theorem btv_nullspace (nA nF n1 n0 : ℝ) :
    (2 * nA - 2 * nF + n1 + 2 * n0 = 0 ∧ 62 * nA + 11/2 * nF + n1 - 28 * n0 = 0 ∧ 12 * nA + 3 * nF + n1 - 8 * n0 = 0) ↔
      (nF = 4 * nA ∧ n1 = 0 ∧ n0 = 3 * nA) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2 h3
    refine ⟨by ring, by ring, by ring⟩

theorem btv_content : (12 : ℝ) * 4 = 48 ∧ (12 : ℝ) * 3 = 36 := by norm_num

/-! ## The golden chemical factor -/

/-- **`det(I − uB_g + 2u²I) = 1 + u + 3u² + 2u³ + 4u⁴`** for the golden block `B_g = [[0, −1], [−1, −1]]`: the product of the two
golden Hecke factors `1 − λu + 2u²`. -/
theorem golden_chemical_factor (u : ℝ) :
    (!![1 + 2 * u ^ 2, u; u, 1 + u + 2 * u ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
  rw [Matrix.det_fin_two_of]
  ring

end RH.ThesisCh4
