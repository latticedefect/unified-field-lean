import Vendor.Whole.Dec26.DiracTwistor.TaubNUT
import Vendor.Whole.Dec26.DiracTwistor.CurvedTwistor

/-!
# The spin of a self-dual hole is a change of place

Tom, 2026-12-26: "do all 3", the third being self-dual holes.

`kerrNUT M N α` is the spinning hole of mass `M`, twist (NUT charge) `N` and spin `α` in imaginary time.

* `kerrNUT_is_kerr`: with `N = 0` it is the tree's `kerrBL` with time and spin made imaginary: one expression in complex letters gives both.
* **`spin_is_a_move`**: with `M = N = m` the metric of the spinning hole is, for every spin, the metric of the hole at rest (`TaubNUT.lean`) carried over by a change of coordinates (`nutMove`, `nutMove_change`): the centre is
  moved by `α` along the axis.
* **`self_dual_hole_vacuum`**: so it is a vacuum, everywhere outside the hole off the axis.
* **`self_dual_hole_curvature`**: its curvature has one hand, is nowhere zero, and has the strength `−4m/(r + m + α cos θ)³`.
* `centre_moved`: one identity is behind this and behind the tree's `complex_distance`: with the centre moved by `σ` the distance is `ρ + σ cos θ`, for any complex `σ`. `σ = α` is the self-dual hole
  (`real_distance`), `σ = −ia` is Kerr's (`kerr_distance`).

**What it teaches.** Kerr's hole is a point mass seen from a complex place (`complex_distance`): the spin is a move by `ia`, and an imaginary move is not a change of coordinates, so it is seen: two light directions, two hands of
curvature with the centres `+ia` and `−ia`. When only one hand is there it has one centre, the move is real, and nothing is left of the spin. A hole's spin is the distance between the places of its two hands.

**Triviality check.** The two metrics are written down independently and `spin_is_a_move` compares all their components, through the Jacobian. The fact is known: Crawley, Guevara, Miller and Strominger,
"Black holes in Klein space", arXiv:2112.03954, for the signature with two times; also arXiv:2405.15946. New here are the proof in Lean, for the positive definite metric, and the joins to the tree's Ricci flow, `kerrBL` and `complex_distance`.

What is not here: the curvature of `kerrNUT` for mass and twist not equal, where both hands are there; the last sentence of "What it teaches" is read off the real hole's `−M/(r − i a cos θ)³` and its conjugate and this one, not a
theorem for every `M` and `N`; the space of twistors of this space; Dirac's equation on it; the axis and the centre.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.BianchiNine RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.HalphenFlow
open Real (sin cos)
open scoped Matrix

/-! ## The spinning hole with a twist, in imaginary time -/

/-- `Ξ = r² − (N + α cos θ)²`. -/
def nutXi (N α r θ : ℝ) : ℝ := r ^ 2 - (N + α * cos θ) ^ 2
/-- `Δ = r² − 2Mr + N² − α²`. -/
def nutDel (M N α r : ℝ) : ℝ := r ^ 2 - 2 * M * r + N ^ 2 - α ^ 2

/-- The frame of the hole: `dr, dθ, α dt + (r² − α² − N²) dφ, dt + (2N cos θ − α sin²θ) dφ`. -/
def nutFrame (N α : ℝ) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, 1, 0; α, 0, 0, q 1 ^ 2 - α ^ 2 - N ^ 2; 1, 0, 0, 2 * N * cos (q 2) - α * sin (q 2) ^ 2]

/-- **The spinning hole of mass `M`, twist `N` and spin `α`, in imaginary time**, coordinates `(t, r, θ, φ)`:
`Ξ (dr²/Δ + dθ²) + (sin²θ/Ξ) (α dt + (r² − α² − N²) dφ)² + (Δ/Ξ) (dt + (2N cos θ − α sin²θ) dφ)²`. -/
def kerrNUT (M N α : ℝ) : MetricField 4 := fun q => (nutFrame N α q)ᵀ *
  Matrix.diagonal ![nutXi N α (q 1) (q 2) / nutDel M N α (q 1), nutXi N α (q 1) (q 2), sin (q 2) ^ 2 / nutXi N α (q 1) (q 2), nutDel M N α (q 1) / nutXi N α (q 1) (q 2)] * nutFrame N α q

theorem kerrNUT_symm (M N α : ℝ) (q : Coord 4) : (kerrNUT M N α q).IsSymm := by
  show (_ * _ * _)ᵀ = _ * _ * _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem quad_kerrNUT (M N α : ℝ) (q v : Coord 4) : quad (kerrNUT M N α) q v = nutXi N α (q 1) (q 2) / nutDel M N α (q 1) * v 1 ^ 2 + nutXi N α (q 1) (q 2) * v 2 ^ 2 +
    sin (q 2) ^ 2 / nutXi N α (q 1) (q 2) * (α * v 0 + (q 1 ^ 2 - α ^ 2 - N ^ 2) * v 3) ^ 2 +
      nutDel M N α (q 1) / nutXi N α (q 1) (q 2) * (v 0 + (2 * N * cos (q 2) - α * sin (q 2) ^ 2) * v 3) ^ 2 := by
  rw [quad, kerrNUT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hf : nutFrame N α q *ᵥ v = ![v 1, v 2, α * v 0 + (q 1 ^ 2 - α ^ 2 - N ^ 2) * v 3, v 0 + (2 * N * cos (q 2) - α * sin (q 2) ^ 2) * v 3] := by
    funext i; fin_cases i <;> simp [nutFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hf]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Kerr's length element as an expression in complex letters. -/
def kerrFormC (M a r c s v0 v1 v2 v3 : ℂ) : ℂ :=
  (-(r ^ 2 - 2 * M * r + a ^ 2) * (v0 - a * s ^ 2 * v3) ^ 2 + s ^ 2 * ((r ^ 2 + a ^ 2) * v3 - a * v0) ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2) +
    (r ^ 2 + a ^ 2 * c ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2) * v1 ^ 2 + (r ^ 2 + a ^ 2 * c ^ 2) * v2 ^ 2

/-- **Without the twist it is Kerr's hole with time and spin made imaginary**: one expression gives the tree's `kerrBL M a` at the real spin `a` and the real time, and `kerrNUT M 0 α` at the spin `iα` and
the time `it`. -/
theorem kerrNUT_is_kerr (M a α : ℝ) (q v : Coord 4) (hS : Sig a (q 1) (q 2) ≠ 0) :
    ((quad (kerrBL M a) q v : ℝ) : ℂ) = kerrFormC M a (q 1) (cos (q 2) : ℝ) (sin (q 2) : ℝ) (v 0) (v 1) (v 2) (v 3) ∧
      ((quad (kerrNUT M 0 α) q v : ℝ) : ℂ) = kerrFormC M (Complex.I * α) (q 1) (cos (q 2) : ℝ) (sin (q 2) : ℝ) (Complex.I * v 0) (v 1) (v 2) (v 3) := by
  constructor
  · rw [quad_BL hS, fB, fW, fX, Sig, Del, kerrFormC]
    push_cast
    ring
  · rw [quad_kerrNUT, nutXi, nutDel, kerrFormC]
    have hI := Complex.I_sq
    have e1 : (Complex.I * (α : ℂ)) ^ 2 = -(α : ℂ) ^ 2 := by rw [mul_pow, hI]; ring
    have e2 : ∀ s2 : ℂ, (Complex.I * (v 0 : ℂ) - Complex.I * α * s2 * v 3) ^ 2 = -((v 0 : ℂ) - α * s2 * v 3) ^ 2 := fun s2 => by
      rw [show Complex.I * (v 0 : ℂ) - Complex.I * α * s2 * v 3 = Complex.I * ((v 0 : ℂ) - α * s2 * v 3) by ring, mul_pow, hI]; ring
    have e3 : ∀ x : ℂ, x * (v 3 : ℂ) - Complex.I * α * (Complex.I * v 0) = x * v 3 + α * v 0 := fun x => by linear_combination (-(α : ℂ) * v 0) * hI
    rw [e1, e2, e3]
    push_cast
    ring

/-! ## Mass equal to twist: the spin is a change of place -/

variable {m α : ℝ}

/-- The distance from the moved centre, `R = r − m + α cos θ`. -/
def nutR (m α : ℝ) (q : Coord 4) : ℝ := q 1 - m + α * cos (q 2)

/-- The cosine of the angle seen from the moved centre. -/
def nutU (m α : ℝ) (q : Coord 4) : ℝ := ((q 1 - m) * cos (q 2) + α) / nutR m α q

/-- Outside the hole and off the axis: `r − m > |α|`, `0 < θ < π`. -/
def nutDomain (m α : ℝ) : Set (Coord 4) := {q | |α| < q 1 - m ∧ q 2 ∈ Set.Ioo 0 Real.pi}

/-- **The change of place**: `(t, r, θ, φ) ↦ (1/(4mR), arccos u, φ, t/(2m))`, `R` and `u` the distance and the cosine from the centre moved by `α` along the axis. -/
def nutMove (m α : ℝ) (q : Coord 4) : Coord 4 := ![1 / (4 * m * nutR m α q), Real.arccos (nutU m α q), q 3, q 0 / (2 * m)]

/-- **The moved centre is a real place**: with `x² + y² = ((r−m)² − α²) sin²θ` and `z = (r−m) cos θ`, the distance from the point `(0, 0, −α)` is `r − m + α cos θ`. For the hole in real time the same square has
`−iα` for `α` (`complex_distance`): there the centre moves to an imaginary place. -/
theorem real_distance {x y z r θ : ℝ} (hxy : x ^ 2 + y ^ 2 = ((r - m) ^ 2 - α ^ 2) * sin θ ^ 2) (hz : z = (r - m) * cos θ) : x ^ 2 + y ^ 2 + (z + α) ^ 2 = (r - m + α * cos θ) ^ 2 := by
  rw [hxy, hz, Real.sin_sq]; ring

/-- **A moved centre, real or not**: if `x² + y² = (ρ² − σ²) sin²θ` and `z = ρ cos θ`, the square of the distance from `(0, 0, −σ)` is `(ρ + σ cos θ)²`, for all complex `ρ` and `σ`. -/
theorem centre_moved {x y z ρ σ c s : ℂ} (h : s ^ 2 + c ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = (ρ ^ 2 - σ ^ 2) * s ^ 2) (hz : z = ρ * c) : x ^ 2 + y ^ 2 + (z + σ) ^ 2 = (ρ + σ * c) ^ 2 := by
  rw [hxy, hz]; linear_combination (ρ ^ 2 - σ ^ 2) * h

/-- Kerr's case, `σ = −ia`: the tree's `complex_distance`, from the same identity. -/
theorem kerr_distance {a x y z r θ : ℝ} (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * sin θ ^ 2) (hz : z = r * cos θ) : (x : ℂ) ^ 2 + y ^ 2 + (z + -(Complex.I * a)) ^ 2 = (r + -(Complex.I * a) * (cos θ : ℝ)) ^ 2 := by
  refine centre_moved (s := ((sin θ : ℝ) : ℂ)) (by exact_mod_cast Real.sin_sq_add_cos_sq θ) ?_ (by rw [hz]; push_cast; ring)
  have h : (x : ℂ) ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * ((sin θ : ℝ) : ℂ) ^ 2 := by exact_mod_cast hxy
  rw [h, neg_sq, mul_pow, Complex.I_sq]; ring

/-- The letters of the algebra at a point of the domain. -/
structure NutLetters (m α : ℝ) (q : Coord 4) (k : ℝ) : Prop where
  k0 : 0 < k
  k2 : k ^ 2 = (q 1 - m) ^ 2 - α ^ 2
  R0 : 0 < nutR m α q
  B0 : 0 < q 1 - m - α * cos (q 2)
  s0 : 0 < sin (q 2)
  one : 1 - nutU m α q ^ 2 = (k * sin (q 2) / nutR m α q) ^ 2

theorem nutLetters {q : Coord 4} (hq : q ∈ nutDomain m α) : NutLetters m α q (√((q 1 - m) ^ 2 - α ^ 2)) := by
  obtain ⟨h1, h2⟩ := hq
  have hρ : 0 < q 1 - m := (abs_nonneg α).trans_lt h1
  have hc : |α * cos (q 2)| ≤ |α| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hd : 0 < (q 1 - m) ^ 2 - α ^ 2 := by rw [← sq_abs α]; nlinarith [abs_nonneg α]
  have hR : 0 < nutR m α q := by unfold nutR; linarith [neg_abs_le (α * cos (q 2))]
  refine ⟨Real.sqrt_pos.2 hd, Real.sq_sqrt hd.le, hR, by linarith [le_abs_self (α * cos (q 2))], Real.sin_pos_of_mem_Ioo h2, ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt hd.le, nutU, div_pow, Real.sin_sq, eq_div_iff (pow_ne_zero 2 hR.ne'), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), nutR]
  ring

theorem nut_sin {q : Coord 4} (hq : q ∈ nutDomain m α) : √(1 - nutU m α q ^ 2) = √((q 1 - m) ^ 2 - α ^ 2) * sin (q 2) / nutR m α q := by
  have L := nutLetters hq
  rw [L.one, Real.sqrt_sq (div_pos (mul_pos L.k0 L.s0) L.R0).le]

theorem nutU_lt {q : Coord 4} (hq : q ∈ nutDomain m α) : -1 < nutU m α q ∧ nutU m α q < 1 := by
  have L := nutLetters hq
  have h := div_pos (mul_pos L.k0 L.s0) L.R0
  have h1 : nutU m α q ^ 2 < 1 := by have := L.one; nlinarith [pow_pos h 2]
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1)

/-- The matrix of the change of place, `k = √((r−m)² − α²)`. -/
def nutJ (m α k R s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(1 / (4 * m * R ^ 2)), α * s / (4 * m * R ^ 2), 0; 0, α * s / (R * k), k / R, 0; 0, 0, 0, 1; 1 / (2 * m), 0, 0, 0]

theorem nutR_smooth (m α : ℝ) (n : WithTop ℕ∞) (q : Coord 4) : ContDiffAt ℝ n (nutR m α) q := by
  unfold nutR
  exact ((contDiff_apply ℝ ℝ (1 : Fin 4)).contDiffAt.sub contDiffAt_const).add (contDiffAt_const.mul ((contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffAt.cos))

theorem nutU_smooth {q : Coord 4} (hq : q ∈ nutDomain m α) (n : WithTop ℕ∞) : ContDiffAt ℝ n (nutU m α) q := by
  have h : ContDiffAt ℝ n (fun q : Coord 4 => (q 1 - m) * cos (q 2) + α) q := by fun_prop
  exact h.div (nutR_smooth m α n q) (nutLetters hq).R0.ne'

theorem nutMove_smooth (hm : 0 < m) {q : Coord 4} (hq : q ∈ nutDomain m α) : ContDiffAt ℝ 3 (nutMove m α) q := by
  obtain ⟨u1, u2⟩ := nutU_lt hq
  have L := nutLetters hq
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact contDiffAt_const.div (contDiffAt_const.mul (nutR_smooth m α 3 q)) (mul_pos (by positivity) L.R0).ne'
  · exact (Real.contDiffAt_arccos u1.ne' u2.ne).comp q (nutU_smooth hq 3)
  · exact (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
  · exact (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.div_const _

theorem nutMove_jacobian (hm : 0 < m) {q : Coord 4} (hq : q ∈ nutDomain m α) : jacobian (nutMove m α) q = nutJ m α (√((q 1 - m) ^ 2 - α ^ 2)) (nutR m α q) (sin (q 2)) := by
  have L := nutLetters hq
  obtain ⟨u1, u2⟩ := nutU_lt hq
  have hs := nut_sin hq
  have hsm := fun i => (contDiffAt_pi.1 (nutMove_smooth hm hq) i).differentiableAt (by norm_num)
  set k := √((q 1 - m) ^ 2 - α ^ 2) with hk
  have hR0 := L.R0.ne'
  have hk0 := L.k0.ne'
  have hs0 := L.s0.ne'
  have hR : nutR m α q = q 1 - m + α * cos (q 2) := rfl
  have dRr : HasDerivAt (fun r => r - m + α * cos (q 2)) 1 (q 1) := ((hasDerivAt_id' (q 1)).sub_const m).add_const _
  have dRθ : HasDerivAt (fun θ => q 1 - m + α * cos θ) (-(α * sin (q 2))) (q 2) := (((Real.hasDerivAt_cos (q 2)).const_mul α).const_add (q 1 - m)).congr_deriv (by ring)
  have dNr : HasDerivAt (fun r => (r - m) * cos (q 2) + α) (cos (q 2)) (q 1) := ((((hasDerivAt_id' (q 1)).sub_const m).mul_const (cos (q 2))).add_const α).congr_deriv (by ring)
  have dNθ : HasDerivAt (fun θ => (q 1 - m) * cos θ + α) (-((q 1 - m) * sin (q 2))) (q 2) := (((Real.hasDerivAt_cos (q 2)).const_mul (q 1 - m)).add_const α).congr_deriv (by ring)
  have hU : nutU m α q = ((q 1 - m) * cos (q 2) + α) / (q 1 - m + α * cos (q 2)) := rfl
  have hk2 := L.k2
  have hc := Real.sin_sq_add_cos_sq (q 2)
  -- the row of the distance
  have hR4 : 4 * m * (q 1 - m + α * cos (q 2)) ≠ 0 := by rw [← hR]; exact (mul_pos (by positivity) L.R0).ne'
  have t1 : HasDerivAt (fun r => 1 / (4 * m * (r - m + α * cos (q 2)))) (-(1 / (4 * m * nutR m α q ^ 2))) (q 1) := by
    refine ((hasDerivAt_const (q 1) (1 : ℝ)).fun_div (dRr.const_mul (4 * m)) hR4).congr_deriv ?_
    rw [← hR]; field_simp; ring
  have t2 : HasDerivAt (fun θ => 1 / (4 * m * (q 1 - m + α * cos θ))) (α * sin (q 2) / (4 * m * nutR m α q ^ 2)) (q 2) := by
    refine ((hasDerivAt_const (q 2) (1 : ℝ)).fun_div (dRθ.const_mul (4 * m)) hR4).congr_deriv ?_
    rw [← hR]; field_simp; ring
  have r0 : ∀ j, coordPartial j (fun q => nutMove m α q 0) q = ![0, -(1 / (4 * m * nutR m α q ^ 2)), α * sin (q 2) / (4 * m * nutR m α q ^ 2), 0] j := fun j =>
    coordPartial_rθ (F := fun r θ => 1 / (4 * m * (r - m + α * cos θ))) (hsm 0) t1 t2 j
  -- the row of the angle
  have r1 : ∀ j, coordPartial j (fun q => nutMove m α q 1) q = ![0, α * sin (q 2) / (nutR m α q * k), k / nutR m α q, 0] j := fun j => by
    have a1 := Real.hasDerivAt_arccos u1.ne' u2.ne
    rw [hs] at a1
    refine coordPartial_rθ (F := fun r θ => Real.arccos (((r - m) * cos θ + α) / (r - m + α * cos θ))) (hsm 1) ?_ ?_ j
    · refine (HasDerivAt.comp (q 1) (h₂ := Real.arccos) a1 (dNr.fun_div dRr (by rw [← hR]; exact hR0))).congr_deriv ?_
      rw [← hR]
      field_simp
      rw [hR]
      linear_combination (-α) * hc
    · refine (HasDerivAt.comp (q 2) (h₂ := Real.arccos) a1 (dNθ.fun_div dRθ (by rw [← hR]; exact hR0))).congr_deriv ?_
      rw [← hR]
      field_simp
      rw [hR, hk2]
      ring
  have r2 : ∀ j, coordPartial j (fun q => nutMove m α q 2) q = ![0, 0, 0, 1] j := fun j => by
    show coordPartial j (fun q : Coord 4 => q 3) q = _
    unfold coordPartial
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) q).fderiv]
    fin_cases j <;> simp
  have r3 : ∀ j, coordPartial j (fun q => nutMove m α q 3) q = ![1 / (2 * m), 0, 0, 0] j := fun j => by
    show coordPartial j (fun q : Coord 4 => q 0 / (2 * m)) q = _
    have h : HasFDerivAt (fun q : Coord 4 => q 0 / (2 * m)) _ q := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) q).mul_const (2 * m)⁻¹
    unfold coordPartial
    rw [h.fderiv]
    fin_cases j <;> simp
  ext i j
  show coordPartial j (fun q => nutMove m α q i) q = _
  fin_cases i
  · exact (r0 j).trans (by fin_cases j <;> rfl)
  · exact (r1 j).trans (by fin_cases j <;> rfl)
  · exact (r2 j).trans (by fin_cases j <;> rfl)
  · exact (r3 j).trans (by fin_cases j <;> rfl)

/-- The algebra of the change of place, in letters. -/
theorem nut_algebra {m α ρ c s k v0 v1 v2 v3 : ℝ} (hk : k ≠ 0) (hR : ρ + α * c ≠ 0) (hB : ρ - α * c ≠ 0) (hV : ρ + α * c + 2 * m ≠ 0) (hk2 : k ^ 2 = ρ ^ 2 - α ^ 2) (hc : c ^ 2 = 1 - s ^ 2) :
    (1 + 2 * m / (ρ + α * c)) * ((v1 - α * s * v2) ^ 2 + (ρ + α * c) ^ 2 * ((α * s / ((ρ + α * c) * k) * v1 + k / (ρ + α * c) * v2) ^ 2 + (k * s / (ρ + α * c)) ^ 2 * v3 ^ 2)) +
      (v0 + 2 * m * ((ρ * c + α) / (ρ + α * c)) * v3) ^ 2 / (1 + 2 * m / (ρ + α * c)) =
    (ρ - α * c) * (ρ + α * c + 2 * m) / k ^ 2 * v1 ^ 2 + (ρ - α * c) * (ρ + α * c + 2 * m) * v2 ^ 2 +
      s ^ 2 / ((ρ - α * c) * (ρ + α * c + 2 * m)) * (α * v0 + (ρ ^ 2 + 2 * m * ρ - α ^ 2) * v3) ^ 2 +
        k ^ 2 / ((ρ - α * c) * (ρ + α * c + 2 * m)) * (v0 + (2 * m * c - α * s ^ 2) * v3) ^ 2 := by
  have hsum : k ^ 2 + α ^ 2 * s ^ 2 = (ρ + α * c) * (ρ - α * c) := by rw [hk2]; linear_combination α ^ 2 * hc
  have hV' : 1 + 2 * m / (ρ + α * c) = (ρ + α * c + 2 * m) / (ρ + α * c) := by field_simp
  -- the two directions of the plane through the axis
  have p1 : (v1 - α * s * v2) ^ 2 + (ρ + α * c) ^ 2 * (α * s / ((ρ + α * c) * k) * v1 + k / (ρ + α * c) * v2) ^ 2 = (ρ + α * c) * (ρ - α * c) * (v1 ^ 2 / k ^ 2 + v2 ^ 2) := by
    rw [← hsum]; field_simp; ring
  -- the time and the turn about the axis
  have p2 : (1 + 2 * m / (ρ + α * c)) * ((ρ + α * c) ^ 2 * ((k * s / (ρ + α * c)) ^ 2 * v3 ^ 2)) + (v0 + 2 * m * ((ρ * c + α) / (ρ + α * c)) * v3) ^ 2 / (1 + 2 * m / (ρ + α * c)) =
      s ^ 2 / ((ρ - α * c) * (ρ + α * c + 2 * m)) * (α * v0 + (ρ ^ 2 + 2 * m * ρ - α ^ 2) * v3) ^ 2 + k ^ 2 / ((ρ - α * c) * (ρ + α * c + 2 * m)) * (v0 + (2 * m * c - α * s ^ 2) * v3) ^ 2 := by
    rw [hV']
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    field_simp
    rw [hk2, hs]
    ring
  have hVR : (1 + 2 * m / (ρ + α * c)) * (ρ + α * c) = ρ + α * c + 2 * m := by field_simp
  linear_combination (1 + 2 * m / (ρ + α * c)) * p1 + p2 + (ρ - α * c) * (v1 ^ 2 / k ^ 2 + v2 ^ 2) * hVR

/-- **It is a change of coordinates** from the outside of the spinning hole into the space of the hole at rest. -/
theorem nutMove_change (hm : 0 < m) (α : ℝ) : Covariance.IsLocalChange (nutMove m α) (nutDomain m α) (eulerSlab (Set.Ioi 0)) where
  isOpen_source := (isOpen_lt (f := fun _ : Coord 4 => |α|) (g := fun q : Coord 4 => q 1 - m) continuous_const (by fun_prop)).inter (isOpen_Ioo.preimage (continuous_apply 2))
  isOpen_target := (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_ne_fun (by fun_prop) continuous_const)
  mapsTo q hq := by
    have L := nutLetters hq
    refine ⟨?_, ?_⟩
    · show 0 < 1 / (4 * m * nutR m α q)
      exact one_div_pos.2 (mul_pos (by positivity) L.R0)
    · show sin (Real.arccos (nutU m α q)) ≠ 0
      rw [Real.sin_arccos, nut_sin hq]
      exact (div_pos (mul_pos L.k0 L.s0) L.R0).ne'
  smooth q hq := nutMove_smooth hm hq
  det_ne q hq := by
    have L := nutLetters hq
    have hR := L.R0
    have hk := L.k0
    have hs := L.s0
    have hd : ∀ k R s : ℝ, (nutJ m α k R s).det = 1 / (2 * m) * (α * s / (4 * m * R ^ 2) * (α * s / (R * k)) + 1 / (4 * m * R ^ 2) * (k / R)) := fun k R s => by
      simp [nutJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [nutMove_jacobian hm hq, hd]
    have h1 : 0 ≤ α * sin (q 2) / (4 * m * nutR m α q ^ 2) * (α * sin (q 2) / (nutR m α q * √((q 1 - m) ^ 2 - α ^ 2))) := by
      rw [div_mul_div_comm, ← sq]; positivity
    have h2 : 0 < 1 / (4 * m * nutR m α q ^ 2) * (√((q 1 - m) ^ 2 - α ^ 2) / nutR m α q) := by positivity
    exact (mul_pos (by positivity) (by linarith)).ne'

/-- **The spin of the self-dual hole is a change of place.** With the mass equal to the twist, the metric of the spinning hole is the metric of the hole at rest seen from a centre moved by `α` along the axis. -/
theorem spin_is_a_move (hm : 0 < m) {q : Coord 4} (hq : q ∈ nutDomain m α) : kerrNUT m m α q = pullback (nutMove m α) (taubNUT m) q := by
  have L := nutLetters hq
  have hφ := nutMove_change hm α
  have hsym : (pullback (nutMove m α) (taubNUT m) q).IsSymm := by
    show (_ * _ * _)ᵀ = _ * _ * _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (taubNUT_metric hm).symm _ (hφ.mapsTo hq), Matrix.mul_assoc]
  refine eq_of_quad (kerrNUT_symm m m α q) hsym fun v => ?_
  show quad (kerrNUT m m α) q v = quad (pullback (nutMove m α) (taubNUT m)) q v
  have ht : 0 < nutMove m α q 0 := (hφ.mapsTo hq).1
  rw [quad_kerrNUT, Covariance.quad_pullback, nutMove_jacobian hm hq, quad_taubNUT hm ht]
  have hR := L.R0.ne'
  have hR' : nutR m α q = q 1 - m + α * cos (q 2) := rfl
  have m0 : nutMove m α q 0 = 1 / (4 * m * nutR m α q) := rfl
  have m1 : nutMove m α q 1 = Real.arccos (nutU m α q) := rfl
  obtain ⟨u1, u2⟩ := nutU_lt hq
  have hs2 : sin (Real.arccos (nutU m α q)) ^ 2 = (√((q 1 - m) ^ 2 - α ^ 2) * sin (q 2) / nutR m α q) ^ 2 := by rw [Real.sin_arccos, nut_sin hq]
  rw [m0, m1, Real.cos_arccos u1.le u2.le, hs2]
  have hJ : nutJ m α (√((q 1 - m) ^ 2 - α ^ 2)) (nutR m α q) (sin (q 2)) *ᵥ v = ![-(1 / (4 * m * nutR m α q ^ 2)) * v 1 + α * sin (q 2) / (4 * m * nutR m α q ^ 2) * v 2,
      α * sin (q 2) / (nutR m α q * √((q 1 - m) ^ 2 - α ^ 2)) * v 1 + √((q 1 - m) ^ 2 - α ^ 2) / nutR m α q * v 2, v 3, 1 / (2 * m) * v 0] := by
    funext i; fin_cases i <;> simp [nutJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hJ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have key := nut_algebra (v0 := v 0) (v1 := v 1) (v2 := v 2) (v3 := v 3) L.k0.ne' hR L.B0.ne' (by have := L.R0; rw [hR'] at this; positivity) L.k2 (Real.cos_sq' (q 2))
  rw [← hR'] at key
  have x1 : nutXi m α (q 1) (q 2) = (q 1 - m - α * cos (q 2)) * (nutR m α q + 2 * m) := by rw [nutXi, hR']; ring
  have x2 : nutDel m m α (q 1) = √((q 1 - m) ^ 2 - α ^ 2) ^ 2 := by rw [L.k2, nutDel]; ring
  have x3 : q 1 ^ 2 - α ^ 2 - m ^ 2 = (q 1 - m) ^ 2 + 2 * m * (q 1 - m) - α ^ 2 := by ring
  rw [x1, x2, x3, ← key]
  have x4 : nutV m (1 / (4 * m * nutR m α q)) = 1 + 2 * m / nutR m α q := by unfold nutV; field_simp; ring
  rw [x4, show ((q 1 - m) * cos (q 2) + α) / nutR m α q = nutU m α q from rfl]
  have hV0 : 1 + 2 * m / nutR m α q ≠ 0 := by have := L.R0; positivity
  generalize 1 + 2 * m / nutR m α q = V at *
  generalize √((q 1 - m) ^ 2 - α ^ 2) = k at *
  generalize nutU m α q = u at *
  have hk0 := L.k0.ne'
  generalize nutR m α q = R at *
  field_simp
  ring

/-- **The self-dual spinning hole is a vacuum.** -/
theorem self_dual_hole_vacuum (hm : 0 < m) (α : ℝ) : IsVacuum (kerrNUT m m α) (nutDomain m α) := by
  have hφ := nutMove_change hm α
  rw [Calculus.isVacuum_congr hφ.isOpen_source fun q hq => spin_is_a_move hm hq, Covariance.isVacuum_pullback_iff hφ (taubNUT_metric hm)]
  rintro _ ⟨q, hq, rfl⟩
  exact taubNUT_vacuum hm _ (hφ.mapsTo hq)

/-- **Its curvature has one hand, and the strength `−4m/(r + m + α cos θ)³`**: the spin enters as a real distance. In real time the hole's curvature is `−M/(r − i a cos θ)³` with its conjugate for the other hand
(`RH.HoleComplexTime.weyl`). -/
theorem self_dual_hole_curvature (hm : 0 < m) {q : Coord 4} (hq : q ∈ nutDomain m α) :
    SelfDual (nutFlow m) (nutMove m α q 0) ∧ (¬ ∀ d e, curv (nutFlow m) (nutMove m α q 0) d e = 0) ∧
      strength (side (nutFlow m) (nutMove m α q 0) 2) (side (nutFlow m) (nutMove m α q 0) 0) (side (nutFlow m) (nutMove m α q 0) 1) /
        (side (nutFlow m) (nutMove m α q 0) 0 * side (nutFlow m) (nutMove m α q 0) 1) = -(4 * m) / (q 1 + m + α * cos (q 2)) ^ 3 := by
  have L := nutLetters hq
  have hR := L.R0
  have ht : 0 < nutMove m α q 0 := ((nutMove_change hm α).mapsTo hq).1
  refine ⟨taubNUT_self_dual hm ht, taubNUT_curved hm ht, ?_⟩
  rw [taubNUT_strength hm ht]
  have e : 1 / (4 * m * nutMove m α q 0) + 2 * m = q 1 + m + α * cos (q 2) := by
    show 1 / (4 * m * (1 / (4 * m * nutR m α q))) + 2 * m = _
    rw [show 1 / (4 * m * (1 / (4 * m * nutR m α q))) = nutR m α q by field_simp, nutR]; ring
  rw [e]

end RH.DiracTwistor
