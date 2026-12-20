import Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy
import Definitions.Def_RH_Lattice_Octavians

/-!
# Lisi's triality on `E8`, and the degree-8 forms it fixes

`tri` is the isometry `t = diag(t₁, t₂)` of the `E8` root space written as a block matrix of `±½` entries in Lisi,
*Division Algebras, Triality, and Exceptional Magic*, eq. (5.1), acting on the doubled coordinates of
`RH.GluedGenus.InE8Dbl` (`y = 2v`, coordinates all even or all odd, `∑ yᵢ ≡ 0 (mod 4)`):
- it maps the doubled `E8` lattice to itself and keeps the norm (`tri_inE8`, `tri_normSq`), has order 3 on it
  (`tri_tri_tri`), so it permutes every shell `S_n = e8ShellDbl n` (`tri_mem_e8ShellDbl`) and every shell sum is
  invariant under it (`sum_e8ShellDbl_tri`);
- it is not in `W(D8)`: it sends the integral root `(2,0,0,0,2,0,0,0)` to the half-integral root `(1,1,1,1,−1,−1,−1,−1)`
  (`tri_glue`, `tri_leaves_D8`);
- the first relation it gives among the degree-8 moments of every shell: `∑_{S_n} (y₀ − y₁ + y₂ + y₃)⁸ = 256 ∑_{S_n} y₀⁸`
  (`e8ShellDbl_moment_tri`).

On `ℚ⁸` (`triQ`): a form `c₀ p₂⁴ + c₁ p₂²p₄ + c₂ p₂p₆ + c₃ p₄² + c₄ p₈ + c₅ x₀⋯x₇` (`d8Form`, the `W(D8)`-invariant
forms of degree 8) is fixed by `tri` exactly when it is `c₀ p₂⁴ + c₁ H₈` (`d8Form_tri_fixed_iff`), with
`H₈ = p₂²p₄ − (8/5) p₂p₆ − p₄² + (12/7) p₈ − 96 x₀⋯x₇` (`H8`, `H8_tri`); `P8 = (45/2) p₂⁴ − 210 H₈` (`P8_eq`, `P8_tri`).

On the record's octavians (`RH.Connect.Octavians`, doubled coordinates): conjugation by the unit octavian
`t = −½(1 + e₁ + e₃ + e₅)` (`tOct = 2t ∈ Omega`, `tOct_mem`), Lisi's §11 triality automorphism on a unit of real part
`−½`, is an automorphism of the octonions (`adQ_mul`, with `t³ = 1`, `tQ_cube`) that permutes the 240 unit octavians
(`adOct_mem`) with order 3 (`adOct_cube`).

Why it is here: on the octavian rung `Δ` enters `E8` through the `W(E8)`-invariant forms of degree 8, and the Hecke
eigenvalue on the harmonic one is the jitterbug's `p⁵ + p⁴ + p² + p + τ(p)²/p⁸` (`RH.HeckeTau.jitter_eq_sym2`). A
`W(E8)`-invariant form is `W(D8)`-invariant and fixed by this element of `W(E8)` outside `W(D8)`, so in the `W(D8)` basis
it is `c₀ p₂⁴ + c₁ H₈`: one direction beyond `p₂⁴`. Shell sums are invariant under it, the symmetry that the degree-8
defect `D(n) = −(3/2) τ(n)` of `RH.E8Anisotropy` needs at every `n`.
-/

set_option autoImplicit false

namespace RH.LisiTriality

open Finset RH.GluedGenus RH.E8Anisotropy

/-! ## The triality on doubled `E8` coordinates -/

/-- `2t y` for Lisi's triality `t = diag(t₁, t₂)`, an integer vector. -/
def triNum (y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![y 0 - y 1 + y 2 + y 3,
    y 0 - y 1 - y 2 - y 3,
    y 0 + y 1 + y 2 - y 3,
    y 0 + y 1 - y 2 + y 3,
    -y 4 + y 5 + y 6 + y 7,
    -y 4 + y 5 - y 6 - y 7,
    -y 4 - y 5 + y 6 - y 7,
    -y 4 - y 5 - y 6 + y 7]

/-- Lisi's triality on doubled coordinates: `tri y = t y`, exact on the doubled `E8` lattice (`two_mul_tri`). -/
def tri (y : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => triNum y i / 2

/-- On the doubled `E8` lattice every coordinate of `2t y` is even, so `tri` is exactly `t`. -/
theorem two_mul_tri {y : Fin 8 → ℤ} (hy : InE8Dbl y) (i : Fin 8) : 2 * tri y i = triNum y i := by
  obtain ⟨hp, hs⟩ := hy
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hp3 := hp 3
  have hp4 := hp 4
  have hp5 := hp 5
  have hp6 := hp 6
  have hp7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  fin_cases i <;> simp [tri, triNum] <;> omega

/-- The six coordinates of `tri y` as linear forms in `y`, halved (from `two_mul_tri`). -/
theorem two_mul_tri_explicit {y : Fin 8 → ℤ} (hy : InE8Dbl y) :
    2 * tri y 0 = y 0 - y 1 + y 2 + y 3
    ∧ 2 * tri y 1 = y 0 - y 1 - y 2 - y 3
    ∧ 2 * tri y 2 = y 0 + y 1 + y 2 - y 3
    ∧ 2 * tri y 3 = y 0 + y 1 - y 2 + y 3
    ∧ 2 * tri y 4 = -y 4 + y 5 + y 6 + y 7
    ∧ 2 * tri y 5 = -y 4 + y 5 - y 6 - y 7
    ∧ 2 * tri y 6 = -y 4 - y 5 + y 6 - y 7
    ∧ 2 * tri y 7 = -y 4 - y 5 - y 6 + y 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | simpa [triNum] using two_mul_tri hy 0
    | simpa [triNum] using two_mul_tri hy 1
    | simpa [triNum] using two_mul_tri hy 2
    | simpa [triNum] using two_mul_tri hy 3
    | simpa [triNum] using two_mul_tri hy 4
    | simpa [triNum] using two_mul_tri hy 5
    | simpa [triNum] using two_mul_tri hy 6
    | simpa [triNum] using two_mul_tri hy 7

/-- The parity and sum conditions of the doubled `E8` lattice pass from `y` to `a = t y`, as integer arithmetic. -/
theorem inE8_aux (y0 y1 y2 y3 y4 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 : ℤ)
    (hp1 : y1 % 2 = y0 % 2)
    (hp2 : y2 % 2 = y0 % 2)
    (hp3 : y3 % 2 = y0 % 2)
    (hp4 : y4 % 2 = y0 % 2)
    (hp5 : y5 % 2 = y0 % 2)
    (hp6 : y6 % 2 = y0 % 2)
    (hp7 : y7 % 2 = y0 % 2)
    (hs : (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7) % 4 = 0)
    (h0 : 2 * a0 = y0 - y1 + y2 + y3)
    (h1 : 2 * a1 = y0 - y1 - y2 - y3)
    (h2 : 2 * a2 = y0 + y1 + y2 - y3)
    (h3 : 2 * a3 = y0 + y1 - y2 + y3)
    (h4 : 2 * a4 = -y4 + y5 + y6 + y7)
    (h5 : 2 * a5 = -y4 + y5 - y6 - y7)
    (h6 : 2 * a6 = -y4 - y5 + y6 - y7)
    (h7 : 2 * a7 = -y4 - y5 - y6 + y7) :
    a1 % 2 = a0 % 2 ∧ a2 % 2 = a0 % 2 ∧ a3 % 2 = a0 % 2 ∧ a4 % 2 = a0 % 2 ∧ a5 % 2 = a0 % 2 ∧ a6 % 2 = a0 % 2 ∧ a7 % 2 = a0 % 2
      ∧ (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) % 4 = 0 := by
  have e1 : a1 = a0 - y2 - y3 := by linarith
  have e2 : a2 = a0 + y1 - y3 := by linarith
  have e3 : a3 = a0 + y1 - y2 := by linarith
  have e4 : 2 * (a0 + a4) = (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7) - 2 * (y1 + y4) := by linarith
  have e5 : a5 = a4 - y6 - y7 := by linarith
  have e6 : a6 = a4 - y5 - y7 := by linarith
  have e7 : a7 = a4 - y5 - y6 := by linarith
  have es : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 = 2 * (y0 - y4) := by linarith
  clear h0 h1 h2 h3 h4 h5 h6 h7
  have q4 : a4 % 2 = a0 % 2 := by clear e1 e2 e3 e5 e6 e7 es; omega
  refine ⟨?_, ?_, ?_, q4, ?_, ?_, ?_, ?_⟩
  · rw [e1]; clear e2 e3 e4 e5 e6 e7 es q4; omega
  · rw [e2]; clear e1 e3 e4 e5 e6 e7 es q4; omega
  · rw [e3]; clear e1 e2 e4 e5 e6 e7 es q4; omega
  · rw [e5]; clear e1 e2 e3 e4 e6 e7 es; omega
  · rw [e6]; clear e1 e2 e3 e4 e5 e7 es; omega
  · rw [e7]; clear e1 e2 e3 e4 e5 e6 es; omega
  · rw [es]; clear e1 e2 e3 e4 e5 e6 e7 q4; omega

/-- `tri` maps the doubled `E8` lattice to itself. -/
theorem tri_inE8 {y : Fin 8 → ℤ} (hy : InE8Dbl y) : InE8Dbl (tri y) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := two_mul_tri_explicit hy
  obtain ⟨hp, hs⟩ := hy
  simp only [Fin.sum_univ_eight] at hs
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, qs⟩ := inE8_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hp 1) (hp 2) (hp 3) (hp 4)
    (hp 5) (hp 6) (hp 7) hs h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [rfl, q1, q2, q3, q4, q5, q6, q7]
  · simpa only [Fin.sum_univ_eight] using qs

/-- `tri` keeps the norm on the doubled `E8` lattice. -/
theorem tri_normSq {y : Fin 8 → ℤ} (hy : InE8Dbl y) : ∑ i, tri y i ^ 2 = ∑ i, y i ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := two_mul_tri_explicit hy
  simp only [Fin.sum_univ_eight]
  have key : 4 * (tri y 0 ^ 2 + tri y 1 ^ 2 + tri y 2 ^ 2 + tri y 3 ^ 2 + tri y 4 ^ 2 + tri y 5 ^ 2 + tri y 6 ^ 2 +
      tri y 7 ^ 2) = 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2) := by
    linear_combination (2 * tri y 0 + (y 0 - y 1 + y 2 + y 3)) * h0 + (2 * tri y 1 + (y 0 - y 1 - y 2 - y 3)) * h1 + (2 * tri y 2 + (y 0 + y 1 + y 2 - y 3)) * h2 + (2 * tri y 3 + (y 0 + y 1 - y 2 + y 3)) * h3 + (2 * tri y 4 + (-y 4 + y 5 + y 6 + y 7)) * h4 + (2 * tri y 5 + (-y 4 + y 5 - y 6 - y 7)) * h5 + (2 * tri y 6 + (-y 4 - y 5 + y 6 - y 7)) * h6 + (2 * tri y 7 + (-y 4 - y 5 - y 6 + y 7)) * h7
  linarith

/-- `t³ = 1` as integer arithmetic: `2a = 2t y`, `2b = 2t a`, `2c = 2t b` give `c = y`. -/
theorem cube_aux (y0 y1 y2 y3 y4 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : ℤ)
    (ha0 : 2 * a0 = y0 - y1 + y2 + y3)
    (ha1 : 2 * a1 = y0 - y1 - y2 - y3)
    (ha2 : 2 * a2 = y0 + y1 + y2 - y3)
    (ha3 : 2 * a3 = y0 + y1 - y2 + y3)
    (ha4 : 2 * a4 = -y4 + y5 + y6 + y7)
    (ha5 : 2 * a5 = -y4 + y5 - y6 - y7)
    (ha6 : 2 * a6 = -y4 - y5 + y6 - y7)
    (ha7 : 2 * a7 = -y4 - y5 - y6 + y7)
    (hb0 : 2 * b0 = a0 - a1 + a2 + a3)
    (hb1 : 2 * b1 = a0 - a1 - a2 - a3)
    (hb2 : 2 * b2 = a0 + a1 + a2 - a3)
    (hb3 : 2 * b3 = a0 + a1 - a2 + a3)
    (hb4 : 2 * b4 = -a4 + a5 + a6 + a7)
    (hb5 : 2 * b5 = -a4 + a5 - a6 - a7)
    (hb6 : 2 * b6 = -a4 - a5 + a6 - a7)
    (hb7 : 2 * b7 = -a4 - a5 - a6 + a7)
    (hc0 : 2 * c0 = b0 - b1 + b2 + b3)
    (hc1 : 2 * c1 = b0 - b1 - b2 - b3)
    (hc2 : 2 * c2 = b0 + b1 + b2 - b3)
    (hc3 : 2 * c3 = b0 + b1 - b2 + b3)
    (hc4 : 2 * c4 = -b4 + b5 + b6 + b7)
    (hc5 : 2 * c5 = -b4 + b5 - b6 - b7)
    (hc6 : 2 * c6 = -b4 - b5 + b6 - b7)
    (hc7 : 2 * c7 = -b4 - b5 - b6 + b7) :
    c0 = y0 ∧ c1 = y1 ∧ c2 = y2 ∧ c3 = y3 ∧ c4 = y4 ∧ c5 = y5 ∧ c6 = y6 ∧ c7 = y7 := by
  omega

/-- `tri` has order 3 on the doubled `E8` lattice. -/
theorem tri_tri_tri {y : Fin 8 → ℤ} (hy : InE8Dbl y) : tri (tri (tri y)) = y := by
  have hy1 := tri_inE8 hy
  have hy2 := tri_inE8 hy1
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := two_mul_tri_explicit hy
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := two_mul_tri_explicit hy1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := two_mul_tri_explicit hy2
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := cube_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7
  funext i
  fin_cases i
  exacts [e0, e1, e2, e3, e4, e5, e6, e7]

/-- `tri` permutes each shell `S_n` of the doubled `E8` lattice. -/
theorem tri_mem_e8ShellDbl {n : ℕ} {y : Fin 8 → ℤ} (hy : y ∈ e8ShellDbl n) : tri y ∈ e8ShellDbl n := by
  rw [mem_e8ShellDbl] at hy ⊢
  exact ⟨tri_inE8 hy.1, (tri_normSq hy.1).trans hy.2⟩

/-- Every sum over a shell `S_n` is invariant under Lisi's triality. -/
theorem sum_e8ShellDbl_tri {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin 8 → ℤ) → M) :
    ∑ y ∈ e8ShellDbl n, f (tri y) = ∑ y ∈ e8ShellDbl n, f y := by
  refine Finset.sum_nbij' tri (fun y => tri (tri y)) (fun y hy => tri_mem_e8ShellDbl hy)
    (fun y hy => tri_mem_e8ShellDbl (tri_mem_e8ShellDbl hy)) (fun y hy => ?_) (fun y hy => ?_) (fun y _ => rfl)
  · exact tri_tri_tri ((mem_e8ShellDbl n y).1 hy).1
  · exact tri_tri_tri ((mem_e8ShellDbl n y).1 hy).1

/-- The integral root `(2,0,0,0,2,0,0,0)` goes to the half-integral root `(1,1,1,1,−1,−1,−1,−1)`. -/
theorem tri_glue : tri ![2, 0, 0, 0, 2, 0, 0, 0] = ![1, 1, 1, 1, -1, -1, -1, -1] := by
  funext i
  fin_cases i <;> rfl

/-- `tri` is not in `W(D8)`: it moves a vector of the integral sublattice `D8` (all doubled coordinates even) of a shell
to one with all doubled coordinates odd. -/
theorem tri_leaves_D8 : ∃ y ∈ e8ShellDbl 1, (∀ i, y i % 2 = 0) ∧ ∀ i, tri y i % 2 = 1 := by
  refine ⟨![2, 0, 0, 0, 2, 0, 0, 0], ?_, by decide, ?_⟩
  · rw [mem_e8ShellDbl]
    decide
  · rw [tri_glue]
    decide

/-- The first triality relation among the degree-8 moments of every shell: `∑_{S_n} (y₀ − y₁ + y₂ + y₃)⁸ = 256 ∑_{S_n} y₀⁸`. -/
theorem e8ShellDbl_moment_tri (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, (y 0 - y 1 + y 2 + y 3) ^ 8 = 256 * ∑ y ∈ e8ShellDbl n, y 0 ^ 8 := by
  rw [← sum_e8ShellDbl_tri n (fun y => y 0 ^ 8), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h0 := (two_mul_tri_explicit ((mem_e8ShellDbl n y).1 hy).1).1
  rw [← h0]
  ring

/-! ## The `W(D8)`-invariant forms of degree 8 that the triality fixes -/

/-- Power sums `p_k(x) = ∑ xᵢᵏ`. -/
def pw (k : ℕ) (x : Fin 8 → ℚ) : ℚ := ∑ i, x i ^ k

/-- `x₀ x₁ ⋯ x₇`. -/
def em (x : Fin 8 → ℚ) : ℚ := ∏ i, x i

/-- The `W(D8)`-invariant forms of degree 8, `c₀ p₂⁴ + c₁ p₂²p₄ + c₂ p₂p₆ + c₃ p₄² + c₄ p₈ + c₅ x₀⋯x₇`. -/
def d8Form (c : Fin 6 → ℚ) (x : Fin 8 → ℚ) : ℚ :=
  c 0 * pw 2 x ^ 4 + c 1 * (pw 2 x ^ 2 * pw 4 x) + c 2 * (pw 2 x * pw 6 x) + c 3 * pw 4 x ^ 2 + c 4 * pw 8 x +
    c 5 * em x

/-- Lisi's triality on `ℚ⁸`. -/
def triQ (x : Fin 8 → ℚ) : Fin 8 → ℚ :=
  ![(x 0 - x 1 + x 2 + x 3) / 2,
    (x 0 - x 1 - x 2 - x 3) / 2,
    (x 0 + x 1 + x 2 - x 3) / 2,
    (x 0 + x 1 - x 2 + x 3) / 2,
    (-x 4 + x 5 + x 6 + x 7) / 2,
    (-x 4 + x 5 - x 6 - x 7) / 2,
    (-x 4 - x 5 + x 6 - x 7) / 2,
    (-x 4 - x 5 - x 6 + x 7) / 2]

/-- `H₈ = p₂²p₄ − (8/5) p₂p₆ − p₄² + (12/7) p₈ − 96 x₀⋯x₇`. -/
def H8 (x : Fin 8 → ℚ) : ℚ := d8Form ![0, 1, -8 / 5, -1, 12 / 7, -96] x

/-- `P8 = (45/2) p₂⁴ − 210 p₂²p₄ + 336 p₂p₆ + 210 p₄² − 360 p₈ + 20160 x₀⋯x₇`. -/
def P8 (x : Fin 8 → ℚ) : ℚ := d8Form ![45 / 2, -210, 336, 210, -360, 20160] x

theorem P8_eq (x : Fin 8 → ℚ) : P8 x = 45 / 2 * pw 2 x ^ 4 - 210 * H8 x := by
  simp only [P8, H8, d8Form]
  simp
  ring

/-- A `W(D8)`-invariant form of degree 8 fixed by Lisi's triality is `c₀ p₂⁴ + c₁ H₈`; invariance at the four points
`e₀`, `e₀ + e₄`, `e₀ + 2e₁`, `(2, 1, …, 1)` already forces it. -/
theorem d8Form_tri_fixed (c : Fin 6 → ℚ) (h : ∀ x, d8Form c (triQ x) = d8Form c x) (x : Fin 8 → ℚ) :
    d8Form c x = c 0 * pw 2 x ^ 4 + c 1 * H8 x := by
  have e1 := h ![1, 0, 0, 0, 0, 0, 0, 0]
  have e2 := h ![1, 0, 0, 0, 1, 0, 0, 0]
  have e3 := h ![1, 2, 0, 0, 0, 0, 0, 0]
  have e4 := h ![2, 1, 1, 1, 1, 1, 1, 1]
  simp [d8Form, pw, em, triQ, Fin.sum_univ_eight, Fin.prod_univ_eight] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  have hc2 : c 2 = -8 / 5 * c 1 := by linarith
  have hc3 : c 3 = -c 1 := by linarith
  have hc4 : c 4 = 12 / 7 * c 1 := by linarith
  have hc5 : c 5 = -96 * c 1 := by linarith
  simp only [H8, d8Form]
  simp
  rw [hc2, hc3, hc4, hc5]
  ring

/-- `p₂` is fixed by the triality. -/
theorem pw_two_tri (x : Fin 8 → ℚ) : pw 2 (triQ x) = pw 2 x := by
  simp [pw, triQ, Fin.sum_univ_eight]
  ring

/-- `H₈` is fixed by the triality. -/
theorem H8_tri (x : Fin 8 → ℚ) : H8 (triQ x) = H8 x := by
  simp [H8, d8Form, pw, em, triQ, Fin.sum_univ_eight, Fin.prod_univ_eight]
  ring

/-- `P8` is fixed by the triality. -/
theorem P8_tri (x : Fin 8 → ℚ) : P8 (triQ x) = P8 x := by
  rw [P8_eq, P8_eq, pw_two_tri, H8_tri]

/-- **The `W(D8)`-invariant forms of degree 8 fixed by Lisi's triality are exactly `c₀ p₂⁴ + c₁ H₈`.** -/
theorem d8Form_tri_fixed_iff (c : Fin 6 → ℚ) :
    (∀ x, d8Form c (triQ x) = d8Form c x) ↔ ∀ x, d8Form c x = c 0 * pw 2 x ^ 4 + c 1 * H8 x := by
  refine ⟨fun h => d8Form_tri_fixed c h, fun h x => ?_⟩
  rw [h, h, pw_two_tri, H8_tri]

/-! ## §11's triality automorphism on the record's octavians -/

open RH.Connect.Octavians in
/-- `2t` for the unit octavian `t = −½(1 + e₁ + e₃ + e₅)`. -/
def tOct : Oct ℤ := ⟨-1, -1, 0, -1, 0, -1, 0, 0⟩

open RH.Connect.Octavians in
/-- `x ↦ t x t̄` on doubled coordinates: `(2t)(2x)(2t̄)/4`. -/
def adOct (u : Oct ℤ) : Oct ℤ :=
  let w := Oct.mul (Oct.mul tOct u) (Oct.conj tOct)
  ⟨w.x0 / 4, w.x1 / 4, w.x2 / 4, w.x3 / 4, w.x4 / 4, w.x5 / 4, w.x6 / 4, w.x7 / 4⟩

/-- `2t` is a unit octavian. -/
theorem tOct_mem : tOct ∈ RH.Connect.Octavians.Omega := by decide +kernel

/-- Conjugation by `t` permutes the 240 unit octavians. -/
theorem adOct_mem : ∀ u ∈ RH.Connect.Octavians.Omega, adOct u ∈ RH.Connect.Octavians.Omega := by decide +kernel

/-- Conjugation by `t` has order 3 on the unit octavians. -/
theorem adOct_cube : ∀ u ∈ RH.Connect.Octavians.Omega, adOct (adOct (adOct u)) = u := by decide +kernel

open RH.Connect.Octavians in
/-- `t = −½(1 + e₁ + e₃ + e₅)` in `𝕆` over `ℚ`. -/
def tQ : Oct ℚ := ⟨-1 / 2, -1 / 2, 0, -1 / 2, 0, -1 / 2, 0, 0⟩

open RH.Connect.Octavians in
/-- `x ↦ t x t̄`. -/
def adQ (x : Oct ℚ) : Oct ℚ := Oct.mul (Oct.mul tQ x) (Oct.conj tQ)

open RH.Connect.Octavians in
/-- `t³ = 1`. -/
theorem tQ_cube : Oct.mul tQ (Oct.mul tQ tQ) = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp only [tQ, Oct.mul]
  norm_num

open RH.Connect.Octavians in
/-- Conjugation by `t` is an automorphism of the octonions: `t (x y) t̄ = (t x t̄)(t y t̄)`. -/
theorem adQ_mul (x y : Oct ℚ) : adQ (Oct.mul x y) = Oct.mul (adQ x) (adQ y) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := y
  simp only [adQ, tQ, Oct.mul, Oct.conj, Oct.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end RH.LisiTriality
