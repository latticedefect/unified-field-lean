import Vendor.Whole.Dec26.GrassmannCluster.X1152
import Vendor.Whole.Oct30.Lucas

/-!
# The Fibonacci order: what `T'` is

Tom 2026-12-26: "find out what T′ is", "Prove it in Lean".

`T' = [[2, 1, 1], [1, −2, 0], [1, 0, −230]]` (`Tx`, `X1152.lean`) is the complement of the X₁₁₅₂ lattice in the `Gr(3, 14)`
rung; since all fibres of the rank-17 fibration are `I₁`, `NS(X₁₁₅₂) = U ⊕ L(−1)` and `T'(−1)` is the transcendental lattice
of the K3 surface. This file identifies `T'` with the norm form of a quaternion order in `M₂(ℚ)`:

* `Fib = [[1, 1], [1, 0]]`, the golden ratio as a matrix (`golden_char`, `Vendor/Whole/Oct30/Lucas.lean`: `F² = F + 1`);
  `det (a + bF) = a² + ab − b²`, the norm of `a + bφ` (`det_golden`).
* **The Fibonacci order** `O = ℤ[F] + 24·M₂(ℤ)` (`InFibOrder`): the integer matrices congruent mod 24 to `a + bF`
  (`inFibOrder_iff`), a ring (`InFibOrder.one`, `.mul`) closed under the adjugate (`.adjugate`). `X² − X − 1` has no root
  mod 2 or mod 3 (`golden_no_root_two`, `golden_no_root_three`), so `ℤ[F]` mod 24 is the non-split Cartan ring at 8 and
  at 3; `ℤ[i]` and `ℤ[ω]` are not (`gaussian_root_two`, `eisenstein_root_three`).
* **Its trace dual**: a trace-zero `x ∈ M₂(ℚ)` has `trace (x y) ∈ ℤ` for every `y ∈ O` iff `x = dualVec α γ n`
  (`mem_dual_iff`), and `576 · det (dualVec α γ n) = −det (α − γF) − 24 n γ` (`det_dualVec`): minus the golden norm, plus
  a hyperbolic term of level 24. Its Gram matrix is `Gfib = [[−2, 1, 0], [1, 2, −24], [0, −24, 0]]` (`gfib_form`).
* **`fib_iso`: `Gfib ≅ T'`** over `ℤ`, by `Pfib = [[3, 5, 7], [−5, −8, 6], [0, 0, 1]]` (Fibonacci numbers in the corner),
  so `T'` is the ternary norm form `576 · nrd` on the trace-zero dual of the Fibonacci order. `fib_complement`: the
  Fibonacci order's lattice is the complement of the X₁₁₅₂ lattice in the rung.
* **`fibUnit_acts`**: every `g ∈ O` with `det g = 1` (the level-24 non-split Cartan group) acts on the dual lattice by
  conjugation, preserving the form: these are isometries of `T'`.

The genus computation (Sage) that found this, and the reading (the Shioda–Inose abelian surface has `NS(A) ≅ T'`; `T'` is
isotropic, not `U ⊕ ⟨−1152⟩`): `intake/raw/plans_2026-12-25/rank33_search/NOTES.md`.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-! ## The Fibonacci matrix -/

/-- The Fibonacci matrix: the golden ratio `φ` acting on `ℤ[φ] = ℤ ⊕ ℤφ`. -/
abbrev Fib : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem fib_sq : Fib * Fib = Fib + 1 := by
  rw [← pow_two]; exact golden_char

/-- The norm of `a + bφ` is the determinant of `a + bF`. -/
theorem det_golden (a b : ℤ) : (a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • Fib).det = a ^ 2 + a * b - b ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.one_fin_two]; ring

/-! ## The order -/

/-- `24 X`, entrywise. -/
def sc24 (X : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => 24 * X i j

@[simp] theorem sc24_apply (X : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) : sc24 X i j = 24 * X i j := rfl

@[simp] theorem sc24_zero : sc24 0 = 0 := by ext; simp

theorem trace_mul_fin_two {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B).trace = A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **The Fibonacci order** `ℤ[F] + 24·M₂(ℤ)`. -/
def InFibOrder (y : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ a b : ℤ, ∃ X : Matrix (Fin 2) (Fin 2) ℤ, y = a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • Fib + sc24 X

/-- The Fibonacci order is the integer matrices congruent mod 24 to `a + bF = [[a + b, b], [b, a]]`. -/
theorem inFibOrder_iff (y : Matrix (Fin 2) (Fin 2) ℤ) :
    InFibOrder y ↔ y 0 1 ≡ y 1 0 [ZMOD 24] ∧ y 0 0 ≡ y 0 1 + y 1 1 [ZMOD 24] := by
  constructor
  · rintro ⟨a, b, X, rfl⟩
    simp only [Int.modEq_iff_dvd]
    refine ⟨⟨X 1 0 - X 0 1, ?_⟩, ⟨X 0 1 + X 1 1 - X 0 0, ?_⟩⟩ <;>
      simp [Matrix.one_fin_two] <;> ring
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp h1)
    obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.mp h2)
    refine ⟨y 1 1, y 0 1, !![-m, 0; k, 0], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two] <;> linarith

theorem InFibOrder.one : InFibOrder 1 :=
  ⟨1, 0, 0, by simp⟩

theorem InFibOrder.mul {y z : Matrix (Fin 2) (Fin 2) ℤ} (hy : InFibOrder y) (hz : InFibOrder z) :
    InFibOrder (y * z) := by
  obtain ⟨a, b, X, rfl⟩ := hy
  obtain ⟨c, d, Y, rfl⟩ := hz
  refine ⟨a * c + b * d, a * d + b * c + b * d,
    X * (c • (1 : Matrix (Fin 2) (Fin 2) ℤ) + d • Fib) + (a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • Fib) * Y
      + sc24 X * Y, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two, Matrix.vecMul, dotProduct] <;> ring

theorem InFibOrder.adjugate {y : Matrix (Fin 2) (Fin 2) ℤ} (hy : InFibOrder y) : InFibOrder y.adjugate := by
  obtain ⟨a, b, X, rfl⟩ := hy
  refine ⟨a + b, -b, !![X 1 1, -X 0 1; -X 1 0, X 0 0], ?_⟩
  rw [Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two] <;> ring

/-- `X² − X − 1`, the characteristic polynomial of `F`, has no root mod 2: `ℤ[F]/2 = 𝔽₄`. -/
theorem golden_no_root_two : ∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0 := by decide

/-- No root mod 3: `ℤ[F]/3 = 𝔽₉`. So `ℤ[F]` mod 24 is the non-split Cartan ring at 8 and at 3. -/
theorem golden_no_root_three : ∀ x : ZMod 3, x ^ 2 - x - 1 ≠ 0 := by decide

/-- `ℤ[i]` is not non-split at 2. -/
theorem gaussian_root_two : (1 : ZMod 2) ^ 2 + 1 = 0 := by decide

/-- `ℤ[ω]` is not non-split at 3. -/
theorem eisenstein_root_three : (1 : ZMod 3) ^ 2 + 1 + 1 = 0 := by decide

/-! ## The trace dual and its norm form -/

/-- The trace-zero dual of the Fibonacci order, in integer coordinates. -/
def dualVec (α γ n : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(α : ℚ) / 24, n - ((α : ℚ) + γ) / 24; (γ : ℚ) / 24, -(α : ℚ) / 24]

theorem trace_dualVec (α γ n : ℤ) : (dualVec α γ n).trace = 0 := by
  simp [dualVec, Matrix.trace_fin_two]; ring

theorem dualVec_injective {α γ n α' γ' n' : ℤ} (h : dualVec α γ n = dualVec α' γ' n') :
    α = α' ∧ γ = γ' ∧ n = n' := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [dualVec] at h00 h10 h01
  have ha : α = α' := by exact_mod_cast h00
  have hg : γ = γ' := by exact_mod_cast h10
  subst ha; subst hg
  refine ⟨rfl, rfl, ?_⟩
  exact_mod_cast (by linarith : (n : ℚ) = n')

/-- **The trace dual of the Fibonacci order.** A trace-zero rational matrix pairs integrally with the whole order exactly
when it is `dualVec α γ n` for integers `α, γ, n`. -/
theorem mem_dual_iff (x : Matrix (Fin 2) (Fin 2) ℚ) (hx : x.trace = 0) :
    (∀ y, InFibOrder y → ∃ z : ℤ, (x * y.map (Int.cast : ℤ → ℚ)).trace = z) ↔ ∃ α γ n : ℤ, x = dualVec α γ n := by
  constructor
  · intro h
    obtain ⟨z1, hz1⟩ := h !![24, 0; 0, 0] ⟨0, 0, !![1, 0; 0, 0], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two]⟩
    obtain ⟨z2, hz2⟩ := h !![0, 24; 0, 0] ⟨0, 0, !![0, 1; 0, 0], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two]⟩
    obtain ⟨z3, hz3⟩ := h Fib ⟨0, 1, 0, by simp⟩
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hz1 hz2 hz3 hx
    refine ⟨z1, z2, z3, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [dualVec] <;> linarith
  · rintro ⟨α, γ, n, rfl⟩ y ⟨a, b, X, rfl⟩
    refine ⟨b * n + α * X 0 0 + (24 * n - α - γ) * X 1 0 + γ * X 0 1 - α * X 1 1, ?_⟩
    rw [trace_mul_fin_two]
    simp [dualVec, Matrix.one_fin_two]
    ring

/-- **The norm form**: `576 · nrd` on the dual is minus the golden norm of `α − γφ`, plus `−24 n γ`. -/
theorem det_dualVec (α γ n : ℤ) :
    (576 : ℚ) * (dualVec α γ n).det
      = -(((α • (1 : Matrix (Fin 2) (Fin 2) ℤ) - γ • Fib).det : ℤ) : ℚ) - 24 * n * γ := by
  simp [dualVec, Matrix.det_fin_two, Matrix.one_fin_two]; ring

/-- The Gram matrix of `576 · nrd` on the dual, in the basis `α, γ, n`. -/
def Gfib : Matrix (Fin 3) (Fin 3) ℤ := !![-2, 1, 0; 1, 2, -24; 0, -24, 0]

theorem gfib_form (α γ n : ℤ) :
    (((![α, γ, n] ⬝ᵥ (Gfib *ᵥ ![α, γ, n]) : ℤ)) : ℚ) = 2 * ((576 : ℚ) * (dualVec α γ n).det) := by
  simp [Gfib, dualVec, dotProduct, mulVec, Fin.sum_univ_three, Matrix.det_fin_two]; ring

/-! ## `T'` is the Fibonacci order's form -/

def Pfib : Matrix (Fin 3) (Fin 3) ℤ := !![3, 5, 7; -5, -8, 6; 0, 0, 1]
def PfibInv : Matrix (Fin 3) (Fin 3) ℤ := !![-8, -5, 86; 5, 3, -53; 0, 0, 1]

theorem fib_T' : Pfibᵀ * Gfib * Pfib = Tx := by decide

/-- **`T'` is the norm form of the Fibonacci order**: `Gfib` and `T'` are integrally congruent. -/
theorem fib_iso : IsoZ Gfib Tx :=
  ⟨Equiv.refl _, Pfib, PfibInv, by decide, by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; exact fib_T'⟩

/-- **The Fibonacci order's lattice is the complement of the X₁₁₅₂ lattice in the `Gr(3, 14)` rung.** -/
theorem fib_complement :
    (Tc * PfibInv)ᵀ * R20 * (Tc * PfibInv) = Gfib ∧ (Tc * PfibInv)ᵀ * R20 * Eemb = 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## The level-24 Cartan units act by isometries -/

/-- **The non-split Cartan group of level 24 acts on `T'`.** Conjugation by `g ∈ O` with `det g = 1` carries the dual
lattice to itself and preserves the form. -/
theorem fibUnit_acts (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : InFibOrder g) (hdet : g.det = 1) (α γ n : ℤ) :
    ∃ α' γ' n' : ℤ, g.map (Int.cast : ℤ → ℚ) * dualVec α γ n * g.adjugate.map (Int.cast : ℤ → ℚ) = dualVec α' γ' n' ∧
      (dualVec α' γ' n').det = (dualVec α γ n).det := by
  set f := Int.castRingHom ℚ
  have hmap : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.map (Int.cast : ℤ → ℚ) = f.mapMatrix M := fun _ => rfl
  have hadj : g.adjugate * g = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have hdetQ : (f.mapMatrix g).det = 1 := by rw [← RingHom.map_det, hdet, map_one]
  have hdetA : (f.mapMatrix g.adjugate).det = 1 := by
    rw [RingHom.map_adjugate, Matrix.det_adjugate, hdetQ, one_pow]
  set x' := g.map (Int.cast : ℤ → ℚ) * dualVec α γ n * g.adjugate.map (Int.cast : ℤ → ℚ) with hx'
  have hcyc : ∀ M : Matrix (Fin 2) (Fin 2) ℚ, (x' * M).trace
      = (dualVec α γ n * (g.adjugate.map (Int.cast : ℤ → ℚ) * M * g.map (Int.cast : ℤ → ℚ))).trace := by
    intro M
    rw [hx', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  have htr : x'.trace = 0 := by
    have := hcyc 1
    rw [Matrix.mul_one, Matrix.mul_one, hmap, hmap, ← RingHom.map_mul, hadj, map_one, Matrix.mul_one,
      trace_dualVec] at this
    exact this
  have hdual := (mem_dual_iff (dualVec α γ n) (trace_dualVec α γ n)).mpr ⟨α, γ, n, rfl⟩
  obtain ⟨α', γ', n', h'⟩ := (mem_dual_iff x' htr).mp (fun y hy => by
    obtain ⟨z, hz⟩ := hdual (g.adjugate * y * g) ((hg.adjugate.mul hy).mul hg)
    refine ⟨z, ?_⟩
    rw [hcyc, hmap, hmap, hmap, ← RingHom.map_mul, ← RingHom.map_mul]
    exact hz)
  refine ⟨α', γ', n', h', ?_⟩
  rw [← h', hx', Matrix.det_mul, Matrix.det_mul, hmap, hmap, hdetQ, hdetA, one_mul, mul_one]

end RH.GrassmannCluster
