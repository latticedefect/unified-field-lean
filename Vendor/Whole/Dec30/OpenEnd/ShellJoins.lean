import Vendor.Whole.Dec30.OpenEnd.Shells
import Vendor.Whole.Dec30.OpenEnd.At167
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Definitions.Def_RH_Lattice_BrandtGolden

/-!
# The shells wired to the rest: the Lucas numbers, the golden pair at 167, and Serre's law

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29). The theorems are mathematics.

Tom, 2026-12-30: "are you wiring this to eveyrthing else".

**What the tree had**, used by name. Ihara's weights `RH.BrandtLoops.ihPow`, `ihPow_roots`, `ihPow_cos`; Tom's Lucas sequences
`RH.LucasDiophantine.lucasV`, `lucas` (`lucasV 1 (−1)`), `lucas_binet` (`L_n = φⁿ + ψⁿ`); the golden pair at 167
(`RH.OpenEnd.At167.B_wave`, `golden_energies`, on `RH.MonsterFlip`'s golden plane) and its block
`RH.Connect.BrandtGolden.goldBlock = [[0, −1], [−1, −1]]`; Serre's law, the Hecke angle law `RH.HeckeAngleLaw.plancherel`, with
its moments `plancherel_moment_pow` (`∫ χ_k dμ_q = q^{−k/2}` for even `k`, `0` for odd) and the characters
`RH.BoostRotation.su2Char`; the shells' series `RH.OpenEnd.Shells.rounds_log` and the transfer's determinant
`RH.OpenEnd.det_one_sub_transfer`.

**1. One sequence, three names.** **`ihPow_eq_lucasV`**: Ihara's weight is Tom's Lucas `V`-sequence,
`ihPow q λ m = lucasV λ q m` (and the exponent ladder's `dk λ q m`, `RH.OpenEnd.EveryLevel.ihPow_eq_dk`).
**`lucas_rounds`**: the Lucas numbers are the closed rounds of the golden step with `λ = 1`, `q = −1`: `ihPow (−1) 1 m = L_m`.
**`lucas_loops`**: their shells, summed, are `Σ L_{m+1} u^{m+1}/(m + 1) = −log(1 − u − u²)` for `φ|u| < 1`: minus the log of the
Fibonacci denominator.

**2. The golden pair at 167.** **`golden167_loops`**: the golden pair's energies `−φ` and `1/φ = φ − 1` (`B_wave`); the sum of
their shells is `−log(1 + u + 3u² + 2u³ + 4u⁴)` for `√2|u| < 1`, and `1 + u + 3u² + 2u³ + 4u⁴ = det(1 − uT)` for the transfer of
the golden block at `q = 2`: a rational factor of the 167 network's closed determinant, though `φ` is not rational.

**3. Serre's law averages the shells.** `char_diff`: `χ_{k+2} − χ_k = 2cos((k + 2)θ)`. **`serre_round_mean`**: averaged over
Serre's law `μ_q`, every closed round of length `k + 2` is `1 − q` for even `k` and `0` for odd `k`.
**`serre_shell_mean`**: those averages, with the shells' weights `u^{k+2}/(k + 2)`, sum to `((q − 1)/2) log(1 − u²)`: the factor
`(1 − u²)^{(q−1)/2}` per mode that Ihara's formula carries for a `(q + 1)`-regular graph.

**What it teaches.** The chain's shells, Ihara's weights, Tom's Lucas sequences and the exponent ladder are one sequence. On it
the Lucas numbers are the shells of the golden step with `q = −1`, whose sum is the logarithm of the Fibonacci denominator; at 167
the golden pair's shells are the logarithm of a rational determinant; and Serre's law turns every shell into the tree's own
`1 − q`, so that, averaged over the latitudes, all the shells together are Ihara's `(1 − u²)` factor.

**Triviality check.** `ihPow_eq_lucasV` is one recursion; `lucas_loops` is two logarithmic series and `(1 − φu)(1 − ψu) =
1 − u − u²`; `golden167_loops` is `rounds_log` twice; `serre_round_mean` is two moments of Serre's law. Not here: the exchange of
the integral over `μ_q` with the sum over all shells (the termwise averages are proved, and their sum); `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.ShellJoins

open Real
open scoped Matrix

/-! ## 1. One sequence, three names -/

/-- **Ihara's weight is the Lucas `V`-sequence**: `ihPow q λ m = lucasV λ q m`. -/
theorem ihPow_eq_lucasV (q lam : ℝ) : ∀ m : ℕ, RH.BrandtLoops.ihPow q lam m = RH.LucasDiophantine.lucasV lam q m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    show lam * RH.BrandtLoops.ihPow q lam (m + 1) - q * RH.BrandtLoops.ihPow q lam m =
      lam * RH.LucasDiophantine.lucasV lam q (m + 1) - q * RH.LucasDiophantine.lucasV lam q m
    rw [ihPow_eq_lucasV q lam (m + 1), ihPow_eq_lucasV q lam m]

/-- **The Lucas numbers are the golden step's closed rounds** with `λ = 1`, `q = −1`. -/
theorem lucas_rounds (m : ℕ) : RH.BrandtLoops.ihPow (-1) 1 m = (RH.LucasDiophantine.lucas m : ℝ) := by
  have h := RH.BrandtLoops.ihPow_roots goldenRatio goldenConj m
  rw [goldenRatio_mul_goldenConj, goldenRatio_add_goldenConj] at h
  rw [h, RH.LucasDiophantine.lucas_binet]

/-- **The Lucas numbers' shells, summed**: `Σ L_{m+1} u^{m+1}/(m + 1) = −log(1 − u − u²)` for `φ|u| < 1`. -/
theorem lucas_loops {u : ℝ} (hu : goldenRatio * |u| < 1) :
    HasSum (fun m : ℕ => (RH.LucasDiophantine.lucas (m + 1) : ℝ) * u ^ (m + 1) / (m + 1)) (-Real.log (1 - u - u ^ 2)) := by
  have hφ := one_lt_goldenRatio
  have hu1 : |u| < 1 := by nlinarith [abs_nonneg u]
  have h1 : |goldenRatio * u| < 1 := by rw [abs_mul, abs_of_pos goldenRatio_pos]; exact hu
  have hψ : |goldenConj| < 1 := by
    rw [abs_lt]; exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
  have h2 : |goldenConj * u| < 1 := by
    rw [abs_mul]
    calc |goldenConj| * |u| ≤ 1 * |u| := by gcongr
      _ < 1 := by rw [one_mul]; exact hu1
  have s := (Real.hasSum_pow_div_log_of_abs_lt_one h1).add (Real.hasSum_pow_div_log_of_abs_lt_one h2)
  have hA : 0 < 1 - goldenRatio * u := by linarith [le_abs_self (goldenRatio * u)]
  have hB : 0 < 1 - goldenConj * u := by linarith [le_abs_self (goldenConj * u)]
  have hprod : (1 - goldenRatio * u) * (1 - goldenConj * u) = 1 - u - u ^ 2 := by
    linear_combination (-u) * goldenRatio_add_goldenConj + u ^ 2 * goldenRatio_mul_goldenConj
  have hf : (fun m : ℕ => (RH.LucasDiophantine.lucas (m + 1) : ℝ) * u ^ (m + 1) / (m + 1)) =
      fun n : ℕ => (goldenRatio * u) ^ (n + 1) / (n + 1) + (goldenConj * u) ^ (n + 1) / (n + 1) := by
    funext m
    rw [RH.LucasDiophantine.lucas_binet, mul_pow, mul_pow]
    ring
  have hv : -Real.log (1 - u - u ^ 2) = -Real.log (1 - goldenRatio * u) + -Real.log (1 - goldenConj * u) := by
    rw [← hprod, Real.log_mul hA.ne' hB.ne']
    ring
  rw [hf, hv]
  exact s

/-! ## 2. The golden pair at 167 -/

/-- The golden block over `ℝ`. -/
def goldR : Matrix (Fin 2) (Fin 2) ℝ := RH.Connect.BrandtGolden.goldBlock.map (Int.cast : ℤ → ℝ)

theorem ihara_factor_pos {lam u : ℝ} (hl : lam ^ 2 < 8) : 0 < 1 - lam * u + 2 * u ^ 2 := by
  nlinarith [sq_nonneg (4 * u - lam)]

/-- A value `λ` with `λ² < 8` is `2√2 cos θ` for some `θ`. -/
theorem angle_of {lam : ℝ} (hl : lam ^ 2 < 8) : ∃ θ : ℝ, 2 * √2 * Real.cos θ = lam := by
  have hs : 0 < √2 := by positivity
  have hss : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : |lam / (2 * √2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √2), div_le_one (by positivity)]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  refine ⟨Real.arccos (lam / (2 * √2)), ?_⟩
  rw [Real.cos_arccos (abs_le.1 hx).1 (abs_le.1 hx).2]
  field_simp

/-- **The golden pair's shells at 167.** The golden pair of `B₂(167)` has the energies `−φ` and `1/φ = φ − 1`; the sum of their
shells is `−log(1 + u + 3u² + 2u³ + 4u⁴)` for `√2|u| < 1`, and that polynomial is `det(1 − uT)` for the transfer of the golden
block at `q = 2`. -/
theorem golden167_loops {u : ℝ} (hu : |√2 * u| < 1) :
    (RH.OpenEnd.At167.B *ᵥ RH.OpenEnd.At167.wave goldenRatio = (-(goldenRatio : ℂ)) • RH.OpenEnd.At167.wave goldenRatio ∧
      RH.OpenEnd.At167.B *ᵥ RH.OpenEnd.At167.wave goldenConj = (-(goldenConj : ℂ)) • RH.OpenEnd.At167.wave goldenConj ∧
      -goldenConj = goldenRatio - 1) ∧
    HasSum (fun m : ℕ => (RH.BrandtLoops.ihPow 2 (-goldenRatio) m + RH.BrandtLoops.ihPow 2 (goldenRatio - 1) m) / m * u ^ m)
      (-Real.log (1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4)) ∧
    (1 - u • transfer (2 : ℝ) goldR).det = 1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
  have g := goldenRatio_sq
  have hφ2 := goldenRatio_lt_two
  have hφ1 := one_lt_goldenRatio
  obtain ⟨e1, e2, -⟩ := RH.OpenEnd.At167.golden_energies
  refine ⟨⟨RH.OpenEnd.At167.B_wave e1, RH.OpenEnd.At167.B_wave e2, by linarith [one_sub_goldenConj]⟩, ?_, ?_⟩
  · have l1 : (-goldenRatio) ^ 2 < 8 := by nlinarith
    have l2 : (goldenRatio - 1) ^ 2 < 8 := by nlinarith
    obtain ⟨θ₁, h₁⟩ := angle_of l1
    obtain ⟨θ₂, h₂⟩ := angle_of l2
    have r1 := RH.OpenEnd.Shells.rounds_log (q := 2) (u := u) (θ := θ₁) (by norm_num) hu
    have r2 := RH.OpenEnd.Shells.rounds_log (q := 2) (u := u) (θ := θ₂) (by norm_num) hu
    rw [h₁] at r1
    rw [h₂] at r2
    have s := r1.add r2
    have hA := ihara_factor_pos (u := u) l1
    have hB := ihara_factor_pos (u := u) l2
    have hprod : (1 - -goldenRatio * u + 2 * u ^ 2) * (1 - (goldenRatio - 1) * u + 2 * u ^ 2) =
        1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
      linear_combination (-u ^ 2) * g
    have hf : (fun m : ℕ => (RH.BrandtLoops.ihPow 2 (-goldenRatio) m + RH.BrandtLoops.ihPow 2 (goldenRatio - 1) m) / m * u ^ m) =
        fun m : ℕ => RH.BrandtLoops.ihPow 2 (-goldenRatio) m / m * u ^ m + RH.BrandtLoops.ihPow 2 (goldenRatio - 1) m / m * u ^ m := by
      funext m
      ring
    have hv : -Real.log (1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4) =
        -Real.log (1 - -goldenRatio * u + 2 * u ^ 2) + -Real.log (1 - (goldenRatio - 1) * u + 2 * u ^ 2) := by
      rw [← hprod, Real.log_mul hA.ne' hB.ne']
      ring
    rw [hf, hv]
    exact s
  · have h1 : ((1 + 2 * u ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - u • goldR).det =
        1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
      have hd : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.det = X 0 0 * X 1 1 - X 0 1 * X 1 0 := fun X => by
        convert Matrix.det_fin_two X
      rw [hd]
      simp [goldR, RH.Connect.BrandtGolden.goldBlock, Matrix.one_apply]
      ring
    convert (det_one_sub_transfer (2 : ℝ) u goldR).trans h1 using 3 <;>
      first
      | rfl
      | (congr; exact Subsingleton.elim _ _)

/-! ## 3. Serre's law averages the shells -/

open RH.BoostRotation in
/-- `χ_{k+2} − χ_k = 2cos((k + 2)θ)`. -/
theorem char_diff : ∀ (k : ℕ) (θ : ℝ), su2Char (k + 2) θ - su2Char k θ = 2 * Real.cos (((k : ℝ) + 2) * θ)
  | 0, θ => by
    have r := su2Char_succ_succ 0 θ
    rw [r, su2Char_one, su2Char_zero, show ((((0 : ℕ) : ℝ)) + 2) * θ = 2 * θ by push_cast; ring, Real.cos_two_mul]
    ring
  | 1, θ => by
    have r3 := su2Char_succ_succ 1 θ
    have r2 := su2Char_succ_succ 0 θ
    rw [su2Char_one, su2Char_zero] at r2
    rw [r3, show (1 + 1 : ℕ) = 0 + 2 from rfl, r2, su2Char_one,
      show ((((1 : ℕ) : ℝ)) + 2) * θ = 3 * θ by push_cast; ring, Real.cos_three_mul]
    ring
  | k + 2, θ => by
    have h1 := char_diff (k + 1) θ
    have h0 := char_diff k θ
    have r4 := su2Char_succ_succ (k + 2) θ
    have r2 := su2Char_succ_succ k θ
    have trig : Real.cos (((k : ℝ) + 4) * θ) + Real.cos (((k : ℝ) + 2) * θ) =
        2 * Real.cos (((k : ℝ) + 3) * θ) * Real.cos θ := by
      rw [show ((k : ℝ) + 4) * θ = ((k : ℝ) + 3) * θ + θ by ring,
        show ((k : ℝ) + 2) * θ = ((k : ℝ) + 3) * θ - θ by ring, Real.cos_add, Real.cos_sub]
      ring
    rw [show k + 1 + 2 = k + 2 + 1 from rfl] at h1
    push_cast at h1 ⊢
    rw [show (k : ℝ) + 2 + 2 = (k : ℝ) + 4 by ring]
    rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring] at h1
    linear_combination r4 + 2 * Real.cos θ * h1 - r2 - h0 - 2 * trig

open RH.HeckeAngleLaw RH.BoostRotation in
/-- **Serre's law averages every closed round**: `∫₀^π ihPow q (2√q cos θ) (k + 2) dμ_q = 1 − q` for even `k`, `0` for odd `k`. -/
theorem serre_round_mean {q : ℝ} (hq : 1 < q) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, RH.BrandtLoops.ihPow q (2 * √q * Real.cos θ) (k + 2) * plancherel q θ =
      if Even k then 1 - q else 0 := by
  have hq0 : 0 ≤ q := by linarith
  have hcont : ∀ j : ℕ, Continuous (fun θ => su2Char j θ * plancherel q θ) := fun j => by
    have h1 : Continuous (su2Char j) := by unfold su2Char; fun_prop
    exact h1.mul (continuous_law (abs_inv_lt_one hq))
  have e : ∀ θ, RH.BrandtLoops.ihPow q (2 * √q * Real.cos θ) (k + 2) * plancherel q θ =
      √q ^ (k + 2) * (su2Char (k + 2) θ * plancherel q θ - su2Char k θ * plancherel q θ) := by
    intro θ
    rw [RH.BrandtLoops.ihPow_cos q θ hq0, show √q ^ (k + 2) * (su2Char (k + 2) θ * plancherel q θ -
      su2Char k θ * plancherel q θ) = √q ^ (k + 2) * ((su2Char (k + 2) θ - su2Char k θ) * plancherel q θ) by ring,
      char_diff]
    push_cast
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _)
    ((hcont _).intervalIntegrable _ _), plancherel_moment_pow hq, plancherel_moment_pow hq]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have he : Even (j + j + 2) := ⟨j + 1, by ring⟩
    rw [if_pos he, if_pos ⟨j, rfl⟩, if_pos ⟨j, rfl⟩, show (j + j + 2) / 2 = j + 1 by omega,
      show (j + j) / 2 = j by omega, show j + j + 2 = 2 * (j + 1) by ring, pow_mul, Real.sq_sqrt hq0, inv_pow, inv_pow]
    have hqne : q ≠ 0 := by linarith
    field_simp
    ring
  · have ho : ¬Even (2 * j + 1 + 2) := by
      rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring]
      exact Nat.not_even_two_mul_add_one (j + 1)
    rw [if_neg ho, if_neg (Nat.not_even_two_mul_add_one j), if_neg (Nat.not_even_two_mul_add_one j)]
    ring

/-- The averaged shell at length `k + 2`. -/
def meanShell (q u : ℝ) (k : ℕ) : ℝ := (if Even k then 1 - q else 0) * u ^ (k + 2) / ((k : ℝ) + 2)

/-- **The averaged shells sum to Ihara's factor**: `Σ_k (Serre's mean of round k + 2) u^{k+2}/(k + 2) = ((q − 1)/2) log(1 − u²)`. -/
theorem serre_shell_mean {q u : ℝ} (hu : |u| < 1) :
    HasSum (meanShell q u) ((q - 1) / 2 * Real.log (1 - u ^ 2)) := by
  have hu2 : |u ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg u]
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hu2).mul_left ((1 - q) / 2)
  have he : HasSum (fun j : ℕ => meanShell q u (2 * j)) ((1 - q) / 2 * -Real.log (1 - u ^ 2)) := by
    have hf : (fun j : ℕ => meanShell q u (2 * j)) = fun j : ℕ => (1 - q) / 2 * ((u ^ 2) ^ (j + 1) / ((j : ℝ) + 1)) := by
      funext j
      rw [meanShell, if_pos (even_two_mul j), show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]
      push_cast
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hf]
    exact h
  have ho : HasSum (fun j : ℕ => meanShell q u (2 * j + 1)) 0 := by
    have hf : (fun j : ℕ => meanShell q u (2 * j + 1)) = fun _ => 0 := by
      funext j
      rw [meanShell, if_neg (Nat.not_even_two_mul_add_one j)]
      ring
    rw [hf]
    exact hasSum_zero
  have hs := he.even_add_odd ho
  rw [show (1 - q) / 2 * -Real.log (1 - u ^ 2) + 0 = (q - 1) / 2 * Real.log (1 - u ^ 2) by ring] at hs
  exact hs

end RH.OpenEnd.ShellJoins
