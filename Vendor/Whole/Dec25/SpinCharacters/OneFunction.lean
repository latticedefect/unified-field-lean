import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower
import Vendor.Whole.Dec22.HartnollAdelic.SymPowerDoor
import Vendor.Whole.Dec22.HartnollAdelic.OneCharacter
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine

/-!
# The spin characters, 1: one function under eight names

The character of `SU(2)` on the spin-`k/2` representation, `h_k = ∑_{i ≤ k} αⁱ β^{k−i}` with `α + β = t`, `αβ = q`, is
defined in the tree in at least eight places, in bodies of work that do not cite one another:

| name | file | form |
|---|---|---|
| `YangMills.HalfStepLetters.hsum`, `symTr` | `.lake/ym_gap/YMGap/HalfStepLetters.lean:88, 96` | the sum; the recursion, any ring |
| `RH.RankinPower.symSum` | `Vendor/Whole/Dec18/TurokCmHartnollMp/RankinPower.lean:34` | the sum (Deligne's mechanism) |
| `RH.LefschetzTau.symTrace` | `Vendor/Whole/Dec18/TurokCmHartnollMp/LefschetzTau.lean:33` | the recursion over `ℤ` (Part A's `heckeTr`) |
| `RH.BilliardBound.symTrace` | `Vendor/Whole/Dec22/HartnollAdelic/SymPowerDoor.lean:42` | the reflected sum over `ℂ` |
| `RH.BoostRotation.heckePow` | `Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean:247` | the recursion over `ℝ` |
| `RH.LucasDiophantine.lucasU` | `Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean:67` | the Lucas sequence, shifted by one |
| `RH.BoostRotation.su2Char`, `RH.BerryPhase.heckeTower` | `BoostRotation.lean:258`, `BerryPhase.lean` | the angle form |
| `RH.WilsonEdgeODE.cu`, Mathlib's `Polynomial.Chebyshev.U` | `WilsonEdgeODE.lean:40` | Chebyshev of the second kind |

ym_gap's two definitions are not in the build; they are restated here verbatim (`hsum`, `symTr`), with the source path and
line. `Definitions/Def_U64_*` carries none of ym_gap's `HalfStepLetters` (searched).

**Used by name.** `RH.RankinPower.symSum`, `symSum_succ`, `symTrace_eq_symSum`; `RH.BilliardBound.symTrace`,
`symTrace_succ`, `symTrace_succ_succ`; `RH.BoostRotation.heckePow`, `heckePow_rotation`, `su2Char`;
`RH.BerryPhase.heckeTower_eq_su2Char` (`Vendor/Whole/Dec22/HartnollAdelic/OneCharacter.lean`);
`RH.WilsonLoops.su2Char_eq_cu` (`Vendor/Whole/Dec18/SethWilsonNotes/WilsonLoops.lean`);
`RH.MigdalJoin.cu_eq_chebyshevU` (`Vendor/Whole/Dec18/SethWilsonNotes/MigdalJoin.lean`);
`RH.LucasDiophantine.lucasU_eq_sum_of_roots`, `heckePow_eq_lucasU`.

**New here.** `symSum_succ_succ` (the two-term recursion of the sum), `symSum_eq_of_rec` (any sequence with the
recursion and the first two values is `symSum`: the one lemma that every join below uses), and the joins
`hsum_eq_symSum`, `symTr_eq_symTrace`, `billiard_eq_symSum`, `heckePow_eq_symSum`, `lucasU_eq_symSum`,
`symSum_angle` (`α = √m e^{iθ}`, `β = √m e^{−iθ}`: `h_k = √m^k χ_k(θ)`), `su2Char_eq_chebyshevU`, and
**`one_function`**, all of them at once.

**Triviality.** `hsum_eq_symSum` is `rfl`: ym_gap's `hsum` and Rankin's `symSum` are the same expression, letter for
letter. `billiard_eq_symSum` is the sum read backwards. The content is in the joins of the sum with the recursions
(`symTr`, `LefschetzTau.symTrace`, `heckePow`, `lucasU`) and with the angle (`su2Char`, `heckeTower`, Chebyshev), which
are definitions of a different shape.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinCharacters

open Finset RH.RankinPower

/-! ## ym_gap's two definitions, verbatim -/

/-- ym_gap's trace on the `n`-th symmetric power of a `2 × 2` matrix with trace `T` and determinant `p`, restated
verbatim from `.lake/ym_gap/YMGap/HalfStepLetters.lean:88` (`YangMills.HalfStepLetters.symTr`; copies in
`intake/raw/ym_gap_wick_2026-12-14/YMGap/HalfStepLetters.lean`, `intake/raw/plans_2026-11-17/ym_gap_newer/
HalfStepLetters.lean`). -/
def symTr {R : Type*} [CommRing R] : ℕ → R → R → R
  | 0, _, _ => 1
  | 1, T, _ => T
  | (n + 2), T, p => T * symTr (n + 1) T p - p * symTr n T p

/-- ym_gap's sum `Σ_{i ≤ n} xⁱ y^{n−i}`, restated verbatim from `.lake/ym_gap/YMGap/HalfStepLetters.lean:96`
(`YangMills.HalfStepLetters.hsum`). -/
def hsum {R : Type*} [CommRing R] (x y : R) (n : ℕ) : R := ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i)

variable {R : Type*} [CommRing R]

/-! ## The sum and its recursion -/

theorem symSum_zero (α β : R) : symSum α β 0 = 1 := by simp [symSum]

theorem symSum_one (α β : R) : symSum α β 1 = α + β := by
  have h := symSum_succ α β 0
  simp only [zero_add, pow_one] at h
  rw [h, symSum_zero]
  ring

/-- **The recursion of the sum**: `h_{k+2} = (α + β) h_{k+1} − αβ h_k`. -/
theorem symSum_succ_succ (α β : R) (k : ℕ) :
    symSum α β (k + 2) = (α + β) * symSum α β (k + 1) - α * β * symSum α β k := by
  have e1 := symSum_succ α β (k + 1)
  have e0 := symSum_succ α β k
  rw [show k + 1 + 1 = k + 2 from rfl] at e1
  rw [e1, e0]
  ring

/-- **Every sequence with the recursion is the sum**: if `g 0 = 1`, `g 1 = α + β` and
`g (k + 2) = (α + β) g (k + 1) − αβ g k`, then `g k = ∑_{i ≤ k} αⁱ β^{k−i}` for every `k`. -/
theorem symSum_eq_of_rec (α β : R) (g : ℕ → R) (h0 : g 0 = 1) (h1 : g 1 = α + β)
    (h2 : ∀ k, g (k + 2) = (α + β) * g (k + 1) - α * β * g k) : ∀ k, symSum α β k = g k
  | 0 => by rw [h0, symSum_zero]
  | 1 => by rw [h1, symSum_one]
  | k + 2 => by
    rw [symSum_succ_succ, h2, symSum_eq_of_rec α β g h0 h1 h2 (k + 1), symSum_eq_of_rec α β g h0 h1 h2 k]

/-! ## The joins -/

/-- **ym_gap's `hsum` is Rankin's `symSum`** (the same expression: `rfl`). -/
theorem hsum_eq_symSum (x y : R) (n : ℕ) : hsum x y n = symSum x y n := rfl

/-- **ym_gap's `symTr` is the tree's `LefschetzTau.symTrace`**, cast to any ring. -/
theorem symTr_eq_symTrace (t q : ℤ) : ∀ n, symTr n (t : R) (q : R) = (RH.LefschetzTau.symTrace n t q : R)
  | 0 => by simp [symTr, RH.LefschetzTau.symTrace]
  | 1 => by simp [symTr, RH.LefschetzTau.symTrace]
  | n + 2 => by
    simp only [symTr, RH.LefschetzTau.symTrace]
    rw [symTr_eq_symTrace t q (n + 1), symTr_eq_symTrace t q n]
    push_cast
    ring

/-- **ym_gap's `symTr` is the sum** (ym_gap's own `symTr_eq_hsum`, here through `symSum_eq_of_rec`). -/
theorem symTr_eq_symSum (α β : R) (n : ℕ) : symTr n (α + β) (α * β) = symSum α β n := by
  refine (symSum_eq_of_rec α β (fun k => symTr k (α + β) (α * β)) rfl rfl (fun k => ?_) n).symm
  rfl

/-- **The tree's `LefschetzTau.symTrace` is the sum** (`RH.RankinPower.symTrace_eq_symSum`). -/
theorem symTrace_eq_symSum' (t q : ℤ) (α β : R) (h1 : α + β = t) (h2 : α * β = q) (n : ℕ) :
    (RH.LefschetzTau.symTrace n t q : R) = symSum α β n :=
  symTrace_eq_symSum t q α β h1 h2 n

/-- **Hartnoll's `BilliardBound.symTrace` is the sum** (read backwards). -/
theorem billiard_eq_symSum (α β : ℂ) (k : ℕ) : RH.BilliardBound.symTrace α β k = symSum α β k := by
  refine (symSum_eq_of_rec α β (RH.BilliardBound.symTrace α β) ?_ ?_
    (fun k => RH.BilliardBound.symTrace_succ_succ α β k) k).symm
  · simp [RH.BilliardBound.symTrace]
  · have h := RH.BilliardBound.symTrace_succ α β 0
    simp only [zero_add, pow_one] at h
    rw [h]
    simp [RH.BilliardBound.symTrace]

/-- **The boost-rotation harmonic `heckePow` is the sum**: for complex roots `α + β = λ`, `αβ = q`. -/
theorem heckePow_eq_symSum (q lam : ℝ) (α β : ℂ) (h1 : α + β = lam) (h2 : α * β = q) (k : ℕ) :
    ((RH.BoostRotation.heckePow q lam k : ℝ) : ℂ) = symSum α β k := by
  refine (symSum_eq_of_rec α β (fun k => ((RH.BoostRotation.heckePow q lam k : ℝ) : ℂ)) ?_ ?_ (fun k => ?_) k).symm
  · simp [RH.BoostRotation.heckePow]
  · simp [RH.BoostRotation.heckePow, h1]
  · simp only [RH.BoostRotation.heckePow]
    push_cast
    rw [h1, h2]

/-- **The Lucas sequence is the sum**, shifted by one: `U_{k+1}(α + β, αβ) = h_k`
(`RH.LucasDiophantine.lucasU_eq_sum_of_roots`). -/
theorem lucasU_eq_symSum (α β : R) (k : ℕ) :
    RH.LucasDiophantine.lucasU (α + β) (α * β) (k + 1) = symSum α β k :=
  RH.LucasDiophantine.lucasU_eq_sum_of_roots rfl rfl k

/-- **The character is Chebyshev's `U`**: `χ_k(θ) = U_k(cos θ)` (`RH.WilsonLoops.su2Char_eq_cu`,
`RH.MigdalJoin.cu_eq_chebyshevU`). -/
theorem su2Char_eq_chebyshevU (k : ℕ) (θ : ℝ) :
    RH.BoostRotation.su2Char k θ = (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) := by
  rw [RH.WilsonLoops.su2Char_eq_cu, RH.MigdalJoin.cu_eq_chebyshevU]

/-- The roots `√m e^{±iθ}`: their sum is `2√m cos θ`. -/
theorem angle_roots_add (m θ : ℝ) :
    (Real.sqrt m : ℂ) * Complex.exp (θ * Complex.I) + (Real.sqrt m : ℂ) * Complex.exp (-θ * Complex.I) =
      ((2 * Real.sqrt m * Real.cos θ : ℝ) : ℂ) := by
  rw [← mul_add, ← Complex.two_cos]
  push_cast
  ring

/-- The roots `√m e^{±iθ}`: their product is `m` (`m ≥ 0`). -/
theorem angle_roots_mul {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) :
    (Real.sqrt m : ℂ) * Complex.exp (θ * Complex.I) * ((Real.sqrt m : ℂ) * Complex.exp (-θ * Complex.I)) =
      (m : ℂ) := by
  have he : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hs : ((Real.sqrt m : ℝ) : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm]
  calc (Real.sqrt m : ℂ) * Complex.exp (θ * Complex.I) * ((Real.sqrt m : ℂ) * Complex.exp (-θ * Complex.I))
      = ((Real.sqrt m : ℂ) * (Real.sqrt m : ℂ)) * (Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I)) := by
        ring
    _ = (m : ℂ) := by rw [hs, he, mul_one]

/-- **The sum at the roots `√m e^{±iθ}` is `√m^k` times the spin-`k/2` character**:
`∑_{i ≤ k} (√m e^{iθ})ⁱ (√m e^{−iθ})^{k−i} = √m^k χ_k(θ)`. -/
theorem symSum_angle {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) (k : ℕ) :
    symSum ((Real.sqrt m : ℂ) * Complex.exp (θ * Complex.I)) ((Real.sqrt m : ℂ) * Complex.exp (-θ * Complex.I)) k =
      ((Real.sqrt m ^ k * RH.BoostRotation.su2Char k θ : ℝ) : ℂ) := by
  rw [← heckePow_eq_symSum m (2 * Real.sqrt m * Real.cos θ) _ _ (angle_roots_add m θ) (angle_roots_mul hm θ),
    RH.BoostRotation.heckePow_rotation hm]

/-- **One function.** For `α + β = t`, `αβ = q` (integers `t, q`, complex `α, β`):
ym_gap's `hsum`, Rankin's `symSum`, Hartnoll's `BilliardBound.symTrace`, ym_gap's `symTr`, the tree's
`LefschetzTau.symTrace`, the boost-rotation `heckePow` and the Lucas `U_{n+1}` are one value; and at `t = 2√m cos θ`,
`q = m` it is `√m^n` times the spin-`n/2` character `su2Char n θ`, which is `heckeTower θ n` and `U_n(cos θ)`. -/
theorem one_function (t q : ℤ) (α β : ℂ) (h1 : α + β = t) (h2 : α * β = q) (n : ℕ) :
    hsum α β n = symSum α β n ∧
    RH.BilliardBound.symTrace α β n = symSum α β n ∧
    symTr n (t : ℂ) (q : ℂ) = symSum α β n ∧
    (RH.LefschetzTau.symTrace n t q : ℂ) = symSum α β n ∧
    ((RH.BoostRotation.heckePow (q : ℝ) (t : ℝ) n : ℝ) : ℂ) = symSum α β n ∧
    RH.LucasDiophantine.lucasU (t : ℂ) (q : ℂ) (n + 1) = symSum α β n ∧
    (∀ (m : ℝ), 0 ≤ m → ∀ θ : ℝ, (t : ℝ) = 2 * Real.sqrt m * Real.cos θ → (q : ℝ) = m →
      symSum α β n = ((Real.sqrt m ^ n * RH.BoostRotation.su2Char n θ : ℝ) : ℂ) ∧
      RH.BoostRotation.su2Char n θ = RH.BerryPhase.heckeTower θ n ∧
      RH.BoostRotation.su2Char n θ = (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ)) := by
  have hL : (RH.LefschetzTau.symTrace n t q : ℂ) = symSum α β n := symTrace_eq_symSum t q α β h1 h2 n
  refine ⟨rfl, billiard_eq_symSum α β n, ?_, hL, ?_, ?_, fun m hm θ ht hq => ⟨?_, ?_, su2Char_eq_chebyshevU n θ⟩⟩
  · rw [symTr_eq_symTrace, hL]
  · exact heckePow_eq_symSum _ _ α β (by rw [h1]; push_cast; rfl) (by rw [h2]; push_cast; rfl) n
  · rw [← h1, ← h2]; exact lucasU_eq_symSum α β n
  · rw [← heckePow_eq_symSum (q : ℝ) (t : ℝ) α β (by rw [h1]; push_cast; rfl) (by rw [h2]; push_cast; rfl) n,
      ht, hq, RH.BoostRotation.heckePow_rotation hm]
  · rw [RH.BerryPhase.heckeTower_eq_su2Char]

end RH.SpinCharacters

#print axioms RH.SpinCharacters.symSum_eq_of_rec
#print axioms RH.SpinCharacters.symTr_eq_symTrace
#print axioms RH.SpinCharacters.billiard_eq_symSum
#print axioms RH.SpinCharacters.heckePow_eq_symSum
#print axioms RH.SpinCharacters.symSum_angle
#print axioms RH.SpinCharacters.su2Char_eq_chebyshevU
#print axioms RH.SpinCharacters.one_function
