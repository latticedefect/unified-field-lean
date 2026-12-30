import Vendor.Whole.Dec30.OpenEnd.Shells
import Vendor.Whole.Dec26.TwinNode.PentagonQuasi
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec30.OpenEnd.PentagonDet

/-!
# The pentagon of §3.0.9: the ring and the Möbius ring, and the shell phases split by the seam

Tom, 2026-12-30: "All five — Pentagon, Dehn–Niven, hexagonal zeta, SSH winding and 12-vertex closure".

`docs/DERIVATION_CHAIN_CLEAN.md` §3.0.9 (lines 8124–8190) gives the pentagon's coupling matrix `A = T + T†`, eigenvalues `2`,
`2cos(2π/5) = φ − 1`, `2cos(4π/5) = −φ`, and near line 8311 the defect that needs two turns, `720°`, "like a Möbius strip →
spin-1/2". Tom's own Lean, `intake/raw/thesis_rh/lean_rh_final/RHClose/PentagonalGoldenShell.lean`, has one golden plane of the
pentagon (`e₁ − e₄`, `e₃ − e₂`) carrying the level-167 golden companion, and a pentagon-to-Brandt intertwiner. Here, in the build:

* `rim ε`: five sites in a ring, hop `1` between neighbours and `ε` across the seam `4–0`. `rim 1` is the pentagon, `rim (−1)` the
  Möbius ring.
* **`rim_det`**: for a seam `ε = ±1`, `det(x − rim ε) = ihPow 1 x 5 − 2ε`. The characteristic polynomial is the fifth closed round
  of the step `x` at `q = 1` (`RH.BrandtLoops.ihPow`, the Ihara weight `αᵐ + βᵐ`), less twice the seam. The two determinants are
  computed in `PentagonDet.lean` with Mathlib's instances and carried over by `det_inst`.
* **`phase_on_rim`**: the shell phase `2cos(kπ/5) = ihPow 1 φ k` (`RH.OpenEnd.Shells.phase_rounds`) is an eigenvalue of
  `rim ((−1)ᵏ)`. Even shells live on the pentagon, odd shells on the Möbius ring: the fifth round of an odd shell is `−2`, so it
  closes only after two turns.
* `plain_det`, `twisted_det`: `(x − 2)(x² + x − 1)²` and `(x + 2)(x² − x − 1)²`; `plain_spectrum`, `twisted_spectrum`: the
  eigenvalues are `{2, φ − 1, −φ}` and `{−2, φ, 1 − φ}`.
* **`breathing_modes`**: the pentagon's Laplacian `2 − rim 1` has eigenvalues `0`, `3 − φ`, `2 + φ` (`lap_det`:
  `det(x − L) = x (x² − 5x + 5)²`), the chain's breathing modes `μ₁ = 3 − φ`, `μ₂ = 2 + φ` (line 13297), on five sites rather
  than its 89-node boundary.
* **`golden_planes`**: over `ℤ`, `rim 1 · P = P · (2 ⊕ G ⊕ G)` with `G = goldBlock = [[0, −1], [−1, −1]]`
  (`RH.Connect.BrandtGolden.goldBlock`, the golden block of `B₂(167)`), and `det P = −5` (`P_det`): the pentagon is the photon
  and two copies of the 167 golden pair. `golden_plane` is Tom's plane.
* **`to167`**: the map `v ↦ ⟨b₁, v⟩ g₁ + ⟨b₂, v⟩ g₂` from the pentagon into the 167 network carries the pentagon's hop to `B₂(167)`
  (`RH.Connect.BrandtGolden.brandt_on_golden_vendored`); `to167_photon`: it kills the photon.
* **`mobius_eq`**: `rim (−1) = −D · rim 1 · D`, `D = diag(1, −1, 1, −1, 1)`: on an odd ring the twist is the sign of the hop.
  **`mobius_plane`**: `rim (−1)` acts on the plane `D·(b₁, b₂)` by `F = −G = [[0, 1], [1, 1]]`, the Fibonacci matrix.
* **`fib_pow`**, **`mobius_hops`**: `n + 1` hops round the Möbius ring on that plane are `[[F_n, F_{n+1}], [F_{n+1}, F_{n+2}]]`;
  by Binet (`Real.coe_fib_eq`) the amplitude grows as `φⁿ`.
* **`tetra_gap`**: the five tetrahedra of `RH.TwistedNode.gap` leave a gap because `2cos tet = 2/3` exceeds the pentagon phase
  `ihPow 1 φ 2 = φ − 1`, and `tet/2π` is irrational (`RH.TwinNode.tet_irrational`, the chain's Dehn–Niven of §17.9F).

**What it teaches.** The pentagon and the Möbius pentagon are one polynomial, `ihPow 1 x 5 = ±2`: the fifth round of the step
must close to `+2` on the ring and to `−2` on the Möbius ring. The ten shell phases of `Shells.lean` are exactly the eigenvalues
of the two rings, split by the parity of the shell. The plain ring's golden pair `φ − 1, −φ` is the 167 golden block (a map into
the 167 network intertwines the hops), and the Möbius ring's is `φ, 1 − φ`, the Fibonacci matrix, whose powers grow as `φⁿ`.
The spin-½ reading of §3.0.9 is the seam: the odd shells, `φ` among them, need two turns.

**Triviality check.** `rim_det` is a five-by-five determinant and `ihPow`'s recursion; `phase_on_rim` is `ihPow_cos` at `5θ = kπ`;
the planes are finite integer identities, as in Tom's file. What is not here: the chain's `m_n = m_e φⁿ` (a mass ladder; the
powers of `F` are a statement about hops, not masses), and that a physical defect is this ring. All α readings stay speculative.
The other three items of the five are already proved in the tree and are used by name: the hexagonal zeta
`Σ_{(m,n) ≠ 0} (m² + mn + n²)^{−s} = 6 ζ(s) L(s, χ₋₃)` is `RH.EisensteinTorus.hasSum_lattice`; Dehn–Niven is
`RH.TwinNode.tet_irrational`, `tet_never_closes`, `gap_irrational`; the twelve-vertex closure of §1.3.3 is
`RH.TwistedNode.sky_nodes` (`Σ (6 − deg v) = 12`, each five-fold node one sixth of a turn, `60°`) and `two_skies`, with
`RH.TwinNode.twelve_pentagons`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.Pentagon

open Matrix Real

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances; here the computable ones decide
attribute [-instance] Classical.decEq Classical.propDecidable

/-- **The ring of five** with seam `ε`: hop `1` between neighbours, `ε` across `4–0`. -/
def rim {R : Type*} [CommRing R] (ε : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, 1, 0, 0, ε;
     1, 0, 1, 0, 0;
     0, 1, 0, 1, 0;
     0, 0, 1, 0, 1;
     ε, 0, 0, 1, 0]

/-! ## 1. One polynomial for both rings -/

/-- Every pair of instances on `Fin 5` gives the same determinant (the two determinants of `PentagonDet.lean` are computed
with Mathlib's own). -/
theorem det_inst {R : Type*} [CommRing R] {i i' : DecidableEq (Fin 5)} {f f' : Fintype (Fin 5)} (M : Matrix (Fin 5) (Fin 5) R) :
    @Matrix.det (Fin 5) i f R _ M = @Matrix.det (Fin 5) i' f' R _ M := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  obtain rfl : f = f' := Subsingleton.elim _ _
  rfl

theorem rim_sub (ε x : ℝ) : x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim ε =
    !![x, -1, 0, 0, -ε; -1, x, -1, 0, 0; 0, -1, x, -1, 0; 0, 0, -1, x, -1; -ε, 0, 0, -1, x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rim]

/-- **The characteristic polynomial is the fifth closed round less twice the seam**: for `ε = ±1`,
`det(x − rim ε) = ihPow 1 x 5 − 2ε`. -/
theorem rim_det (ε x : ℝ) (hε : ε ^ 2 = 1) :
    (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim ε).det = RH.BrandtLoops.ihPow 1 x 5 - 2 * ε := by
  rw [rim_sub]
  refine (det_inst _).trans ((RH.OpenEnd.PentagonDet.rimDet ε x hε).trans ?_)
  simp [RH.BrandtLoops.ihPow]
  ring

/-- **The shell phase `2cos(kπ/5)` is an eigenvalue of the ring with seam `(−1)ᵏ`.** -/
theorem phase_on_rim (k : ℕ) :
    (RH.BrandtLoops.ihPow 1 goldenRatio k • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim ((-1 : ℝ) ^ k)).det = 0 := by
  rw [rim_det _ _ (by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]), (RH.OpenEnd.Shells.phase_rounds k).1]
  have h := RH.BrandtLoops.ihPow_cos 1 (k * (π / 5)) zero_le_one 5
  simp only [Real.sqrt_one, mul_one, one_pow] at h
  rw [h, show ((5 : ℕ) : ℝ) * (k * (π / 5)) = (k : ℝ) * π by push_cast; ring, Real.cos_nat_mul_pi]
  ring

/-- The pentagon: `(x − 2)(x² + x − 1)²`. -/
theorem plain_det (x : ℝ) : (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim 1).det = (x - 2) * (x ^ 2 + x - 1) ^ 2 := by
  rw [rim_det _ _ (by norm_num)]
  simp [RH.BrandtLoops.ihPow]
  ring

/-- The Möbius ring: `(x + 2)(x² − x − 1)²`. -/
theorem twisted_det (x : ℝ) : (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim (-1)).det = (x + 2) * (x ^ 2 - x - 1) ^ 2 := by
  rw [rim_det _ _ (by norm_num)]
  simp [RH.BrandtLoops.ihPow]
  ring

/-- **The pentagon's eigenvalues are `2`, `φ − 1`, `−φ`.** -/
theorem plain_spectrum (x : ℝ) :
    (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim 1).det = 0 ↔ x = 2 ∨ x = goldenRatio - 1 ∨ x = -goldenRatio := by
  have g := Real.goldenRatio_sq
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have e : (x - 2) * (x ^ 2 + x - 1) ^ 2 = (x - 2) * ((x - (goldenRatio - 1)) * (x + goldenRatio)) ^ 2 := by
    congr 2
    linear_combination (-1 : ℝ) * g + (1 / 2 : ℝ) * h5
  rw [plain_det, e, mul_eq_zero, pow_eq_zero_iff two_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **The Möbius ring's eigenvalues are `−2`, `φ`, `1 − φ`.** -/
theorem twisted_spectrum (x : ℝ) :
    (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim (-1)).det = 0 ↔ x = -2 ∨ x = goldenRatio ∨ x = 1 - goldenRatio := by
  have g := Real.goldenRatio_sq
  have e : (x + 2) * (x ^ 2 - x - 1) ^ 2 = (x + 2) * ((x - goldenRatio) * (x - (1 - goldenRatio))) ^ 2 := by
    congr 2
    linear_combination g
  rw [twisted_det, e, mul_eq_zero, pow_eq_zero_iff two_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The pentagon's graph Laplacian `L = D − A = 2 − rim 1`, its breathing operator. -/
def lap : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) - rim 1

theorem lap_sub (x : ℝ) : x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - lap =
    !![x - 2, 1, 0, 0, 1; 1, x - 2, 1, 0, 0; 0, 1, x - 2, 1, 0; 0, 0, 1, x - 2, 1; 1, 0, 0, 1, x - 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lap, rim] <;> ring

/-- `det(x − L) = x (x² − 5x + 5)²`. -/
theorem lap_det (x : ℝ) : (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - lap).det = x * (x ^ 2 - 5 * x + 5) ^ 2 := by
  rw [lap_sub]
  exact (det_inst _).trans (RH.OpenEnd.PentagonDet.lapDet x)

/-- **The pentagon's breathing modes are `0`, `3 − φ` and `2 + φ`** (the chain, line 13297: `μ₁ = 3 − φ`, `μ₂ = 2 + φ`): the
Laplacian's eigenvalues are `2` less the ring's, the photon at `0` and each golden mode twice. -/
theorem breathing_modes (x : ℝ) :
    (x • (1 : Matrix (Fin 5) (Fin 5) ℝ) - lap).det = 0 ↔ x = 0 ∨ x = 3 - goldenRatio ∨ x = 2 + goldenRatio := by
  have g := Real.goldenRatio_sq
  have e : x * (x ^ 2 - 5 * x + 5) ^ 2 = x * ((x - (3 - goldenRatio)) * (x - (2 + goldenRatio))) ^ 2 := by
    congr 2
    linear_combination g
  rw [lap_det, e, mul_eq_zero, pow_eq_zero_iff two_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ## 2. The golden planes: two copies of the 167 golden block -/

/-- Tom's golden plane of the pentagon: the columns `b₁ = e₁ − e₄`, `b₂ = e₃ − e₂`. -/
def gold : Matrix (Fin 5) (Fin 2) ℤ := !![0, 0; 1, 0; 0, -1; 0, 1; -1, 0]

/-- The photon, Tom's plane, and its turn by one site (`e₂ − e₀`, `e₄ − e₃`), as columns. -/
def P : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, -1, 0;
     1, 1, 0, 0, 0;
     1, 0, -1, 1, 0;
     1, 0, 1, 0, -1;
     1, -1, 0, 0, 1]

/-- `2 ⊕ G ⊕ G`, `G` the 167 golden block. -/
def J : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, 0, 0, 0, 0;
     0, 0, -1, 0, 0;
     0, -1, -1, 0, 0;
     0, 0, 0, 0, -1;
     0, 0, 0, -1, -1]

/-- **Tom's plane carries the 167 golden block**: `rim 1 · (b₁, b₂) = (b₁, b₂) · goldBlock`. -/
theorem golden_plane : rim (1 : ℤ) * gold = gold * RH.Connect.BrandtGolden.goldBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rim, gold, RH.Connect.BrandtGolden.goldBlock, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The pentagon is the photon and two copies of the golden pair**: `rim 1 · P = P · (2 ⊕ G ⊕ G)`. -/
theorem golden_planes : rim (1 : ℤ) * P = P * J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rim, P, J, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The five columns are a basis over `ℚ`**: `det P = −5`. -/
theorem P_det : P.det = -5 := by
  unfold P
  exact (det_inst _).trans RH.OpenEnd.PentagonDet.pDet

/-- The plane's coordinates `(⟨b₁, v⟩, ⟨b₂, v⟩)`, sent to the 167 golden vectors `g₁ = e₄ − e₆`, `g₂ = e₇ − e₈`. -/
def to167 (v : Fin 5 → ℤ) : Fin 15 → ℤ :=
  (goldᵀ *ᵥ v) 0 • RH.Connect.BrandtGolden.gold1 + (goldᵀ *ᵥ v) 1 • RH.Connect.BrandtGolden.gold2

theorem gold_transpose : goldᵀ * rim (1 : ℤ) = RH.Connect.BrandtGolden.goldBlock * goldᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rim, gold, RH.Connect.BrandtGolden.goldBlock, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The pentagon maps into the 167 network, hop to hop**: `B₂(167) · to167 v = to167 (rim 1 · v)`. -/
theorem to167_hop (v : Fin 5 → ℤ) :
    RH.Connect.BrandtGolden.brandt167 *ᵥ to167 v = to167 (rim 1 *ᵥ v) := by
  obtain ⟨h1, h2⟩ := RH.Connect.BrandtGolden.brandt_on_golden_vendored
  have hc : goldᵀ *ᵥ (rim 1 *ᵥ v) = RH.Connect.BrandtGolden.goldBlock *ᵥ (goldᵀ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, gold_transpose, ← Matrix.mulVec_mulVec]
  unfold to167
  rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
  set a := (goldᵀ *ᵥ v) 0
  set b := (goldᵀ *ᵥ v) 1
  have e0 : (RH.Connect.BrandtGolden.goldBlock *ᵥ (goldᵀ *ᵥ v)) 0 = -b := by
    simp [RH.Connect.BrandtGolden.goldBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b]
  have e1 : (RH.Connect.BrandtGolden.goldBlock *ᵥ (goldᵀ *ᵥ v)) 1 = -a - b := by
    simp [RH.Connect.BrandtGolden.goldBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
    ring
  rw [e0, e1]
  module

/-- The photon `(1, 1, 1, 1, 1)` is the pentagon's top mode, eigenvalue `2`, and the map to 167 kills it. -/
theorem to167_photon : rim (1 : ℤ) *ᵥ (fun _ => 1) = (2 : ℤ) • (fun _ => 1) ∧ to167 (fun _ => 1) = 0 := by
  constructor
  · funext i
    fin_cases i <;> simp [rim, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · funext i
    simp [to167, gold, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-! ## 3. The Möbius ring: the twist is the sign, and the hops are Fibonacci -/

/-- `D = diag(1, −1, 1, −1, 1)`. -/
def D : Matrix (Fin 5) (Fin 5) ℤ := Matrix.diagonal ![1, -1, 1, -1, 1]

/-- **On an odd ring the twist is the sign of the hop**: `rim (−1) = −D · rim 1 · D`, `D² = 1`. -/
theorem mobius_eq : rim (-1 : ℤ) = -(D * rim 1 * D) ∧ D * D = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rim, D, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.one_apply]

/-- The Fibonacci matrix `F = −G`. -/
def F : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]

theorem F_eq : F = -RH.Connect.BrandtGolden.goldBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F, RH.Connect.BrandtGolden.goldBlock]

/-- **The Möbius ring acts on the plane `D·(b₁, b₂)` by the Fibonacci matrix.** -/
theorem mobius_plane : rim (-1 : ℤ) * (D * gold) = (D * gold) * F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rim, D, gold, F, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]

/-- `Fⁿ⁺¹ = [[F_n, F_{n+1}], [F_{n+1}, F_{n+2}]]`. -/
theorem fib_pow (n : ℕ) :
    F ^ (n + 1) = !![(Nat.fib n : ℤ), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib (n + 2)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

theorem pow_intertwine {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m m ℤ}
    {X : Matrix m n ℤ} {B : Matrix n n ℤ} (h : A * X = X * B) (k : ℕ) : A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- **`n + 1` hops round the Möbius ring on its golden plane are Fibonacci numbers.** -/
theorem mobius_hops (n : ℕ) : rim (-1 : ℤ) ^ (n + 1) * (D * gold) =
    (D * gold) * !![(Nat.fib n : ℤ), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib (n + 2)] := by
  rw [pow_intertwine mobius_plane, fib_pow]

/-! ## 4. The five tetrahedra and the pentagon phase -/

/-- **Five tetrahedra leave a gap because `2cos tet = 2/3` exceeds the pentagon phase `ihPow 1 φ 2 = φ − 1`**; six overfill, and
no number closes (`tet/2π` irrational, Dehn–Niven). -/
theorem tetra_gap :
    RH.BrandtLoops.ihPow 1 goldenRatio 2 < 2 * Real.cos RH.TwistedNode.tet ∧ 5 * RH.TwistedNode.tet < 2 * π ∧
      2 * π < 6 * RH.TwistedNode.tet ∧ Irrational (RH.TwistedNode.tet / (2 * π)) := by
  refine ⟨?_, RH.TwistedNode.gap.1, RH.TwistedNode.gap.2, RH.TwinNode.tet_irrational⟩
  rw [RH.OpenEnd.Shells.phase_values.1, RH.TwinNode.cos_tet]
  have h5 : √5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [goldenRatio]
  linarith

end RH.OpenEnd.Pentagon
