import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Nov07.GrossLattice
import Vendor.Whole.Dec31.ThesisCh7.GoldenPID

/-!
# Chapter 7: Kohnen's form `g₆`, the weight-`3/2` partner of the golden form at 167

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`. Tom's construction is
thesis chapter 11, receipt 110 (`intake/raw/thesis_other/11_qm_brandt_arithmetic/sage/110f_kohnen_eigenform_by_hecke_matrices.gp`,
output `_out/110f_gp_raw.txt`): the Kohnen plus-space eigenform of `S_{3/2}(Γ₀(668))` with `T(9) = −y`, `y² = y + 1`,
normalised by `c(20) = 1`. Its coefficients lie in `ℤ[φ]` (`GoldenPID.Zφ`); `kTab` is that table, nonzero entries,
`n ≤ 1000`, as `(n, A, B)` for `c(n) = A + B y`.

What the kernel checks here, on the table:
* `hecke_3` … `hecke_13`: the eigen-relations `c(p²n) + (−n/p) c(n) + p c(n/p²) = a_p c(n)` for `p = 3, 5, 7, 11, 13`,
  every `n` with `p²n ≤ 1000`, with `a_3 = −y`, `a_5 = −1`, `a_7 = y − 3`, `a_11 = 0`, `a_13 = −y − 2`;
* `plus_space`: `c(n) = 0` for `n ≡ 1, 2 (mod 4)`;
* `inert_zero`: `c(n) = 0` whenever `(−n | 167) = −1`, Kohnen's sign condition at `p = 167`, on every `n ≤ 1000`. This is
  the content of `GoldenSurface.kohnen_sign` (whose field is typed `ℤ → ℤ` and cannot hold these values);
* `chapter_values`: the chapter's coefficients `c(15) = −φ`, `c(20) = 1`, `c(40) = φ`, `c(43) = −1/φ`, `c(52) = φ²`,
  `c(120) = √5`, `c(123) = 1/φ²`, `c(148) = −√5`, `c(163) = 2`, `c(187) = −2`, and `c(3) = c(4) = c(7) = c(8) = c(11) = c(12) = 0`;
* **correction** `c67_correction`: `c(67) = −φ²`; the chapter (§7 line 565) prints `c(67) = φ²`.

The `a_p` are the tree's golden Hecke values (`RH.ThesisCh7.golden_values`: `B₂ = −μ`, `B₃ = μ − 1`, `B₅ = −1`,
`B₇ = −2 − μ`) at `μ = 1 − y`, the other root (`golden_values_conj`).

The lattice side (`lam1_theta_below_p`): Gross's theta series are counts on the lattices `{2x − Tr x : x ∈ O_i}` of the
15 left orders; for the `j = 1728` order `Lam1 41` (`RH.GrossLattice`, maximal by `isMaximalOrder_Lam1`) every value
below `167` is `4b²`, with `(−4b² | 167) = −1`, so that class contributes nothing to `g₆` below `p`. `g₆` is **not**
Gross's ternary sum `Σᵢ vᵢ θᵢ/wᵢ`: the golden form has root number `−1`, and on such forms that sum is identically `0`
(Sage, 2027-01-01: zero for both golden vectors, against the Hurwitz class numbers for the Eisenstein vector and nonzero
values for the degree-12 `W = +1` orbit). `g₆` is the Gross–Kohnen–Zagier form, read off the Heegner points, as receipt 110 builds it.
-/

namespace RH.ThesisCh7.Kohnen

attribute [-instance] Classical.propDecidable Classical.decEq

/-- Tom's `g₆` (receipt 110f), nonzero coefficients `(n, A, B)`, `c(n) = A + B y`, `n ≤ 1000`. -/
def kTab : List (ℕ × ℤ × ℤ) := [
  (15, 0, -1), (20, 1, 0), (23, 1, 0), (35, -1, 0), (39, -1, 0), (40, 0, 1), (43, 1, -1), (51, 1, -1),
  (52, 1, 1), (60, -1, 1), (67, -1, -1), (68, 0, -1), (71, 0, 1), (79, -1, -1), (80, -1, 1), (83, -1, 1),
  (91, 1, -1), (92, -2, 1), (103, 0, 1), (104, -1, 0), (111, 0, -1), (119, 0, 1), (120, -1, 2), (123, 2, -1),
  (131, -1, 1), (135, 1, 1), (136, 1, 1), (139, 0, 1), (140, 0, -1), (148, 1, -2), (151, -1, 0), (156, 2, -1),
  (160, 1, 0), (163, 2, 0), (164, 1, 0), (167, 0, -1), (172, -1, 0), (180, -1, -1), (184, 1, 1), (187, -2, 0),
  (204, -1, 0), (207, -1, -1), (208, 0, 1), (219, -1, -1), (227, 1, -1), (235, -1, 1), (240, 2, 1), (259, 1, 0),
  (268, -1, -2), (272, -1, 0), (276, 1, 0), (280, -1, -1), (284, 1, -1), (287, 1, 0), (292, -2, -1), (296, -2, 1),
  (303, 0, -1), (307, -1, 0), (312, 3, 1), (315, 1, 1), (316, 1, 0), (320, 0, -1), (323, -2, 2), (328, 0, -1),
  (331, 1, 1), (332, 1, 0), (339, 0, -1), (344, 2, -1), (347, 0, 1), (351, 0, 1), (360, -1, 0), (364, -1, 0),
  (368, 1, -2), (371, 2, 0), (375, 0, 1), (379, -1, 1), (387, 2, -1), (403, 0, 2), (404, -1, 0), (408, -2, 1),
  (412, 1, -1), (416, 1, -1), (420, 1, -2), (424, -2, 0), (435, -2, 1), (436, -2, -2), (439, 1, 1), (440, 0, -2),
  (443, 0, 1), (444, -1, 1), (447, 1, 1), (452, -1, 2), (459, 1, 0), (463, 1, -1), (468, 0, -1), (472, 0, 2),
  (476, 1, -1), (480, 3, -1), (483, -1, -2), (487, 1, 1), (492, -1, 1), (499, -3, 2), (500, -1, 0), (511, 0, -1),
  (516, -1, -1), (524, 1, 0), (527, 2, 0), (535, 1, 1), (536, 0, -1), (540, -1, 0), (544, 0, 1), (547, 1, -2),
  (552, 0, 1), (556, 1, 1), (560, 1, 0), (568, -1, 0), (571, -3, 0), (579, -1, 2), (580, 1, 0), (583, 0, 2),
  (584, 1, -1), (587, -1, 0), (591, -1, -1), (592, -3, 1), (596, 0, 1), (603, 0, 1), (604, 2, -1), (607, 0, 1),
  (611, -2, 1), (612, 1, 2), (619, 0, -2), (624, -1, 2), (632, 0, -1), (635, -1, 1), (639, -1, -2), (640, -1, -1),
  (643, 2, 1), (644, 1, -1), (647, -1, 0), (652, 0, 2), (656, -1, 1), (660, -2, 0), (664, -2, -1), (667, 1, 0),
  (668, -1, 1), (683, -2, 3), (688, -1, 1), (691, -1, 1), (703, 0, -2), (707, 1, 0), (708, 2, -2), (711, 0, 1),
  (719, 0, 1), (720, 0, -1), (723, -1, -2), (727, 1, 0), (728, 2, -1), (735, -1, 1), (736, 0, 1), (739, 1, 0),
  (747, 0, -1), (748, 0, -2), (751, -1, -1), (759, -2, 0), (760, 2, -2), (763, 2, -2), (771, 1, -2), (772, 3, 1),
  (779, 2, 0), (787, 0, -2), (788, 2, -3), (791, -1, 0), (799, 1, 0), (803, 2, 0), (804, -1, 1), (807, -1, 0),
  (808, 2, 1), (811, 1, 1), (816, -1, 1), (819, 2, -1), (823, -2, -1), (824, -1, 0), (827, 1, 0), (828, 1, 0),
  (831, 1, 1), (832, -1, -2), (835, -1, 0), (840, 0, 3), (852, 0, -1), (872, -2, 0), (875, 1, 0), (876, -1, -2),
  (887, 1, 1), (888, 1, 2), (895, 1, 0), (903, -1, -1), (904, 2, -3), (908, -1, 0), (915, 0, 1), (927, -1, 0),
  (936, 1, 1), (939, 1, -2), (940, 1, 0), (948, -1, 1), (952, 1, 0), (955, 0, -1), (960, 1, 0), (964, 1, -1),
  (971, -1, -1), (975, 2, 0), (980, -4, 1), (984, 1, 2), (991, 2, 0), (995, 0, 1), (996, -1, 3), (999, 1, 1),
  (1000, 0, -1)]

/-- The coefficient `c(n)` as a pair `(A, B)`. -/
def cP (n : ℕ) : ℤ × ℤ := ((kTab.find? (fun e => e.1 == n)).map (·.2)).getD (0, 0)

/-- Multiplication in `ℤ[y]`, `y² = y + 1`, on pairs. -/
def mulP (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)

/-- The Legendre symbol `(−n | p)` by Euler's criterion, `p` an odd prime. -/
def kr (p n : ℕ) : ℤ :=
  if n % p = 0 then 0 else if (p - n % p) ^ ((p - 1) / 2) % p = 1 then 1 else -1

/-- The `T(p²)` relation at `n`. -/
def heckeAt (p : ℕ) (ap : ℤ × ℤ) (n : ℕ) : Bool :=
  let lhs := cP (p * p * n) + kr p n • cP n + (if n % (p * p) = 0 then (p : ℤ) • cP (n / (p * p)) else (0, 0))
  lhs == mulP ap (cP n)

/-- The `T(p²)` relation on every `1 ≤ n` with `p²n ≤ 1000`. -/
def heckeOK (p : ℕ) (ap : ℤ × ℤ) : Bool :=
  (List.range (1000 / (p * p) + 1)).all fun n => n == 0 || heckeAt p ap n

theorem hecke_3 : heckeOK 3 (0, -1) = true := by decide +kernel
theorem hecke_5 : heckeOK 5 (-1, 0) = true := by decide +kernel
theorem hecke_7 : heckeOK 7 (-3, 1) = true := by decide +kernel
theorem hecke_11 : heckeOK 11 (0, 0) = true := by decide +kernel
theorem hecke_13 : heckeOK 13 (-2, -1) = true := by decide +kernel

/-- **Plus space.** `c(n) = 0` for `n ≡ 1, 2 (mod 4)`, `n ≤ 1000`. -/
theorem plus_space : (List.range 1001).all (fun n => (n % 4 == 1 || n % 4 == 2) → cP n == (0, 0)) = true := by
  decide +kernel

/-- **Kohnen's sign condition at 167.** `c(n) = 0` whenever `(−n | 167) = −1`, `n ≤ 1000`. -/
theorem inert_zero : (List.range 1001).all (fun n => kr 167 n == -1 → cP n == (0, 0)) = true := by
  decide +kernel

/-- The norm `A² + AB − B²` of `A + Bφ`. -/
def normP (u : ℤ × ℤ) : ℤ := u.1 * u.1 + u.1 * u.2 - u.2 * u.2

/-- **Receipt 109's range.** Below `200` every coefficient has norm `0, ±1, ±4, ±5`: zero, a unit, `2·unit` or `√5·unit`. -/
theorem norms_below_200 :
    (List.range 200).all (fun n => ([0, 1, -1, 4, -4, 5, -5] : List ℤ).contains (normP (cP n))) = true := by
  decide +kernel

/-- **Past 200.** `c(571) = −3`, of norm `9`: not of the form `c·φᵏ` with `c ∈ {±1, ±√5, ±2}`. -/
theorem c571 : cP 571 = (-3, 0) ∧ normP (cP 571) = 9 := by decide +kernel

open GoldenPID

/-- `c(n)` in `ℤ[φ]`. -/
def c (n : ℕ) : Zφ := ⟨(cP n).1, (cP n).2⟩

/-- `φ = y` in `ℤ[φ]`. -/
def φ : Zφ := ⟨0, 1⟩

theorem c_eq {n : ℕ} {a b : ℤ} (h : cP n = (a, b)) : c n = ⟨a, b⟩ := by simp [c, h]

/-- The table at the chapter's discriminants, as pairs `(A, B)`. -/
theorem chapter_pairs :
    cP 15 = (0, -1) ∧ cP 20 = (1, 0) ∧ cP 40 = (0, 1) ∧ cP 43 = (1, -1) ∧ cP 52 = (1, 1) ∧ cP 120 = (-1, 2) ∧
      cP 123 = (2, -1) ∧ cP 148 = (1, -2) ∧ cP 163 = (2, 0) ∧ cP 187 = (-2, 0) ∧ cP 67 = (-1, -1) ∧
      cP 3 = (0, 0) ∧ cP 4 = (0, 0) ∧ cP 7 = (0, 0) ∧ cP 8 = (0, 0) ∧ cP 11 = (0, 0) ∧ cP 12 = (0, 0) := by
  decide +kernel

/-- **The chapter's coefficients**, in the units `φ`, `1/φ = φ − 1`, `φ² = φ + 1`, `1/φ² = 2 − φ`, `√5 = 2φ − 1`. -/
theorem chapter_values :
    c 15 = -φ ∧ c 20 = 1 ∧ c 40 = φ ∧ c 43 = -(φ - 1) ∧ c 52 = φ + 1 ∧ c 120 = 2 * φ - 1 ∧
      c 123 = 2 - φ ∧ c 148 = -(2 * φ - 1) ∧ c 163 = 2 ∧ c 187 = -2 ∧
      c 3 = 0 ∧ c 4 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 11 = 0 ∧ c 12 = 0 := by
  obtain ⟨h15, h20, h40, h43, h52, h120, h123, h148, h163, h187, -, h3, h4, h7, h8, h11, h12⟩ := chapter_pairs
  rw [c_eq h15, c_eq h20, c_eq h40, c_eq h43, c_eq h52, c_eq h120, c_eq h123, c_eq h148, c_eq h163, c_eq h187,
    c_eq h3, c_eq h4, c_eq h7, c_eq h8, c_eq h11, c_eq h12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [φ] <;> rfl

/-- **Correction.** `c(67) = −φ²`; the chapter prints `φ²`. -/
theorem c67_correction : c 67 = -(φ + 1) := by
  rw [c_eq chapter_pairs.2.2.2.2.2.2.2.2.2.2.1]; ext <;> simp [φ] <;> rfl

/-- `φ² = φ + 1` in `ℤ[φ]`. -/
theorem φ_sq : φ ^ 2 = φ + 1 := by ext <;> simp [φ, pow_two] <;> rfl

/-- **The Hecke eigenvalues are the tree's golden values at the other root.** For `μ² = μ + 1`, `y = 1 − μ` is a root
too, and `a_2 = y − 1 = −μ`, `a_3 = −y = μ − 1`, `a_5 = −1`, `a_7 = y − 3 = −2 − μ`: the values of
`RH.ThesisCh7.golden_values`. -/
theorem golden_values_conj {R : Type*} [CommRing R] {μ : R} (hμ : μ ^ 2 = μ + 1) :
    (1 - μ) ^ 2 = (1 - μ) + 1 ∧ (1 - μ) - 1 = -μ ∧ -(1 - μ) = μ - 1 ∧ (1 - μ) - 3 = -2 - μ := by
  refine ⟨by linear_combination hμ, by ring, by ring, by ring⟩

/-- **The `j = 1728` class below `p`.** Every value of the Gross form of `Lam1 41` below `167` is `4b²`
(`RH.GrossLattice.p_le_grossQ`). -/
theorem lam1_theta_below_p {b c d : ℤ} (h : RH.GrossLattice.grossQ 41 b c d < 167) :
    c = 0 ∧ d = 0 ∧ RH.GrossLattice.grossQ 41 b c d = 4 * b ^ 2 := by
  by_cases hcd : (c, d) = (0, 0)
  · simp only [Prod.mk.injEq] at hcd
    obtain ⟨rfl, rfl⟩ := hcd
    exact ⟨rfl, rfl, by unfold RH.GrossLattice.grossQ; ring⟩
  · have := RH.GrossLattice.p_le_grossQ 41 (b := b) (by norm_num) hcd
    omega

/-- **The `j = 1728` class is silent below `p`:** `(−4b² | 167) = −1` for `1 ≤ b ≤ 6`, so `c(4b²) = 0` there. -/
theorem lam1_values_inert : (List.range 7).all (fun b => b == 0 || (kr 167 (4 * b ^ 2) == -1 && cP (4 * b ^ 2) == (0, 0))) = true := by
  decide +kernel

end RH.ThesisCh7.Kohnen
