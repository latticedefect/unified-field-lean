import Vendor.Whole.Dec31.ThesisCh4.Signatures
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec30.ThesisCh7.GoldenAngles
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec14.CMCorners.CMCorners
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2.10, §7.3.1, §7.3.1c, §7.7.1b–e, §7.7.1h3, §7.7.1k0d: golden closure at the lepton levels, the colour
planes, the Hecke transition, the photon's closed phase

Thesis chapter 7 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`,
items 70, 93–95, 114, 125, 134, 197–201, 203, 210–211 (the matrix part), 214, 218–224, 239–240, 259.

Every matrix is the tree's: `B₂(167) = RH.Thesis.Framework.Brandt.B167`, `B₃(167) = B3_167`, the level matrices
`RH.ThesisCh4.Cascade.Bm c197, c263, c349` with their characteristic polynomials `RH.ThesisCh4.Signatures.charpoly_197, _263, _349`
(`Signatures`), the colouring `RH.ThesisCh4.plane` (`R = {1, 4, 7, 10}`, `G = {2, 3, 5, 13}`, `B = {6, 8, 9, 14}`, the shed
`{0, 11, 12}`), the golden vectors `RH.ThesisCh7.goldVec` (join 569), the Legendre symbol `RH.CMCorners.legendre167`.

## Why things are

* **"Mass is the remainder" made exact** (items 93–95). The orbit-a polynomial `X² + X − 1` is the characteristic polynomial
  of the integer matrix `G = [[0, 1], [1, −1]]` (the tree's `RH.AlphaDigits.goldenG`, the golden plane of `B₂(167)`). For any
  integer polynomial `f`, `f(G) = rG + sI` exactly when `f ≡ rX + s (mod X² + X − 1)` (`rem_of_aeval`); so the remainder of
  the level's characteristic polynomial is read off one 2 × 2 evaluation. At 197, 263, 349 it is `−93X + 59`,
  `−392X − 419`, `−59456X + 36688`, as the chapter says; at 167 it is `0` (`cpZ_factor`). Its norm `s² − rs − r² =
  det(rG + sI)` is `319, −142351, −7684864`, and each is divisible by `11 = 3² + 3 − 1`: the photon eigenvalue `3` is in
  every level's spectrum and `3² + 3 − 1` is its golden defect.
* **The chapter's inter-plane matrix needs the loop** (item 199). Summing `B₂(167)` over the plane blocks gives
  `[[0, 6, 5], [6, 0, 5], [5, 5, 1]]`, with the Bekenstein loop `B[14, 14] = 1` on the blue diagonal; this matrix has
  characteristic polynomial `(λ − 11)(λ + 4)(λ + 6)`, trace 1, determinant 264, the chapter's numbers. The zero-diagonal
  matrix the chapter prints has determinant 300 and eigenvalues `−6, 3 ± √59` (`printed_plane_matrix`).
* **The photon's phase is closed, and only the photon's** (items 239–240). `ΔL = (q₂ − q₁)I − (B_{q₂} − B_{q₁})` kills the
  constants whenever both operators have row sums `q + 1` (`photon_closed`). At `2 → 3` on level 167 the kernel is
  exactly the constants (`kernel_is_photon`): an integer matrix `N` with `N·ΔL = 12(15I − J)` is the certificate, so
  `ΔL v = 0` forces `v = (Σv/15)·1`. The chapter's argument for this ("Ramanujan and Sato–Tate prevent" a cancellation) is
  not a proof; this is.
* **The transition on the golden plane is `±√5`** (item 224): `B₂` acts by `−μ` and `B₃` by `μ − 1` (`golden_values`),
  so `Δ = B₃ − B₂` acts by `2μ − 1 = ±√5`.
-/

namespace RH.ThesisCh7.Spectral

open Matrix Polynomial
open RH.Thesis.Framework.Brandt (B167 B3_167)
open RH.ThesisCh4.Cascade (Bm)

/-! ## The golden remainder -/

/-- The golden plane of `B₂(167)`: `G = [[0, 1], [1, −1]]`, characteristic polynomial `X² + X − 1`. -/
abbrev G : Matrix (Fin 2) (Fin 2) ℤ := RH.AlphaDigits.goldenG

theorem G_golden : G ^ 2 + G - 1 = 0 := RH.AlphaDigits.golden_poly.1

/-- `Xⁿ + Σ c_j Xʲ` evaluated at `G`. -/
theorem aeval_cp {n : ℕ} (c : Fin n → ℤ) :
    aeval G (RH.ThesisCh4.Krylov.cp c) = G ^ n + ∑ j : Fin n, c j • G ^ (j : ℕ) := by
  simp [RH.ThesisCh4.Krylov.cp, map_sum, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]

/-- **`f(G) = rG + sI` iff the remainder of `f` by `X² + X − 1` is `rX + s`** (the direction used). -/
theorem rem_of_aeval (f : ℤ[X]) (r s : ℤ) (h : aeval G f = r • G + s • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    f %ₘ (X ^ 2 + X - 1) = C r * X + C s := by
  have hm : (X ^ 2 + X - 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 + X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  set g := f %ₘ (X ^ 2 + X - 1) with hg
  have hdeg : g.degree ≤ 1 := by
    have h1 : (X ^ 2 + X - 1 : ℤ[X]) ≠ 1 := fun h => by
      rw [h, natDegree_one] at hd; omega
    have := natDegree_modByMonic_lt f hm h1
    rw [hd, ← hg] at this
    exact degree_le_of_natDegree_le (Nat.le_of_lt_succ this)
  have hlin := eq_X_add_C_of_degree_le_one hdeg
  have hG0 : aeval G (X ^ 2 + X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]; exact G_golden
  have hfg : aeval G f = aeval G g := by
    conv_lhs => rw [← modByMonic_add_div f (X ^ 2 + X - 1)]
    rw [map_add, map_mul, hG0, zero_mul, add_zero]
  have hval : aeval G g = g.coeff 1 • G + g.coeff 0 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    conv_lhs => rw [hlin]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hfg, hval] at h
  have e01 := congrFun (congrFun h 0) 1
  have e00 := congrFun (congrFun h 0) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, G, RH.AlphaDigits.goldenG, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul] at e01 e00
  simp [Matrix.intCast_apply] at e01 e00
  rw [hlin, e01, e00]

/-- **The golden remainders at the lepton levels** (item 93): `charpoly B₂(p) mod (X² + X − 1)` is `−93X + 59`,
`−392X − 419`, `−59456X + 36688` at `p = 197, 263, 349`; at 167 it is `0`. -/
theorem golden_remainders :
    (Bm RH.FillM8.c197).charpoly %ₘ (X ^ 2 + X - 1) = C (-93) * X + C 59 ∧
      (Bm RH.FillM8.c263).charpoly %ₘ (X ^ 2 + X - 1) = C (-392) * X + C (-419) ∧
      (Bm RH.ThesisCh4.c349).charpoly %ₘ (X ^ 2 + X - 1) = C (-59456) * X + C 36688 ∧
      (X ^ 2 + X - 1 : ℤ[X]) ∣ RH.ThesisCh4.cpZ := by
  refine ⟨?_, ?_, ?_, ⟨(X - 3) * RH.ThesisCh4.qbZ, by rw [RH.ThesisCh4.cpZ_factor]; ring⟩⟩
  · rw [RH.ThesisCh4.Signatures.charpoly_197]; exact rem_of_aeval _ _ _ (by rw [aeval_cp]; decide +kernel)
  · rw [RH.ThesisCh4.Signatures.charpoly_263]; exact rem_of_aeval _ _ _ (by rw [aeval_cp]; decide +kernel)
  · rw [RH.ThesisCh4.Signatures.charpoly_349]; exact rem_of_aeval _ _ _ (by rw [aeval_cp]; decide +kernel)

/-- **The norms of the remainders** (items 94, 95): `det(rG + sI) = s² − rs − r²`, which is `cp(φ⁻¹)·cp(−φ)` up to the
sign `(−1)^H`: `319 = 11·29`, `−142351 = −11·12941`, `−7684864 = −2⁸·11·2729`; `11 = 3² + 3 − 1` divides each. -/
theorem remainder_norms :
    (∀ r s : ℤ, (r • G + s • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det = s ^ 2 - r * s - r ^ 2) ∧
      ((59 : ℤ) ^ 2 - (-93) * 59 - (-93) ^ 2 = 11 * 29) ∧ ((-419 : ℤ) ^ 2 - (-392) * (-419) - (-392) ^ 2 = -(11 * 12941)) ∧
      ((36688 : ℤ) ^ 2 - (-59456) * 36688 - (-59456) ^ 2 = -(2 ^ 8 * 11 * 2729)) ∧ (3 ^ 2 + 3 - 1 : ℤ) = 11 := by
  refine ⟨fun r s => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have e : r • G + s • (1 : Matrix (Fin 2) (Fin 2) ℤ) = !![s, r; r, s - r] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, RH.AlphaDigits.goldenG, Matrix.intCast_apply] <;> ring
  rw [e, Matrix.det_fin_two_of]; ring

/-! ## The level-197 anchor (§7.3.1c) -/

/-- **At the electron's level** (items 125, 134): `det(I − B₂(197)) = charpoly(1) = −24`, `charpoly′(1) = −404`, so for
`P(u) = det(I − uB) = u^{17} charpoly(1/u)`, `P′(1) = 17·(−24) + 404 = −4` and `Z₁₉₇(1) − H = −P′(1)/P(1) = −1/6`. -/
theorem electron_anchor :
    (Bm RH.FillM8.c197).charpoly.eval 1 = -24 ∧ (derivative (Bm RH.FillM8.c197).charpoly).eval 1 = -404 ∧
      (17 * -24 - (-404) : ℤ) = -4 ∧ (-(-4 : ℚ)) / (-24) = -1 / 6 := by
  rw [RH.ThesisCh4.Signatures.charpoly_197]
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · simp [RH.ThesisCh4.Krylov.cp, eval_finset_sum]; decide
  · simp [RH.ThesisCh4.Krylov.cp, eval_finset_sum, derivative_X_pow]; decide

/-! ## The Heegner symbols (§7.2.10, §7.3.1b Links 5, 14) -/

/-- **`(−d/167)`** (items 70, 114): `−1` at `d = 1, 2, 3, 7, 11, 19` (the six inert class-number-one discriminants) and
at `4, 8, 24, 31`; `+1` at `43, 67, 163` and at the Heegner discriminants `15, 20, 23, 35, 39, 40` (Mathlib's Legendre
symbol, through the tree's `legendre167_eq`). -/
theorem heegner_symbols :
    (∀ d ∈ ([1, 2, 3, 4, 7, 8, 11, 19, 24, 31] : List ℤ), legendreSym 167 (-d) = -1) ∧
      (∀ d ∈ ([15, 20, 23, 35, 39, 40, 43, 67, 163] : List ℤ), legendreSym 167 (-d) = 1) := by
  simp only [← RH.CMCorners.legendre167_eq]
  constructor <;> decide +kernel

/-! ## The colour planes (§7.7.1b) -/

/-- The plane blocks summed: `coarse M i j = Σ_{plane a = i, plane b = j} M a b` over the core (planes `0, 1, 2`). -/
def coarse (M : Matrix (Fin 15) (Fin 15) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => ∑ a, ∑ b,
    if RH.ThesisCh4.plane a = Fin.castSucc i ∧ RH.ThesisCh4.plane b = Fin.castSucc j then M a b else 0

/-- **The plane matrix, with the loop** (items 197, 198, 199): `coarse B₂(167) = [[0, 6, 5], [6, 0, 5], [5, 5, 1]]`; the
only in-plane entry is the Bekenstein loop `B[14, 14] = 1`; between-plane total `32 = 2(6 + 5 + 5)`. -/
theorem plane_matrix :
    coarse B167 = !![0, 6, 5; 6, 0, 5; 5, 5, 1] ∧ B167 14 14 = 1 ∧ RH.ThesisCh4.plane 14 = 2 := by
  refine ⟨?_, by decide, by decide⟩; decide +kernel

/-- **Its spectrum is the chapter's** (item 199): `(M − 11)(M + 4)(M + 6) = 0`, trace `1`, determinant `264 = 11·4·6`. -/
theorem plane_spectrum :
    let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 6, 5; 6, 0, 5; 5, 5, 1]
    (M - 11) * (M + 4) * (M + 6) = 0 ∧ M.trace = 1 ∧ M.det = 264 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Matrix.det_fin_three]; decide

/-- **The matrix the chapter prints** (item 199, the correction): without the loop, trace `0` and determinant `300`, and
`(M + 6)(M² − 6M − 50) = 0`, so its spectrum is `−6, 3 ± √59`, not `11, −4, −6`. -/
theorem printed_plane_matrix :
    let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 6, 5; 6, 0, 5; 5, 5, 0]
    (M + 6) * (M * M - 6 * M - 50) = 0 ∧ M.trace = 0 ∧ M.det = 300 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Matrix.det_fin_three]; decide

/-- **The coarsened walk matrices** (item 201): the plane diagonals of `B^k` are `(0, 0, 1)`, `(19, 20, 18)`,
`(19, 15, 27)`, `(133, 144, 124)` for `k = 1 … 4`. -/
theorem walk_matrices :
    coarse (B167 ^ 2) = !![19, 6, 8; 6, 20, 7; 8, 7, 18] ∧ coarse (B167 ^ 3) = !![19, 45, 34; 45, 15, 37; 34, 37, 27] ∧
      coarse (B167 ^ 4) = !![133, 69, 91; 69, 144, 77; 91, 77, 124] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **`B₃` on the planes** (items 214, 220, 223): `coarse B₃(167) = [[4, 4, 6], [4, 5, 3], [6, 3, 6]]`, trace `15`,
determinant `−48`, between-plane total `26 = 32 − 6`; so `Tr M₁(Δ) = 15 − 1 = 14`. -/
theorem strong_planes :
    coarse B3_167 = !![4, 4, 6; 4, 5, 3; 6, 3, 6] ∧ (!![4, 4, 6; 4, 5, 3; 6, 3, 6] : Matrix (Fin 3) (Fin 3) ℤ).det = -48 ∧
      (15 : ℤ) - 1 = 14 ∧ (2 * (4 + 6 + 3) : ℤ) = 32 - 6 := by
  refine ⟨by decide +kernel, by rw [Matrix.det_fin_three]; decide, by norm_num, by norm_num⟩

/-! ## The Hecke transition `Δ = B₃ − B₂` (§7.7.1e) -/

/-- **The transition's traces** (items 218, 219, 221): `[B₂, B₃] = 0`, `Tr Δ = 6 − 4 = 2`, `Tr(B₂B₃) = 4`. -/
theorem transition_traces :
    B167 * B3_167 = B3_167 * B167 ∧ (B3_167 - B167).trace = 2 ∧ (B167 * B3_167).trace = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The in-plane parts of `Δ`** (item 222): on red `x²(x² − 2)`, on green `x(x − 1)(x² − 2x − 1)`, on blue
`x(x − 1)(x² − 2)` kill the blocks: eigenvalues `{±√2, 0, 0}`, `{1 ± √2, 1, 0}`, `{±√2, 1, 0}`. (The chapter gives
blue the red spectrum; blue carries the extra `1`.) -/
theorem transition_planes :
    let D := B3_167 - B167
    let R := D.submatrix RH.ThesisCh7.red RH.ThesisCh7.red
    let Gr := D.submatrix RH.ThesisCh7.green RH.ThesisCh7.green
    let Bl := D.submatrix RH.ThesisCh7.blue RH.ThesisCh7.blue
    R * R * (R * R - 2) = 0 ∧ Gr * (Gr - 1) * (Gr * Gr - 2 * Gr - 1) = 0 ∧ Bl * (Bl - 1) * (Bl * Bl - 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **`Δ = ±√5` on the golden plane** (item 224): on `goldVec μ` (`μ² = μ + 1`) the transition acts by `2μ − 1`, which is
`√5` at `μ = φ` and `−√5` at `μ = ψ`. -/
theorem transition_golden {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    (B3_167 - B167).map (Int.cast : ℤ → ℝ) *ᵥ RH.ThesisCh7.goldVec μ = (2 * μ - 1) • RH.ThesisCh7.goldVec μ := by
  obtain ⟨h2, h3, -⟩ := RH.ThesisCh7.golden_values hμ
  have e : (B3_167 - B167).map (Int.cast : ℤ → ℝ) = B3_167.map Int.cast - B167.map Int.cast := by
    ext i j; simp
  rw [e, Matrix.sub_mulVec, h3, h2, ← sub_smul]; congr 1; ring

theorem two_phi_sub_one : 2 * Real.goldenRatio - 1 = √5 ∧ 2 * Real.goldenConj - 1 = -√5 := by
  constructor
  · rw [Real.goldenRatio]; ring
  · rw [Real.goldenConj]; ring

/-! ## The Euler–Noether theorem (§7.7.1h3) -/

/-- **The photon's phase is always closed** (item 239): if `B₁`, `B₂` have constant row sums `q₁ + 1`, `q₂ + 1`, then
`ΔL = (q₂ − q₁)I − (B₂ − B₁)` kills the constant vector. -/
theorem photon_closed {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (B₁ B₂ : Matrix n n R) (q₁ q₂ : R)
    (h₁ : B₁ *ᵥ (fun _ => 1) = fun _ => q₁ + 1) (h₂ : B₂ *ᵥ (fun _ => 1) = fun _ => q₂ + 1) :
    ((q₂ - q₁) • (1 : Matrix n n R) - (B₂ - B₁)) *ᵥ (fun _ => 1) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, h₁, h₂, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i; simp

/-- The certificate: `N·(I − Δ) = 12(15I − J)`. -/
def Ncert : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-42, 108, -36, 204, -30, -228, -30, 6, 6, 264, 84, -124, -120, -24, 0;
    48, -72, -36, -156, -30, 132, -30, -84, -84, -276, -96, 56, 60, -24, 0;
    -42, -72, -36, -156, -120, -48, -120, -84, -84, -96, -96, 56, -120, -24, 0;
    138, -72, -36, -156, 150, 312, 150, 6, 6, -276, -96, 116, 240, -24, 0;
    48, 108, 54, 204, 150, 132, 150, 96, 186, 174, 84, -4, 150, 66, 0;
    -42, 288, 144, 384, 150, -48, 150, 186, 186, 444, 264, -124, 60, 156, 0;
    48, 108, 54, 204, 150, 132, 150, 186, 96, 174, 84, -4, 150, 66, 0;
    3, -72, -36, -66, -30, 42, 60, -84, 6, -186, -96, 56, 60, -24, 0;
    3, -72, -36, -66, 60, 42, -30, 6, -84, -186, -96, 56, 60, -24, 0;
    48, -432, -216, -516, -120, 132, -120, -354, -354, -816, -456, 176, 60, -204, 0;
    -42, -252, -216, -336, -210, -48, -210, -264, -264, -456, -276, 56, -120, -204, 0;
    -132, 288, 324, 384, -30, -408, -30, 276, 276, 804, 444, -184, -300, 156, 0;
    48, 288, 144, 384, 240, 132, 240, 276, 276, 444, 264, -64, 240, 156, 0;
    -42, -72, -36, -156, -120, -48, -120, -84, -84, -96, -96, -4, -120, -24, 0;
    -42, -72, -36, -156, -210, -228, -210, -84, -84, 84, 84, -64, -300, -24, 0]

/-- The transition Laplacian at `2 → 3`. -/
def ΔL : Matrix (Fin 15) (Fin 15) ℤ := 1 - (B3_167 - B167)

theorem Ncert_mul : Ncert * ΔL = (12 : ℤ) • ((15 : ℤ) • 1 - Matrix.of fun _ _ => 1) := by decide +kernel

/-- **Every cuspidal phase is broken** (item 240): over `ℚ`, `ΔL v = 0` forces `v` constant; with `photon_closed`, the
kernel of the `2 → 3` transition Laplacian at level 167 is exactly the photon line. -/
theorem kernel_is_photon (v : Fin 15 → ℚ) (hv : ΔL.map (Int.cast : ℤ → ℚ) *ᵥ v = 0) :
    v = fun _ => (∑ i, v i) / 15 := by
  have h := congrArg (fun w => Ncert.map (Int.cast : ℤ → ℚ) *ᵥ w) hv
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h
  have hm : Ncert.map (Int.cast : ℤ → ℚ) * ΔL.map Int.cast = (Ncert * ΔL).map (Int.cast : ℤ → ℚ) :=
    (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  rw [hm, Ncert_mul] at h
  funext i
  have hi := congrFun h i
  have key : (12 * (15 * v i - ∑ j, v j) : ℚ) = 0 := by
    rw [show (0 : ℚ) = (0 : Fin 15 → ℚ) i from rfl, ← hi]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_ite,
      Int.cast_zero]
    simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, ite_mul]
    ring
  linarith

/-! ## The Clifford blocks (§7.7.1k0d) -/

/-- **The two chiral blocks** (item 259): on `{0, 1}` (the `j = 1728` cell and its neighbour) `det = −2`; on `{2, 11}`
(`j = 0`) `det = −3`; at `q = 3` the `{0, 1}` block has `det = 0`. With `M` the chiral `4 × 4` block on `{0, 1, 2, 11}`,
`(M − Mᵀ)² = diag(−1, −1, −4, −4)`, i.e. the antisymmetric part `A = (M − Mᵀ)/2` has `A² = diag(−¼, −¼, −1, −1)`. -/
theorem clifford_blocks :
    (B167.submatrix ![0, 1] ![0, 1]).det = -2 ∧ (B167.submatrix ![2, 11] ![2, 11]).det = -3 ∧
      (B3_167.submatrix ![0, 1] ![0, 1]).det = 0 ∧
      (let M := B167.submatrix ![0, 1, 2, 11] ![0, 1, 2, 11]
       (M - Mᵀ) * (M - Mᵀ) = Matrix.diagonal ![-1, -1, -4, -4]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]; decide
  · simp [Matrix.det_fin_two]; decide
  · simp [Matrix.det_fin_two]; decide
  · decide +kernel

end RH.ThesisCh7.Spectral
