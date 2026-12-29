import Mathlib

/-!
# Popa–Zagier's Hecke element `T̃` and its weighted pieces

A. A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula* (arXiv 1711.00327). Matrices
`M = (a b; c d)` are taken modulo `±1`; a weighted set `⟨#⟩` is the sum of the matrices satisfying the inequalities `#`
(representative with `c ≥ 0`), weighted `1` inside, `1/2` on one boundary face, and `1/4`, `1/3`, `1/6` where two
faces of the first line meet (independent, overlapping, nested). Here everything is scaled by `12`, so the weights are
`12, 6, 3, 4, 2`, and a set modulo `±1` is the even function `M ↦ raw M + raw (−M)` on `ℤ⁴` (`sym`).

* `Tt`: the element of Popa–Zagier's (15), `T̃ = T₁ − T₂ − T₃ − T₄`;
* `TtE`: their (14), `T̃ = −E + H + X − SXS + Y − U²YU + Z − U²ZU` (`E` the elliptic matrices with fixed point in
  their fundamental domain `F`, `H` the split hyperbolic ones, the rest differences of conjugates);
* `TtF`, `TtG`: the two forms of their (16), `T̃ = −F − UFS − U²F + T₁(1 − S)` and
  `T̃ = −G − SGU + T₁(1 − U) + (1/12)[a − d = c = −b; d ≤ 0 < a](1 − U)`.

The three identities `Tt = TtE = TtF = TtG` hold at every integer matrix (`tt_eq_ttE`, `tt_eq_ttF`, `tt_eq_ttG`); each
is a finite case analysis on homogeneous linear inequalities in `(a, b, c, d)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace RH.EichlerSelberg

/-- A `2 × 2` integer matrix `(a b; c d)`. -/
@[ext] structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Mat

instance : Mul Mat := ⟨fun M N => ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c,
  M.c * N.b + M.d * N.d⟩⟩
instance : Neg Mat := ⟨fun M => ⟨-M.a, -M.b, -M.c, -M.d⟩⟩
instance : One Mat := ⟨⟨1, 0, 0, 1⟩⟩

@[simp] theorem mul_a (M N : Mat) : (M * N).a = M.a * N.a + M.b * N.c := rfl
@[simp] theorem mul_b (M N : Mat) : (M * N).b = M.a * N.b + M.b * N.d := rfl
@[simp] theorem mul_c (M N : Mat) : (M * N).c = M.c * N.a + M.d * N.c := rfl
@[simp] theorem mul_d (M N : Mat) : (M * N).d = M.c * N.b + M.d * N.d := rfl
@[simp] theorem neg_a (M : Mat) : (-M).a = -M.a := rfl
@[simp] theorem neg_b (M : Mat) : (-M).b = -M.b := rfl
@[simp] theorem neg_c (M : Mat) : (-M).c = -M.c := rfl
@[simp] theorem neg_d (M : Mat) : (-M).d = -M.d := rfl
@[simp] theorem one_a : (1 : Mat).a = 1 := rfl
@[simp] theorem one_b : (1 : Mat).b = 0 := rfl
@[simp] theorem one_c : (1 : Mat).c = 0 := rfl
@[simp] theorem one_d : (1 : Mat).d = 1 := rfl

theorem mul_assoc' (L M N : Mat) : L * M * N = L * (M * N) := by ext <;> simp <;> ring
theorem neg_neg' (M : Mat) : -(-M) = M := by ext <;> simp
theorem neg_mul' (M N : Mat) : -M * N = -(M * N) := by ext <;> simp <;> ring
theorem mul_neg' (M N : Mat) : M * -N = -(M * N) := by ext <;> simp <;> ring
theorem one_mul' (M : Mat) : 1 * M = M := by ext <;> simp
theorem mul_one' (M : Mat) : M * 1 = M := by ext <;> simp

/-- The determinant. -/
def det (M : Mat) : ℤ := M.a * M.d - M.b * M.c
/-- The trace. -/
def tr (M : Mat) : ℤ := M.a + M.d

theorem det_mul (M N : Mat) : (M * N).det = M.det * N.det := by simp only [det, mul_a, mul_b, mul_c, mul_d]; ring
theorem det_neg (M : Mat) : (-M).det = M.det := by simp only [det, neg_a, neg_b, neg_c, neg_d]; ring
theorem tr_neg (M : Mat) : (-M).tr = -M.tr := by simp only [tr, neg_a, neg_d]; ring

end Mat

open Mat

/-- `S = (0 −1; 1 0)`. -/
def S : Mat := ⟨0, -1, 1, 0⟩
/-- `S⁻¹ = (0 1; −1 0)`. -/
def Si : Mat := ⟨0, 1, -1, 0⟩
/-- `U = (1 −1; 1 0)`, of order `3` modulo `±1`. -/
def U : Mat := ⟨1, -1, 1, 0⟩
/-- `U⁻¹ = (0 1; −1 1)`. -/
def Ui : Mat := ⟨0, 1, -1, 1⟩
/-- `T = (1 1; 0 1)`. -/
def T : Mat := ⟨1, 1, 0, 1⟩
/-- `T' = (1 0; 1 1)`. -/
def T' : Mat := ⟨1, 0, 1, 1⟩

/-- The even function of a set modulo `±1`. -/
def sym (f : Mat → ℤ) (M : Mat) : ℤ := f M + f (-M)

theorem sym_neg (f : Mat → ℤ) (M : Mat) : sym f (-M) = sym f M := by
  unfold sym; rw [neg_neg', add_comm]

/-! ## The weights (times `12`)

Every condition is written as nested `if`s of single comparisons, so that a case split adds one linear fact at a time.
The weights are those of `RH.DeuringCount` (PZTriangles): `wNest x y z = plusW y x z`, `wInd = minusW`,
`wChain x y z = triW y x z` (`chiMinus12`), see `EichlerSelberg/Links.lean`. -/

/-- Two nested faces `x ≤ y ≤ z`: `12`, `6` on one face, `2` where both meet. -/
def wNest (x y z : ℤ) : ℤ := if x = y then (if y = z then 2 else 6) else (if y = z then 6 else 12)

/-- Three chained faces `0 ≤ x ≤ y ≤ z`: `12`, `6` on one face, `2` for two adjacent faces, `3` for `0 = x`, `y = z`. -/
def wChain (x y z : ℤ) : ℤ :=
  if 0 = x then (if x = y then 2 else if y = z then 3 else 6)
  else (if x = y then (if y = z then 2 else 6) else (if y = z then 6 else 12))

/-- The faces `0 ≤ x`, `x ≤ y`, `x ≤ z` of `F`: `2` for `0 = x = y` or `0 = x = z` (nested), `4` for `x = y = z`
(overlapping, the corner `ρ`), `6` on one face. -/
def wF (x y z : ℤ) : ℤ :=
  if 0 = x then (if x = y then 2 else if x = z then 2 else 6)
  else (if x = y then (if x = z then 4 else 6) else (if x = z then 6 else 12))

/-- Two independent faces `0 ≤ x`, `y ≤ z`: `3` where both meet. -/
def wInd (x y z : ℤ) : ℤ := if 0 = x then (if y = z then 3 else 6) else (if y = z then 6 else 12)

/-! ## The pieces of `T̃` -/

/-- `T₁ = ⟨a − d ≤ −b ≤ c; 0 ≤ c < a⟩`. -/
def T1r (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.c < M.a then if M.a - M.d ≤ -M.b then if -M.b ≤ M.c then
    wNest (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0
/-- `T₂ = ⟨−b ≤ a − d ≤ c; b < d ≤ 0⟩`. -/
def T2r (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.b < M.d then if M.d ≤ 0 then if -M.b ≤ M.a - M.d then if M.a - M.d ≤ M.c then
    wNest (-M.b) (M.a - M.d) M.c else 0 else 0 else 0 else 0 else 0
/-- `T₃ = ⟨0 ≤ a − d ≤ c ≤ −b; a ≤ 0 < c⟩`. -/
def T3r (M : Mat) : ℤ :=
  if 0 < M.c then if M.a ≤ 0 then if 0 ≤ M.a - M.d then if M.a - M.d ≤ M.c then if M.c ≤ -M.b then
    wChain (M.a - M.d) M.c (-M.b) else 0 else 0 else 0 else 0 else 0
/-- `T₄ = ⟨0 ≤ a − d ≤ −b ≤ c; d ≤ 0 < −b⟩`. -/
def T4r (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.d ≤ 0 then if 0 < -M.b then if 0 ≤ M.a - M.d then if M.a - M.d ≤ -M.b then
    if -M.b ≤ M.c then wChain (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0 else 0 else 0

/-- **Popa–Zagier's Hecke element** (their (15)), times `12`: `12 T̃ = 12 (T₁ − T₂ − T₃ − T₄)`. -/
def Tt (M : Mat) : ℤ := sym T1r M - sym T2r M - sym T3r M - sym T4r M

/-- `E = ⟨0 ≤ a − d ≤ −b; a − d ≤ c; b < 0 < c⟩`: the elliptic matrices with fixed point in `F`, weighted by the angle. -/
def Er (M : Mat) : ℤ :=
  if 0 < M.c then if M.b < 0 then if 0 ≤ M.a - M.d then if M.a - M.d ≤ -M.b then if M.a - M.d ≤ M.c then
    wF (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0 else 0
/-- `H = ⟨a − d ≤ −b ≤ c; c = 0 < a⟩`: the split hyperbolic matrices. -/
def Hr (M : Mat) : ℤ :=
  if M.c = 0 then if 0 < M.a then if M.a - M.d ≤ -M.b then if -M.b ≤ M.c then
    wNest (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0
/-- `X = ⟨0 ≤ a − d; −b ≤ c; b < 0 < d⟩` (two independent faces). -/
def Xr (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.b < 0 then if 0 < M.d then if 0 ≤ M.a - M.d then if -M.b ≤ M.c then
    wInd (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0 else 0
/-- `Y = ⟨a − d ≤ −b ≤ c; 0 < c < a⟩`. -/
def Yr (M : Mat) : ℤ :=
  if 0 < M.c then if M.c < M.a then if M.a - M.d ≤ -M.b then if -M.b ≤ M.c then
    wNest (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0
/-- `Z = ⟨a − d ≤ c ≤ −b; 0 < a; 0 < c⟩`. -/
def Zr (M : Mat) : ℤ :=
  if 0 < M.c then if 0 < M.a then if M.a - M.d ≤ M.c then if M.c ≤ -M.b then
    wNest (M.a - M.d) M.c (-M.b) else 0 else 0 else 0 else 0

/-- `S⁻¹ M S⁻¹ = (−d c; b −a)`. -/
def cS (M : Mat) : Mat := ⟨-M.d, M.c, M.b, -M.a⟩
/-- `U⁻² M U⁻¹ = (b − d, c − a + d − b; b, −a − b)`. -/
def cU (M : Mat) : Mat := ⟨M.b - M.d, M.c - M.a + M.d - M.b, M.b, -M.a - M.b⟩

/-- **Popa–Zagier's (14)**, times `12`: `−E + H + X − SXS + Y − U²YU + Z − U²ZU`. -/
def TtE (M : Mat) : ℤ :=
  -sym Er M + sym Hr M + sym Xr M - sym Xr (cS M) + sym Yr M - sym Yr (cU M) + sym Zr M - sym Zr (cU M)

/-- `F = ⟨0 ≤ a − d ≤ c; a − d ≤ −b; d ≤ b < 0 < c⟩`. -/
def Fr (M : Mat) : ℤ :=
  if 0 < M.c then if M.d ≤ M.b then if M.b < 0 then if 0 ≤ M.a - M.d then if M.a - M.d ≤ M.c then
    if M.a - M.d ≤ -M.b then wF (M.a - M.d) M.c (-M.b) else 0 else 0 else 0 else 0 else 0 else 0

/-- `U⁻¹ M S⁻¹ = (−d, c; b − d, c − a)`. -/
def lUiS (M : Mat) : Mat := ⟨-M.d, M.c, M.b - M.d, M.c - M.a⟩
/-- `U⁻² M = (c − a, d − b; −a, −b)`. -/
def lUU (M : Mat) : Mat := ⟨M.c - M.a, M.d - M.b, -M.a, -M.b⟩
/-- `M S⁻¹ = (−b, a; −d, c)`. -/
def rS (M : Mat) : Mat := ⟨-M.b, M.a, -M.d, M.c⟩

/-- **The first form of (16)**, times `12`: `−F − UFS − U²F + T₁(1 − S)`. -/
def TtF (M : Mat) : ℤ := -sym Fr M - sym Fr (lUiS M) - sym Fr (lUU M) + sym T1r M - sym T1r (rS M)

/-- The weight of `G`: `3` at `a − d = c = −b` or `a = d = −b − c`, `6` on a face, `12` inside. -/
def wG (M : Mat) : ℤ :=
  if M.a - M.d = M.c then (if M.c = -M.b then 3 else if 0 = M.a - M.d then (if M.a = -M.b - M.c then 3 else 6) else 6)
  else if 0 = M.a - M.d then (if M.a = -M.b - M.c then 3 else 6)
  else if M.a - M.d = -M.b then 6 else if M.a = -M.b - M.c then 6 else 12

/-- `G = ⟨0 ≤ a − d ≤ c; a − d ≤ −b; a ≤ −b − c; a ≤ 0; b < 0 < c⟩*`. -/
def Gr (M : Mat) : ℤ :=
  if 0 < M.c then if M.a ≤ 0 then if M.b < 0 then if 0 ≤ M.a - M.d then if M.a - M.d ≤ M.c then
    if M.a - M.d ≤ -M.b then if M.a ≤ -M.b - M.c then wG M else 0 else 0 else 0 else 0 else 0 else 0 else 0

/-- `[a − d = c = −b; d ≤ 0 < a]`, unweighted (it enters `T̃` with the factor `1/12`). -/
def Br (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.a - M.d = M.c then if M.c = -M.b then if M.d ≤ 0 then if 0 < M.a then 1
    else 0 else 0 else 0 else 0 else 0

/-- `S⁻¹ M U⁻¹ = (−d, c + d; b, −a − b)`. -/
def lSrU (M : Mat) : Mat := ⟨-M.d, M.c + M.d, M.b, -M.a - M.b⟩
/-- `M U⁻¹ = (−b, a + b; −d, c + d)`. -/
def rU (M : Mat) : Mat := ⟨-M.b, M.a + M.b, -M.d, M.c + M.d⟩

/-- **The second form of (16)**, times `12`: `−G − SGU + T₁(1 − U) + (1/12)[⋯](1 − U)`. -/
def TtG (M : Mat) : ℤ := -sym Gr M - sym Gr (lSrU M) + sym T1r M - sym T1r (rU M) + sym Br M - sym Br (rU M)

/-- `T₂ = T₁U` (Popa–Zagier, proof of Theorem 4). -/
theorem t2_eq_t1U (M : Mat) : sym T2r M = sym T1r (rU M) := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, T1r, T2r, rU, wNest, neg_a, neg_b, neg_c, neg_d]
  omega

/-- A raw set supported on `c ≥ 0`. -/
def CNonneg (f : Mat → ℤ) : Prop := ∀ M : Mat, M.c < 0 → f M = 0

theorem sym_of_pos {f : Mat → ℤ} (hf : CNonneg f) {M : Mat} (h : 0 < M.c) : sym f M = f M := by
  unfold sym; rw [hf (-M) (by simp; omega), add_zero]

theorem sym_of_neg {f : Mat → ℤ} (hf : CNonneg f) {M : Mat} (h : M.c < 0) : sym f M = f (-M) := by
  unfold sym; rw [hf M h, zero_add]

theorem cnn_T1 : CNonneg T1r := fun M h => by unfold T1r; rw [if_neg (by omega)]
theorem cnn_T2 : CNonneg T2r := fun M h => by unfold T2r; rw [if_neg (by omega)]
theorem cnn_T3 : CNonneg T3r := fun M h => by unfold T3r; rw [if_neg (by omega)]
theorem cnn_T4 : CNonneg T4r := fun M h => by unfold T4r; rw [if_neg (by omega)]
theorem cnn_E : CNonneg Er := fun M h => by unfold Er; rw [if_neg (by omega)]
theorem cnn_H : CNonneg Hr := fun M h => by unfold Hr; rw [if_neg (by omega)]
theorem cnn_X : CNonneg Xr := fun M h => by unfold Xr; rw [if_neg (by omega)]
theorem cnn_Y : CNonneg Yr := fun M h => by unfold Yr; rw [if_neg (by omega)]
theorem cnn_Z : CNonneg Zr := fun M h => by unfold Zr; rw [if_neg (by omega)]
theorem cnn_F : CNonneg Fr := fun M h => by unfold Fr; rw [if_neg (by omega)]
theorem cnn_G : CNonneg Gr := fun M h => by unfold Gr; rw [if_neg (by omega)]
theorem cnn_B : CNonneg Br := fun M h => by unfold Br; rw [if_neg (by omega)]

theorem sym_pos' {f : Mat → ℤ} (hf : CNonneg f) (M : Mat) (h : 0 < M.c) : sym f M = f M := sym_of_pos hf h
theorem sym_neg' {f : Mat → ℤ} (hf : CNonneg f) (M : Mat) (h : M.c < 0) : sym f M = f (-M) := sym_of_neg hf h

/-! ## Evenness -/

theorem lUiS_neg (M : Mat) : lUiS (-M) = -lUiS M := by ext <;> simp [lUiS] <;> ring
theorem lUU_neg (M : Mat) : lUU (-M) = -lUU M := by ext <;> simp [lUU] <;> ring
theorem rS_neg (M : Mat) : rS (-M) = -rS M := by ext <;> simp [rS]
theorem lSrU_neg (M : Mat) : lSrU (-M) = -lSrU M := by ext <;> simp [lSrU] <;> ring
theorem rU_neg (M : Mat) : rU (-M) = -rU M := by ext <;> simp [rU] <;> ring
theorem cS_neg (M : Mat) : cS (-M) = -cS M := by ext <;> simp [cS]
theorem cU_neg (M : Mat) : cU (-M) = -cU M := by ext <;> simp [cU] <;> ring

theorem Tt_neg (M : Mat) : Tt (-M) = Tt M := by simp only [Tt, sym_neg]
theorem TtF_neg (M : Mat) : TtF (-M) = TtF M := by simp only [TtF, sym_neg, lUiS_neg, lUU_neg, rS_neg]
theorem TtG_neg (M : Mat) : TtG (-M) = TtG M := by simp only [TtG, sym_neg, lSrU_neg, rU_neg]
theorem TtE_neg (M : Mat) : TtE (-M) = TtE M := by simp only [TtE, sym_neg, cS_neg, cU_neg]

/-- An even identity on `ℤ⁴` follows from the matrices with `c > 0` and those with `c = 0 ≤ a`. -/
theorem even_reduce {f g : Mat → ℤ} (hf : ∀ M, f (-M) = f M) (hg : ∀ M, g (-M) = g M)
    (hpos : ∀ a b c d : ℤ, 0 < c → f ⟨a, b, c, d⟩ = g ⟨a, b, c, d⟩)
    (hzero : ∀ a b d : ℤ, 0 ≤ a → f ⟨a, b, 0, d⟩ = g ⟨a, b, 0, d⟩) (M : Mat) : f M = g M := by
  obtain ⟨a, b, c, d⟩ := M
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [← hf, ← hg]; exact hpos _ _ _ _ (by simp; omega)
  · rcases le_or_gt 0 a with ha | ha
    · exact hzero a b d ha
    · rw [← hf, ← hg]
      have e : -(⟨a, b, 0, d⟩ : Mat) = ⟨-a, -b, 0, -d⟩ := by ext <;> simp
      rw [e]
      exact hzero (-a) (-b) (-d) (by omega)
  · exact hpos a b c d h

end RH.EichlerSelberg
