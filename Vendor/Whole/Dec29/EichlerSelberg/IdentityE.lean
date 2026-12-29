import Vendor.Whole.Dec29.EichlerSelberg.Weights

/-!
# Popa–Zagier's Lemma 4: `(15) = (14)`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace RH.EichlerSelberg

open Mat

/-! ### `(15) = (14)` through Popa–Zagier's pieces (the proof of their Lemma 4)

`E = A₁ + A₂ + B₁ + B₂` (`A`, `B` the parts of `F` with `|z| ≥ 1`, `|z| ≤ 1`, split by the sign of `a`, resp. `d`),
`Z = Z₁ + A₁` (`a ≤ d`, `a ≥ d`), `U²ZU = Z₃ + T₂`, `SXS = Z₁`, `X = B₁ + Z₃ + U²YU`, `T₁ = Y + H`; and `A₂ = T₃`,
`B₂ = T₄` by definition. -/

/-- `A₁ = ⟨0 ≤ a − d ≤ c ≤ −b; 0 < a; 0 < c⟩`. -/
def A1r (M : Mat) : ℤ :=
  if 0 < M.c then if 0 < M.a then if 0 ≤ M.a - M.d then if M.a - M.d ≤ M.c then if M.c ≤ -M.b then
    wChain (M.a - M.d) M.c (-M.b) else 0 else 0 else 0 else 0 else 0
/-- `B₁ = ⟨0 ≤ a − d ≤ −b ≤ c; b < 0 < d⟩`. -/
def B1r (M : Mat) : ℤ :=
  if 0 ≤ M.c then if 0 < M.d then if M.b < 0 then if 0 ≤ M.a - M.d then if M.a - M.d ≤ -M.b then
    if -M.b ≤ M.c then wChain (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0 else 0 else 0
/-- `Z₁ = ⟨a − d ≤ 0; c ≤ −b; 0 < a; 0 < c⟩` (two independent faces). -/
def Z1r (M : Mat) : ℤ :=
  if 0 < M.c then if 0 < M.a then if M.a - M.d ≤ 0 then if M.c ≤ -M.b then
    wInd (M.a - M.d) M.c (-M.b) else 0 else 0 else 0 else 0
/-- `Z₃ = ⟨−b ≤ a − d ≤ c; b < 0 < d⟩`. -/
def Z3r (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.b < 0 then if 0 < M.d then if -M.b ≤ M.a - M.d then if M.a - M.d ≤ M.c then
    wNest (-M.b) (M.a - M.d) M.c else 0 else 0 else 0 else 0 else 0

set_option maxHeartbeats 800000 in
theorem E_split (M : Mat) : sym Er M = sym A1r M + sym T3r M + sym B1r M + sym T4r M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, Er, A1r, T3r, B1r, T4r, wF, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 800000 in
theorem Z_split (M : Mat) : sym Zr M = sym Z1r M + sym A1r M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, Zr, Z1r, A1r, wNest, wInd, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 800000 in
theorem UZU_split (M : Mat) : sym Zr (cU M) = sym Z3r M + sym T2r M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, Zr, cU, Z3r, T2r, wNest, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 800000 in
theorem SXS_eq (M : Mat) : sym Xr (cS M) = sym Z1r M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, Xr, cS, Z1r, wInd, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 800000 in
theorem X_split (M : Mat) : sym Xr M = sym B1r M + sym Z3r M + sym Yr (cU M) := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, Xr, B1r, Z3r, Yr, cU, wInd, wChain, wNest, neg_a, neg_b, neg_c, neg_d]
  omega

set_option maxHeartbeats 800000 in
theorem T1_split (M : Mat) : sym T1r M = sym Yr M + sym Hr M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [sym, T1r, Yr, Hr, wNest, neg_a, neg_b, neg_c, neg_d]
  omega

/-- **`(15) = (14)`** (Popa–Zagier's Lemma 4): `T̃ = −E + H + X − SXS + Y − U²YU + Z − U²ZU` at every integer matrix. -/
theorem tt_eq_ttE (M : Mat) : Tt M = TtE M := by
  have h1 := E_split M; have h2 := Z_split M; have h3 := UZU_split M; have h4 := SXS_eq M
  have h5 := X_split M; have h6 := T1_split M
  simp only [Tt, TtE]
  linarith


end RH.EichlerSelberg
