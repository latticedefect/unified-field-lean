import Vendor.Whole.Dec29.EichlerSelberg.Weights

/-!
# Popa–Zagier's (16), second form: `T̃ = −G − SGU + T₁(1 − U) + (1/12)[a − d = c = −b; d ≤ 0 < a](1 − U)`

Region by region (`scripts/es_regions.py G`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace RH.EichlerSelberg

open Mat

-- BEGIN regions G
set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnnn (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : d < 0) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnnz (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : d < 0) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnnp (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : d < 0) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnzn (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : d = 0) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnzz (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : d = 0) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnzp (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : d = 0) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnpn (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : 0 < d) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnpz (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : 0 < d) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pnpp (a b c d : ℤ) (h0 : 0 < c) (h1 : b < 0) (h2 : 0 < d) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pznn (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : d < 0) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pznz (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : d < 0) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pznp (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : d < 0) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pzzn (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : d = 0) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pzzz (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : d = 0) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pzzp (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : d = 0) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pzpn (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : 0 < d) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pzpz (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : 0 < d) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pzpp (a b c d : ℤ) (h0 : 0 < c) (h1 : b = 0) (h2 : 0 < d) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_ppnn (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : d < 0) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_ppnz (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : d < 0) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_ppnp (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : d < 0) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_ppzn (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : d = 0) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_ppzz (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : d = 0) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_ppzp (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : d = 0) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pppn (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : 0 < d) (h3 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pppz (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : 0 < d) (h3 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_pppp (a b c d : ℤ) (h0 : 0 < c) (h1 : 0 < b) (h2 : 0 < d) (h3 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznnn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : d < 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznnz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : d < 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznnp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : d < 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznzn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : d = 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznzz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : d = 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznzp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : d = 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznpn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : 0 < d) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznpz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : 0 < d) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zznpp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b < 0) (h3 : 0 < d) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzznn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : d < 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzznz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : d < 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzznp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : d < 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzzzn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : d = 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzzzz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : d = 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzzzp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : d = 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzzpn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : 0 < d) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzzpz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : 0 < d) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzzpp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : b = 0) (h3 : 0 < d) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzpnn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : d < 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzpnz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : d < 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzpnp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : d < 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzpzn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : d = 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzpzz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : d = 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzpzp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : d = 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzppn (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : 0 < d) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzppz (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : 0 < d) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zzppp (a b c d : ℤ) (h0 : c = 0) (h1 : a = 0) (h2 : 0 < b) (h3 : 0 < d) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnnn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : d < 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnnz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : d < 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnnp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : d < 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnzn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : d = 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnzz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : d = 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnzp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : d = 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnpn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : 0 < d) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnpz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : 0 < d) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpnpp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b < 0) (h3 : 0 < d) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpznn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : d < 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpznz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : d < 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpznp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : d < 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpzzn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : d = 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpzzz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : d = 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpzzp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : d = 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpzpn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : 0 < d) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpzpz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : 0 < d) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpzpp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : b = 0) (h3 : 0 < d) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zppnn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : d < 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zppnz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : d < 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zppnp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : d < 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zppzn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : d = 0) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zppzz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : d = 0) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zppzp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : d = 0) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpppn (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < d) (h4 : a < 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpppz (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < d) (h4 : a = 0) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 400000 in
theorem tt_eq_ttG_r_zpppp (a b c d : ℤ) (h0 : c = 0) (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < d) (h4 : 0 < a) :
    Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
  simp only [Tt, TtG, lSrU, rU]
  try simp (disch := (dsimp only; omega)) only [sym_pos' cnn_T1, sym_neg' cnn_T1, sym_pos' cnn_T2, sym_neg' cnn_T2, sym_pos' cnn_T3, sym_neg' cnn_T3, sym_pos' cnn_T4, sym_neg' cnn_T4, sym_pos' cnn_G, sym_neg' cnn_G, sym_pos' cnn_B, sym_neg' cnn_B]
  try simp only [sym, T1r, T2r, T3r, T4r, Gr, Br, wG, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

/-- **`(15) = (16)`, second form**: `T̃ = −G − SGU + T₁(1 − U) + (1/12)[a − d = c = −b; d ≤ 0 < a](1 − U)`. -/
theorem tt_eq_ttG (M : Mat) : Tt M = TtG M := by
  refine even_reduce Tt_neg TtG_neg (fun a b c d hc => ?_) (fun a b d ha => ?_) M
  · rcases lt_trichotomy (b) 0 with h1 | h1 | h1 <;> rcases lt_trichotomy (d) 0 with h2 | h2 | h2 <;> rcases lt_trichotomy (a) 0 with h3 | h3 | h3 <;>
    first | exact tt_eq_ttG_r_pnnn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnnz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnnp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnzn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnzz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnzp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnpn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnpz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pnpp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pznn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pznz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pznp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pzzn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pzzz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pzzp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pzpn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pzpz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pzpp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_ppnn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_ppnz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_ppnp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_ppzn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_ppzz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_ppzp a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pppn a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pppz a b c d hc h1 h2 h3 | exact tt_eq_ttG_r_pppp a b c d hc h1 h2 h3
  · have hz : ∀ c : ℤ, c = 0 → Tt ⟨a, b, c, d⟩ = TtG ⟨a, b, c, d⟩ := by
      intro c hc0
      rcases (show a = 0 ∨ 0 < a by omega) with ha' | ha' <;> rcases lt_trichotomy (b) 0 with h1 | h1 | h1 <;> rcases lt_trichotomy (d) 0 with h2 | h2 | h2 <;> rcases lt_trichotomy (a) 0 with h3 | h3 | h3 <;>
      first | exact tt_eq_ttG_r_zznnn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznnz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznnp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznzn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznzz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznzp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznpn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznpz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zznpp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzznn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzznz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzznp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzzzn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzzzz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzzzp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzzpn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzzpz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzzpp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzpnn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzpnz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzpnp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzpzn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzpzz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzpzp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzppn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzppz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zzppp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnnn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnnz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnnp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnzn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnzz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnzp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnpn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnpz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpnpp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpznn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpznz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpznp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpzzn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpzzz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpzzp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpzpn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpzpz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpzpp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zppnn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zppnz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zppnp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zppzn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zppzz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zppzp a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpppn a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpppz a b c d hc0 ha' h1 h2 h3 | exact tt_eq_ttG_r_zpppp a b c d hc0 ha' h1 h2 h3
    exact hz 0 rfl
-- END regions G

end RH.EichlerSelberg
